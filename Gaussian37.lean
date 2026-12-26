import Std

/-! Gaussian Fermat at multiples of 37. Lean 4.24.0, standard library only.
The multiplication law, finite checks and abstract iteration are proved below.
The number-field argument producing a bounded, successor-closed set of
valuations from a counterexample is an explicit hypothesis. See Sections 4–7.
-/
namespace Gaussian37
structure GInt where
  re : Int
  im : Int

namespace GInt
instance : Zero GInt := ⟨⟨0,0⟩⟩
instance : One GInt := ⟨⟨1,0⟩⟩
instance : Add GInt := ⟨fun a b => ⟨a.re+b.re,a.im+b.im⟩⟩
instance : Mul GInt := ⟨fun a b =>
  ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩⟩
def power (a : GInt) : Nat → GInt
  | 0 => 1
  | n+1 => power a n * a
instance : Pow GInt Nat := ⟨power⟩

theorem mr (a b : GInt) : (a*b).re = a.re*b.re - a.im*b.im := rfl
theorem mi (a b : GInt) : (a*b).im = a.re*b.im + a.im*b.re := rfl
theorem one_re : (1 : GInt).re = 1 := rfl
theorem one_im : (1 : GInt).im = 0 := rfl

theorem assoc (a b c : GInt) : a * b * c = a * (b * c) := by
  change GInt.mk _ _ = GInt.mk _ _
  congr 1 <;> simp only [mr, mi] <;> grind

theorem power_add (a : GInt) (m n : Nat) :
    a ^ (m+n) = a ^ m * a ^ n := by
  induction n with
  | zero =>
    change a ^ m = a ^ m * (1 : GInt)
    generalize a ^ m = b
    cases b
    change GInt.mk _ _ = GInt.mk _ _
    congr 1 <;> simp only [one_re, one_im] <;> grind
  | succ n ih =>
    change a ^ (m+n) * a = a ^ m * (a ^ n * a)
    rw [ih, assoc]

theorem power_mul (a : GInt) (m n : Nat) :
    a ^ (m*n) = (a ^ m) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, power_add, ih]
    rfl

def norm (a : GInt) : Int := a.re*a.re + a.im*a.im
theorem norm_mul (a b : GInt) : norm (a*b) = norm a * norm b := by
  simp only [norm, mr, mi]
  grind

theorem norm_ne {a : GInt} (ha : a ≠ 0) : norm a ≠ 0 := by
  intro h
  unfold norm at h
  have sq (x : Int) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have hx : 0 ≤ -x := by omega
      have hh := Int.mul_nonneg hx hx
      grind
  have hr := sq a.re
  have hi := sq a.im
  have xr : a.re * a.re = 0 := by omega
  have xi : a.im * a.im = 0 := by omega
  have r := (Int.mul_eq_zero.mp xr).elim id id
  have i := (Int.mul_eq_zero.mp xi).elim id id
  apply ha
  cases a
  simp at r i
  subst_vars
  rfl

theorem power_ne {a : GInt} (n : Nat) (ha : a ≠ 0) : a ^ n ≠ 0 := by
  induction n with
  | zero => exact fun h => absurd (congrArg GInt.re h) (by decide : (1:Int) ≠ 0)
  | succ n ih =>
    intro h
    change a ^ n * a = 0 at h
    have hz := congrArg norm h
    rw [norm_mul] at hz
    exact (Int.mul_eq_zero.mp hz).elim (norm_ne ih) (norm_ne ha)
end GInt

def Holds (k : Nat) : Prop :=
  ∀ a b c : GInt, a ≠ 0 → b ≠ 0 → c ≠ 0 → a^k + b^k ≠ c^k

theorem multiples {k : Nat} (h : Holds k) (n : Nat) : Holds (k*n) := by
  intro a b c ha hb hc heq
  rw [Nat.mul_comm k n, GInt.power_mul, GInt.power_mul, GInt.power_mul] at heq
  exact h _ _ _ (GInt.power_ne n ha) (GInt.power_ne n hb) (GInt.power_ne n hc) heq

theorem family_iff : Holds 37 ↔ ∀ n : Nat, 0 < n → Holds (37*n) := by
  constructor
  · exact fun h n _ => multiples h n
  · intro h
    simpa only [Nat.mul_one] using h 1 Nat.one_pos

theorem paper_form {k : Nat} (hk : Holds k) (a b c : GInt)
    (h : a ^ k + b ^ k = c ^ k) : a * b * c = 0 := by
  have zl (x : GInt) : 0 * x = 0 := by
    change GInt.mk (0*x.re - 0*x.im) (0*x.im + 0*x.re) = GInt.mk 0 0
    simp
  have zr (x : GInt) : x * 0 = 0 := by
    change GInt.mk (x.re*0 - x.im*0) (x.re*0 + x.im*0) = GInt.mk 0 0
    simp
  by_cases ha : a = 0
  · subst a; simp only [zl]
  by_cases hb : b = 0
  · subst b; simp only [zl, zr]
  by_cases hc : c = 0
  · subst c; simp only [zr]
  exact (hk a b c ha hb hc h).elim

theorem fermat37n (base37 : Holds 37) (n : Nat) (hn : 0 < n)
    (a b c : GInt) (h : a^(37*n) + b^(37*n) = c^(37*n)) : a*b*c = 0 :=
  paper_form (family_iff.mp base37 n hn) a b c h

def height (m : Nat) : Nat → Nat
  | 0 => m
  | n+1 => 2*height m n - 37

theorem closed_form (m : Nat) (hm : 37 < m) (n : Nat) :
    height m n = 37 + 2^n*(m-37) := by
  induction n with
  | zero => simp [height]; omega
  | succ n ih =>
    rw [height, ih, Nat.pow_succ, Nat.mul_right_comm (2^n) 2 (m-37)]
    omega

theorem growth (m : Nat) (hm : 37 < m) (n : Nat) : m+n ≤ height m n := by
  induction n with
  | zero => simp [height]
  | succ n ih => rw [height]; omega

/-- V is the finite list of possible valuations at one fixed P for one fixed S. -/
theorem no_iteration (V : List Nat) (m : Nat) (hm : 37 < m) (start : m ∈ V)
    (step : ∀ v ∈ V, 37 < v → 2*v-37 ∈ V) : False := by
  have mem (n : Nat) : height m n ∈ V := by
    induction n with
    | zero => exact start
    | succ n ih =>
      have := growth m hm n
      exact step _ ih (by omega)
  have bound (xs : List Nat) (x : Nat) (hx : x ∈ xs) : x ≤ xs.sum := by
    induction xs with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.mem_cons] at hx
      rw [List.sum_cons]
      rcases hx with h | h
      · omega
      · have := ih h; omega
  have := bound V _ (mem V.sum)
  have := growth m hm V.sum
  omega

namespace Residues
-- At Q_s and exceptional j, the entry is (f_a/t)^4 in F_149.
-- All indices are one-based. Only nonexceptional columns are compared.
def D (r : Nat) : Nat := (300 - ((5^r)%149 + (5^(37-r%37))%149)) % 149
def entry (s j a : Nat) : Nat :=
  (((D (s*j) + 149 - D (s*a)) * (D (s*a)^147 % 149)) % 149)^4 % 149
def agrees (n j k : Nat) : Bool :=
  let cols := ((List.range n).map (·+1)).filter (fun a => a != j && a != k)
  match cols with
  | [] => true
  | b :: rest => rest.all fun a =>
    (entry 1 j a * (entry 2 k b)^16)%149 ==
    (entry 1 j b * (entry 2 k a)^16)%149
def indices := (List.range 18).map (·+1)
def survivors (n : Nat) : Nat :=
  (indices.flatMap fun j => indices.filter fun k => agrees n j k).length

set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
theorem slope : 36 % 37 = (16*30)%37 := by decide
-- Section 1: assign 6+i and 6-i to x, y, z or no base.
def H : List Nat := [1,44,105,148]
def P (a b j : Nat) : Nat :=
  ((if a == j then 50 else 1) * (if b == j then 111 else 1))%149
def slot (a b h k : Nat) : Bool :=
  let x := h * (P a b 1)^147 % 149
  let y := k * (P a b 0)^147 % 149
  (x^37+y^37)%149 == 0 &&
  (if (x+y)%149 == 0 then
     H.contains ((37*x^36*(P a b 2)^147)%149)
   else H.contains (((x+y)*P a b 2)%149))
def hits : List (Nat × Nat × Nat × Nat) :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
    H.flatMap fun h => H.filterMap fun k =>
      if slot a b h k then some (a,b,h,k) else none
theorem forced : hits = [(2,2,1,148),(2,2,44,105),(2,2,105,44),(2,2,148,1)] := by
  decide +kernel

-- Section 3: signed character sums evaluated modulo 37².
def charSum (k : Nat) : Nat :=
  (List.range 74).foldl (fun s j =>
    let a := 2*j+1
    let sign := if j%2 == 0 then 1 else 1368
    (s + sign*a*(a^(37*k)%1369))%1369) 0
def residues : List Nat :=
  (List.range 17).map fun j => ((charSum (2*j+2) / 37)*28)%37
theorem factors :
    ((List.range 17).all fun j => (charSum (2*j+2))%37 == 0) = true ∧
    residues = [19,16,12,29,8,24,30,3,35,24,29,19,5,4,27,29,2] := by
  decide +kernel
theorem residue_order : 5^37 % 149 = 1 ∧ 44^2 % 149 = 148 := by decide
theorem counts : survivors 3 = 6 ∧ survivors 4 = 1 ∧ survivors 5 = 0 := by
  decide +kernel

def nonconstant (s j : Nat) : Bool :=
  let cols := indices.filter (· != j)
  cols.any fun a => cols.any fun b => entry s j a != entry s j b

theorem single : (indices.all fun j => nonconstant 1 j && nonconstant 2 j) = true := by
  decide +kernel
end Residues

/-- External implication from Sections 1–7. For a counterexample, take V
to list the valuations from admissible t at one fixed prime, with L and S
fixed. This includes the unformalized number theory, S-unit finiteness,
and the connection between the residue checks and those number fields. -/
def FieldBridge : Prop :=
  ∀ a b c : GInt, a ≠ 0 → b ≠ 0 → c ≠ 0 → a^37 + b^37 = c^37 →
  ∃ (V : List Nat) (m : Nat), 37 < m ∧ m ∈ V ∧
    ∀ v ∈ V, 37 < v → 2*v-37 ∈ V

theorem base37_of_bridge (bridge : FieldBridge) : Holds 37 := by
  intro a b c ha hb hc h
  obtain ⟨V,m,hm,start,step⟩ := bridge a b c ha hb hc h
  exact no_iteration V m hm start step

theorem paper37 (bridge : FieldBridge) (n : Nat) (hn : 0 < n)
    (a b c : GInt) (h : a^(37*n) + b^(37*n) = c^(37*n)) : a*b*c = 0 :=
  fermat37n (base37_of_bridge bridge) n hn a b c h
end Gaussian37

#print Gaussian37.FieldBridge
#print axioms Gaussian37.Residues.forced
#print axioms Gaussian37.Residues.factors
#print axioms Gaussian37.Residues.counts
#print axioms Gaussian37.Residues.single
#print axioms Gaussian37.closed_form
#print axioms Gaussian37.no_iteration
#print axioms Gaussian37.family_iff
#print axioms Gaussian37.paper37
#check Gaussian37.fermat37n
#check Gaussian37.paper37
