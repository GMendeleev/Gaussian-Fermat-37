# Gaussian Fermat 37 revision

- Added the substitution z = −c, an iteration lemma for fixed L and S,
  the closed valuation formula, and the positive-multiple argument.
- Clarified the two field automorphisms, residue maps, Hasse index,
  circular unit quotient, local integrality and archimedean places.
- Added the determinant slope 16 check (6, 1, 0) and retained the
  independent all-slope counts (103, 13, 0). Both scripts assert the counts.
- Added Gaussian37.lean and Appendix C. Lean proves the exponent reduction,
  selected arithmetic checks and the abstract iteration contradiction.
  The inference from a Gaussian counterexample to the finite list with
  successor closure (FieldBridge) is not proved in Lean. In particular
  the residue computations do not themselves prove that implication.
- The mathematical derivation is in Sections 1–7. No specific fatal
  inference was identified in this review. Independent review is still
  appropriate. No claim of priority or complete formalization is made.

## Reproduce

Run in this directory with Python 3.9+ and Lean 4.24.0.

    python verify37.py
    python audit37.py
    lean Gaussian37.lean

Compare with verify.log, audit.log and lean.log. The toolchain file pins
the Lean version when using elan. No Mathlib or Python packages are required.
