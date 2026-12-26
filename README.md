# Gaussian Fermat 37

[Read the research draft](Gaussian37Reviewed.pdf) · [View the Lean file](Gaussian37.lean) · [Related exponent-29 project](https://github.com/GMendeleev/Gaussian-Fermat-29)

This project investigates whether, for every positive integer $n$ and all Gaussian integers $a,b,c$,

$$a^{37n}+b^{37n}=c^{37n} \implies abc=0.$$

## Status

**Proposed proof under review.** The draft uses reduction modulo 149, cyclotomic units and an iteration in a fixed number field. The Lean formalization is partial. Its final theorem assumes `FieldBridge`, the number-field implication discussed in Appendix C. The computational checks alone do not establish this implication.

## Reproduce the checks

Use Python 3.9 or newer with assertions enabled and Lean 4.24.0. Run from the repository directory.

```sh
python verify37.py
python audit37.py
lean Gaussian37.lean
```

Compare the output with [verify.log](verify.log), [audit.log](audit.log) and [lean.log](lean.log).

The [Typst source](Gaussian37Reviewed.typ) and [revision notes](CHANGELOG.md) are included. This project was developed with ChatGPT assistance. Independent review of Sections 2–6 is welcome through GitHub Issues.
