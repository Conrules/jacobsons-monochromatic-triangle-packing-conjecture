# Jacobson's monochromatic triangle-packing conjecture

Chengshuo Qiao, Zhijun Lu, Qirui Ying

This repository contains the paper, its independent exact-arithmetic verifiers, and a Lean formalization of the asymptotic equality `J(n) = (1/20 + o(1)) n²`.

- [Paper (PDF)](paper/manuscript/jacobson.pdf) and [LaTeX source](paper/manuscript/jacobson.tex)
- [Paper code, certificate data, and reproduction commands](paper/source.md)
- [Lean theorem statement](lean/Jacobson/Statement.lean), [proof](lean/Jacobson/CertificateTwoVarianceIntegerAssembly.lean), and [kernel receipts](lean/verification/kernel-receipts.json)

## Lean verification

The project uses Lean and Mathlib v4.33.1. Its rounding proof imports the separate [Alon–Kim Lean project](https://github.com/Conrules/alon-kim-lean). Check out [its release commit](https://github.com/Conrules/alon-kim-lean/commit/5b39a54837f3b6050414b33bae5fffc994b819e1) in a directory named `alon-kim-lean` next to this repository. The pinned Mathlib revision is recorded in [the Lake manifest](lean/lake-manifest.json).

Run these commands from the `lean/` directory with the declared toolchain.

```sh
lake build +Jacobson.CertificateTwoVarianceIntegerAudit:olean
lake env lean --trust=0 Jacobson/CertificateTwoVarianceIntegerAudit.lean
```

The audit prints the axioms of `Jacobson.Manuscript.asymptotic_of_frozen_integer_certificates`. The recorded acceptance used compiled dependencies and lists `propext`, `Classical.choice`, and `Quot.sound`. A full build from an empty cache has yet to be recorded. The generated certificate sources are included and a fresh build can require substantial time and memory.
