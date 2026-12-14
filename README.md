# Analytic convergence of the symmetric-group KP series

This preprint gives an analytic version of [Karp and Purbhoo, Problem 5.26, §5.5, arXiv v2, p. 68](https://arxiv.org/pdf/2309.04645v2#page=68). Absolute summability of reciprocal parameters suffices for a commutative Banach-algebra-valued analytic KP function. The paper also identifies sharp convergence conditions for the truncations in normalized regular Schatten norms and constructs a scalar trace-class Sato realization with an ordinary Wronskian approximation. It does not classify every fiber or prove that one fixed finite-dimensional space has the infinite product as its ordinary Wronskian.

[PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean core](lean/LastTouch.lean)

Lean checks finite forced-image and branching counts only. The exact Python scripts check finite support counts, trace moments, finite Hirota residues, hook signs, and Wronskian identities. The analytic limit arguments and the infinite-dimensional realization are paper proofs.

```sh
python3 -I verification/verify.py
python3 -I verification/independent.py
cd lean
lake update
lake exe cache get
lake env lean -j1 -DwarningAsError=true LastTouch.lean
```

AI assistance was used in mathematical exploration, drafting, and verification. Internal checks do not constitute external peer review.
