# Tight Alternating Knot Constant (`C_22b`)

A Lean 4.36.0 (`Mathlib v4.36.0`) formalization establishing a family of alternating torus-knot embeddings of thickness $\ge 1$ (unit tube radius) with explicit contour-length bounds for [`teorth/optimizationproblems` constant `22b`](https://teorth.github.io/optimizationproblems/constants/22b.html). Combined with Murasugi's (1987) crossing-number theorem $\mathrm{cr}(T(2, c)) = c$ (for odd $c \ge 3$) and taking $n \to \infty$, this implies $C_{22b} \le 706780/100000 = 7.06780$.

## Contents

| Directory | Implied Bound | Main Theorem | Comparator Config |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | $C_{22b} \le \frac{706780}{100000} = 7.06780$ | `TightKnotC22b.c22b_alternating_torus_knot_ropelength_bound` | `upper-bound-lean/comparator.json` |

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for details.

## Building

```bash
cd upper-bound-lean
lake exe cache get
lake build
lake build AxiomAudit
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This work is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
