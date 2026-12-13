# Tight Alternating Knot Constant (`C_22b`)

Lean 4.36.0 (+ Mathlib v4.36.0) formalizations of bounds on the tight alternating knot constant $C_{22b}$ ([`teorth/optimizationproblems` constant `22b`](https://teorth.github.io/optimizationproblems/constants/22b.html)).

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | $C_{22b} \le \frac{706780}{100000} = 7.06780$ | `TightKnotC22b.c22b_alternating_torus_knot_ropelength_bound` | `upper-bound-lean/comparator.json` |

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for mathematical background, proof architecture, scope, and build instructions.

## Building

```bash
cd upper-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
