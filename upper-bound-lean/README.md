# An Upper Bound of `7.06780` for the Tight Alternating Knot Constant (`C_{22b}`)

This directory contains a Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `TightKnotC22b.c22b_alternating_torus_knot_ropelength_bound`: for every integer $n \ge 1$, there exists a simple closed curve of thickness at least $1$ ($\Delta(\gamma) \ge 1$) in $\mathbb{R}^3$, ambient isotopic to the standard alternating torus knot $T(2, 4880n + 3)$, with contour length at most $(706780/100000)(4880n + 3) + 1352/10$. Combined with Murasugi's (1987) crossing-number theorem and taking $n \to \infty$, this implies $C_{22b} \le 7.06780$.

## Mathematical Background and Result

For a smooth (or $C^{1,1}$) simple closed curve $\gamma \subset \mathbb{R}^3$, its **thickness** $\Delta(\gamma)$ (Gonzalez–Maddocks 1999; Cantarella–Kusner–Sullivan 2002) is the infimum over all distinct triples of points on $\gamma$ of the circumradius of the triangle they span, equivalently the supremum of $\tau > 0$ such that

$$2\tau\,\|(\gamma(s_2) - \gamma(s_1)) \times (\gamma(s_3) - \gamma(s_1))\| \le \|\gamma(s_2) - \gamma(s_1)\|\,\|\gamma(s_3) - \gamma(s_2)\|\,\|\gamma(s_1) - \gamma(s_3)\|$$

for all $s_1, s_2, s_3$. Its **ropelength** is $L(\gamma) / \Delta(\gamma)$.

Constant `22b` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/22b.html) is the largest constant $C_{22b}$ such that $R(K) := \inf_{\gamma \in K} L(\gamma)/\Delta(\gamma) \ge C_{22b}\,\mathrm{cr}(K)$ for every nontrivial alternating knot or link $K$ of crossing number $\mathrm{cr}(K)$. Selected upper bounds on `22b` (snapshot December 2026; asterisks `*` mark limited verification under `teorth/optimizationproblems` conventions; this repository is currently unreviewed):

| Source | Finite bound | Limiting bound |
| :--- | :--- | :--- |
| Huh–Kim–Oh (2018) | — | $7.63$ |
| `[Claude2026]` (code in `YouhuaLi/tight-alternating-knot-constant`) | — | $7.2012719^*$ |
| Pinho (2026) | — | $7.090412^*$ |
| Kharlamova et al. (SCiEL 2026) | — | $7.087662112^*$ |
| Pinho (2026b) | $7.184572832^*$ | $7.087559024^*$ |
| Kharlamova et al. (SCiEL 2026b) | $7.087035280^*$ ($T(2, 12891)$) | $7.0782077^*$ |
| **This formalization** | $< 7.081649^*$ ($n = 2$, $T(2, 9763)$) | $7.06780^*$ |

For every odd $c \ge 3$, the standard closure of the two-strand braid $\sigma_1^c$ is a reduced alternating diagram of $T(2, c)$ with $c$ crossings, so $\mathrm{cr}(T(2, c)) = c$ by Murasugi (1987, Theorems A and B). Hence every $n \ge 1$ in `TightKnotC22b.c22b_alternating_torus_knot_ropelength_bound` (with $c_n = 4880n + 3$) yields $R(T(2, c_n)) / c_n \le 7.06780 + 135.2 / c_n$. In particular, $n = 2$ ($T(2, 9763)$) already gives a valid finite upper bound $C_{22b} \le R(T(2, 9763))/9763 < 7.081649$, and letting $n \to \infty$ gives $C_{22b} \le 706780 / 100000 = 7.06780$.

Building on the phase-modulated four-strand superhelix of Kharlamova et al. (SCiEL 2026b, up to 10 harmonics at twist ratio $N = 1611/35$), this construction extends the modulation to 24 harmonics and chooses the twist ratio $N = 1220/31$ (`paramP = 1220`, `paramQ = 31`) with a split-cap closure and formalizes the curvature, separation, length, and ambient-isotopy certificates in Lean 4 using precomputed harmonic lookup tables (`HarmTable*`) and integer interval arithmetic at scale $2^{48}$.

## Proof Architecture

The proof has three geometric components, assembled in `Solution.lean` via `C22b.IsotopyCap` (modules abbreviated):

1. **Superhelix Body** (`C22b.Defs`, `C22b.Thickness`, `C22b.IntervalArith`, `C22b.OctantTrig*`, `C22b.CertParams`, `C22b.SuperhelixBase`, `C22b.SuperhelixDef`, `C22b.HarmTable*`, `C22b.FlatCover`, `C22b.SuperhelixDist*`, `C22b.SuperhelixLen*`):
   - Implements fixed-point integer interval arithmetic at scale $2^{48}$ (`Iv`, `fadd`, `fmul`, `fcosSinIv`, `evalCosSin24`) and precomputed harmonic tables.
   - Parameterizes the 24-harmonic four-strand superhelix at $N = 1220/31$ and certifies curvature $\kappa \le 1$, speed bounds, intra-/inter-strand separation ($\ge 2$ at arc distance $\ge \pi$), and the per-period arc-length integral upper bound (`strandLen_sum_le`).
2. **Closing the Four Strands and Global Thickness** (`C22b.CapGeom`, `C22b.CapDefs`, `C22b.CapCert*`, `C22b.CapSep*`, `C22b.PieceChain`, `C22b.LoopClose`, `C22b.CurveDef`, `C22b.CurveLoop`, `C22b.ArcLength`, `C22b.KnotThick`, `C22b.KnotImage`):
   - Joins the four helical body strands ($1220n$ modulation periods, $31n$ superhelix turns) via $C^1$-matched circular fillets, vertical spacers, and semicircular bridges into a 20-piece closed curve `rawLoop n hn` of total length at most $(706780/100000)(4880n + 3) + 1352/10$ (`rawLoop_len_le`), with combined cap length at most $1352/10$ (`capTotalLen_le`).
   - Reflects across $y = 0$ (preserving length and thickness) to match the orientation of `stdTorusKnot`, and derives global 3-point thickness $\Delta \ge 1$ (`ArcPiece.closeLoop`) from local curvature $\kappa \le 1$ and far-chord separation $\ge 2$ across all $20 \times 20$ arc pairs (`thickKnotCurve`).
3. **Explicit $\mathbb{R}^3$ Ambient Isotopy to `stdTorusKnot (4880 * n + 3)`** (`C22b.VZMono`, `C22b.IsotopyElem`, `C22b.IsotopyPwl*`, `C22b.IsotopyFan`, `C22b.IsotopyTorus*`, `C22b.IsotopyGraph`, `C22b.IsotopyTopModel`, `C22b.IsotopyCapBody*`, `C22b.IsotopyCapTop*`, `C22b.IsotopyBotModel*`, `C22b.IsotopyBotWarps*`, `C22b.IsotopyCapBot`, `C22b.IsotopyCap`):
   - Certifies strict vertical monotonicity `strandVZ > 0` (`VZMono`), unwinds the $31n$ superhelix turns onto an 8-arc intermediate model (`body_full_to_preFan`), deforms the top and bottom caps onto model arcs via half-space graph isotopies and a fan homeomorphism (`isotopy_top_caps_and_hFan`, `isotopy_bot_caps`), and applies a circle warp onto `stdTorusKnot (4880 * n + 3)` (`thickKnotCurve_ambientIsotopic`).

`Solution.lean` combines `rawLoop_len_le`, `thickKnotCurve`, and `thickKnotCurve_ambientIsotopic` into `TightKnotC22b.c22b_alternating_torus_knot_ropelength_bound`.

## Verification, Scope, and Building

Toolchain: Lean 4.36.0 with Mathlib v4.36.0 (pinned commit `fc4f59e5` in `lakefile.toml`).

- `Solution.lean` and its 136 transitively imported modules contain no `sorry` or `native_decide`; `Solution.lean` does not import `Challenge.lean`. Interval certificate checks use `decide +kernel`.
- **External steps**: Lean verifies the 3D curves, 3-point circumradius thickness $\Delta \ge 1$, contour-length bound, and ambient isotopy to `stdTorusKnot (4880 * n + 3)`. The 3-point thickness inequality directly matches the definition used for constant `22b` (for regular curves, its equivalence with normal injectivity radius is established in Cantarella–Kusner–Sullivan 2002, Lemma 2). The crossing number $\mathrm{cr}(T(2, c)) = c$ for odd $c \ge 3$ (Murasugi 1987, Theorems A and B) and the limiting deduction $C_{22b} \le 7.06780$ are cited results and a short deduction carried out outside Lean (see `formalization.yaml` `fidelity`).
- **Certificate generation**: Offline optimization scripts that produced the 24-harmonic and cap parameters are not included.
- **Review status**: This repository has not undergone independent human review (`formalization.yaml` `review.status: unreviewed`).
- **Checksums and external checking**: `SHA256SUMS.txt` covers the 146 other files inside `upper-bound-lean/`. `AxiomAudit.lean` prints the axioms of `TightKnotC22b.c22b_alternating_torus_knot_ropelength_bound` (`propext`, `Classical.choice`, `Quot.sound`); it is not in `defaultTargets` and must be built separately. `comparator.json` configures external checking via Comparator (not executed by `lake build`).

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

Running `lake build` compiles `Challenge.lean` (producing an expected warning for its single intentional Comparator `sorry` placeholder) and `Solution.lean`.

## References

Full citations and persistent identifiers (Murasugi 1987, Gonzalez–Maddocks 1999, Cantarella–Kusner–Sullivan 2002, Huh–Kim–Oh 2018, Kim–Oh–Huh 2024, `[Claude2026]`, Pinho 2026/2026b, Kharlamova et al. SCiEL 2026/2026b) are listed in [`formalization.yaml`](formalization.yaml).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
