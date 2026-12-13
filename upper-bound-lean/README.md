# TightKnotC22b: Upper Bound `C_{22b} <= 7.06780` for the Tight Alternating Knot Constant

This repository contains a self-contained Lean 4.36.0 (+ Mathlib v4.36.0) formalization proving `TightKnotC22b.c22b_alternating_torus_knot_ropelength_bound`: for every $n \ge 1$, there exists a simple closed curve of thickness at least $1$ ($\Delta(\gamma) \ge 1$) in $\mathbb{R}^3$, ambient isotopic to the alternating torus knot $T(2, 4880n + 3)$, of contour length at most $(706780/100000)(4880n + 3) + 1352/10$, yielding $C_{22b} \le 7.06780$. All interval-arithmetic, curvature, separation, length, and ambient-isotopy steps are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Mathematical Background & Result

For a smooth (or $C^{1,1}$) simple closed curve $\gamma \subset \mathbb{R}^3$, its **thickness** $\Delta(\gamma)$ in the sense of Cantarella–Kusner–Sullivan (2002) is the infimum over all distinct triples of points on $\gamma$ of the circumradius of the triangle they span (equivalently, the supremum of $\tau > 0$ such that $2\tau \|(\gamma(s_2)-\gamma(s_1)) \times (\gamma(s_3)-\gamma(s_1))\| \le \|\gamma(s_2)-\gamma(s_1)\|\,\|\gamma(s_3)-\gamma(s_2)\|\,\|\gamma(s_1)-\gamma(s_3)\|$ for all $s_1, s_2, s_3$). Its **ropelength** is $L(\gamma)/\Delta(\gamma)$.

Constant `22b` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/22b.html) is the largest constant $C_{22b}$ such that the ropelength $R(K) := \inf_{\gamma \in K} L(\gamma)/\Delta(\gamma)$ satisfies $R(K) \ge C_{22b}\,\mathrm{cr}(K)$ for every nontrivial alternating knot or link $K$ of crossing number $\mathrm{cr}(K)$. Prior recorded upper bounds on `22b` (where an asterisk `*` indicates the catalog's current verification status on `teorth/optimizationproblems`) include $7.63$ (Huh–Kim–Oh 2018), $7.2012719^*$ (`[Claude2026]`, Claude Opus 5.5; code in `YouhuaLi/tight-alternating-knot-constant`), $7.090412^*$ (Pinho 2026), $7.087662112^*$ (SCiEL 2026), $7.184572832^*$ finite / $7.087559024^*$ limiting (Pinho 2026b), and $7.087035280^*$ finite ($T(2, 12891)$) / $7.0782077^*$ limiting (SCiEL 2026b).

This formalization proves `TightKnotC22b.c22b_alternating_torus_knot_ropelength_bound`: for every integer $n \ge 1$, there exists an $L$-periodic, $1$-Lipschitz simple closed curve $C$ of thickness at least $1$ ($\Delta(\gamma) \ge 1$) in $\mathbb{R}^3$, ambient isotopic in $\mathbb{R}^3$ to the standard alternating torus knot $T(2, 4880n + 3)$, with

$$L \le \frac{706780}{100000}\,(4880n + 3) + \frac{1352}{10}.$$

For every odd $c \ge 3$, the standard closure of the two-strand braid $\sigma_1^c$ gives a reduced alternating diagram of $T(2, c)$ with $c$ crossings; by the minimality of crossing numbers of reduced alternating diagrams (Murasugi 1987, Theorems A and B), $\mathrm{cr}(T(2, c)) = c$. Since `ThickClosedCurve L 1` certifies contour length at most $L$ and thickness $\Delta(\gamma) \ge 1$, every $n \ge 1$ satisfies $R(T(2, 4880n + 3)) / (4880n + 3) \le 7.06780 + 135.2 / (4880n + 3)$, yielding:

- **Finite $n = 2$ ($T(2, 9763)$)**: $R(T(2, 9763)) / 9763 \le 7.06780 + 135.2 / 9763 < 7.081649$ (below the prior finite candidate $7.087035280^*$ of SCiEL 2026b);
- **Limiting bound ($n \to \infty$)**: $C_{22b} \le 706780 / 100000 = 7.06780$ (below the prior limiting candidate $7.0782077^*$ of SCiEL 2026b).

## Proof Architecture

The main theorem in `Solution.lean` imports `C22b.IsotopyCap` and combines four self-contained formal components over Mathlib:

1. **Interval Arithmetic, 3-Point Thickness Reduction & Superhelix Body (`C22b.Defs`, `C22b.Thickness`, `C22b.IntervalArith`, `C22b.CertParams`, `C22b.SuperhelixDef`, `C22b.SuperhelixDist*`, `C22b.SuperhelixLen*`)**:
   - Implements fixed-point $2^{48}$-scaled integer interval arithmetic (`Iv`, `fadd`, `fmul`, `fcosSinIv`, `evalCosSin24`) checked inside the Lean kernel (`decide`, no `native_decide`).
   - Parameterizes a 24-harmonic Fourier-modulated four-strand superhelix at twist ratio $N = 1220/31$ (`paramP = 1220`, `paramQ = 31`).
   - Certifies pointwise curvature $\kappa \le 1$, speed bounds, pairwise intra-strand and inter-strand separation ($\ge 2$ at arc distance $\ge \pi$), and the per-period arc-length integral upper bound (`strandLen_sum_le`).
2. **Split-Cap Closure & Global $20 \times 20$ Thickness Certification (`C22b.CapGeom`, `C22b.CapDefs`, `C22b.CapCertSmall`, `C22b.CapCertOO*`, `C22b.CapCertOI*`, `C22b.CapCertIO*`, `C22b.CapSepBase`, `C22b.CapSep`, `C22b.CapArcSep`, `C22b.PieceChain`, `C22b.LoopClose`, `C22b.CurveDef`, `C22b.CurveLoop`, `C22b.ArcLength`, `C22b.KnotThick`, `C22b.KnotImage`)**:
   - Joins the four helical body strands (each spanning $1220n$ modulation periods and $31n$ superhelix turns around the axis) via $C^1$-matched circular fillets, vertical spacers, and semicircular bridges into a 20-piece closed curve `rawLoop n hn` with certified cap overhead `capTotalLen <= 1352 / 10` (`rawLoop_len_le`), then reflects across the plane $y = 0$ (preserving contour length and thickness) to form `thickKnotCurve` matching the standard torus knot embedding.
   - Proves global 3-point circumradius thickness $\Delta \ge 1$ (`ArcPiece.closeLoop`) from local curvature $\kappa \le 1$ and global far-chord separation $\ge 2$ across all $20 \times 20$ arc pairs (`thickKnotCurve`).
3. **Explicit $\mathbb{R}^3$ Ambient Isotopy to `stdTorusKnot (4880 * n + 3)` (`C22b.VZMono`, `C22b.IsotopyElem`, `C22b.IsotopyPwl`, `C22b.IsotopyFan`, `C22b.IsotopyTorus`, `C22b.IsotopyTorusModel`, `C22b.IsotopyGraph`, `C22b.IsotopyTopModel`, `C22b.IsotopyCapBodyA/B/C/D`, `C22b.IsotopyCapTop`, `C22b.IsotopyBotModel`, `C22b.IsotopyBotWarps`, `C22b.IsotopyBotWarpsW`, `C22b.IsotopyCapBot`, `C22b.IsotopyCap`)**:
   - Certifies strict vertical monotonicity `strandVZ > 0` and unwound tube bounds (`VZMono`), then unwinds the $31n$ superhelix turns, straightens the inner strands, synchronizes outer-strand height and phase, and rescales onto the canonical 8-arc pre-fan model (`body_full_to_preFan`).
   - Deforms both top caps onto `gFan '' (topArc1 ∪ topArc2)` via `ambientIsotopic_graph_halfspace` and mirror conjugation, applies the closed-form fan homeomorphism `hFan` (`isotopy_top_caps_and_hFan`), deforms both bottom caps in slope-depth coordinates inside the bottom wedge onto `botArcIn ∪ botArcOut` (`isotopy_bot_caps`), and finishes with the circle warp `polarWarp (gCirc (1220 * n))` onto `stdTorusKnot (4880 * n + 3)` (`thickKnotCurve_ambientIsotopic`).
4. **Main Theorem & Axiom Audit (`Solution.lean`, `AxiomAudit.lean`)**:
   - Packages `rawLoop_len_le`, `thickKnotCurve`, and `thickKnotCurve_ambientIsotopic` into `TightKnotC22b.c22b_alternating_torus_knot_ropelength_bound` and verifies `#print axioms`.

## Scope & Limitations

- The Lean proof certifies the complete 3D geometric construction, thickness at least $1$ (unit circumradius convention), contour length bound, and global $\mathbb{R}^3$ ambient isotopy to `stdTorusKnot (4880 * n + 3)` for every $n \ge 1$ under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The classical topological fact that $\mathrm{cr}(T(2, c)) = c$ for odd $c \ge 3$ (from the $c$-crossing reduced alternating closure of the two-strand braid $\sigma_1^c$ and Murasugi 1987, Theorems A and B) is cited from the knot-theory literature rather than re-formalized in Lean.
- The upper bound $C_{22b} \le 7.06780$ does not determine the exact value of $C_{22b}$.
- The formalization is machine-checked in Lean 4.36.0 under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
