# Isaac Newton’s two mathematical problems (1697)

> This formalization covers the specific printing recorded in [formalization.yaml](formalization.yaml). The page numbers and the interpretation below refer to that version of the text.

The two entry points are `Papers.newton_brachistochrone_1697.problemI` and `Papers.newton_brachistochrone_1697.problemII`. Import [Main](Papers/newton_brachistochrone_1697/Main.lean) to use both. The names below omit their common namespace.

## Source & Attribution

- Isaac Newton, *Epistola missa … in qua solvuntur duo problemata mathematica* (short title), **Acta Eruditorum**, May 1697, [p. 223](https://archive.org/details/s1id13206640/page/223/mode/1up) and [p. 224](https://archive.org/details/s1id13206640/page/224/mode/1up). The communication appeared anonymously. See [MacTutor’s historical account](https://mathshistory.st-andrews.ac.uk/HistTopics/Brachistochrone/) for attribution.
- The historical printing is public domain (`LicenseRef-PublicDomain`). See the [Wellcome Library scan record](https://archive.org/metadata/s1id13206640). The package contains no manuscript or facsimile.
- Newton gives the cycloid construction and omits the analytic proof of global minimality. Our modern proof adapts the idea of comparison by normals from Gary Lawlor, [*A New Minimization Proof for the Brachistochrone*](https://doi.org/10.2307/2975375), **American Mathematical Monthly** 103 (1996), 242–249. The positive time shift, the absolutely continuous formulation and the equality argument below describe this formalization. We attribute only the construction to Newton in Problem I.
- Related independent work includes [lean-mechanics, Variational.lean](https://github.com/raphos-com/lean-mechanics/blob/7e41dfe34f43b0095be77a8ab85a2ae9def7adf2/ClassicalMechanics/Variational.lean) on cycloid mechanics. This package proves a global time comparison directly and has no dependency on that development.
- Lean formalization by Hirofumi Nakano with OpenAI Codex assistance. The user specified the model, proof strategy and checks. AI agents wrote and tested the Lean code. Review status is self-assessed. The code is licensed under [Apache-2.0](LICENSE).

## Main Results

All nine files are in [Papers/newton_brachistochrone_1697](Papers/newton_brachistochrone_1697). The metadata records 36 principal results.

| Source and module | Declarations to read | Conclusion |
|---|---|---|
| I, p. 223 · Motion | `Motion`, `ac_nonincreasing` | Admissible trajectories and the integral comparison for absolutely continuous functions |
| I · Angle | `existsUnique_angle`, `newton_similarity`, `newton_parameters` | Unique half-angle, dilation, radius and time |
| I · Cycloid | `cycloid_energy`, `cycloidMotion` | Pointwise energy equality and attainment |
| I · Comparison | `comparison_identity`, `Motion.ae_comparison_identity`, `Motion.comparison_le`, `Motion.time_lower_bound`, `Motion.level_lower_bound` | Global lower bounds including the terminal cusp |
| I · Rigidity | `Motion.comparison_nonpos`, `Motion.comparison_zero`, `velocity_rigidity`, `Motion.unique_cycloid` | Equality of trajectories on the closed time interval |
| I · Vertical | `vertical_identity`, `Motion.depth_bound`, `vertical_optimal`, `not_motion_of_neg_depth` | Free fall, its optimality and the forbidden half-plane |
| I · Main | `problemI`, `problemI_left`, `level_optimal`, `origin_optimal`, `has_fastest_iff` | Minimum for every reachable target, uniqueness for positive depth and nonzero horizontal displacement |
| II, pp. 223–224 · PowerSums | `newton_power_sum`, `quadratic_power_sums`, `cubic_power_sums`, `quadratic_recurrence`, `cubic_recurrence` | General identity and explicit formulas with multiplicity |
| II · Radial | `newton_transversal`, `PositiveRadial.intersections`, `PositiveRadial.secant`, `odd_constant_zero`, `problemII` | Two actual intersections, exact polynomial root set, signs and existence of closed curves |

## Formalization Notes

### I. The fastest descent

Put the starting point $A$ at the origin, with depth measured downwards from the rolling line. The target is $B=(X,Y)$. For $g>0$ a competitor of duration $D\ge 0$ has two absolutely continuous coordinates on $[0,D]$, the prescribed endpoints, nonnegative depth everywhere and $x'^2+y'^2\le 2gy$ almost everywhere. It may pause, reverse direction, ascend or have a vertical tangent. The statement quantifies over physical time trajectories. It does not require a graph over the horizontal axis or a separate reparametrization theorem.

For $X,Y>0$ the residual $H(s)=X\sin^2 s-Y(s-\sin s\cos s)$ has one zero in $(0,\pi)$. Its derivative changes sign once there. The endpoint zero at $0$ is excluded. Put $R=Y/(2\sin^2 s)$, $a=\sqrt{R/g}$ and $T=2as$. On the reference cycloid of radius $R_0>0$ the point $Q$ is $(R_0/R)B$. The theorem proves the dilation in both directions and the length ratio $AB/AQ=R/R_0$. With $u=t/(2a)$, the minimizing path is

$$
(x_*,y_*)=2ga^2(u-\sin u\cos u,\sin^2 u).
$$

For a proposed earlier arrival choose $e=T-D>0$. Then $0<\theta=(t+e)/(2a)\le s<\pi$. The proof checks that $\sin\theta$ is nonzero and uses $F_e=x+y\cos\theta/\sin\theta-gat$. Almost everywhere,

$$
-4ga\sin^2\theta\, F'_e
=(x'-2ga\sin^2\theta)^2+(y'-2ga\sin\theta\cos\theta)^2
+2gy-(x')^2-(y')^2.
$$

The right side is nonnegative. Absolute continuity gives $F_e(D)\le F_e(0)=0$, whereas the endpoint gives $F_e(D)=ga(T-D)>0$. For an arrival at $T$, first take the shift to zero from above at each interior time. Comparison on the remaining interval gives the reverse inequality. Hence $F_0$ vanishes in the interior. Both velocity errors vanish almost everywhere and integration gives pointwise equality on $[0,T]$. Values outside this interval are immaterial.

Reflection covers negative horizontal displacement. For a vertical target, $y/(t+e)-gt/2$ bounds $Y$ by $gD^2/2$, attained by free fall at $\sqrt{2Y/g}$. For $X>0,Y=0$ take $R=X/(2\pi)$ and $s=\pi$. An early competitor is tested with **half** the remaining time gap, keeping the comparison regular at both ends. The origin has minimum time zero. Negative depth is unreachable. In particular, `has_fastest_iff` classifies all endpoints. The vertical and level cases assert attainment and minimality without an extra uniqueness claim.

### II. Powers along a secant

Normalize the pole $P$ to zero. A line is parametrized by $tw$ with $|w|=1$, so the distance is $|t|$. For the auxiliary transversal through $A=1$ the coordinate of $D$ is $\operatorname{Im}w/\operatorname{Re}w$. A second chart handles the parallel direction. The names in this diagram are independent of Problem I.

Use a monic polynomial in the signed coordinate. For two roots $u,v$, set $Q=-(u+v)$ and $R=uv$. Then $p_1=-Q$, $p_2=Q^2-2R$, $p_3=-Q^3+3QR$ and $p_4=Q^4-4Q^2R+2R^2$. Thus the expression $Q^3-3QR$ is constant with value $-C$ exactly when $p_3=C$ (`quadratic_cubic_constant_iff`). For three roots the constant term $S$ is minus their product and $p_3=-Q^3+3QR-3S$. Both recurrences hold from index zero. `newton_power_sum` evaluates Mathlib’s `MvPolynomial.psum_eq_mul_esymm_sub_sum` for any finite family in a commutative ring. The three-root assertion is algebraic, allowing multiplicities. The geometric existence examples concern two distinct real intersections.

For a continuous positive radius, the image of $w$ under $r(w)w$ is a simple closed curve. Lean proves that the two and only two intersection coordinates are $u=r(w)>0$ and $v=-r(-w)<0$. These are exactly the real roots of the displayed quadratic. For every positive integer $k$, $C>0$ and $0<b<C/2$ use

$$
r(w)=(C/2+b\operatorname{Re}w)^{1/k}.
$$

The base is strictly positive. The opposite directions have complementary $k$-th powers, giving the unsigned sum $C$ for all $k$ and the directed sum $C$ for even $k$. The radii at $1$ and $-1$ differ. For odd $k$ a directed constant valid for both orientations must vanish. Every antipodally symmetric radius gives zero, and the unit circle witnesses existence. The explicit radial constructions are modern witnesses to the coefficient conditions.

## Verification

From this directory with elan and Python 3.11 or later installed, run

```bash
lake resolve-deps
lake exe mathlib/cache get --repo=leanprover-community/mathlib4
lake build
python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
python3 .lake/packages/PaperLib/scripts/period_ci.py audit --paper-dir .
LEAN_NUM_THREADS=1 lake env leanchecker -v Papers.newton_brachistochrone_1697
```

Lean, Mathlib and PaperLib are pinned to v4.37.0. The 9 modules contain 1,325 physical lines, 78 proved theorems and 14 definitions or structures. The local build, PaperLib audit and kernel replay passed. The audit covered 168 declarations including generated ones. Its axiom set was `propext`, `Classical.choice` and `Quot.sound`, with zero PaperLib megatheorems. Local dependencies came from source archives matching the manifest revisions. The shipped manifest uses Git and contains no local overrides.
