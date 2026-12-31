# Independent continuation of Problem 4.4

Owner instruction: 2026-12-31. Continue the geometric programme in this fork,
independently of Kirill's decision to close upstream. Keep project files,
mathematical notes and Astra instructions in English.

## Checked migration baseline

Targeted migration validation is complete on the pinned Lean 4.36.0 toolchain.
All four follow-up modules and their dependencies passed: 36 local module checks,
with fingerprint-matched outputs reused where unchanged. The three open-ring
application scripts and the direct audit of six core declarations passed. The
existing area-application script also passed for the identity, the square map
on a disk containing its critical point, and `extLength_pullback_le`.

Every printed axiom list contains only `propext`, `Classical.choice`, `Quot.sound`.
The public statements of all four follow-up modules match recovered commit
`e4c6faab`; only proof syntax and API references were ported. The common
measure lemma was moved without changing its statement or proof.

The R236 record now names the verified weighted-arc and joining-family upper
bound. All node states, closure verdicts and register coverage are unchanged;
R236, VT and all five dynamical obligations remain open. Full integration has
not been run. The validation phase made no commits, pushes, PRs or external
messages. The owner subsequently authorized committing this prepared baseline
and updating its branch in our fork. The subsequent end-correspondence work
has separate validation status below.

The tracked plan records the validation results and reproduction commands. Local
`.ci` reports, compiled artifacts, installed toolchains and dependency checkouts
are not part of the commit and must not be assumed available on another laptop.

## Migration baseline and recovered work

* New branch: `problem44/lean436-integration`.
* Upstream baseline: `f2fe7b0dc11195f9a083e9b589f10b28a62e2269`.
* Previous local branch: `r236_open_annulus_transport`, at `eb3d7827`.
* Recovered fork tip: `e4c6faab20965f61bfa50aa3958346335aead213`.
  This adds `FQcWeightedRadial.lean` and `FQcOpenAnnulusBound.lean`; those files
  were absent from the old local checkout. No validation log was included in
  that commit. Both modules have now passed the local checks described here.
* Our PR #99 was already merged upstream as `f7c6823d`. Its area theorem,
  proper-map multiplicity results and closed-annulus comparison are inherited;
  do not duplicate or replay those seven original commits.
* The two later follow-up commits have been applied as local changes, preserving
  the old branches. Their four modules are included in `Mlc.Foundations`.

The pinned Lean version is 4.36.0. Inherited dependency revisions are unchanged:

| Dependency | Revision |
| --- | --- |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Tau Ceti | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| Kurik's MLC | `1927e00ddc59c199d6968d699b3ab8f20c5e8296` |

The old Lean 4.28 `.lake` directory is preserved in the ignored directory
`.ci/problem44-lean436-migration/lake-4.28`. It must not be used as a Lean 4.36
compiled cache. The patch and recovery checkpoint are in the same parent directory.
Do not run `make clean` while this backup is needed: the inherited target removes
the whole `.ci` directory, including this preserved environment and recovery files.

Repeated full Tau Ceti fetches failed with HTTP stream errors. Git's standard
partial-clone and sparse-checkout features were used instead, at the same pinned
commit. The selected sections include plane separation and the conformal and
topological sections imported by this project. Add further paths with
`git sparse-checkout add` inside that package when needed; do not interpret an
absent sparse path as the absence of a theorem from the complete library.

## Results to reuse

Read the source statements before using these results; module inclusion alone
does not discharge their hypotheses. Our four follow-up modules were compiled and
audited locally; the additional Kirill and Kurik results below were inspected as
source, without a fresh independent build or audit in this pass.

| Source | Result or construction | Intended use and limits |
| --- | --- | --- |
| Kirill, `FQcRingSum.lean` | `extLength_ring_sum_le` | Adds actual joining-family extremal lengths for nested open sets with inner closures contained in the next outer set. It supplies no dynamical nests. |
| Kirill, `FQcJoinBound.lean` | `extLength_join_le_of_continuum`, `subsingleton_of_tsum_ring_eq_top` | Bounds joining-family extremal length and proves a connected common subset is a singleton when the sum diverges. Boundedness, connectedness and nesting hypotheses remain to be checked in applications. |
| Kirill, `FQcJoinLower.lean` | `le_extLength_joinFamilyMeasures`, `extLength_join_pos` | Quantitative lower bounds from separation and finite area, with the hypotheses in the source. |
| Our `FQcOpenAnnulus.lean` | `extWidth_loopFamily_openRing_eq` | Transports actual separating-loop width on open rings; currently requires supplied marked-end correspondence. |
| Our `FQcRadialCrossing.lean` | `ae_radial_continuous_completion`, `exists_joining_arc_of_radial_completion` | Completes almost every radial image for a finite-area univalent chart and extracts a rectifiable simple joining arc under marked-end hypotheses. |
| Recovered `FQcWeightedRadial.lean` | `ae_weighted_radial_joining_arc` | Bounds weighted arc length by the open-ray integral, with null endpoint contributions. Compiled and directly audited on the new pins. |
| Recovered `FQcOpenAnnulusBound.lean` | `extLength_joinFamily_openRoundAnnulus_le` | Sharp joining-family bound `log(R/r)/(2*pi)` under finite image area, marked ends and the stated geometric hypotheses. Compiled and directly audited; it is an upper bound, not a proof of full duality for arbitrary rings. |
| Kurik, `MLC/Funnel.lean` | `modGE_of_isMod` | A supplied cylindrical uniformization of `V \ K` yields separating level circles when `V` is bounded and open, `K` is compact and connected, and `K` is contained in `V`. Its definitions differ from our measure-family definitions. |

The Kirill statements above were read at the migration baseline. Kurik's statement
was first read at `771506228137ae50064b4b6cfd1c060eb10723b5` and has now also been
checked in the fetched registered dependency pin: the theorem and its stated
hypotheses are present there. Its Apache license was inspected. This is source
inspection, not a fresh compilation or axiom audit. `IsMod`, `ModGE` and `MapsRingEnd` are
different predicates. Do not treat Kurik's theorem as an existing proof of
`MapsRingEnd` or of the full joining/loop comparison.

Kurik's dependency has Apache License 2.0; keep attribution and the license if
adapting code. It is already an optional dependency of upstream. This migration
does not add an import of the complete external MLC proof to `Mlc.Foundations`.
The inherited unconditional target and its authorship remain documented in README.

## Library search and further sources

The source-level search compared our four follow-up modules with the three new
Kirill modules listed above and inspected Kurik's cylindrical definitions and
`modGE_of_isMod`. No equivalence of the two formalisms has been proved here.

Upstream's inventory in `ROADMAP.md`, "Tau Ceti and Mathlib: use what exists",
reports reusable results for plane separation, length-area, crosscuts, prime ends,
Riemann mapping and normal families. This is an upstream report, not a completed
audit by this fork. Search the pinned library sources by statement before any new
proof, and record matching declarations and their actual assumptions here.

Upstream also reports a separate measurable Riemann mapping port, but its bridge
to this project's `C¹` quasiconformal interface remains open. No new dependency
on that port is part of this migration.

## The owner's five obligations

Keep these numbers and report an actual closure explicitly. Conditional tools or
a change of definitions alone do not close an obligation for the dynamical objects.

1. **Construct the required towers and parameter nests.** Produce them for the
   required parameters, tied to the dynamics and geometric dictionary. **Open.**
2. **Prove the geometry of their annuli.** Establish closedness, openness, strict
   nesting and other geometric hypotheses for those actual objects. **Open.**
3. **Overcome the boundary restriction.** Open-ring loop transport, radial
   completion and the sharp weighted joining-family upper bound have passed the
   new pinned checks. Automatic end correspondence and its two applications
   have also passed, as has the reverse inequality for bounded rings with
   open round charts. The bounded-fibre comparison now works on open rings
   under properness. The dynamical application remains open.
   **Open, with partial supporting results.**
4. **Construct and control the maps between the required annuli.** Polynomial
   holomorphicity is available; the required dynamical domains, images and marked
   ends still need proofs. **Open.**
5. **Obtain a uniform multiplicity bound.** A bound for each individual proper map
   does not give a bound independent of the level. The programme permits dependence
   on the parameter and earlier quantified data. **Open.**

`VirtualComparison` already implies the appropriate transfer statement under its
hypotheses. R236 and the dynamical instance of VT remain open; the migration changes
no progress percentages, closure verdicts or validation policies.

## Automatic end correspondence

The candidate holds. The new module `Mlc/Foundations/FQcOpenAnnulusEnds.lean`
works in `MLC.Foundations.Qc`. Let `A = openRoundAnnulus r R` with `0 < r < R`,
`O` bounded and open in ℂ, `K` nonempty compact with `K ⊆ O`, and `D = O \ K`.

* `mapsRingEnd_openRoundAnnulus` takes continuous maps on A and D, both
  `MapsTo` conditions, `LeftInvOn g f A` and `RightInvOn g f D`. It identifies
  `closedBall 0 r` and `(ball 0 R)ᶜ` with `frontier K` and `frontier O`, in
  either order, in the full sense of `MLC.Research.MapsRingEnd`. The proof
  needs neither connectedness of K nor analyticity or boundary values.
* `mapsRingEnd_frontier_iff` replaces a closed target mark by its frontier
  when the image avoids that mark. The closure of the image of any subset
  avoids the mark's interior. `mapsRingEnd_pair_frontier_iff` applies this
  to K and Oᶜ, using `frontier_compl` to handle O and preserving both orders.
* `openRoundAnnulus_join_le_and_loop_eq` keeps the geometry and assumes
  `DifferentiableOn ℂ f A`, `InjOn f A` and `f '' A = D`. It derives the inverse
  from `MLC.Foundations.Riem.exists_holomorphic_inverse` and finite image
  area from boundedness. With `c = ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi))`
  it gives both
  `extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) ≤ c`
  and `extWidth volume (loopFamily D K O) = c`. The consumers are
  `extLength_joinFamily_openRoundAnnulus_le`, `extWidth_loopFamily_openRing_eq`
  and `extWidth_loopFamily_round_open`.

### Proof and hypothesis checks

Choose open U with K inside U and compact closure inside O. The inverse
image of the compact shell `closure U \ U` is compact in A. Its minimum and
maximum radii cut out a compact middle band M and two connected open collars.
Each collar maps into U or the exterior of its closure. Adding M to both
collars gives a cover P, Q of A. The compact image of M introduces no contact
with either mark. The closure of D meets K and Oᶜ at their respective
frontiers, so surjectivity forces the collars to choose opposite sides.

For **each** B ⊆ A, put S = B ∩ P. Contact of the closure of B with P's mark
is equivalent to failure of `closure S ⊆ A`, since the closure of Q misses
that mark and P can escape only there. The same argument applies to f(B),
f(S) and f(Q). The two containment tests are equivalent by compactness of
the closures inside the bounded rings and continuity in both directions.
Interchange P and Q for the other mark. This covers disconnected, nonmeasurable
and empty test sets. No radial limit or pointwise boundary extension enters.

The swap is needed even for `2 / z` on the annulus of radii 1 and 2.
If surjectivity is dropped, the identity on that annulus inside the ring
of radii 1 and 3 misses the outer mark even for B = A. With K empty and
O = A the identity cannot match either end to the empty mark. Without
boundedness, rescaling each ray to radius `(s-r)/(R-s)` gives a homeomorphism
onto ℂ minus zero, with empty outer frontier.

### Search and attribution at the pins above

* Tau Ceti's `Analysis/Complex/Annulus/Basic.lean` (Tau Ceti contributors,
  Apache-2.0) supplies `TauCeti.Complex.ball_diff_closedBall_eq_preimage`
  and `TauCeti.Complex.isPreconnected_ball_diff_closedBall`. The closed
  annulus and plane separation results inspected do not identify the marks.
  Prime-end transport inspected there needs control on the closure.
* Mathlib's connectedness, compactness, closure and regularity sources supply
  `IsPreconnected.subset_or_subset`, `nonempty_frontier_iff`,
  `IsOpen.inter_closure`, `exists_open_between_and_isCompact_closure` and
  compact extrema. Searches for annulus homeomorphisms and closure contact
  in these sources and other GitHub Lean sources found no matching theorem.
* Kaarel Kurik's `lean/MLC/Funnel.lean`, `MLC.Funnel.modGE_of_isMod`
  (Apache-2.0), uses a compact shell, an open cover by cylinder bands,
  periodicity and preconnected sides to obtain separating level curves.
  `IsMod` supplies an onto cylindrical embedding and `ModGE` requires separation
  at each level. We reuse the separator idea, with a compact inverse image
  in place of the cylinder cover. The all-subset argument and frontier
  conversion are local proofs. No Kurik code was copied or imported.

### Focused validation passed on Lean 4.36.0

At `48688452`, the proof and test from `497e39b7` passed unchanged. The official
Windows compiler (Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
ran with the pinned sources above. Mathlib's cache code selected 3,697 compiled
dependencies for 48 direct imports. The focused run compiled 37 project modules
and Tau Ceti's `Annulus.Basic` with `lean -j 2 -R … -o …` and an explicit
`LEAN_PATH`, then ran `scripts/check_open_annulus_ends.lean`.

The script applied both estimates to the identity on `1 < |z| < 2` assigned
zero outside, without any supplied marks. All 19 axiom reports listed only
`propext`, `Classical.choice` and `Quot.sound`. They cover the four new
public declarations, the two Tau Ceti facts, key Mathlib inputs, the inverse,
the existing joining and loop theorems, and the example.

On this Windows checkout the ignored `.ci/ends436/` directory holds the
isolated toolchain, packages, `validation.json`, `logs/` and resumable
`verify.py`. Run that script with Python 3 to recheck changed modules and
the example. It leaves the earlier Lean 4.28 setup intact.

On another machine with the pinned dependencies, including the Tau Ceti
annulus file, the equivalent Lake commands are

```sh
lake build Mlc.Foundations.FQcOpenAnnulusEnds
lake env lean scripts/check_open_annulus_ends.lean
```

These Lake commands and full integration were not run here.

## Open-chart joining and loop duality

`Mlc/Foundations/FQcOpenAnnulusDuality.lean` proves
`MLC.Foundations.Qc.le_extLength_joinFamily_openRoundAnnulus` and
`MLC.Foundations.Qc.extLength_joinFamily_eq_extWidth_openRoundAnnulus`.
For `0 < r < R`, bounded open O, nonempty compact K inside O and a holomorphic
bijection from `openRoundAnnulus r R` onto `O \ K`, the actual families satisfy

```lean
extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) =
  extWidth volume (loopFamily (O \ K) K O)
```

Both quantities equal `ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi))`
by the exact loop formula above. The reverse bound uses the same hypotheses.
No boundary extension, prescribed end correspondence or connectedness of K is required.

### Proof

1. Construct the holomorphic inverse g and apply the automatic end theorem.
   Convert the marks using `mapsRingEnd_pair_frontier_iff` and reverse them
   with `MapsRingEnd.symm`. For every `r < s < R`, `separates_circle` and
   `Separates.image_openRing` give a separating image circle.
2. A joining trace meets that circle. Restrict the curve to the interval
   between its two marked points, traversing it in whichever direction is
   needed. The points can occur anywhere on the curve. Thus `log ‖g z‖` on
   the trace intersected with the open ring covers `(log r, log R)`.
3. Use `hausdorffMeasure_image_le_lintegral` on that measurable intersection.
   The chain rule and `norm_fderiv_logNorm_le` bound the derivative norm by
   `‖g z‖⁻¹ * ‖deriv g z‖`. The length is at least `log (R / r)`. The discarded
   boundary part can have positive length, and nonnegativity suffices.
4. The existing `exists_pullback_weight` in `FQcOpenAnnulusBound` is now public.
   Apply it to g and the round metric. The pullback agrees pointwise in the
   open ring and its area is at most `2π log (R / r)` by the sharp multiplicity-one
   estimate. Monotonicity of extended nonnegative division gives the lower
   bound without assuming positive pullback area. Combine it with
   `openRoundAnnulus_join_le_and_loop_eq`.

### Search and checks

The pinned Tau Ceti tree and its `Conformal/LengthArea`, `ClosedAnnulus` and
Green curve-area annulus files cover circle estimates, compactness and winding.
Kurik's pinned `MLC/Funnel.lean` treats cylinders and level separation.
Searches of Mathlib, Tau Ceti and GitHub Lean sources for extremal length,
annulus metrics, joining measures and marked ends found no matching open-chart
comparison. The local closed-chart proof in `FQcAnnulusComparison` requires
a chart on a neighbourhood of the closed ring. Its proof cannot be applied
directly here. The open-ring separation, Hausdorff estimate and round metric
lemmas above suffice.

The focused Lean 4.36 run covered 39 modules including the new module, with
unchanged dependencies reused. The end checks passed again. The new script
checked both equality and the exact value for the identity and `2 / z` on
`1 < |z| < 2`, each assigned zero elsewhere. All 19 end reports and all 10
duality reports used only `propext`, `Classical.choice` and `Quot.sound`.
The local runner is `.ci/ends436/dualverify.py`. Equivalent commands on a
prepared Lake checkout are

```sh
lake build Mlc.Foundations.FQcOpenAnnulusDuality
lake env lean scripts/check_open_annulus_ends.lean
lake env lean scripts/check_open_annulus_duality.lean
```

Full integration remains deferred. No chart existence or dynamical instance
follows from duality.

## Bounded multiplicity on open annular charts

The duality work through `e9858aa6` supplies the target comparison. The new
`FQcOpenAnnulusComparison.lean` uses `OpenRoundAnnulusChart K O` for a bounded
open O, a nonempty compact K contained in O, positive radii r < R and a
holomorphic injection from the open annulus onto O minus K. The two rings
can have different radii. Neither chart has any boundary hypothesis.

* `extWidth_loopFamily_le_of_proper_fibre_bound` proves
  `W(target) ≤ d * W(source)` for a proper holomorphic map between the
  open rings with at most d distinct preimages per value in the source
  and a positive natural d. Here `W(K,O)` means
  `extWidth volume (loopFamily (O \ K) K O)`. Properness means compact
  relative preimages of compact subsets of the target. Surjectivity,
  global measurability, boundary values and end data are absent from
  the hypotheses.
* `extWidth_loopFamily_openChart_le_of_fibre_bound` gives the same result
  with the original comparison's assumptions on the map. It is globally
  measurable and holomorphic on an open neighbourhood U of the closed
  source ring, carries the closed ring and its frontier marks into their
  counterparts in either order, and has fibres bounded by d on U.
  The chart-independent joining comparison is factored out as
  `extLength_joinFamily_le_of_fibre_bound` in `FQcAnnulusComparison.lean`.
  The original closed-chart theorem keeps its signature.

### Proof for proper maps

1. Compose the map with the source chart. The inverse chart proves
   compactness of relative preimages, and injectivity preserves the fibre
   bound. The image is open by the holomorphic open mapping theorem and
   local nonconstancy. It is relatively closed by restricting to compact
   closed balls in the target. The target chart gives preconnectedness,
   hence the map is onto.
2. `mapsRingEnd_openRoundAnnulus_of_proper` pulls back the compact separator
   using properness. Each preconnected collar approaches a single mark.
   Surjectivity and contact with both marks force opposite assignments.
   For any subset of a collar, compactness of its image closure inside
   the target forces its closure to stay inside the source by properness.
   This replaces the inverse in the proof for arbitrary test subsets.
3. The fibre bound in `Form.areaMultiplicity_of_fibre_bound` controls
   derivative energy and the area of every pulled-back weight. A measurable
   hull suffices for the image area. The existing radial completions,
   arc extraction and endpoint null-set argument then work for these maps.
   Averaging compares the squared minimum length to d times the weight area.
   Only the positive finite factor d is cancelled, so zero area is allowed.
   `extLength_joinFamily_openRoundAnnulus_le_of_fibre_bound` gives the
   exact upper bound `d * ofReal (log (R/r) / (2*pi))`. Apply target
   duality and the source width formula. The univalent APIs follow at d = 1.

### Reuse and examples

The pinned Tau Ceti annulus and length-area sources supply preconnectedness
and related circle estimates. The compact separator retains the Kurik
attribution above. Mathlib provides the local analytic open mapping theorem
and compactness and closure facts. Searches of those libraries and GitHub
Lean sources for proper holomorphic maps, marked ends, fibre bounds and
annulus width comparison found no direct theorem for these families.
The local `FFormProperFibre` supplies properness and local nonconstancy.
`Form.ProperHolomorphic.fibre_bound_of_regular_value` in
`FFormProperDegree.lean` is a possible input for future uniform
bounds. No degree theorem or new external dependency was imported.

The focused example maps `1 < |z| < 2` to `1 < |z| < 4` by squaring,
assigning zero everywhere else. It proves properness, the two-point bound
and equality in the comparison. The identity inclusion between the same
rings is holomorphic and injective, but the target width is strictly larger.
Consequently a fibre bound and an open-ring inclusion alone do not suffice.

### Validation and next application

The focused Lean 4.36 runner checked the 41-module dependency set, reusing
unchanged cached outputs. The comparison script passed all 26 axiom reports.
The existing ends and duality scripts passed again with 19 and 10 reports.
All reports used only `propext`, `Classical.choice` and `Quot.sound`. The
local runners are `.ci/ends436/compareverify.py` and `dualverify.py`.
Equivalent commands on a prepared Lake checkout are

```sh
lake build Mlc.Foundations.FQcOpenAnnulusComparison
lake env lean scripts/check_open_annulus_comparison.lean
lake env lean scripts/check_open_annulus_ends.lean
lake env lean scripts/check_open_annulus_duality.lean
```

Full integration remains deferred, including the aggregate import. For
`LevelGeometry.VirtualComparison`, the source must be the parameter ring
with marks `closure (D.piece (k+1))` and `D.piece k`. The target has marks
`L.filled k` and `L.target k`. Unfolding `ConnectedNest.loops` and
`LevelTower.modulus` gives exactly the required direction. The nest field
`nested` alone gives no inclusion of the inner closure in the outer piece.
Construct the actual levels, nest, strict nesting, charts and maps, and
bound one regular fibre per map independently of k if using the proper
route. R236, VT and all five obligations remain open.

## Critical-orbit parameter disks

The next application uses the moving critical value
`P_n(t) = (fun z => z^2 + t)^[n] t`. This unfolds to the iterate in
`Form.differentiable_phaseParameter` in `FFormIterate.lean`. Both the map
and the starting point depend on t. The explicit function avoids the full
Mathlib import in
`Yoccoz/Quadratic/Complex/Basic.lean`.

### Quantitative result

`FFormPhaseDisk.lean` works at any complex centre c. Write A for the
parameter derivative and e for the secant error on a closed disk of radius r.
They start at 1 and 0 and obey

```
A(n+1) = 2 P_n(c) A(n) + 1
e(n+1) = 2 |P_n(c)| e(n) + 2 r (|A(n)| + e(n))^2
```

`secant_error` bounds the error in linearizing P_n between any two points
of that disk by e(n) times their distance. Factoring the difference of two
squares proves the recurrence. If e(n) < |A(n)| then the map is injective
on the closed disk and its image of the open disk contains the ball of
radius (|A(n)| - e(n))r about P_n(c). The proof uses Mathlib's quantitative
inverse function theorem. The derivative at a single point alone would
give no such radius.

`FQcPhaseNest.lean` takes times n_k, parameter radii r_k and phase radii
0 < a_k < b_k. At each k let L = |A(n_k)| - e(n_k) and U = |A(n_k)| + e(n_k),
with the error evaluated at r_k. Require b_k < L r_k and U r_(k+1) ≤ a_k.
The k-th domain consists exactly of points in the open parameter disk
whose image lies within b_k of P_(n_k)(c).

* `Scales.strict_nesting` and `Scales.connected_domain` prove compact
  containment of successive pieces and connectedness in the plane.
* `Scales.annular_branch` exhibits a subannulus of each parameter ring
  mapping properly onto the round phase annulus with radii a_k and b_k.
  It is onto with exactly one sheet for every k. This uses the two-point
  estimate directly. No bound on the global polynomial degree is needed.
* `round_le_piece` uses the holomorphic inverse on a neighbourhood of
  the closed phase disk and the existing conformal loop transport. The
  next closed piece maps into the inner disk. Thus the pullback of a
  separating loop separates it from the exterior of the current piece.
  `Scales.le_width` gives the lower bound log(b_k/a_k)/(2π) for the actual
  nest loops. `Scales.chart_le_width` compares a supplied level chart
  with R/r ≤ b_k/a_k at constant one. The phase disks need no identification
  with a virtual filled set, which could have empty interior.

### Selecting scales and limits of the application

`exists_scales` takes prescribed times with nonzero parameter derivative
and ratios q_k > 1. Continuity in r gives e < |A|/2 at sufficiently small
positive r. Choose b = |A|r/4, a = b/q, and the next radius below r/(8q).
The choice can preserve any condition available at arbitrarily small radii
at each time. `exists_comparison_nest` applies this to relative connectivity
and q_k = R_k/r_k from the supplied open charts. It constructs a
`ConnectedNest S c` with strict nesting and the level inequality for
`loopFamily` and `N.loops`. Substitution of the level sets gives the
direction used by `LevelGeometry.VirtualComparison`.

For S equal to the Mandelbrot set, arbitrarily small relatively connected
pieces already imply local connectivity at c. This strong sufficient
condition cannot serve as an independent proof of VT. The finite-scale
criterion above is separate and only uses connectivity at the selected
radii. No actual virtual levels or admissible times have been constructed.
The degree-one conclusion concerns the indicated round subannuli. It gives
no bound for maps on whole prescribed virtual rings.

### Search and checks

The pinned Tau Ceti paths for annuli, local degree and conformal inverses,
Mathlib inverse function and open mapping sources, and GitHub Lean searches
for quadratic critical orbits, parameter derivatives and univalence yielded
no matching parameter disk estimate. Reused Mathlib
`ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse`, the
repository's `Riem.exists_holomorphic_inverse`, conformal embeddings and
`extWidth_loopFamily_le_map`. The local `FDynVirtualReturn` and
`FDynVirtualRing` concern phase branches with parameter fixed.
`FDynParaTransfer`, `FFormIterateComparison` and `Wave/WV2Compare` assume
the transfer inequality, a bound or charts. None supplies connectivity of
these moving-parameter pullbacks. No new dependency was added.

The test at c = -2 uses time k, parameter radius 1/(16·4^k), and phase
radii 1/50 and 1/40 for every k. It proves injectivity at all depths and
a plane nest with loop width at least log(5/4)/(2π) at every level, hence
divergent moduli. The ambient set is the plane. This Misiurewicz parameter
is a test of the estimates, outside the intended virtual classes.

The isolated Lean 4.36 run checked the 43-module dependency set, reusing
unchanged cached artifacts. All 31 reports from the new focused script
used only `propext`, `Classical.choice` and `Quot.sound`. Local logs and
the runner `phaseverify.py` are in the ignored `.ci/ends436/` directory.
The equivalent commands in a prepared Lake checkout are

```sh
lake build Mlc.Foundations.FQcPhaseNest
lake env lean scripts/check_phase_nest.lean
```

The aggregate import and full integration remain unchecked. The next
question is whether a dynamically defined parapuzzle provides relative
connectivity at **selected** scales compatible with the derivative
estimates. An argument using local connectivity or shrinking as an input
would not establish that direction. The faithful virtual tower and its
level charts still have to be supplied. R236 and VT remain open.

## Opening the pieces left by finitely many cuts

The parameter disk work through `a57149f8` bounds the modulus for a
particular pullback. The new argument allows larger open pieces. This
matters because the pullback can have disconnected intersection with
the ambient compact connected set S.

### Checked finite-scale argument

In `FQcPhaseWake.lean`, let A and B be open with c ∈ A ∩ S and A ⊆ B.
`SeparatingCuts S A B` asks for each x ∈ S outside B to lie in an open
set L disjoint from A ∩ S, with frontier L ∩ S contained in a singleton
{y}. If y ∈ B ∩ S, require one open neighbourhood V of y inside B with
V ∩ S connected.

* `SeparatingCuts.exists_open_between` takes a finite subcover of S outside
  B. Deleting the chosen sets leaves a connected core in B containing
  A ∩ S. Away from the finitely many frontiers it is relatively open.
  At a remaining contact point attach the specified V. The union of the
  resulting neighbourhoods with A is open, lies in B and meets S in a
  connected set.
* For `D : Scales c`, use A = D.domain k
  and B = ball c (D.radius k). The estimate `Scales.domain_subset_ball`
  bounds A by the disk of radius b_k/(|A_k| − e_k), where A_k denotes
  the parameter derivative. `Scales.next_ball_in_inner` controls the
  entire next closed parameter disk. Thus every permitted enlargement
  contains the closure of the next piece. `Scales.width_between` uses
  loop family inclusion to preserve the bound log(b_k/a_k)/(2π).
* `Scales.exists_nest_of_cuts` constructs one `ConnectedNest S c` with
  all these properties. `Scales.comparison_of_cuts` gives the level
  loop width ≤ the corresponding nest loop width when supplied with
  open charts of ratios R_k/r_k ≤ b_k/a_k.
* There is an obstruction to this method.
  `SeparatingCuts.subset_of_punctured_preconnected` proves that any
  preconnected T ⊆ S remaining preconnected after deletion of any
  one point and meeting A in at least two points must be contained
  in B. A continuum violating this test rules out the proposed cuts
  at that scale. Other ways to produce connected pieces remain possible.

### Sources and dynamical gap

The pinned Tau Ceti index for wakes, crosscuts and prime ends, Mathlib
connectedness and compactness sources, and GitHub Lean searches for finite
frontier cuts and parapuzzle connectivity yielded no direct theorem.
Reused Mathlib's finite subcover and connected union lemmas. Moved
`isPreconnected_diff_of_frontier` and `isPreconnected_diff_biUnion`
unchanged from `PlaneRegions` to `PlaneCuts`, retaining the namespace.
`HalfLimb` gives a closed side, `TipOpen` treats specific estimates,
and `OpenBasis` needs small connected sets at the centre. The singleton
intersection input in `YoccozTheorem` would require separate proof.

The pending specialization in `Mlc/Research/PhaseWakeComparison.lean`
uses `MLC.Quadratic.isOpen_wake`,
`frontier_wake_inter_mandelbrot` and `GoodParam.exists_open_connected`.
`D.WakeSeparation` asks for two parameter rays landing at a common y
whose wake contains x and avoids D.domain k ∩ M, for every k and
x ∈ M outside the parameter disk. It requires `GoodParam y` only for
roots in the disk. It does not ask for `GoodParam c`. The proposed
`Scales.comparison_of_wakes` takes c ∈ M, these wakes, a level tower
and compatible charts to obtain the comparison with constant one.

The next section tests the strength of this input and gives a
comparison using the level widths directly.

### Focused validation

The isolated Lean 4.36 runner `wakeverify.py` checked the generic
dependency graph with unchanged artifacts reused. All 45 reports from
`check_phase_nest.lean` used only `propext`, `Classical.choice` and
`Quot.sound`. At c = −2, `real_slice_nest` proves strict nesting and
divergent moduli on the real interval [−2, 0] using half-plane cuts.
In `disconnected_trace` deleting the sphere of radius 1/4 from the open
unit disk about −2 disconnects the intersection with that interval.
The construction gives an open enlargement inside the disk of radius
3/2 with connected intersection. Both tests use the interval as S.

Reproduction in a prepared checkout for the generic result

```sh
lake build Mlc.Foundations.FQcPhaseWake
lake env lean scripts/check_phase_nest.lean
```

## Choosing scales and testing the virtual hypothesis

The current class label and bounded virtual widths **do not imply**
the required one-point cuts. This is an obstruction to that method.
A genuine virtual parameter might have additional properties which
exclude the example.

### The obstruction at the cusp

`SeparatingCuts.subset_of_open` shows that if c belongs to the closure
of an open connected U ⊆ S, any cut system protecting an open A around
c must keep all of U inside B. In fact A ∩ U is nonempty and open, and
deleting a single point from U preserves preconnectedness. The three
puncture lemmas moved unchanged from `FDynWakeConnected` to
`FDynPunctured` so the argument can be checked without importing ray
dynamics.

At c = 1/4 use U = ball 0 (1/4) inside the actual Mandelbrot set M.
When the outer parameter radius is at most 1/4, the point 0 is outside
that disk. `not_separatingCuts_quarter` rules out cuts at that scale.
`no_cuts_quarter` in `PhaseWakeObstruction` (namespace
`MLC.Foundations.Form.PhaseDisk`) obtains such a scale from any uniform
ratio q > 1. In `formal_virtual_without_cuts` the test dictionary assigns
`virtualNearNeutral` everywhere and has a constant virtual tower of
width one realized by `WidthTower.toLevelTower`. The existing cusp
membership and frontier theorems give all the parameter premises of
`VirtualComparison`. No choice of orbit times and scales can furnish
the one-point cuts at the corresponding ratios.

`Geometry.IsVirtual` in `Problem44` only tests `cls`. The specification
fields in `CaseTree` and `WDY.FaithfulDictionary` leave this example's
virtual class unconstrained. The test does not identify 1/4 with a
dynamically defined virtual chain. It also gives no counterexample to
VT or to the comparison itself. For example, `Cusp.lean` proves
`exists_open_connected_quarter` by a different method.

### What suffices for the comparison

In `FQcPhaseSelection`, `SmallSeparations S c P` asks for arbitrarily
small positive r such that each x ∈ S outside ball c r has an allowed
open L containing x with c outside the closure of L ∩ S. P r L can
include a condition on the landing point. No uniform distance from c
or phase disk is given.

* `SmallSeparations.common_gap` covers the compact exterior by finitely
  many such L. The union of the closures of their traces misses c, giving
  a protected ball of radius 0 < d ≤ r.
* `exists_scales_within` in `FQcPhaseNest` uses r for univalence and
  sets b = |slope| d/4. The error is less than |slope|/2, so the entire
  pullback is inside the protected ball by `domain_subset_ball`. The
  next radius is less than d/(8q). The old `exists_scales` takes d = r.
* `SmallSeparations.select` permits prescribed times with nonzero
  parameter derivative and any ratios q_k > 1. If no times are prescribed,
  `exists_regular_times` picks one of 2k and 2k+1 since a zero derivative
  is followed by one. These need not be dynamical return times.
* For positive w_k ≤ B, `smallSeparations_iff_scales` gives an exact
  equivalence for ratios at least exp(2π/w_k). Indeed `radius_step`
  implies exp(2π/B) r_(k+1) < r_k, so the radii tend to zero. The protected
  domains are open at c and supply the relative gaps in the converse.
* The forward comparison `SmallSeparations.comparison` needs only
  positivity of w_k, compact connected S, c ∈ S and the implication from
  allowed cuts to `SeparatingCuts`. It constructs one strictly nested
  `ConnectedNest` with (ofReal w_k)⁻¹ ≤ extWidth volume (N.loops k).
  For the given tower this left side is exactly `L.modulus k` by
  `LevelTower.modulus_eq`. No geometry or map between individual
  virtual rings is inferred from that identity.

The application in `PhaseWakeComparison` uses `LandingCut c r` for
landing ray pairs with `GoodParam` required at roots in ball c r.
`smallSeparations_iff_wakeSeparation` relates the test to the earlier
`WakeSeparation`. `virtualComparison_of_smallSeparations` takes the
separation hypothesis at virtual boundary parameters and recovers the
actual level tower via `vtower_eq`. The comparison constant is one.
A sufficient stronger input in the test script is a pair for every
x ≠ c in M with x in the wake, c outside, root distinct from c and
a repelling periodic dynamical landing tail at the root for one ray.
`goodParam_of_tail` then applies. `PairPull.root_good` needs its specific
pullback and tail data. Neither statement constructs the required pairs.

### Search, checks and next question

The pinned Tau Ceti index, Mathlib connectedness, convexity and geometric
limit sources, and GitHub Lean searches for parameter wake separation,
punctured connected regions and quadratic parameter derivatives yielded
no matching selection theorem. The proof uses Mathlib's compact finite
subcover and geometric limit. The relevant local results are in
`FDynWakeConnected`, `PlaneCuts`, `MandelbrotCompact`, `WDYExamples`,
`RoundTower`, `PrimitiveNhd` and `LevelTower`. `RayNestOpen` and
`TipOpen` use specific landing and approximation hypotheses.
`Wave/WT1Cut` allows more general separation lines including arcs
through components of the interior, but requires connected traces of
the finite cut pieces. `WVTLocalConn` explains the strength of assuming
open local connectivity at the centre.

* The isolated Lean 4.36 runner `selectverify.py` checked the 47-module
  dependency graph with cache reuse. All 63 reports in
  `check_phase_nest.lean` passed, including the real-interval comparison
  for every positive width sequence.
* `cuspverify.py` checked the obstruction and its seven reports in
  `CuspSlice.lean`, using the original definitions and proof bodies
  selected from the sources above with a smaller import set. This
  includes the actual quarter-disk and cusp theorems, both dictionary
  structures, the virtual predicate and the round realization.
* `rayinputsverify.py` type-checked the wake and transfer proofs
  conditionally in `WakeInputs.lean` using the original definition
  of `VirtualComparison`. The ray results, root theorem, compactness
  and connectedness were explicit inputs. Three conditional reports
  passed. The test harness emitted linter warnings for its local class
  parameter. It supplies no instance and does not validate the imports.
* The focused axiom reports used only `propext`, `Classical.choice`
  and `Quot.sound`. The isolated files and logs in `.ci/ends436/` are
  local. The broad Mathlib, `GoodParameters` and `LevelTower` imports
  are absent from this cache. Both research modules with their normal
  imports, the 17 integration reports including `formalVirtual_faithful`,
  `FDynWakeConnected`, `PlaneRegions` and the aggregate remain unchecked.

Reproduction commands for a prepared checkout, with prior discussion
if a long build is required

```sh
lake build Mlc.Foundations.FQcPhaseSelection
lake env lean scripts/check_phase_nest.lean
lake build Mlc.Research.PhaseWakeObstruction Mlc.Research.PhaseWakeComparison Mlc.Research.PrimitiveNhd
lake env lean scripts/check_phase_cusp.lean
lake env lean scripts/check_phase_wake_comparison.lean
```

## Level sets crossing an interior component

The obstruction at 1/4 applies to one-point attachments. A chord of the
multiplier disk can cross the interior. In the new proof the cuts are
relative to S. The argument only uses frontiers in the subspace
and requires no extension of a coordinate to the plane.

### Finite intersections

`FQcLevelCuts.lean` works in an arbitrary topological space X.

* `preconnected_sdiff_of_trace` takes a closed preconnected Y, an open
  L and a preconnected C with frontier L ∩ Y ⊆ C ⊆ Y ∖ L. Then Y ∖ L
  is preconnected. In a closed separation of the remainder, C must lie
  on one side. Adjoining the closure of L to that side would separate Y.
* For continuous real functions hᵢ, `CompatibleLevels` requires such a
  C for the next sublevel cut after any finite set of retained closed
  inequalities. `closed_sides` proves preconnectedness by induction.
  For two points in a finite intersection of strict sides, replace each
  threshold by the smaller of the two function values. The resulting
  closed intersection contains both points and lies in the open one.
  This proves `open_sides` without assuming connected neighbourhoods at
  the endpoints or at any other point.
* `of_disks` checks this condition using a continuous disk map for
  each cut. Outside its disk the coordinate is locally constant. In
  that disk its levels are convex and each previously retained side
  is convex. Their intersection maps to a suitable C. Different cuts
  may use different disks.
* `eq_of_single_contact` shows that a continuous coordinate locally
  constant off one disk is constant on any connected set meeting it
  in at most one point. A fibre missing that contact is relatively
  open and closed. Thus `of_touching_disks` only checks convexity in
  a cut's own coordinates. Two cuts must use the same disk map or
  have images meeting in at most one point. No injectivity is required.

Individual connected traces are insufficient. In the square [−1,1]²
remove y > 0 and y < 1/2 − |x|. Both frontiers meet the square in
connected graphs. What remains contains (−1,0) and (1,0) but no point
with x = 0. `PhaseCutChecks.crossing_failure` verifies the example.
The other tests compare arbitrary positive width sequences at 1 in
the closed unit disk and exclude the one-point criterion there.

### Comparison and cusp application

For compact connected S in the plane, `CompatibleLevels.exists_piece`
assumes each x ≠ c in S has some i with hᵢ(x) < 0 < hᵢ(c).
Finitely many negative sides cover S outside the selected parameter
disk. Intersect their positive sides and lift the relatively open trace
to an open set in that disk. `comparison_at` chooses the protected
radius inside this set using `exists_scales_within` and
`Scales.domain_subset_gap`. The new `Scales.exists_nest_between`
factors out the enlargement argument shared with the one-point method.
At any prescribed noncritical times, for any positive widths wₖ, the
result is a single strict nest with the kth actual loop width at least
(ofReal wₖ)⁻¹. `comparison_of_disk` chooses regular times and uses
parallel cuts when the real coordinate attains its strict maximum at c.

`PhaseCuspComparison.lean` takes σ = cardioidMap. For −1 < a,
`cardioid_cut_frontier` identifies the relative frontier of Re σ < a
in M exactly with the image under z ↦ z/2 − z²/4 of the closed disk
chord Re z = a. Local constancy excludes points off the closed cardioid.
Approach each chord point, endpoints included, by moving toward −1
in the multiplier disk. `interior_of_disk_multiplier` places the open
chord in the interior of M using continuity of the inverse multiplier.
These are cuts of M. No pair of exterior rays has been constructed.

The existing no-limb theorem `cardioidMap_ne_one` and the inverse
formula imply that Re σ has its strict maximum at c = 1/4.
`comparison_at_quarter` gives for every L : LevelTower one
N : ConnectedNest MandelbrotSet (1/4) with closure of piece k+1
contained in piece k and L.modulus k ≤ extWidth volume (N.loops k)
for all k. The test uses the same formal virtual tower for which
the one-point cuts fail. No previously proved local connectivity
statement at the cusp enters this argument.

### Sources and validation

The pinned Tau Ceti crosscut and locally constant function index,
`Topology/LocallyConstant/Preconnected.lean`, Mathlib connectedness,
convexity, frontier and compactness sources, and GitHub Lean searches
for frontier removal and Mandelbrot separation lines yielded no direct
theorem about surviving traces. The Tau Ceti local constancy result
requires local constancy along the whole set. Mathlib's
`IsPreconnected.subset_of_closure_inter_subset` handles an exceptional
contact via the interior of a fibre. The local `PlaneCuts` applies to
one-point contacts. `Wave/WT1Cut` assumes connectivity of finite cut
pieces. The retraction argument in `Cusp` already gives connected
preimages for a single retract. Here the finite intersection proof
allows several disks. The cusp application reuses `MainCardioid`,
`CardioidRetraction`, `Cusp` and `LevelTower.modulus_eq`.

The isolated Lean 4.36 cache in `.ci/ends436/` supplied the unchanged
artifacts in the 49-module dependency graph. After the helper refactor,
`selectverify.py` checked all 63 reports in `check_phase_nest.lean`.
`clipverify.py` checked the two new foundation modules and all 20
reports in `scripts/check_phase_cuts.lean`.

The full Mathlib and dynamical imports are uncached. The local
`chordinputs.py` checked the cusp proof, frontier identity and example
together using source excerpts and explicit parameters for the
cardioid map, its continuity, identity in multiplier coordinates,
local constancy outside the closed cardioid, norm bound, no-limb
result, membership of the multiplier parameters and connectedness of M.
All ten conditional reports passed. The reports used only `propext`,
`Classical.choice` and `Quot.sound`. The normal research imports,
the 17 reports in `check_phase_cusp_comparison.lean`, the aggregate
and full integration remain unchecked.

Commands for a prepared checkout after discussing any long build

```sh
lake build Mlc.Foundations.FQcPhaseCuts
lake env lean scripts/check_phase_nest.lean
lake env lean scripts/check_phase_cuts.lean
lake build Mlc.Research.PhaseCuspComparison Mlc.Research.PhaseWakeObstruction
lake env lean scripts/check_phase_cusp_comparison.lean
```

The next question is whether the actual cycle multiplier disks admit
such coordinates and satisfy the contact condition. The main cardioid
coordinate alone cannot distinguish points in the same attached limb.
Check what additional disk coordinates or landing pairs can separate a
genuine virtual centre. A formal class label does not supply this step.
R236, VT and all five dynamical obligations remain open. Metrics are
unchanged.

## Validation and stop rules

The migration machine recorded its completed checks in the ignored directory
`.ci/problem44-lean436-migration/`:

* `focused-validation.json`: 36 successful module checks, three successful
  application checks, and the direct six-declaration axiom audit. Artifacts are
  in `lean436/`, separate from the saved Lean 4.28 environment.
* `area-applications-lean436.json` and its log: identity with factor one, square
  map with factor two on a domain containing zero, and the pullback application.
* `partial-record-validation.json`: problem payload, declaration references,
  register coverage and unchanged node states, verdicts and register gap.
* `checkpoint.json`: current state and recovery paths. The local runner now
  records each pending command before launch and replaces its report atomically.

Validation used the pinned `lean -o` with an explicit package search path, not a
full `lake build`. The outputs do not populate Lake's normal project trace cache.
The migration machine can reuse them through `validate_focused.py`. A fresh checkout
can use the ordinary module target `lake build Mlc.Foundations.FQcOpenAnnulusBound`
and then `lake env lean scripts/check_open_annulus.lean`,
`lake env lean scripts/check_radial_crossing.lean`,
`lake env lean scripts/check_open_annulus_bound.lean` and
`lake env lean scripts/check_area_multiplicity.lean`, after agreeing any long setup
or build. Those Lake commands are reproduction instructions, not claims that they
were executed in this pass.

The new concrete joining-family example uses the identity on `1 < |z| < 2` and
assigns zero on both boundary circles. It proves the marked-frontier hypotheses
from closure contact and applies the bound `log 2 / (2*pi)`. This checks a
nonvacuous application without assuming continuous assigned boundary values.

Porting changes were limited to interval/complement membership elaboration,
renamed Mathlib APIs, explicit set arguments in the area applications, and
`noncomputable` scope in the examples. The generic import refactor moves
`withDensity_map_comp` from the dynamical area module to its basic module and
imports `NestModulus` and `CauchyIntegral` explicitly in `QuasiInvariance`.
The latter import supplies `DifferentiableOn.contDiffOn`. All mathematical
statements remain unchanged.

The initial cold checks hit short budgets and a quota interruption. The recovered
report then had 26 successful modules and an unfinished `FQcSubarc`. This is now
superseded by the successful targeted report. The old dynamical import loaded all
Mathlib through the 60-line Yoccoz basic module; that invocation took about eight
minutes. The import refactor removes that chain from the four follow-up modules.
It does not justify removing any hypothesis from their statements.

Still deferred by agreement: the aggregate build, `make check`, repository-wide
axiom audit, full script and grid suites, dependency-graph generation and external
MLC target. No successful result is claimed for those checks. The inherited
full-project validation policies remain unchanged.

Before any new proof, search Mathlib, Tau Ceti and relevant external statements,
then check the actual downstream use and all remaining assumptions. Discuss
long checks before starting a new phase. No axioms, `sorry`, `admit`,
`native_decide`, metric inflation or validation-policy changes. No commit or
publication beyond the prepared fork baseline without a new instruction from the
owner. The owner subsequently authorized a commit and push of this work to
the fork branch. No PR or external message is authorized.
