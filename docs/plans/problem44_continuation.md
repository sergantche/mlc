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

## A second multiplier disk and a joint fibre

On the owner's request the branch was pushed through `9402a68a`,
including `e9858aa6` and `a57149f8`. The advertised branch hash on
GitHub matched local HEAD. The following work came after that push.

### Joint separation

`FQcDiskCoordinates.lean` defines `DiskCoordinate S` by a continuous
map p from the closed unit disk into S and a continuous complex
coordinate σ with σ(p(z)) = z, locally constant off the image of p.
`DiskCoordinate.comparison` takes compact preconnected S in the plane,
a centre c in S and any family of these coordinates. Distinct disk
images must meet at most once. The only separation hypothesis is

    ∀ x : S, (∀ i, (D i).coord x = (D i).coord c) → x = c.

The real and imaginary parts and their negatives separate any two
distinct coordinate values by a strict affine inequality. All affine
cuts use `CompatibleLevels.of_touching_disks` followed by
`comparison_at`. For every positive w this gives one strict connected
nest at c with (ofReal (w k))⁻¹ ≤ extWidth volume (N.loops k) for
every k. `DiskCoordinate.constant_on` shows that each coordinate
collapses the other disk when they meet at most once.

### The first period doubling

`PeriodTwoDisk.lean` uses the actual quadratic family. Its two-cycle
equation is z² + z + c + 1 = 0. The map interchanges the roots and
the second iterate has derivative 4(c+1) at either root. The orbit
has exact period two except at the collision c = −3/4. Attracting
parameters and closedness give `PeriodTwo.param_mem` for p(u) = u/4 − 1
when ‖u‖ ≤ 1.

`PeriodTwo.coord` applies the repository's `cycleMap` to one chosen
root. Wherever the cycle repels, `CycleRoot.iterate` and uniqueness
give the same value at either point. Hence a local continuation proves
local constancy there. On the closed disk the coordinate agrees with
4(c+1). The error bound `CycleRoot.norm_sub_le` tends to zero at its
boundary, including the double root. This proves continuity without
requiring continuous global square-root selection.

`PhaseHalfRootComparison.lean` gives the following results.

* `disk_contact` and `disk_contact_unique` use real parts to show that
  the two closed disks can meet only at −3/4. This parameter is both
  p(1) and the main cardioid parameter for multiplier −1.
  `cardioid_on_periodTwo` and `periodTwo_on_cardioid` give the constant
  values −1 and 1 respectively.
* `PeriodTwo.joint_fibre` proves that the coordinate pair (−1,1)
  occurs only at −3/4. Outside both disks the fixed point with ray
  rotation −1 has a ray of exact period two. A repelling two-cycle
  with ray rotation 1 would also have a ray fixed by two doublings.
  Its landing point is nonfixed, so its angle is nonfixed. Modulo 1
  the only nonfixed possibilities are 1/3 and 2/3. They are interchanged
  by doubling, so both must land at the fixed point, a contradiction.
* `coordinate_alternative` proves that every parameter has either
  first coordinate −1 or second coordinate 1. Otherwise its joint
  fibre would miss both disks and be nonempty, proper and clopen in M.
  Thus `periodTwo_fibre` identifies the joint fibre at (−1,u) with
  the entire second-coordinate fibre whenever u ≠ 1.
* `root_of_joint_collision` shows that a second point sharing the
  values at p(u) must be outside the disk and u must be a nontrivial
  root of unity. `comparison_on_periodTwo` assumes ‖u‖ ≤ 1 and either
  u = 1 or u^m ≠ 1 for every positive m. For every L : LevelTower it
  supplies one N : ConnectedNest MandelbrotSet (p u) with closure of
  piece k+1 contained in piece k and L.modulus k ≤ extWidth volume
  (N.loops k) for every k. `comparison_at_half_root` specializes to
  −3/4. Both applications derive separation without a local
  connectivity assumption.
* `real_interval_same_coordinates` exhibits an actual obstruction.
  On [−2, −5/4] both coordinates are −1. The interval lies in M by
  `mem_mandelbrot_of_real` and meets the second disk only at −5/4.
  Apply `eq_of_single_contact` to the function x ↦ ‖PeriodTwo.coord x + 1‖, then use `periodTwo_fibre`. No cuts obtained solely from
  these two coordinates separate −5/4 from −2.

### Search and focused validation

The pinned Tau Ceti index and available sources, Mathlib and GitHub
Lean searches for period-two multipliers, Mandelbrot retractions and
joint separation yielded no ready-made global coordinate. The GitHub
search also surfaced a conjecture statement for hyperbolicity, which
supplies no retraction. No external dependency was introduced.
Mathlib provides `Function.minimalPeriod_eq_prime`, `IsClopen.eq_univ`,
linear half-spaces and coordinate projections. The local sources
`FDynCycleContinuation`, `IndifferentCycle`, `CyclePortrait`, `RayPeriod`,
`RealSlice` and `CardioidRetraction` supply the cycle and landing facts.
`SatelliteRoot` already excludes simultaneous limiting values locally
and gives connected neighbourhoods by other means. Its `newMap` uses
a nearby cycle. The argument here treats both coordinates globally and
does not invoke that neighbourhood result.

The isolated Lean 4.36 runner `.ci/ends436/diskverify.py` compiled
`FQcDiskCoordinates` with cached dependencies and passed four direct
axiom reports. `ptverify.py` checked the research proof bodies and
examples against source excerpts and explicit inputs. It passed 38
reports, including some of the same foundation results. Every report
used only `propext`, `Classical.choice` and `Quot.sound`.

The conditional check takes the ray and turn functions as parameters.
It assumes the repository statements for attracting membership, cycle
continuation and period stability, the cycle map and root estimates,
the two ray-period results, ray doubling and integer translation, and
connectedness of M. The runner reads the signatures from the sources.
Those inputs were not themselves validated by this test. The actual
research modules use ordinary imports. The full Mathlib and dynamics
cache is absent, so those imports, the 63 reports in the tracked script
and aggregate integration remain unchecked. The script tests −1,
the need for both coordinates, and equal values at distinct endpoints.

In a prepared checkout, after discussing any long check, run

```sh
lake build Mlc.Foundations.FQcDiskCoordinates Mlc.Research.PhaseHalfRootComparison
lake env lean scripts/check_phase_half_root.lean
```

## Local satellite cuts and the closed period-two disk

### What the local multiplier maps give

Fix an exact period n ≥ 1 cycle at c with multiplier l a primitive
root of unity of order q ≥ 2. The repository's `exists_satellite`
gives one local continuation ζ, a second multiplier μ and radii r,R.
Use the old coordinate σ = cycleMap ζ n and the coordinate τ of
`SatelliteRoot.lean`. On the attached limb T, τ is the new cycle map.
Off T it equals 1. The old multiplier is λ(x) = (f_x^n)'(ζ(x)).
The parameters in T satisfy ‖λ‖ > 1 and σ = l in the local chart.

The proof of `exists_open_connected_of_satellite` already produced
connected traces, then discarded the coordinate description. The
refactor retains the old theorem with its original type. For fixed
satellite data, `Satellite.small_cuts` produces arbitrarily small
ρ in (0,r) with the following properties.

* `Satellite.Isolates` says that the joint fibre of (l,1) in the
  closed ρ-ball is the centre alone. The two isolated multiplier
  values handle the nonrepelling cases. In the remaining case
  `Satellite.eventually_not_both` excludes simultaneous ray rotations.
* There is a Δ > 0 such that **every** 0 < δ < Δ works. The cut in M
  is the intersection of the open ρ-ball with the inverse image of
  the open δ-ball about (l,1) under (σ,τ), using the maximum metric.
  It is relatively open, contains c and is preconnected. The existing
  open-map and clopen-fibre argument proves this for each δ.
* Its frontier in M equals `Satellite.cutEdge`. Inside the ρ-ball
  the old part has ‖λ‖ ≤ 1 and dist(λ,l) = δ. The new part lies in T,
  has ‖μ‖ ≤ 1 and dist(μ,1) = δ. These parts are disjoint. Compactness
  of the cutoff sphere and δ < Δ exclude that sphere even from the
  closure of the cut. Elsewhere both coordinates are locally constant
  away from the centre and the two nonrepelling loci. For the reverse
  inclusion, move the multiplier along the open segment toward its
  central value. Nearby points remain in the closed unit disk and
  enter the strict δ-ball. Openness of the local multiplier map lifts
  them into every neighbourhood, staying in T for the second part.

This gives connected pieces without claiming that each part of the
frontier is connected. No global period-four chart, injectivity of
the multipliers or inverse branch at a critical point is required.

### Width comparison and the real interval

`Scales.exists_nest_between_with` and `comparison_of_pieces` preserve a
predicate on each chosen open piece. The previous theorems follow by
taking that predicate to be True. `PhaseSatelliteComparison.lean` uses
`Satellite.IsCutPiece` to retain the trace and relative frontier when
lifting cuts to plane neighbourhoods. `Satellite.comparison_at` works
at any prescribed times with nonzero parameter derivative, for any
positive sequence of upper bounds on both cut radii and any LevelTower.
Each protected critical-orbit domain lies inside the chosen piece, which
lies in its parameter disk. `comparison_of_satellite` chooses regular
times and a single set of local satellite data for the entire nest.

At c = −5/4 the period-two point has exact period two and multiplier −1.
`comparison_at_period_doubling` applies with n = q = 2, giving a local
cycle of period four. `Satellite.tau_ne_one_of_periodTwo` shows that τ
differs from 1 at every other point in the old period-two fibre of −1
in the chosen closed ball. The test `comparison_and_separation` finds
such a real parameter inside **each** selected piece with both old
global coordinates equal to −1. This resolves the earlier obstruction
at the centre. It does not separate every pair of points in the interval.

`comparison_on_closed_periodTwo` assumes only ‖4(c+1)‖ ≤ 1 and a tower
L. It gives one N : ConnectedNest MandelbrotSet c with

    ∀ k, closure (N.piece (k+1)) ⊆ N.piece k ∧
      L.modulus k ≤ extWidth volume (N.loops k).

For a nontrivial root of unity take its exact order and use the local
satellite result. For multiplier 1 or a non-root of unity use
`comparison_on_periodTwo`. The script also tests multiplier i.

### Search, checks and remaining gap

The pinned Tau Ceti index and available sources, Mathlib and GitHub
Lean searches for satellite multipliers, connected inverse images and
sublevel frontiers gave no ready-made satellite cut theorem. Mathlib's
`frontier_lt_subset_eq` requires global continuity. The proof uses
continuity on a closed neighbourhood, `mem_closure_iff`,
`segment_subset_closure_openSegment` and
`Convex.openSegment_closure_interior_subset_interior`. The local sources
`SatelliteCycle`, `SatelliteRoot` and `IndifferentCycle` supply the two
coordinates, isolated values, exclusion and open-map argument. The
proof reuses that argument in place. No dependencies or pins changed.

In the isolated Lean 4.36 cache, `localverify.py` rechecked the changed
foundation modules and downstream disk comparisons, reusing unchanged
artifacts. Seven direct axiom reports passed. `satverify.py` checked the
satellite proof bodies, the preserved neighbourhood theorem, the width
applications and examples with 28 reports, some overlapping the seven.
The only axioms reported were `propext`, `Classical.choice` and
`Quot.sound`. A subsequent edit changed one word in a docstring.

The latter check is conditional. It includes source excerpts for the
definitions, the open-map and fibre arguments and the preceding disk
proofs. It takes the ray data and dynamical facts listed in the previous
section as inputs, plus multiplier analyticity and openness, satellite
existence, the simultaneous-rotation exclusion and the existing local
coordinate laws. It does not audit the proofs of those inputs. The
normal Mathlib and dynamical imports are uncached. The 40 reports under
the real imports, the aggregate and full integration remain unchecked.
In a prepared checkout, after discussing any long check, run

```sh
lake build Mlc.Foundations.FQcDiskCoordinates Mlc.Research.PhaseSatelliteComparison
lake env lean scripts/check_phase_nest.lean
lake env lean scripts/check_phase_cuts.lean
lake env lean scripts/check_phase_half_root.lean
lake env lean scripts/check_phase_satellite.lean
```

Next consider roots tending to a different centre c. A local cut at
a root is useful at c only when it actually contains c. Compare the
joint coordinate distance at c to the minimum on the cutoff sphere.
Establishing this at arbitrarily small scales for a genuine virtual
chain is a separate dynamical problem. None of the comparison theorems
constructs the required virtual tower or identifies regular times
with its return times. R236, VT and the five obligations remain open.
No progress metrics changed.

## Connected cuts at limits of satellite roots

### What the comparison needs at an individual target

In `PhaseSatelliteLimits.lean`, `SatelliteLimits.Root` records an exact
period n ≥ 1 cycle with multiplier l of order q ≥ 2, its parameter a ∈ M
and local satellite data. `root_of_cycle` derives the last two items
from the cycle hypotheses. Write d(y) for `Satellite.offset`, the distance
from (σ(y),τ(y)) to (l,1) in the maximum metric. The multipliers and
their rotation coordinates can differ at repelling cycles.

For x ∈ M and 0 < ρ < r, `Root.Gap ρ x` requires |x−a| < ρ and
d(x) < d(y) at every y ∈ M with |y−a| = ρ. With d(x) < ε this is
equivalent by `Root.gap_iff` to the existence of a threshold 0 < δ < ε
putting x inside the cut and satisfying δ < d(y) on that sphere.
`Satellite.exists_threshold` uses compactness and continuity on the
sphere, treating the empty sphere separately. `Satellite.cut_of_barrier`
retains the connected trace and exact relative frontier for each such
threshold. Isolation of the centre is used to produce examples at the
roots. The test at x does not require isolation.

`RecurrentCuts x` asks for this strict comparison for every k with
n,q > k and ρ,d(x) < 1/(k+1). It makes no assertion about connectedness.
`RecurrentCuts.exists_piece` takes a sufficiently late test so that twice
the source radius is below the requested size, and lifts the relative
cut to an open plane piece. `LimitPiece` records the centre in the piece,
the two radii, the threshold inequalities, the exact trace containing x
and its relative frontier. `RecurrentCuts.comparison_at` fits the protected
orbit domains at any given times with nonzero parameter derivative.
`RecurrentCuts.comparison` chooses regular times and gives, for every
LevelTower L, a ConnectedNest N of M at x with

    ∀ k, LimitPiece x k (N.piece k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧
      L.modulus k ≤ extWidth volume (N.loops k).

### Which limits pass the test

Let X be `SatelliteLimits.locus`, the closure in M of the actual root
parameters. `residual_comparison` proves that a single residual set in
X has all periodic cycles repelling and satisfies the displayed conclusion
for every L. Here residual refers to Baire category relative to X. The
following arguments establish density and give concrete instances.

* `Root.exists_near` uses openness of the new multiplier at value 1
  to hit primitive roots exp(2πi/q') for arbitrarily large q'. At these
  distinct parameters the new cycle has exact period nq. Repeating this
  once gives `exists_large_near`, with both period and order arbitrarily
  large in every relative neighbourhood in X.
* A successful threshold works throughout its open cut. At a root the
  joint offset vanishes and an isolating radius makes the offset positive
  on the sphere. Thus each scale test is relatively open and dense in X.
  Their countable intersection gives `residual_cuts`.
* At a root the old cycle is parabolic for the nq iterate. Every point
  fixed by an iterate of positive length p < n lies off this cycle by
  minimal period, so `ParaPt.repelling` applies. For fixed p and a fixed
  compact ball in the dynamical plane this strict repulsion condition is
  open by joint continuity and compactness. Intersect over p and integer
  ball radii to obtain `residual_allRepelling`. Compactness of X gives
  `dense_limits` by Baire. These limits differ from every satellite root.
* The focused script extracts convergent centres from a nest. It also
  finds such a limit in every neighbourhood of −5/4. Repulsion at the
  explicit period-two point gives ‖4(x+1)‖ > 1, outside the closed disk
  covered by the previous result.

### Reuse and validation

The pinned Tau Ceti index, available sources and GitHub Lean searches for
satellite multipliers, Baire category and local connectivity gave no
matching dynamical theorem. Mathlib supplies the compact minimum,
primitive roots of unity, minimal period along an orbit, compact
quantification, countable intersections and the Baire theorem for
complete metric spaces. `ParabolicNear.exists_root_near` treats a
multiplier-one cycle. The new proof uses its exponential limit argument
with the satellite multiplier. `FastSatellite` uses additional tuning
and copy hypotheses. No correspondence to those copies is assumed here.

The isolated Lean 4.36 runner `.ci/ends436/limverify.py` checked the
refactored cut proof, the new proof bodies and both examples with explicit
dynamical inputs. All 36 requested reports in this conditional check
listed only standard Lean axioms. As in the previous check, ray and
satellite facts are inputs. This runner additionally takes the existing
`ParaPt.repelling` and `continuous_iterate_joint` statements as inputs.
It does not check the dynamical imports or audit those input proofs.
The tracked script requests 39 reports including the three real
declarations omitted from the conditional audit. In a prepared environment
after discussing any long check, also run

```sh
lake build Mlc.Research.PhaseSatelliteLimits
lake env lean scripts/check_phase_satellite.lean
lake env lean scripts/check_phase_satellite_limits.lean
```

Convergence of an arbitrary prescribed sequence gives no estimate relative
to its cut radii. The Baire argument chooses roots afresh at each scale.
It gives no assertion about a specified virtual parameter or its return
times. The next result below locates X on the boundary. Obtaining
the strict comparison along a prescribed virtual chain remains open.

## Boundary of the satellite locus

### Results and proof

`MultiplierBoundary.mem_frontier` in `Mlc/Research/MultiplierBoundary.lean`
is independent of quadratic dynamics. Let S ⊆ ℂ be compact and c ∈ S.
Suppose f is analytic on a ball of positive radius about c, sends its open
subsets to open sets, and ‖f(c)‖ = 1. Assume a coordinate σ on S is
continuous in that ball, agrees with f at unit values and is locally
constant relative to S wherever ‖f‖ > 1. Then c ∈ frontier S.

If c were interior, take a small closed ball inside S. Analytic isolation
and openness allow the central fibre to miss its sphere. Compactness then
gives a multiplier ball about l = f(c) disjoint from the sphere image and
covered by the open parameter ball. Pick an exterior multiplier in this
ball and a lift with rotation value v. Let J be the multiplier image of the
closed rotation fibre of v in the compact parameter ball. It is closed.
Every exterior point of J in the multiplier ball is interior to J by local
constancy and openness, since no lift can be on the cutoff sphere.

For small t > 0 choose the exterior multiplier (1+t)l. For unit w close
to l, the disk of radius t centred at (1+t)w contains (1+t)l, lies in the
multiplier ball and stays strictly outside the unit circle. Connectedness
puts the entire disk in J. Its point of contact w belongs to J by
closedness, hence w = v. This applies both to l and to a distinct w
obtained by a small rotation, a contradiction. There is no univalence
or smoothness assumption on the parameter set.

`Mlc/Research/PhaseSatelliteBoundary.lean` applies this as follows.

* `mem_frontier_of_neutral_ne_one` uses continuation at exact period,
  the open old multiplier and `cycleMap`. Membership in M follows from
  attracting parameters and closedness. In particular every satellite
  root lies in frontier M.
* `Root.parabolic`, extracted from the proof of `Root.repelling_below`
  in `PhaseSatelliteLimits.lean`, takes the iterate n q. Conversely
  `exists_root_near` approximates any `ParaPt` by periodic points with
  nontrivial root-of-unity multiplier. Its iterate need not be minimal.
  `root_of_iterate` passes to the exact period d. If n = dk, then u at
  period d satisfies u^k ≠ 1 and u^(kq) = 1. Its exact order is at least
  two. This gives `closure_parabolic_eq`, an equality of closures in ℂ.
* `mem_frontier_of_neutral` needs only n ≥ 1, (f_c)^[n](z) = z and
  ‖((f_c)^[n])'(z)‖ = 1. Multiplier one follows by the closure argument.
  Otherwise the exact-period multiplier is still unit and differs from one.
* `image_locus` identifies the image in ℂ of the relative closure X in M
  with the closure of the parabolic parameters. `locus_subset_frontier`
  gives the requested inclusion. `RecurrentCuts.mem_locus` takes centres
  approaching the target, so `RecurrentCuts.mem_frontier` holds at each
  individual target. `closure_repelling_cuts` identifies the relative
  closure of the all-repelling parameters passing the cut test with X.

### Reuse and checks

Searches in the pinned Tau Ceti index and available sources, Mathlib and
GitHub Lean sources for boundary criteria at neutral cycles and density
of satellite roots found no ready-made implication. Mathlib provides
analytic isolated zeros, connected propagation via
`IsPreconnected.subset_of_closure_inter_subset`, compact images,
primitive roots and the closed-embedding closure identity. Locally,
`IndifferentCycle` and `FDynCycleContinuation` provide the rotation and
multiplier laws. The open-map argument in `subset_of_openMap` works on
the nonrepelling side. Here the two tangent disks use the exterior.
`ParabolicNear.mem_closure_compl_of_parabolic` applies at multiplier one
over the exact period. The stronger closure comparison uses that file's
`exists_root_near` and `PrimitiveCycle.norm_deriv_iterate_mul`.
The pins and dependencies are unchanged.

The isolated Lean 4.36 compiler checked `MultiplierBoundary.lean` with
its actual imports. The ignored runner `.ci/ends436/frontierverify.py`
then checked the dynamical proof bodies and examples with the previous
explicit inputs plus `exists_root_near` and `norm_deriv_iterate_mul`.
All 21 requested reports in that run used only `propext`,
`Classical.choice` and `Quot.sound`. Examples cover −5/4, the whole
period-two circle including −3/4, the cusp 1/4, and distinct boundary
points with only repelling cycles and the comparison for every tower
arbitrarily close to each parabolic parameter. The dynamical import graph
and the ten input reports in the tracked script remain unchecked.
After discussing any long run, use a prepared checkout to run

```sh
lake build Mlc.Research.PhaseSatelliteBoundary
lake env lean scripts/check_phase_satellite_limits.lean
lake env lean scripts/check_phase_satellite_boundary.lean
```

## The satellite closure is the whole boundary

### Statement and scope

`PhaseSatelliteDensity.lean` establishes the reverse inclusion.
In namespace `MLC.Quadratic.SatelliteLimits`, the following equalities
use closure and frontier in the plane.

    image_locus_eq_frontier
      Subtype.val '' locus = frontier MandelbrotSet
    closure_roots_eq_frontier
      closure (range fun A : Root => (A.base : ℂ)) = frontier MandelbrotSet
    closure_parabolic_eq_frontier
      closure {c : ℂ | ∃ z n, ParaPt c z n} = frontier MandelbrotSet
    closure_repelling_cuts_eq_frontier
      closure (Subtype.val '' {x : MandelbrotSet | RecurrentCuts x ∧ AllRepelling x})
        = frontier MandelbrotSet

`locus_eq_frontier` identifies the corresponding set in M.
`residual_frontier_comparison` transfers the previous Baire theorem to
the entire boundary viewed as a subspace of M. On a single residual set,
every periodic cycle repels and **for every LevelTower L** there exists
a ConnectedNest N at the parameter x with

    ∀ k, LimitPiece x k (N.piece k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧
      L.modulus k ≤ extWidth volume (N.loops k).

The residual quantifier is relative to the boundary. It gives neither a
pointwise theorem for every boundary parameter nor a measure statement.
The density of attracting parameters below concerns neighbourhoods of
boundary points. It makes no assertion about density inside M.

### Neutral multipliers and persistence

`neutral_mem_locus` assumes only a positive iterate fixing z and a unit
multiplier at z. For multiplier one use the parabolic closure theorem.
Otherwise continue the fixed point of this iterate. Its multiplier is open
near the parameter. In the image of every sufficiently small ball, approximate
the unit value by exp(2πi a) with a rational and exclude 1. Its order is the
denominator of a. Apply `root_of_iterate` to account for a possible shorter
period.

For fixed n ≥ 1 the attracting locus of the n-th iterate is open by
continuation and lies in M. Its closure is contained in the projection
of a compact set of pairs (parameter, periodic point) with multiplier of
norm at most one. Parameters have norm at most 2, and the elementary
escape bound excludes periodic points of norm greater than 3. At a
frontier point of this open locus the limiting multiplier must have
norm one. Hence `frontier_attracting_subset` places that frontier in
the satellite closure. By `attracting_persists`, on a preconnected set
disjoint from the closure the fixed iterate either has an attracting
point everywhere or nowhere. A disk meeting the boundary and avoiding
the closure therefore has no attracting cycles of any period.

### Why such a disk is impossible

`CriticalReturn.lean` rules it out without using ray impressions, a
boundary extension, or density of hyperbolicity as a hypothesis. Put
P_n(x) = f_x^[n](0).

1. For ‖x‖ ≤ 3 and n ≥ 1, `return_lower` gives
   1 ≤ 64^n ‖P_n(x)‖ if no fixed point of the n-th iterate attracts.
   Indeed, a smaller return has norm below r/2 for r = 1/(4·8^n).
   The critical orbit through time n stays in the disk of radius 3,
   since a larger value at least doubles at every step. For ‖z‖ ≤ r
   the error through step k ≤ n is at most 8^k r, so the perturbed
   orbit stays in the disk of radius 4. The critical first factor in
   the derivative is bounded by 2r and all later factors by 8. The
   return is 1/2-Lipschitz on the closed r-disk and maps it to itself.
   Banach's theorem supplies an attracting fixed point, a contradiction.
2. Let c be on the boundary and choose an escaping parameter b with
   d = |b−c| < min(ε,1)/4. The closed 2d-disk at b lies inside the
   requested neighbourhood and satisfies ‖x‖ ≤ 3. Continuity at b gives
   a small circle of radius e < d on which some fixed iterate has norm
   greater than 3. After e is chosen, set B = (d/e)^16. Doubling brings
   all these orbits above B+1 by a common step m. Each of the next m
   steps multiplies the norm by at least B. For n = 2m the inner circle
   satisfies ‖P_n(x)‖ > 2(d/e)^(8n).
3. If the neighbourhood had no attracting parameter, the function
   F(x) = ((x−b)/(c−b))^(8n) P_n(x) would have no zero on that closed
   annulus by step 1. On the inner circle ‖F‖ > 2 by step 2. On the
   outer circle ‖F‖ ≥ 2^(8n)/64^n > 2. But ‖F(c)‖ ≤ 2 since c ∈ M.
   Maximum modulus for 1/F contradicts these inequalities. This proves
   `CriticalReturn.exists_attracting_near` and completes the reverse
   inclusion using `no_attracting_on_disk`.

### Search and focused validation

The pinned Tau Ceti index and available sources, Mathlib and GitHub Lean
searches for density of parabolic parameters, critical returns, attracting
cycles and roots of unity gave no ready-made boundary density theorem.
The available Montel results concern bounded families. The proof instead
uses Mathlib's `Complex.isPrimitiveRoot_exp_rat`, `Rat.denseRange_cast`,
`Convex.lipschitzOnWith_of_nnNorm_deriv_le`,
`ContractingWith.exists_fixedPoint'`, and
`Complex.exists_mem_frontier_isMaxOn_norm`. Local inputs include the
escape characterization in `MandelbrotCompact`, the chain rule and
`differentiable_phaseParameter` in `FFormIterate`, the cycle continuation
and the previous satellite results. No pins or dependencies changed.

The isolated Lean 4.36 runner `.ci/ends436/densityverify.py` checked the
critical-return proofs with the actual definitions and relevant proof
bodies extracted from the local modules. They require no assumed ray or
cycle data. The density application was checked with the same explicit
dynamical inputs as the preceding boundary check. It relies in particular
on cycle continuation, multiplier analyticity and openness, attracting
membership in M and joint continuity of iteration. Its checks use the
statements of these results, without rechecking their proofs.

All four focused examples passed. They cover −2 on the boundary, arbitrarily
large periods and rotation orders near −2, all unit period-two multipliers,
and all-repelling comparison parameters arbitrarily close to any boundary
point. All 30 reports from the focused run listed only `propext`,
`Classical.choice` and `Quot.sound`. The ignored log reader initially
missed the apostrophe in the fixed point theorem name. The corrected
parser checked the original successful compiler output. The real imports
and five additional input reports in the tracked script remain unchecked.
The local Mathlib aggregate is absent. After discussing any long checks,
run in a prepared environment

```sh
lake build Mlc.Research.CriticalReturn Mlc.Research.PhaseSatelliteDensity
lake env lean scripts/check_phase_satellite_density.lean
```

## Multiplier tests and limits of successive satellites

`Mlc/Research/PhaseSatelliteMultipliers.lean` treats a specified x in M
and a supplied sequence of charts. It also constructs sequences with
a common good target. The construction is free to choose the children.

### An individual parameter

* `Window` consists of a satellite chart A, a source radius 0 < ρ < A.r
  and a threshold 0 < δ ≤ 1 strictly below the joint offset at every
  point of M on the sphere of radius ρ about A.base. `Root.exists_window`
  makes both numbers arbitrarily small at any root. It provides no
  uniform lower bound on δ.
* Write u for the multiplier at the root, w for the old multiplier at
  x, and v for the new multiplier there. Define
  `cost p a z = dist z a + 2 * rootRadius p z`.
  A sufficient condition is dist(x,A.base) < ρ together with
  `cost n u w < δ` off the attached limb or `cost (n*q) 1 v < δ`
  on the limb. The limb is precisely `limbSet` from `SatelliteRoot`.
  On it the old rotation coordinate is u. On its complement the second
  coordinate is 1. These are the two implications in `Root.RawBound`.
* In `cycleMap_lt` the nonrepelling case uses the actual multiplier
  and zero error. In the repelling case the cost bound implies
  `rootRadius ≤ 1`, so `CycleRoot.norm_sub_le` and the triangle
  inequality apply. For the new cycle `Root.offset_lt` chooses an
  actual point of exact period nq, identifies its derivative via
  `Satellite.multiplier` and uses `Satellite.newMap_eq`.
  `Window.Fits.mem_cut` and `Window.Fits.gap` give membership and
  strict separation from every point of the sphere.
* A stronger test `Window.Close` avoids any limb decision. In addition
  to the radius condition it requires both
  `32 n |w−u| < δ²` and `32 nq |v−1| < δ²`. For |a| = 1,
  log(max(1,|z|)) ≤ |z−a|. With p ≥ 1 and 0 < δ ≤ 1, the scalar
  bound gives |z−a| < δ/2 and rootRadius < δ/4. The factor 32 is
  sufficient. No optimality is claimed.
* `Window.comparison_at` assumes ρ tends to zero and `Fits` holds
  infinitely often. For any times with nonzero slopes and any
  `LevelTower` it gives scales at those times and a connected nest
  with `L.modulus k ≤ extWidth volume (N.loops k)`. At level k some
  supplied index i ≥ k gives the exact cut and relative frontier of
  the piece via `Root.lift_cut`. This is a cofinal choice of indices,
  without requiring strict increase, growth of periods or orders, or
  a particular rate for δ. `Window.comparison` uses frequent `Close`
  and chooses regular times.

### Sequences constructed from a first root

`PhaseSatelliteLimits.lean` now retains the point chosen in the
attachment argument. `Root.exists_child_near` supplies a `Root.Child`
B with B.n = A.n * A.q, a new point in A's chart that is the old
point of B, and equality of the corresponding multipliers. Its
rotation order can exceed any given bound. The old `Root.exists_near`
signature is preserved.

`Root.exists_chain` starts at any A, takes any positive ε and any
sequence b of natural numbers, and constructs windows W and x in M.
The initial root is A, dist(x,A.base) < ε, every successive pair
satisfies `Root.Child`, and the order at step k+1 exceeds b(k).
The centres converge to x. All periodic points at x are repelling.
Both scalar tests hold at x at every step.

Continuity gives a neighbourhood of the current centre passing both
tests. Since the current period exceeds k, every point fixed by the
positive iterate k is repelling there. Repulsion persists locally by
`isOpen_repelling_on_ball` and the bound of 3 on periodic points in M.
For k = 0 there is no repulsion condition. Choose the next root and
its entire closed source ball in M in this neighbourhood. The balls
are nested compact sets and shrink to a common point. The estimates
survive at the limit because they hold strictly on each next closed
ball. `ChildChain.comparison` uses the same sequence for every tower.

`closure_chain_limits` identifies the plane closure of these
all-repelling targets with the entire Mandelbrot boundary for each b.
The forward inclusion follows from recurrent cuts. For the reverse
inclusion approximate every satellite root by a chain limit and use
`closure_roots_eq_frontier`. No conclusion about a prescribed
combinatorial itinerary or about renormalizability follows here.

### Search and validation

Searches of the pinned Tau Ceti index and available sources, Mathlib
and GitHub Lean sources found no ready-made variable-chart test.
The local `IndifferentCycle` bound and the fixed-chart argument in
`SatelliteRoot.tendsto_newMap` supply the rotation estimate. The new
work compares it with each individual sphere threshold. Mathlib
supplies the logarithm and square-root inequalities and compact
intersection of nested closed sets. Dependencies and pins are unchanged.

The cached Lean 4.36 runner `.ci/ends436/multiplierverify.py` checked
the revised limit proofs, boundary and density proofs and new module
with the existing explicit dynamical inputs. All four tests passed
in this harness, covering both limb branches separately, the root
and a chain starting at −5/4 with successive orders exceeding 2^k.
Its limit lies outside the closed period-two disk. All 45 focused
reports used only `propext`, `Classical.choice` and `Quot.sound`.
The runner checks proofs against supplied statements for the ray,
cycle, satellite and parabolic results. The full imports and the
nine additional input reports in the tracked script remain unchecked.
After discussing long checks, use a prepared environment to run

```sh
lake build Mlc.Research.PhaseSatelliteMultipliers
lake env lean scripts/check_phase_satellite_limits.lean
lake env lean scripts/check_phase_satellite_boundary.lean
lake env lean scripts/check_phase_satellite_density.lean
lake env lean scripts/check_phase_satellite_multipliers.lean
```

## Parameter distance and successive displacements

`Mlc/Research/PhaseSatelliteDistance.lean` gives a numerical sufficient
condition for a supplied sequence of charts. It also proves a restriction
on the orders of any children passing that condition.

### Estimates

Write d = min(A.r, 1), p = A.n * A.q and let ρ and δ be the actual
source radius and separating threshold of a `Window`. Then

```text
factor(m)  = (6^m + 1) / d
safeRadius = min(ρ, d, δ² / (32 p factor(p)))
```

* The centre belongs to M, so every parameter in the open d-disk
  has norm at most 3. For a periodic point of period m ≥ 1 the
  entire orbit has norm at most 3 there by `CriticalReturn.periodic_bound`.
  `multiplier_bound` uses the product formula to bound the multiplier
  by 6^m, including outside M.
* Both multipliers are analytic on the disk and have norm one at its
  centre. For the new multiplier use a new periodic point away from
  the centre and `mu_self` at the collision. Schwarz's lemma gives
  `Root.old_dist_le` and `Root.new_dist_le`, bounding the errors by
  factor(n) and factor(p) times the parameter distance. The longer
  period controls both tests. `Window.close_of_dist_lt` puts the
  relative open ball of radius safeRadius in `Close`, hence in the cut.
  This estimate may be very small and makes no uniform claim about δ.

### Supplied sequences and examples

Let j(k) be the distance between centres k and k+1. For summable j,
`tailLength W k` sums j from index k onwards. `Window.comparison_of_tail`
assumes the centres tend to a supplied x, ρ tends to zero and the tail
is strictly less than safeRadius infinitely often. It gives the width
comparison with constant one for any regular times and tower, retaining
the actual cuts from the supplied charts.

`Window.Budget` takes any nonnegative bounds B with j(k) + B(k+1) ≤ B(k).
Summing these inequalities proves summability and bounds each tail by
j(k) + B(k+1). Completeness gives a limit in M. In particular
`Window.comparison_of_children` needs only these inputs on W.

* Each successive pair satisfies `Root.Child`.
* j(k) + ρ(k+1) ≤ ρ(k) for all k.
* j(k) + ρ(k+1) < safeRadius(k) infinitely often.

The radii are nonincreasing. At successful steps the next radius is below
1/p, and p is the next period, which grows at every step. Consequently
the radii tend to zero. The theorem supplies a single limit and a
connected nest comparison for every LevelTower. It makes no assumption
of prior convergence or multiplier control at that limit.

`PhaseSatelliteMultipliers.lean` now allows any positive cap on the
next displacement plus the next radius in `Root.exists_chain_with`.
The earlier `Root.exists_chain` keeps its signature. Taking safeRadius
as the cap gives `Root.exists_chain_of_small_steps` from any initial
root with arbitrary lower bounds on successive orders. This particular
construction also gives all cycles repelling at the limit.

### Limitation for bounded orders

For a primitive q-th root u, q ≥ 2, `primitive_dist_lower` gives
1 ≤ q |u−1| by summing the powers of u and bounding the chords with
geometric sums. A child B has its central multiplier equal to the
parent's new multiplier there. The two scalar tests at B therefore
require 32 B.n < B.q, since δ ≤ 1. This applies even to j(k) alone
being smaller than safeRadius(k) by `Window.order_of_jump`.

In particular an order-two child fails that step. With eventually
bounded orders and summable jumps, `Window.tail_obstruction` proves
that the total remaining length is eventually at least safeRadius.
This rules out the distance test along such a chain. It leaves open
membership of the actual limit in the cuts, where displacements can
cancel and only the active rotation coordinate matters.

### Reuse and focused checks

The pinned Tau Ceti index and available sources, Mathlib and GitHub
Lean searches were checked for multiplier variation on a disk, satellite
displacement estimates and chord bounds for complex roots of unity.
The index lists Schwarz and Schwarz–Pick material. The local
`BackwardOrbit` uses Mathlib's `Complex.dist_le_div_mul_dist_of_mapsTo_ball`,
which supplies the required disk estimate directly. Mathlib also provides
`dist_le_tsum_dist_of_tendsto`, `cauchySeq_of_summable_dist`,
`Real.tsum_le_of_sum_range_le`, `IsPrimitiveRoot.geom_sum_eq_zero`
and `geom_sum_mul`. No ready satellite criterion was found.

The cached Lean 4.36 run in `.ci/ends436/distanceverify.py` checked
the new proofs and the modified selection proof with the previous
explicit dynamical inputs. Five focused examples passed, covering
the relative ball, the collision, successful even steps, a chain
starting at −3/4 and the order-two obstruction. The four earlier
multiplier examples passed again. All 52 focused reports used only
`propext`, `Classical.choice` and `Quot.sound`. Full imports and five
additional input reports remain unchecked. After discussing long
checks, use a prepared environment to run

```sh
lake build Mlc.Research.PhaseSatelliteDistance
lake env lean scripts/check_phase_satellite_multipliers.lean
lake env lean scripts/check_phase_satellite_distance.lean
```

## Parent and child rotation coordinates

`Mlc/Research/PhaseSatelliteOverlap.lean` determines the original
parent cut test on the two attached limbs. It also constructs witnesses
and proves when parent limb membership follows automatically.

### Continuation throughout the overlap

Let A.Child B and let U be the intersection of the two open parameter
disks. At B.base the strict spatial conditions in `NewPt` persist
locally by continuity, and the fixed point equation comes from B.
Thus A.μ and B.old agree near B.base. Analytic uniqueness on the
convex intersection gives `Root.Child.multiplier_eq` on U. The parent
centre is excluded from U. Otherwise B's longer cycle would have
multiplier one there, contradicting repulsion off A's parabolic orbit.

`Root.Child.exists_new_iterate` proves that somewhere on the old
orbit of B there is a representative satisfying the parent's `NewPt`
condition throughout U. Having such a representative is open by the
same strict inequalities. If the orbit misses, choose one local
continuation of a new point. Its separation from the finite orbit
persists. All new points belong to one orbit, so the miss persists
as well. Connectedness proves the claim. At a given parameter the
representative may be different from B's marked point.

`Root.Child.newMap_eq` identifies the parent's new rotation coordinate
with the child's old one on M in U. For a nonrepelling cycle use the
ordinary multipliers. In the repelling case use `Satellite.newMap_eq`,
`CycleRoot.iterate` and uniqueness on the orbit.

### Original cuts and the doubling obstruction

Write x ∈ A.limb for membership in the existing `limbSet`.
If x lies on both limbs, both disk memberships are automatic.
`Root.Child.offset_on_limbs` and `cut_on_limbs` give

```text
A.chart.offset x = dist B.central 1
x ∈ A.chart.cut ρ δ  ↔  dist x A.base < ρ  and  dist B.central 1 < δ
```

* The primitive chord estimate gives 1 ≤ B.q times the parent offset.
  Thus eventually bounded child orders and thresholds tending to zero
  eventually exclude any target lying on both limbs at all sufficiently
  late steps, independently of the source radii or displacements.
  This is `Root.eventually_miss_of_bounded_orders`.
* For B.q = 2 the central multiplier is −1 and the offset is exactly 2.
  This is the maximum anywhere on M in the parent disk. For ρ < A.r,
  `Root.gap_iff_of_two` identifies the strict gap with containment of
  all M in the open ρ-ball by connectedness and the intermediate
  value theorem. This handles an empty cutoff sphere too. For ρ ≤ 1
  even this is impossible since −2 and 0 belong to M.
* No threshold δ ≤ 2 includes the order-two target. At any threshold
  satisfying the original strict sphere barrier with ρ < A.r, a cut
  containing it equals all M by `Root.cut_eq_univ_of_two`. These
  statements concern this parent cut and assume both limb memberships.
  They do not exclude different neighbourhoods, and the bounded-order
  statement requires shrinking thresholds.

### Supplying the limb hypotheses

`Root.children_in_limb` shows that all sufficiently close child centres
of a fixed parent belong to its limb. The neighbourhood depends on A.
To prove this, cut off the parent disk at an interior radius and take
a small disk about 1 missed by A.μ on that sphere. Fix the old rotation
value at a nearby child and project its compact fibre in the closed
source ball by A.μ. In the open unit disk the new cycle attracts, so
the old one repels and its rotation is locally constant. Openness of
A.μ makes the projected fibre relatively open in the intersection of
the two disks. It is also relatively closed by compactness. The old
cycle repels at the child by the period inequality, so this image
meets the open cap even though the child's multiplier is on its rim.
Connectedness and closure give 1 in the image. Its unique preimage
is A.base, forcing the required rotation value.

Parent limb membership is constant on any connected subset of M in U
by `Root.Child.limb_iff`. In particular `Root.children_cuts_in_limb`
places the entire connected child cut there if the centre displacement
plus the child radius is sufficiently small. `Root.exists_common_limb`
gives actual simultaneous witnesses. `Root.exists_chain_on_limbs`
chooses a chain from any initial root with one all-repelling target on
every limb, the exact offset formula and arbitrary lower bounds on
successive orders. The construction chooses the children. It does
not assert a common target for a prescribed sequence of doublings.

### Reuse and validation

Searches of the pinned Tau Ceti index and available sources, Mathlib
and GitHub Lean sources found no satellite overlap or double-limb cut
theorem. Mathlib supplies analytic uniqueness, reduction of periodic
iterates modulo the period, the order-two root formula, connectedness
and the intermediate value theorem. Local inputs include the orbit
and continuation fields of `Satellite`, the portrait invariance used
in `PeriodTwoDisk`, `PostCritical` for repulsion and the compact
fibre and open mapping arguments of `IndifferentCycle` and
`SatelliteRoot`. No dependency changes.

The cached Lean 4.36 runner `.ci/ends436/overlapverify.py` checked
the proof bodies in two parts with explicit dynamical inputs. In
addition to the previous inputs it uses the statements of
`inBasin_of_attracting` and `repelling_of_inBasin`. All five examples
passed, covering the child centre, both threshold regimes, small gaps
and a chain starting at −3/4. In the last example the initial order
is two and subsequent orders can grow. All 44 focused axiom reports
used only `propext`, `Classical.choice` and `Quot.sound`. Full imports
and 17 additional input reports remain unchecked. After discussing
long checks, use a prepared environment to run

```sh
lake build Mlc.Research.PhaseSatelliteOverlap
lake env lean scripts/check_phase_satellite_overlap.lean
```

## Rotation thresholds for supplied chains

`Mlc/Research/PhaseSatelliteThreshold.lean` works in
`MLC.Quadratic.SatelliteLimits`. Fix a sequence W of the existing
`Window` records. Each provides a root A, 0 < ρ < A.r, 0 < δ ≤ 1
and the strict offset barrier on the sphere of radius ρ in M.
Write Sₖ for the open ρ-ball in M and Cₖ for the original relative
cut. Closures of these sets are taken in M.

### Exact criterion

Assume successive roots are children and Sₖ₊₁ ⊆ Sₖ. Under just these
two hypotheses, `ChordChain.iff_unique_target` proves the equivalence
of the following conditions.

* Every child centre lies on the parent's attached limb and its
  central multiplier u satisfies dist(u, 1) < δₖ.
* There is exactly one x in every Cₖ and on every attached limb.

`ChordChain W` packages the two hypotheses and the two adjacent tests.
There is no specified limit, bound on ordinary multipliers at x,
assumption of shrinking radii or uniform margin in the strict tests.
The reverse proof `ChordChain.of_mem` needs only existence. On the
connected child cut the parent limb flag is constant by
`Root.Child.limb_iff`, so the child centre has the flag of x.
`Root.Child.offset_on_limbs` gives the required chord inequality.

`Root.chord_lt_iff` expresses the exact threshold as
|arg u| < arccos(1 − δₖ²/2). The squared chord is 2(1 − Re u).
By `Root.angle_lower`, q |arg u| ≥ 2π since the q-th power is one
and the root is nontrivial. Even at δₖ = 1 the angle must be strictly
below π/3. Hence `ChordChain.order` forces every **child** order
to be at least seven. Order alone is insufficient to certify the
angle test. The initial root can have order two.

### Proof of the forward direction

1. By `Root.Child.ne_parent` and nesting, each later source ball
   excludes every earlier centre. Take a convergent subsequence in
   compact M. Two close subsequence terms bound the later radius
   by their distance. That later ball contains every subsequent
   centre, proving convergence of the whole sequence. Each radius
   after the first is bounded by the preceding step length, so
   the radii tend to zero.
2. At the child centre its old rotation coordinate is the ordinary
   unit multiplier. The parent limb flag and chord test therefore
   put that centre in the parent cut. Adjacent cuts meet there.
   The closure of each later cut is preconnected and lies in the
   relevant chart overlap by nesting and ρ < A.r. Inducting along
   these intersections propagates the parent limb flag to each
   later closed cut (`closure_subset_limb`).
3. Two or more steps later, both limb flags hold. The offset is
   exactly the chord. Its strict inequality excludes the parent
   cutoff sphere by the barrier, giving closure Cⱼ ⊆ Cₖ for j ≥ k+2
   (`closure_subset_cut`). Every later centre lies in Cₖ. The limit
   lies in closure Cₖ₊₂, hence belongs to Cₖ and the attached limb
   with that exact offset. This avoids passing a strict inequality
   directly to the limit.
4. `ChordChain.tendsto_iff` identifies a given x as the limit exactly
   when x belongs to arbitrarily late Sₖ. Shrinking radii and nesting
   give uniqueness even for common cut membership alone.

### Comparison and its scope

`Window.comparison_of_cuts_at` selects genuine cuts containing x at
arbitrarily small scales using `Root.lift_cut` and
`comparison_of_pieces`. It needs no `Window.Fits` certificate.
`ChordChain.comparison_at` allows any prescribed nonzero-slope times
and any cofinal index set. It gives phase scales D, a connected
parameter nest N and a strictly increasing selector φ into that set.
Each piece has the original `Window.Piece` trace and frontier,
contains D.domain k, lies in the radius ball and contains the
closure of the next piece. For any supplied `LevelTower` L,

```text
L.modulus k ≤ extWidth volume (N.loops k).
```

A reversal of indices would put an earlier centre in a later ball.
Repeating a positive index would give a nonempty clopen cut in M
missing the initial centre. These two exclusions prove strict
increase. `ChordChain.comparison` chooses the common limit and
regular times. `ChildChain.toChordChain` applies to the earlier
constructed examples with a common target on the limbs.

`virtualComparison_of_chordChains` obtains
`LevelGeometry.VirtualComparison` with constant one **conditional**
on the following supply. For each boundary c labelled virtual with
LG.vlevels c = some L and L.width bounded by some positive B, give
a `ChordChain` whose source balls contain c arbitrarily late. The
bounds serve only to specify which parameters require this supply.
The theorem recovers the supplied tower via LG.vtower_eq. Existing
`LevelGeometry.virtualTransfer` then applies under the same condition.

### Focused checks

No corresponding chain theorem was located in the pinned Tau Ceti
index and available sources, Mathlib or GitHub Lean searches.
Mathlib provides compact subsequences, closure and connectedness,
the complex exponential kernel and trigonometric order lemmas.
The local overlap, cut lifting and phase selection results supply
the dynamical identities and comparison. No dependency changes.

The short Lean 4.36 check used the existing local
`.ci/ends436/lib/ThresholdBase.olean`, the source definitions of
the dictionary and virtual comparison, and the new proof bodies.
The previous ray, dynamical, satellite, parabolic and basin inputs
were explicit hypotheses. All five examples passed, covering
equality at the angle cutoff, small child orders, closure two steps
later, even-index selection at prescribed regular times and a chain
starting at −3/4. All 62 focused axiom reports used only `propext`,
`Classical.choice` and `Quot.sound`. Normal imports and five more
reports in the script remain unchecked. With a prepared checkout,
after discussing any long checks, run

```sh
lake build Mlc.Research.PhaseSatelliteThreshold
lake env lean scripts/check_phase_satellite_threshold.lean
```

### Next question for the actual virtual levels

The dictionary's virtual label does not supply a chain. Its bounds
on relative periods do not identify them with the child orders.
If such an identification forces a child order ≤ 6, the criterion
fails there. Density of constructed targets gives no chain through
a prescribed c. This only obstructs the proposed method.

Identify the actual return times and domains for a virtual level.
Compare `Scales.annular_branch` in `FQcPhaseNest`, which maps a
subannulus to a chosen round annulus, with the required target
L.target k ∖ L.filled k. Determine which inclusions or pullback
identities would relate them, then prove the marked-end and uniform
fibre estimates for those actual maps. A choice of regular times
alone makes no such identification.

R236, VT and all five dynamical obligations remain open. Metrics
are unchanged.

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
