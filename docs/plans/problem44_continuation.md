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
   open round charts. The dynamical application remains open.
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

Full integration remains deferred. The next comparison to investigate is
`extWidth_loopFamily_le_of_fibre_bound` for rings given only open charts.
Its existing proof also uses control of the map between the rings on the
closed source and its marks. Separate those assumptions from the chart
assumptions. No chart existence or dynamical instance follows from duality.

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
