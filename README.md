# A belated attempt to prove MLC, with its complete formalization in Lean 4

> **Independent continuation of Problem 4.4.** This fork continues the geometric
> programme and the R236 work after upstream closed on 26 December 2026. The
> current branch is `problem44/lean436-integration`; see the
> [continuation plan](docs/plans/problem44_continuation.md) for the imported sources,
> unresolved obligations and migration checks. The upstream account below is
> preserved, including credit for the external proof of MLC. That proof does not
> supply a solution of Problem 4.4 as formulated by Dudko.
> Only targeted migration checks have been rerun in this fork; full integration is pending.

MLC is the conjecture that the Mandelbrot set M is locally connected. **It is proved, and the complete, unconditional proof is
[KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc)**, by Kaarel Kurik, registered on
25 December 2026 as [PALOMAR-2026-12-25-000167](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000167&version=1).
It formalizes and adapts preprints of Manvir Jaswal, who announced the proof on paper: [*The Mandelbrot set is locally connected*](https://doi.org/10.5281/zenodo.25542974) (first version 20 December 2026).

> [!IMPORTANT]
> **The priority is theirs:** Jaswal's for the proof on paper, Kurik's for the proof in Lean. Both came first, and the Lean proof uses nothing of this repository. Our own attempt was late and did not reach the conjecture without theirs.
>
> **Where we were.** We had local connectivity at every c ∈ M without an infinite tower of renormalizations, and the
> [necklace statement](#the-necklace-statement): every nest of small copies of M shrinks to a point. It is equivalent to MLC, and we could not prove it.
>
> **Where they overtook us.** They proved the estimates that make the nests shrink. So the conjecture was closed by a statement of the necklace kind, about the
> small copies of M, and not by a solution of Dudko's Problems 4.3 and 4.4. We had the statement on 30 November, [judged on the same day that it was no shortcut](#the-wrong-turn), and turned to these two problems on 12 December.
>
> **What this repository is still good for.** It is a further check of Kurik's result (rebuilt from source, two independent kernels, our own definition of M), and an
> independent proof for the finitely renormalizable parameters.
>
> The project was closed on 26 December 2026, and the repository will be archived.

[![build](https://github.com/kirill-kondrashov/mlc/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/kirill-kondrashov/mlc/actions/workflows/lean_action_ci.yml)
[![pages](https://github.com/kirill-kondrashov/mlc/actions/workflows/graph_pages.yml/badge.svg)](https://kirill-kondrashov.github.io/mlc/mlc_conjecture/)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blue)](https://github.com/leanprover-community/mathlib4)
[![axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Quot.sound%20%7C%20Classical.choice-brightgreen)](#build-and-check)
[![report](https://img.shields.io/badge/progress-PDF-orange)](docs/mlc_progress.pdf)
[![license](https://img.shields.io/badge/license-MIT-green)](LICENSE)

## The complete proof

The theorem of the external proof, in the words of Mathlib only and with no hypotheses:

```lean
theorem mandelbrot_locallyConnected :
    LocallyConnectedSpace {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}
```

It is a Lake dependency here, pinned to the registered commit `1927e00d`. [`MlcUnconditional.lean`](MlcUnconditional.lean) joins it to our code. All of this is without hypotheses, with the axioms `propext`, `Classical.choice`, `Quot.sound` only:

| theorem | what it says |
|---|---|
| `MLC.mandelbrotSet_locallyConnected` | MLC for our separately written `mandelbrotSet` |
| `MLC.mandelbrotSet_eq_isBounded` | our set is their set |
| `MLC.external_iff_missingPart` | their theorem is equivalent to `MissingPart`, the part that we did not prove: local connectivity at the c ∈ M with an infinite tower of renormalizations. The proof is ours and does not use theirs |
| `MLC.Necklace.necklace` | the necklace statement for M ([`MlcUnconditional/Necklace.lean`](MlcUnconditional/Necklace.lean)) |

The proof on paper is Manvir Jaswal's [*The Mandelbrot set is locally connected*](https://doi.org/10.5281/zenodo.25542974), which puts the cases together and also proves that ∂M has zero area. We have read only its abstract.
The Lean proof adapts three other preprints of Jaswal (Zenodo, first versions 18 and 19 December 2026): [the size of primitive copies](https://doi.org/10.5281/zenodo.25506930) (also on [Hexagon](https://hexagonmath.org/pdf/2612.06496v1)),
[satellite parameters with unbounded denominators](https://doi.org/10.5281/zenodo.25506943), and [nearly neutral cycles](https://doi.org/10.5281/zenodo.25506946), which the second one uses.
For satellite copies of bounded type the preprints cite [Dudko and Lyubich](https://arxiv.org/abs/2309.02107); the Lean proof has an argument of its own there.

## The necklace statement

> **Along every chain of nested small copies of M the centers converge.** Equivalently: the copies of the chain shrink to one point.

*Its strength.* It is not a step on the way to MLC, it is equivalent to MLC. It says the whole conjecture in terms of the *size of sets in the parameter plane*, with no degeneration of maps, no
pseudo-Siegel disk and no Molecule. The reduction behind it is due to Yoccoz (equation (2.1) of [Dudko's survey](https://arxiv.org/abs/2512.24171)); what we added is its formal version and two conditional ways to prove it.
[`CopyChains.lean`](Mlc/Research/CopyChains.lean) and [`FastSatellite.lean`](Mlc/Research/FastSatellite.lean) are from 30 November and 9 December 2026, before the preprints.

*How the preprints and the Lean proof close it.* A chain of copies belongs to one of three cases. Each case is an estimate that makes the copies small:

| the chain has | what closes it | what we had |
|---|---|---|
| infinitely many primitive copies | Jaswal: the copy lies in a disc about its center, of radius at most a constant times the conformal radius of its main component; an area argument then makes the radii tend to 0 (`shrink_primitive`) | the same area argument, with this estimate as a hypothesis: `finite_large_of_fat_cores`, `exists_unique_limit_of_fat_cores` |
| from some level on only satellite copies, with unbounded periods | Jaswal: at a *record*, a period larger than all earlier ones, the next copy is small compared with the main component before it (`shrink_satellite`) | the chain shrinks if infinitely often the next copy is below a threshold: `tendsto_diam_of_frequently_fast`. Our threshold was not explicit |
| from some level on only satellite copies, with bounded periods | the Lean proof: bounded widths, then rigidity (`dlfib_of_wave`) | only a reference to Dudko and Lyubich |

*The link is checked in Lean.* [`MlcUnconditional/Necklace.lean`](MlcUnconditional/Necklace.lean) puts their estimates into our theorems, for the copies of M itself:

* `necklace`: every nest of copies has diameters that tend to 0 and exactly one common point Z, and the centers converge to Z. The last step is our `Nest.exists_unique_limit`.
* `finite_large_primitive`: for every ε > 0 only finitely many primitive copies have diameter at least ε. This is our `finite_large_of_fat_cores`; its hypothesis (the area of the main component is at least a constant times the square of the diameter of the copy) follows directly from the estimate of the first preprint.
* `tendsto_diam_of_frequently_primitive`: so the first case of the table follows from our area argument.
* `locallyConnected_of_necklace`: the necklace statement implies MLC (with their theorems for the other parameters).

The estimates are the hard part, and they are theirs. We had the frame and the two conditional theorems, not the estimates, and we do not know whether we would have found them.

*The closest match* is the preprint on [the size of primitive copies](https://hexagonmath.org/pdf/2612.06496v1). Its Corollary 1.2 is the necklace statement for the chains with infinitely many primitive copies. Its Theorem 1.1 is the part of
Dudko's Conjecture 1.2 that says that the diameter of a primitive copy is comparable to the diameter of its main component, and it notes that this conjecture implies MLC by a comparison of areas. That comparison is the
argument that we formalized on 30 November, with the conjecture as a hypothesis. The argument is from Dudko's survey, not ours; the estimate, about 70 pages, is Jaswal's.

## The wrong turn

| date (2026) | what we did |
|---|---|
| **30 November** | the necklace statement, its equivalence with MLC and the area argument (update 51). **On the same day the roadmap judged it:** equivalent to MLC "and no shortcut" |
| 9 and 10 December | satellite chains: fast words shrink, a zero–one law, bounded windows (updates 56, 57, 60 to 62) |
| **12 December** | **the turn to Problems 4.3 and 4.4**, recorded in [`ROADMAP.md`](ROADMAP.md) (commit `9b690771`). Updates 96 to 118, two days, are steps towards these two problems; none of them gave a bound of the kind that the problems ask for |
| 13 to 22 December | the parameter plane: rays, wakes, single parameters. On 19 and 20 December the necklace came back, but only as numerical evidence and heuristics *for* Problems 4.3 and 4.4 |
| 18 to 23 December | Jaswal's preprints appear on Zenodo; the first one on 18 December, with the title *A diameter bound in the quadratic family*. Our last literature search was on 19 December and covered only arXiv, so it missed them |
| 22 to 26 December | local connectivity at single parameters, then at all parameters without an infinite tower |

*Why we left it.* On 30 November we wrote in the roadmap that the necklace statement is "MLC in another form" and "no shortcut", and that the size estimate of the area argument (Conjecture 1.2 of the survey) was expected to need Problem 4.3 first.
The equivalence is right; the conclusion that this is not a way to a proof was wrong.
We took this expectation as a fact and did not look for a direct estimate of the size of the copies. The preprints give such an estimate for the primitive copies.

*What this shows.* The strength was in closing a statement of the necklace kind, not in more work on Problems 4.3 and 4.4. The external sources do not mention these problems, pseudo-Siegel disks or the Molecule.
Both problems stay open as they were stated; the conjecture did not need them. Bounds on widths in the dynamical plane were still needed, for the primitive copies and for satellite copies of bounded type.

## The two proofs side by side

We compared the definitions and the theorems by reading their statements. Where a row does not say "proved", the match is by meaning, not a theorem.

**Definitions**

| notion | here | [mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc) | how close |
|---|---|---|---|
| Mandelbrot set | `mandelbrotSet` | `M` | equal (proved) |
| local connectivity at c | `LocallyConnectedAtSet` | `LCAt` | the same definition; the small neighbourhood is preconnected here, connected there |
| Green function | `green_function` | `Gr` | the same limit, 2⁻ⁿ log max(1, \|fⁿ(z)\|) |
| puzzle piece | `PuzzleBase.piece`, `famPiece` | `P` | the same: a component of the complement of rays and an equipotential |
| tableau of the critical orbit | `RuleT`, `RuleA` | `Tab` | the same combinatorics, other axioms |
| renormalization of period p | `RenormPeriod` | `Renorm` | both by a quadratic-like restriction of fᵖ. Theirs also asks p > 1 and that the small Julia sets meet at most at the β fixed point |
| infinitely renormalizable | `RenormalizationTower` | `renPeriods c` infinite, `InfRen` | the same idea; the equivalence is not proved |
| copies and chains | `copyOf`, `prefixProd` (a monoid that acts on a space) | `TuningData.copy`, `TuningData.pre` | ours is abstract; theirs is the abstract form *and* its construction for M (the tuning theorem of Douady and Hubbard), which we did not have |
| center of a copy | `centre` | `TuningData.center` | the same: the image of 0 |

**Theorems and methods**

| step | here | there | method |
|---|---|---|---|
| no renormalization ⇒ locally connected (Yoccoz) | `nonempty_parameterRealization_of_yoccoz` | `Yoc.core` | both by puzzle and tableau; the steps to the parameter plane differ, see the next rows |
| the tableau gives enough annuli | `tableau_depth_tsum_top` | `Yoc.exTimes` | the same idea: count the descendants of a critical ring |
| from the dynamical to the parameter plane | `energy_box` | `Yoc.transfer` | different: ours uses length and area, without holomorphic motions; theirs uses holomorphic motions and quasiconformal maps |
| a periodic critical nest gives a renormalization | `PuzzlePeriod.renormPeriod` | `Yoc.perRen` | close: both thicken a puzzle piece |
| finitely renormalizable ⇒ locally connected | `nonempty_parameterRealization_of_renormPeriods_le` | `Tr.ren` | different: ours takes finer graphs of rays; theirs carries the result along the tuning map |
| a nest shrinks ⇔ its kernel is a point | `Nest.tendsto_diam_zero_iff` | `unique_of_small` (one direction) | the same |
| disjoint sets in a bounded region are mostly small | `finite_of_disjoint_volume_ge` | `tendsto_confRadius` | the same area argument |
| size of the primitive copies | a hypothesis | `Bd.primitive_sizes₁` | theirs only |
| size of the satellite copies at records | a hypothesis | `SizeClaims.record`, proved for M | theirs only |
| satellite copies of bounded type | a citation | `Bus.dlfib_of_wave` | theirs only |

So the frame was close: the same split into finitely and infinitely renormalizable parameters, the same nests, the same area argument. The analysis that fills the frame in the infinite case is theirs.

**What we lacked** is four things: the tuning theorem for M (the copies as homeomorphic images of M), the size of the primitive copies, the size of the satellite copies at records, and the rigidity
of the satellite chains with bounded periods. The rest of their proof has a counterpart here or is foundation work. An earlier version of this page said that 97% of their declarations belong to the
part that we lacked. That number counts code, including foundations that are also here (rays, puzzles, plane topology), and it does not measure the distance between the two proofs.

## What was checked

Done on 26 and 27 December 2026, on the registered commit.

| check | result |
|---|---|
| the formal statement | read: it is the conjecture, with the definitions of Mathlib only |
| a text search of the sources for `axiom`, `sorry`, `native_decide`, `implemented_by`, metaprograms | nothing, except the two intended `sorry` in `Challenge.lean`, which states the theorems |
| build of the whole proof from source (22,333 jobs, 19 minutes on 12 threads) | passed, no errors |
| `lake build MlcUnconditional`: their proof together with our code | passed; every theorem named above has the three standard axioms |
| two checkers that do not use Lean's kernel, on `MLC.mandelbrotSet_locallyConnected` and all that it uses | accepted: `nanoda` 152,129 declarations, `con-ron --verified` 147,179 (they count differently). They were not run on `Necklace.lean` |

*Not done:* we did not read the whole external proof, and we did not compare its inner statements with the preprints. By that project's own account, its proofs and formal statements were written by AI agents, and no human expert has reviewed them.
The proofs of this repository were also written with AI agents and have no independent human reader. An error in an inner definition cannot make the final theorem false. Trusted are Lean, its exporter and the compiled Mathlib.

## What remains of our own work

* Local connectivity of M at every c ∈ M without an infinite tower of renormalizations: `locallyConnectedAt_of_isEmpty_tower` ([`MissingPart.lean`](Mlc/Research/MissingPart.lean)), an independent proof.
* Rational rays separate the critical point from every point of its orbit: `exists_pair_of_critical` ([`CriticalSeparation.lean`](Mlc/Research/CriticalSeparation.lean)).
* The classical theory of the quadratic family, and a certified area bound for the non-interior part of M.
* A reduction of MLC to operational forms of Problems 4.3 and 4.4, `MLC.mlc_conjecture` ([`Mlc/Dudko.lean`](Mlc/Dudko.lean), [`Mlc/ProgrammeRoot.lean`](Mlc/ProgrammeRoot.lean)). It is conditional, and the proof above does not need it.

Further reading. These documents describe the project as it was when it was closed:

- [Progress report (PDF)](docs/mlc_progress.pdf): what is proved, the numbered and dated updates,
  the map of the certified regions
- [Interactive proof spine](https://kirill-kondrashov.github.io/mlc/mlc_conjecture/)
- [Roadmap](ROADMAP.md): the programme tree, the sources, the attack plans
- [Scripts](scripts/README.md) and [continuous integration](docs/ci.md)

## External sources

What the repository takes from elsewhere, and why.

- [KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc) at commit `1927e00d` (Apache License 2.0), a Lake
  dependency: the complete proof of MLC. Only `MlcUnconditional.lean` and `MlcUnconditional/Necklace.lean` import it.
- [Mathlib](https://github.com/leanprover-community/mathlib4) `v4.36.0`, a Lake dependency: the library every
  file builds on.
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `v4.36.0` (Apache License 2.0), a Lake dependency: an
  AI-written library downstream of Mathlib. The tag is the one of our toolchain and pins the same Mathlib
  revision, so the two are updated together. Three files import it directly:
  [`Mlc/Foundations/FCaraExtension.lean`](Mlc/Foundations/FCaraExtension.lean) (Carathéodory's continuity theorem
  from the complement), [`Mlc/Foundations/FWindJordanFull.lean`](Mlc/Foundations/FWindJordanFull.lean) (the full
  Jordan curve theorem) and [`Mlc/Research/Wave/WT1AgmGauss.lean`](Mlc/Research/Wave/WT1AgmGauss.lean) (Gauss's
  formula and the logarithmic asymptotics of the arithmetic-geometric mean). Through the first of them,
  [`Mlc/Foundations/FCaraMandelbrot.lean`](Mlc/Foundations/FCaraMandelbrot.lean) proves that $M$ is locally connected
  exactly when $\partial M$ is, exactly when $\Phi_M^{-1}$ extends continuously to the unit circle. The proof of `MLC.mlc_conjecture` does not depend on it.
- [`girving/ray`](https://github.com/girving/ray) at commit `75d38a90` (Apache License 2.0,
  [`Ray/LICENSE`](Ray/LICENSE)), vendored in [`Ray/`](Ray): the Böttcher map of $z^d + c$, the Böttcher
  isomorphism of the exterior of the Multibrot set, the connectedness of the Multibrot set and of its
  complement. It is an independent, published check of the parameter-plane foundations:
  [`Mlc/Research/RayBridge.lean`](Mlc/Research/RayBridge.lean) proves that its `multibrot 2` is our
  `MandelbrotSet` (`multibrot_two_eq`) and transports the connectedness of $M$ and of $\mathbb{C} \setminus M$
  (`isConnected_mandelbrot_via_ray`), alongside our own proof in `Mlc/Foundations/FDynMandelbrotConnected.lean`.
  It is vendored because `ray` targets an older Lean/Mathlib; the port to `v4.36.0` needed eight local fixes
  (commit `298af2cb`). Only `RayBridge` imports it; the proof of `MLC.mlc_conjecture` does not depend on it.
- [`kirill-kondrashov/yoccoz-theorem`](https://github.com/kirill-kondrashov/yoccoz-theorem), vendored in
  [`Yoccoz/`](Yoccoz): the quadratic family $f_c$, the filled Julia set, `MandelbrotSet` (bounded critical
  orbit), escape and Green function basics: the definitions the whole tree is stated in. It is vendored so
  that both evolve together during the programme, and will move back to that repository once it is done.
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures),
  `FormalConjectures/Wikipedia/Mandelbrot.lean`, referenced and not imported: its statement `Mandelbrot.MLC`
  defines $M$ by non-escape; `mem_mandelbrot_iff_not_tendsto` in `RayBridge` shows it is our statement
  (question Q15).
- D. Dudko, [arXiv:2512.24171](https://arxiv.org/abs/2512.24171), §4: Problems 4.3 and 4.4, the two open
  inputs of the reduction ([`Mlc/Dudko.lean`](Mlc/Dudko.lean)).
- The literature (Douady–Hubbard, Yoccoz, Lyubich, Milnor and others):
  [`docs/literature/sources.json`](docs/literature/sources.json) and the bibliography of the
  [progress report](docs/mlc_progress.pdf). Each Lean file names its source in the module docstring
  ("By hand: …"); the report lists every source and the files that use it.

## Build and check

```bash
make build
make check
make graphs       # the proof spine and the progress page, in site/
make report-pdf   # docs/mlc_progress.pdf
scripts/report/build_pdf.sh   # the same without make, xelatex, inkscape or root: in Docker
```

The complete proof is not a part of `make build` or of the continuous integration, because it builds about 1200 more
modules (about 20 minutes on 12 threads, 3 GB of memory for each):

```bash
lake build MlcUnconditional   # MLC without hypotheses and the necklace statement; prints their axioms
```

Expected `make check` output:

```text
✅ The proof of 'MLC.mlc_conjecture' is free of 'sorry'.
All axioms used:
- propext
- Quot.sound
- Classical.choice
```

Lean 4.36.0 (`lean-toolchain`); the scripts use Python 3.12 (`pip install -r scripts/requirements.txt` for the map).

## License

The repository is released under the [MIT License](LICENSE). The vendored [`Ray/`](Ray) keeps its own
Apache License 2.0 ([`Ray/LICENSE`](Ray/LICENSE)).
