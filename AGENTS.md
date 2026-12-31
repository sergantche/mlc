# Notes for agents and contributors

* **Independent fork continuation (owner instruction, 2026-12-31).** This fork continues
  Dudko's Problem 4.4 and the R236 route independently of the upstream project's closure.
  Work on `problem44/lean436-integration`; the current plan is
  [`docs/plans/problem44_continuation.md`](docs/plans/problem44_continuation.md).
  The closure and archive notice below describes upstream. Preserve its attribution and
  mathematical results. Discuss long builds and integration checks with the user before
  starting them. The owner authorized preparing and publishing this baseline in the
  fork. Mathematical work is not assigned in this preparation step: the task and
  context will be supplied separately. Further publication requires the owner's
  instructions. Do not open a PR or contact anyone without an explicit request.
  Write project material and Astra handoffs in English.

* **The project is closed (2026-12-26), and the repository will be archived.** MLC is proved in Lean by [KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc), which is a dependency here (`MlcUnconditional.lean`, `README.md`).
  Do not start new work unless the owner asks for it. The notes below are kept as they were.

* The repository is a Lean 4 reduction of the local connectivity of the Mandelbrot set; see `README.md`, `ROADMAP.md`, `scripts/README.md`
  and `docs/ci.md` for the layout, the build and the checks (`make build`, `make check`).
* **Do not reinvent the wheel (the owner's rule of 2026-12-24, for all the work).** Before you prove something from scratch or formalize mathematics from a text, look whether a library has it: Tau Ceti (`.lake/packages/TauCeti/TauCeti`),
  Mathlib (`.lake/packages/mathlib/Mathlib`), then other Lean repositories on GitHub. Search by name and by statement, use what is there, and do not duplicate it. Write in the plan of the series what you searched for and what you found.
  The known overlaps are in [`ROADMAP.md`](ROADMAP.md), section "Tau Ceti and Mathlib: use what exists"; the other repositories in [`docs/plans/external_libraries.md`](docs/plans/external_libraries.md).
* **Before you include an external repository**, check the licence, read the statements, and check with `#print axioms` that every theorem that is used depends only on `propext`, `Classical.choice`, `Quot.sound`: no `sorryAx`, no new axiom.
* **What to do next is in [`docs/plans/NEXT.md`](docs/plans/NEXT.md)**: the current plan, the next step and the stop rule. Read it first; if the owner only says "continue", do that step.
  Rewrite it at the end of every session, and when a plan is finished, stopped or replaced. The current plan is named only there; the list below is the finished plans.
* **The last plan** (Lemma T at every parameter that is only finitely often renormalizable, by quadratic-like maps; rational rays separate 0 from its orbit: done in updates 219 to 222) is in
  [`docs/plans/finite_renormalization.md`](docs/plans/finite_renormalization.md).
* The plan before it (Lemma T for every finite graph of rays that separates the critical orbit from the critical point; every finitely renormalizable real c: done in updates 208 to 218) is in
  [`docs/plans/preperiodic_rays.md`](docs/plans/preperiodic_rays.md); the last theorem is in its section 8.14.
* The plan before it (Lemma T for the rays at finitely many repelling cycles, and uncountably many renormalizable real c that satisfy the hypotheses: done in updates 201 to 206) is in
  [`docs/plans/finitely_renormalizable.md`](docs/plans/finitely_renormalizable.md).
* The plan before it (parameters that satisfy the hypotheses of the theorem of Yoccoz: c = −2 and uncountably many real c, done in update 200) is in
  [`docs/plans/yoccoz_example.md`](docs/plans/yoccoz_example.md); read its section "Result".
* The plan before it (Lemma T at the parameters that are not renormalizable, the theorem of Yoccoz in the parameter plane: done in update 199, question Q42 is answered for the puzzle at α) is in
  [`docs/plans/yoccoz_theorem.md`](docs/plans/yoccoz_theorem.md); read its section "Result". The proof is in [`docs/plans/yoccoz_theorem_proof.md`](docs/plans/yoccoz_theorem_proof.md).
* The plan before it (Lemma T at every primitive root, so at every parameter with an indifferent cycle: done in update 196, question Q41 is answered) is in
  [`docs/plans/primitive_roots.md`](docs/plans/primitive_roots.md); the proof is in [`docs/plans/primitive_roots_proof.md`](docs/plans/primitive_roots_proof.md).
* The plan before it (Lemma T at the cusp 1/4 and all satellite roots: done in updates 182 and 184) is in
  [`docs/plans/parabolic_parameters.md`](docs/plans/parabolic_parameters.md); read its section "Result".
* The plan before it (Lemma T at every parameter with an irrationally indifferent cycle: done in update 181, question Q40 is answered) is in
  [`docs/plans/hyperbolic_components.md`](docs/plans/hyperbolic_components.md); read its section "Result".
* The plan before it (Lemma T at the irrational points of the main cardioid by the Yoccoz inequality: done in update 180, question Q36 is answered) is in
  [`docs/plans/cardioid_limbs.md`](docs/plans/cardioid_limbs.md); read its section "Result".
* The plan before it (every repelling periodic point is the landing point of a periodic ray: done in update 179, question Q39 is answered) is in
  [`docs/plans/repelling_rays.md`](docs/plans/repelling_rays.md); read its section "Result".
* The plan before it (Lemma T at every Misiurewicz parameter with a rational ray: done in update 178) is in
  [`docs/plans/lemma_t_all_misiurewicz.md`](docs/plans/lemma_t_all_misiurewicz.md); the proof is in [`docs/plans/misiurewicz_itineraries.md`](docs/plans/misiurewicz_itineraries.md).
* The plan before it (Lemma T at the branch point x_1: done in update 177) is in [`docs/plans/lemma_t_x1.md`](docs/plans/lemma_t_x1.md).
* The plan before it (Lemma T at Misiurewicz parameters, question Q39, branch `lemma_t_misiurewicz`: closed in update 175 by its stop rule;
  update 176 adds any number of rays) is in [`docs/plans/lemma_t_misiurewicz.md`](docs/plans/lemma_t_misiurewicz.md). Read it before starting a related
  series; update it at the end of every session.
* The plan before it (Lemma T at c = i, question Q38, update 174) is in [`docs/plans/lemma_t_at_i.md`](docs/plans/lemma_t_at_i.md).
* The earlier closed plan (Lemma T at the tip c = −2, question Q37, update 168) is in [`docs/plans/lemma_t_tip_neg_two.md`](docs/plans/lemma_t_tip_neg_two.md); its
  Rules section has the build, registration and report procedure for each numbered update.
* Lean commits in this fork do not require a progress milestone. Update the ledger when
  tracked metrics change. Keep the Lean and axiom checks in place.
