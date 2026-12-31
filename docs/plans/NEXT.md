# What to do next

This independent fork continues Dudko's Problem 4.4, as requested by its owner on
2026-12-31. Upstream's closure and archive decision is historical context.

* **Current plan:** [`problem44_continuation.md`](problem44_continuation.md).
* **Branch:** `problem44/lean436-integration`, based on upstream `f2fe7b0d`.
* `FFormPhaseDisk.lean` and `FQcPhaseNest.lean` give explicit univalent
  parameter disks, strictly nested pullback domains and a degree-one
  annular branch at every certified level. The test at c = −2 constructs
  a nest in the plane with a uniform positive width bound at all depths.
  See the plan for the precise limits of this example.
* **Next step** — Identify actual virtual times and parameter pieces
  with connected intersections with the Mandelbrot set. Investigate
  which parapuzzle or wake results could establish that connectivity
  at the selected scales without assuming shrinking or local connectivity.
  Check compatibility with the scale inequalities in `PhaseDisk.Scales`
  and with the actual virtual level charts. The arbitrarily small radius
  hypothesis in `exists_comparison_nest` is already strong enough for
  local connectivity, so it cannot be taken for granted.
* The isolated Lean 4.36 compiler, cache, logs and local runners
  `dualverify.py`, `compareverify.py` and `phaseverify.py` are in the
  ignored directory `.ci/ends436/`.
* **Reuse:** the exact pins and selected source results are recorded in the plan.
  The migration machine kept its checked artifacts and resumable runner in
  `.ci/problem44-lean436-migration/`. Do not delete that directory or run `make clean`
  while those artifacts and the saved Lean 4.28 environment are needed.
  These local files are not in Git and will not appear on another laptop; use the
  tracked plan for results and reproduction commands.
* **Validation boundary:** full integration is still deferred by agreement. Discuss
  any long build or broad audit before starting it. Do not repeat unchanged checks.
* **Mathematical status:** R236 and VT remain open. None of the owner's five
  dynamical obligations is closed. Node states, verdicts and coverage are unchanged.
* The owner authorized committing and pushing the end-correspondence work
  to this branch in the fork. The later duality work was committed locally as
  `e9858aa6`. PRs and external messages remain out of scope.
* **Upstream warning:** `MLC.yoccoz_theorem` in `Yoccoz/` is vacuous
  (`WT1.not_nonRenormalizable`). Do not use it.
