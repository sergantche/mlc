# What to do next

This independent fork continues Dudko's Problem 4.4, as requested by its owner on
2026-12-31. Upstream's closure and archive decision is historical context.

* **Current plan:** [`problem44_continuation.md`](problem44_continuation.md).
* **Branch:** `problem44/lean436-integration`, based on upstream `f2fe7b0d`.
* For successive satellite children with nested relative source balls,
  the adjacent limb and strict chord tests are equivalent to existence
  of a unique target on every limb and in every cut. Radii shrink
  automatically. Every child order must be at least seven.
* `PhaseSatelliteThreshold` gives the constant-one comparison at that
  target with strictly increasing chart indices. The virtual application
  still requires such a chain through each relevant parameter.
* **Next step** — Identify actual virtual return times and domains.
  Compare the round target in `Scales.annular_branch` with the level
  annulus before claiming any marked-end or uniform degree bound.
  Relative periods have no proved identification with chart orders.
* Five examples and 62 focused axiom reports passed in Lean 4.36
  with explicit dynamical inputs. Normal imports and five further
  reports remain unchecked. See the plan for reproduction commands.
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
* The rotation-threshold proof builds on the satellite overlap results
  in `ce24ee85`. See `scripts/check_phase_satellite_threshold.lean`
  for the examples and the remaining checks.
* **Upstream warning:** `MLC.yoccoz_theorem` in `Yoccoz/` is vacuous
  (`WT1.not_nonRenormalizable`). Do not use it.
