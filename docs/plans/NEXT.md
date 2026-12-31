# What to do next

This independent fork continues Dudko's Problem 4.4, as requested by its owner on
2026-12-31. Upstream's closure and archive decision is historical context.

* **Current plan:** [`problem44_continuation.md`](problem44_continuation.md).
* **Branch:** `problem44/lean436-integration`, based on upstream `f2fe7b0d`.
* The targeted Lean 4.36 migration checks passed on the baseline.
  The new `FQcOpenAnnulusEnds.lean` supplies automatic end correspondence
  and both applications in source. Its Lean checks and axiom audit are pending.
* **Next step** — On a prepared Lean 4.36 checkout, follow the focused commands
  in the plan for `Mlc.Foundations.FQcOpenAnnulusEnds` and
  `scripts/check_open_annulus_ends.lean`. The current checkout lacks those
  caches. Discuss any long build first. After validation the reverse joining
  inequality and the actual dynamical applications remain open.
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
  to this branch in the fork. PRs and external messages remain out of scope.
* **Upstream warning:** `MLC.yoccoz_theorem` in `Yoccoz/` is vacuous
  (`WT1.not_nonRenormalizable`). Do not use it.
