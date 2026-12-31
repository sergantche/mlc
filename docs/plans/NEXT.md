# What to do next

This independent fork continues Dudko's Problem 4.4, as requested by its owner on
2026-12-31. Upstream's closure and archive decision is historical context.

* **Current plan:** [`problem44_continuation.md`](problem44_continuation.md).
* **Branch:** `problem44/lean436-integration`, based on upstream `f2fe7b0d`.
* The focused Lean 4.36 checks passed for automatic end correspondence,
  the reverse joining inequality and open-chart joining/loop duality.
  The 39-module check and both example scripts passed. All 29 axiom
  reports used only the three standard axioms.
* **Next step** — Investigate how to apply the new duality to the bounded
  fibre comparison in `FQcAnnulusComparison.lean`. Distinguish assumptions
  about the open charts from boundary control of the map between rings.
  The required dynamical charts and maps still need construction.
* This checkout keeps the isolated Lean 4.36 compiler, focused cache, logs
  and resumable `dualverify.py` under `.ci/ends436/`. These files are ignored.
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
