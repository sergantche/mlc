# What to do next

This independent fork continues Dudko's Problem 4.4, as requested by its owner on
2026-12-31. Upstream's closure and archive decision is historical context.

* **Current plan:** [`problem44_continuation.md`](problem44_continuation.md).
* **Branch:** `problem44/lean436-integration`, based on upstream `f2fe7b0d`.
* **State:** targeted Lean 4.36 migration validation passed. The four follow-up
  modules, their dependency closure (36 module checks), three open-ring examples,
  the direct six-declaration axiom audit and the identity/square/pullback area
  examples passed. Only the three standard axioms were reported.
* **Next step:** wait for the separately supplied mathematical task and context.
  This branch is the prepared baseline for work on another laptop. Do not start
  a proof task as part of repository preparation. Automatic correspondence of
  annular ends remains a candidate in the plan, not an assignment yet.
* **Reuse:** the exact pins and selected source results are recorded in the plan.
  The local checked artifacts and resumable runner are in
  `.ci/problem44-lean436-migration/`. Do not delete that directory or run `make clean`
  while those artifacts and the saved Lean 4.28 environment are needed.
  These local files are not in Git and will not appear on another laptop; use the
  tracked plan for results and reproduction commands.
* **Validation boundary:** full integration is still deferred by agreement. Discuss
  any long build or broad audit before starting it. Do not repeat unchanged checks.
* **Mathematical status:** R236 and VT remain open. None of the owner's five
  dynamical obligations is closed. Only the verified partial R236 note was updated;
  node states, closure verdicts and register coverage are unchanged.
* **Publication:** the owner authorized a commit and update of this branch in our
  fork. No upstream PR or external message is authorized.
* **Upstream warning:** `MLC.yoccoz_theorem` in `Yoccoz/` is vacuous
  (`WT1.not_nonRenormalizable`). Do not use it.
