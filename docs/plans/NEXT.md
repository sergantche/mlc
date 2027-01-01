# What to do next

This independent fork continues Dudko's Problem 4.4, as requested by its owner on
2026-12-31. Upstream's closure and archive decision is historical context.

* **Current plan:** [`problem44_continuation.md`](problem44_continuation.md).
* **Branch:** `problem44/lean436-integration`, based on upstream `f2fe7b0d`.
* On both attached limbs the original parent offset equals the
  distance from the child's central multiplier to 1. For a child of
  order two the offset is maximal. Any parent cut satisfying the
  strict sphere barrier and containing such a target equals all M.
  Bounded orders also obstruct thresholds tending to zero on both limbs.
* Sufficiently close child centres and sufficiently small nearby
  connected child cuts lie in the parent limb. A chosen chain can
  have a common all-repelling target on every limb.
* **Next step** — Test the original chord thresholds for supplied
  chains. Propagate membership from child centres to later centres
  by backward induction and then to their limit. Use the actual
  cut membership in the comparison. The plan records the hypotheses
  to check, including the sphere barrier and overlap.
* Five examples and 44 axiom reports passed in the focused Lean 4.36
  harness with explicit dynamical inputs. Full imports remain unchecked.
  The local runner is `.ci/ends436/overlapverify.py`.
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
* The owner requested a commit and push. GitHub was verified at
  `9402a68a`, including `e9858aa6` and `a57149f8`. The subsequent
  period-two, satellite, density and overlap work is local. No PRs
  or external messages.
* **Upstream warning:** `MLC.yoccoz_theorem` in `Yoccoz/` is vacuous
  (`WT1.not_nonRenormalizable`). Do not use it.
