# What to do next

This independent fork continues Dudko's Problem 4.4, as requested by its owner on
2026-12-31. Upstream's closure and archive decision is historical context.

* **Current plan:** [`problem44_continuation.md`](problem44_continuation.md).
* **Branch:** `problem44/lean436-integration`, based on upstream `f2fe7b0d`.
* The one-point cut criterion fails at 1/4. The new level-set method
  allows cuts through the interior. `FQcLevelCuts` proves connectivity
  for finite families and `FQcPhaseCuts` gives the comparison with
  constant one. The cusp application has passed a conditional check.
  See the tracked plan for the exact hypotheses and validation limits.
* **Next step** — In a prepared environment check the research modules
  and cusp example against their real imports. Identify actual cycle
  multiplier disks with continuous coordinates on M, local constancy
  away from each disk and at most one point of contact between distinct
  disks. Use `CompatibleLevels.of_touching_disks`. Determine which
  coordinates or additional ray pairs can distinguish parameters
  remaining in the same attached limb. Do not assume trivial fibres,
  shrinking or local connectivity at a general virtual centre.
* The isolated Lean 4.36 compiler, cache and logs are in the ignored
  directory `.ci/ends436/`. The latest local runners are `clipverify.py`,
  `selectverify.py` and `chordinputs.py`.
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
  `e9858aa6` and the parameter disk work as `a57149f8`.
  PRs and external messages remain out of scope.
* **Upstream warning:** `MLC.yoccoz_theorem` in `Yoccoz/` is vacuous
  (`WT1.not_nonRenormalizable`). Do not use it.
