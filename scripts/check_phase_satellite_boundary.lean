import Mlc.Research.PhaseSatelliteBoundary

open Set Metric Topology MeasureTheory MLC.Quadratic MLC.Research
open MLC.Quadratic.SatelliteLimits MLC.Foundations.Form.PhaseDisk

namespace SatelliteBoundaryChecks

/-- At the first period doubling of the two-cycle the old multiplier is −1. -/
theorem period_doubling : (-5 / 4 : ℂ) ∈ frontier MandelbrotSet := by
  have hm : PeriodTwo.multiplier (-5 / 4) = -1 := by unfold PeriodTwo.multiplier; ring
  apply mem_frontier_of_neutral_ne_one (by decide : 1 ≤ 2)
    (PeriodTwo.period (PeriodTwo.point_eq _) (by rw [hm]; norm_num))
  · rw [PeriodTwo.deriv_eq (PeriodTwo.point_eq _), hm, norm_neg, norm_one]
  · rw [PeriodTwo.deriv_eq (PeriodTwo.point_eq _), hm]
    norm_num

/-- The entire period-two circle, including the collision at −3/4.
The fixed point of the second iterate need not have exact period two. -/
theorem period_two_circle {c : ℂ} (hc : ‖4 * (c + 1)‖ = 1) :
    c ∈ frontier MandelbrotSet := by
  refine mem_frontier_of_neutral (by decide : 1 ≤ 2)
    (PeriodTwo.fixed (PeriodTwo.point_eq c)) ?_
  rw [PeriodTwo.deriv_eq (PeriodTwo.point_eq c)]
  exact hc

/-- A multiplier-one fixed point at the cusp. -/
theorem cusp : (1 / 4 : ℂ) ∈ frontier MandelbrotSet := by
  refine mem_frontier_of_neutral (z := 1 / 2) (n := 1) le_rfl ?_ ?_
  · change (1 / 2 : ℂ) ^ 2 + 1 / 4 = 1 / 2
    ring
  · rw [Function.iterate_one, (MLC.Foundations.Form.hasDerivAt_fc _ _).deriv,
      show (2 : ℂ) * (1 / 2) = 1 by ring, norm_one]

/-- Every parabolic parameter has nearby, distinct boundary parameters
where all cycles repel and the comparison holds for every tower. -/
theorem nearby {c z : ℂ} {n : ℕ} (h : ParaPt c z n) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : MandelbrotSet, dist (x : ℂ) c < ε ∧ (x : ℂ) ≠ c ∧
      (x : ℂ) ∈ frontier MandelbrotSet ∧ AllRepelling x ∧
      ∀ L : LevelTower, ∃ N : ConnectedNest MandelbrotSet x, ∀ k,
        LimitPiece x k (N.piece k) ∧ closure (N.piece (k+1)) ⊆ N.piece k ∧
          L.modulus k ≤ extWidth volume (N.loops k) := by
  have ha : c ∈ closure {b : ℂ | ∃ w p, ParaPt b w p} := subset_closure ⟨z, n, h⟩
  rw [← image_locus, ← closure_repelling_cuts] at ha
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨x, ⟨hc, hr⟩, hx⟩ := Metric.mem_closure_iff.mp ha ε hε
  refine ⟨x, (dist_comm _ _).trans_lt hx, ?_, hc.mem_frontier, hr, hc.comparison⟩
  intro he
  have hp : ParaPt x z n := he.symm ▸ h
  have hrep := hr n hp.pos z hp.fix
  rw [hp.mult, norm_one] at hrep
  exact lt_irrefl _ hrep

end SatelliteBoundaryChecks

#print axioms MultiplierBoundary.mem_frontier
#print axioms AnalyticAt.eventually_eq_or_eventually_ne
#print axioms IsPreconnected.subset_of_closure_inter_subset
#print axioms Complex.isPrimitiveRoot_exp
#print axioms IsClosed.isClosed_eq
#print axioms mem_frontier_of_neutral_ne_one
#print axioms Root.mem_frontier
#print axioms Root.parabolic
#print axioms root_of_iterate
#print axioms closure_parabolic_eq
#print axioms closure_parabolic_subset_frontier
#print axioms mem_frontier_of_neutral
#print axioms image_locus
#print axioms locus_subset_frontier
#print axioms RecurrentCuts.mem_locus
#print axioms RecurrentCuts.mem_frontier
#print axioms closure_repelling_cuts
#print axioms SatelliteBoundaryChecks.period_doubling
#print axioms SatelliteBoundaryChecks.nearby
#print axioms SatelliteBoundaryChecks.period_two_circle
#print axioms SatelliteBoundaryChecks.cusp
#print axioms exists_cycle_continuation
#print axioms eventually_minimalPeriod
#print axioms analyticAt_multiplier
#print axioms isOpen_image_multiplier
#print axioms mem_mandelbrot_of_attracting
#print axioms continuousAt_cycleMap
#print axioms cycleMap_of_le
#print axioms cycleMap_eventually_eq
#print axioms norm_deriv_iterate_mul
#print axioms exists_root_near
