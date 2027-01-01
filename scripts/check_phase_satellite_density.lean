import Mlc.Research.PhaseSatelliteDensity
import Mlc.Research.RealSlice

open Set Metric Topology MeasureTheory MLC.Quadratic MLC.Research
open MLC.Quadratic.SatelliteLimits MLC.Foundations.Form.PhaseDisk

namespace SatelliteDensityChecks

/-- Test a parameter away from the period-two disk and the main cardioid.
No assumption of parabolicity or a ray landing theorem is needed. -/
theorem tip : (-2 : ℂ) ∈ frontier MandelbrotSet := by
  have hm : (-2 : ℂ) ∈ MandelbrotSet := by
    simpa using mem_mandelbrot_of_real (x := -2) le_rfl (by norm_num)
  refine ⟨subset_closure hm, fun hi => ?_⟩
  have h := interior_mono mandelbrot_subset_closedBall hi
  rw [interior_closedBall _ (by norm_num), mem_ball, dist_zero_right, norm_neg,
    Complex.norm_ofNat] at h
  exact lt_irrefl _ h

/-- The actual exact periods and rotation orders can both be required
to exceed any given threshold in any neighbourhood of the tip. -/
theorem large_roots_at_tip (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Root, dist (A.base : ℂ) (-2) < ε ∧ k < A.n ∧ k < A.q := by
  have h := tip
  rw [← image_locus_eq_frontier] at h
  obtain ⟨a, ha, he⟩ := h
  rw [← he]
  exact exists_large_near ⟨a, ha⟩ k hε

/-- All neutral period-two multipliers, including the collision and
irrational rotations, are in the closure of satellite roots. -/
theorem circle {c : ℂ} (hc : ‖4 * (c + 1)‖ = 1) :
    c ∈ closure (range fun A : Root => (A.base : ℂ)) := by
  rw [← closure_parabolic_eq, ← image_locus]
  refine neutral_mem_locus (by decide : 1 ≤ 2) (PeriodTwo.fixed (PeriodTwo.point_eq c)) ?_
  rw [PeriodTwo.deriv_eq (PeriodTwo.point_eq c)]
  exact hc

/-- One nearby parameter works for every tower at any given boundary point. -/
theorem near_boundary {c : ℂ} (hc : c ∈ frontier MandelbrotSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : MandelbrotSet, dist (x : ℂ) c < ε ∧ (x : ℂ) ∈ frontier MandelbrotSet ∧
      AllRepelling x ∧ ∀ L : LevelTower, ∃ N : ConnectedNest MandelbrotSet x, ∀ k,
        LimitPiece x k (N.piece k) ∧ closure (N.piece (k+1)) ⊆ N.piece k ∧
          L.modulus k ≤ extWidth volume (N.loops k) := by
  rw [← closure_repelling_cuts_eq_frontier] at hc
  obtain ⟨_, ⟨x, ⟨hx, hr⟩, rfl⟩, he⟩ := Metric.mem_closure_iff.mp hc ε hε
  exact ⟨x, (dist_comm _ _).trans_lt he, hx.mem_frontier, hr, hx.comparison⟩

end SatelliteDensityChecks

#print axioms CriticalReturn.periodic_bound
#print axioms CriticalReturn.return_lower
#print axioms CriticalReturn.exists_attracting_near
#print axioms neutral_mem_locus
#print axioms isOpen_attracting
#print axioms attracting_subset
#print axioms frontier_attracting_subset
#print axioms attracting_persists
#print axioms no_attracting_on_disk
#print axioms image_locus_eq_frontier
#print axioms closure_parabolic_eq_frontier
#print axioms closure_roots_eq_frontier
#print axioms locus_eq_frontier
#print axioms closure_repelling_cuts_eq_frontier
#print axioms residual_frontier_comparison
#print axioms SatelliteDensityChecks.tip
#print axioms SatelliteDensityChecks.large_roots_at_tip
#print axioms SatelliteDensityChecks.circle
#print axioms SatelliteDensityChecks.near_boundary
#print axioms Complex.isPrimitiveRoot_exp_rat
#print axioms Rat.denseRange_cast
#print axioms ContractingWith.exists_fixedPoint'
#print axioms Convex.lipschitzOnWith_of_nnNorm_deriv_le
#print axioms Complex.exists_mem_frontier_isMaxOn_norm
#print axioms IsPreconnected.subset_of_closure_inter_subset
#print axioms MLC.Foundations.Form.differentiable_phaseParameter
#print axioms MLC.Foundations.Form.hasDerivAt_iterate_fc
#print axioms closure_parabolic_eq
#print axioms root_of_iterate
#print axioms residual_comparison
#print axioms exists_cycle_continuation
#print axioms analyticAt_multiplier
#print axioms isOpen_image_multiplier
#print axioms mem_mandelbrot_of_attracting
#print axioms continuous_iterate_joint
