import Mlc.Research.PhaseSatelliteLimits

open Set Metric Topology Filter MeasureTheory MLC.Research MLC.Quadratic
open MLC.Foundations.Form.PhaseDisk MLC.Quadratic.SatelliteLimits

namespace SatelliteLimitChecks

/-- The centres of the cuts can be chosen to converge to the target.
Each centre differs from the target when all cycles repel. -/
theorem centres {x : MandelbrotSet} (hr : AllRepelling x)
    (N : ConnectedNest MandelbrotSet x) (h : ∀ k, LimitPiece x k (N.piece k)) :
    ∃ A : ℕ → Root, Tendsto (fun k => (A k).base) atTop (𝓝 x) ∧
      ∀ k, (A k).base ≠ x ∧ k < (A k).n ∧ k < (A k).q ∧ ((A k).base : ℂ) ∈ N.piece k := by
  choose A ha using h
  refine ⟨A, Metric.tendsto_nhds.mpr ?_, fun k =>
    ⟨(hr.ne_root _).symm, (ha k).1, (ha k).2.1, (ha k).2.2.1⟩⟩
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with k hk
  obtain ⟨ρ, _, hρ, _, _, hg, _⟩ := (ha k).2.2.2
  rw [dist_comm]
  exact hg.1.trans (hρ.2.trans hk)

/-- Every neighbourhood of the period-doubling root contains a limit
outside the entire closed period-two disk. One limit works for all towers. -/
theorem near_period_doubling {ε : ℝ} (hε : 0 < ε) :
    ∃ x : MandelbrotSet, dist (x : ℂ) (-5 / 4) < ε ∧ 1 < ‖PeriodTwo.multiplier x‖ ∧
      AllRepelling x ∧ ∀ L : LevelTower, ∃ N : ConnectedNest MandelbrotSet x, ∀ k,
        LimitPiece x k (N.piece k) ∧ closure (N.piece (k+1)) ⊆ N.piece k ∧
          L.modulus k ≤ extWidth volume (N.loops k) := by
  have hm : PeriodTwo.multiplier (-5 / 4) = -1 := by unfold PeriodTwo.multiplier; ring
  have hp := PeriodTwo.period (PeriodTwo.point_eq (-5 / 4)) (by rw [hm]; norm_num)
  have hpr : IsPrimitiveRoot (deriv ((fc (-5 / 4))^[2]) (PeriodTwo.point (-5 / 4))) 2 := by
    rw [PeriodTwo.deriv_eq (PeriodTwo.point_eq _), hm]
    exact IsPrimitiveRoot.neg_one 0 (by decide)
  obtain ⟨A, ha, _, _⟩ := root_of_cycle (by decide) le_rfl hp hpr
  let a : locus := ⟨A.base, subset_closure ⟨A, rfl⟩⟩
  obtain ⟨x, hx, hc, hr⟩ := Metric.dense_iff.mp dense_limits a ε hε
  refine ⟨x.val, ?_, ?_, hr, hc.comparison⟩
  · rw [← ha]
    exact hx
  · rw [← PeriodTwo.deriv_eq (PeriodTwo.point_eq _)]
    exact hr 2 (by decide) _ (PeriodTwo.fixed (PeriodTwo.point_eq _))

end SatelliteLimitChecks

#print axioms Satellite.open_new
#print axioms Satellite.mem_of_new
#print axioms Satellite.exists_threshold
#print axioms Satellite.isolating_radii
#print axioms Satellite.cut_of_barrier
#print axioms Satellite.small_cuts
#print axioms root_of_cycle
#print axioms Root.norm_one
#print axioms Root.exists_near
#print axioms exists_large_near
#print axioms Root.gap_iff
#print axioms isOpen_reaches
#print axioms Root.mem_reaches
#print axioms dense_reaches
#print axioms Root.fixed
#print axioms AllRepelling.ne_root
#print axioms Root.repelling_below
#print axioms residual_allRepelling
#print axioms residual_cuts
#print axioms dense_limits
#print axioms RecurrentCuts.exists_piece
#print axioms RecurrentCuts.comparison_at
#print axioms RecurrentCuts.comparison
#print axioms residual_comparison
#print axioms SatelliteLimitChecks.centres
#print axioms SatelliteLimitChecks.near_period_doubling
#print axioms IsCompact.exists_isMinOn
#print axioms Complex.isPrimitiveRoot_exp
#print axioms Function.minimalPeriod_apply_iterate
#print axioms IsCompact.eventually_forall_of_forall_eventually
#print axioms residual_of_dense_open
#print axioms eventually_countable_forall
#print axioms dense_of_mem_residual
#print axioms MLC.Foundations.Form.hasDerivAt_iterate_fc
#print axioms comparison_of_pieces
#print axioms exists_regular_times
#print axioms exists_satellite
#print axioms ParaPt.repelling
#print axioms continuous_iterate_joint
