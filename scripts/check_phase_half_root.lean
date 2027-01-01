import Mlc.Research.PhaseHalfRootComparison

/-! The two disk coordinates distinguish the attachment point. At the
next period doubling they agree on distinct real parameters. -/

open Set MeasureTheory MLC.Foundations.Form.PhaseDisk MLC.Quadratic MLC.Research

namespace HalfRootChecks

theorem comparison_at_minus_one (L : LevelTower) :
    ∃ N : ConnectedNest MandelbrotSet (-1), ∀ k,
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  have h := comparison_on_periodTwo ⟨0, by simp⟩
    (Or.inr (fun m hm => by change (0 : ℂ) ^ m ≠ 1; rw [zero_pow (by omega)]; norm_num)) L
  rw [show (-1 : ℂ) = PeriodTwo.param 0 by unfold PeriodTwo.param; ring]
  exact h

theorem both_coordinates_needed :
    ∃ a b : MandelbrotSet, cardioidMap a = -1 ∧ PeriodTwo.coord a = 0 ∧
      cardioidMap b = 0 ∧ PeriodTwo.coord b = 1 := by
  let z : ↥(Metric.closedBall (0 : ℂ) 1) := ⟨0, by simp⟩
  exact ⟨periodTwoDisk.param z, mainDisk.param z, cardioid_on_periodTwo z,
    periodTwoDisk.inverse z, mainDisk.inverse z, periodTwo_on_cardioid z⟩

theorem distinct_with_same_coordinates :
    ∃ a b : MandelbrotSet, a ≠ b ∧ cardioidMap a = cardioidMap b ∧
      PeriodTwo.coord a = PeriodTwo.coord b := by
  let a : MandelbrotSet := ⟨((-2 : ℝ) : ℂ), mem_mandelbrot_of_real le_rfl (by norm_num)⟩
  let b : MandelbrotSet := ⟨((-5 / 4 : ℝ) : ℂ), mem_mandelbrot_of_real (by norm_num) (by norm_num)⟩
  have ha := real_interval_same_coordinates a (t := -2) ⟨le_rfl, by norm_num⟩ rfl
  have hb := real_interval_same_coordinates b (t := -5 / 4) ⟨by norm_num, le_rfl⟩ rfl
  refine ⟨a, b, ?_, ha.1.trans hb.1.symm, ha.2.trans hb.2.symm⟩
  intro he
  have : (-2 : ℝ) = -5 / 4 := Complex.ofReal_injective (congrArg Subtype.val he)
  norm_num at this

end HalfRootChecks

#print axioms DiskCoordinate.constant_on
#print axioms DiskCoordinate.comparison
#print axioms PeriodTwo.multiplier_param
#print axioms PeriodTwo.param_multiplier
#print axioms PeriodTwo.continuous_multiplier
#print axioms PeriodTwo.continuous_param
#print axioms PeriodTwo.point_eq
#print axioms PeriodTwo.fixed
#print axioms PeriodTwo.deriv_eq
#print axioms PeriodTwo.period
#print axioms PeriodTwo.param_mem
#print axioms PeriodTwo.coord_of_le
#print axioms PeriodTwo.root
#print axioms PeriodTwo.coord_eq_cycleMap
#print axioms PeriodTwo.coord_eventually_eq
#print axioms PeriodTwo.continuous_coord
#print axioms PeriodTwo.joint_fibre
#print axioms mainDisk
#print axioms periodTwoDisk
#print axioms disk_contact
#print axioms disk_contact_unique
#print axioms cardioid_on_periodTwo
#print axioms periodTwo_on_cardioid
#print axioms coordinate_alternative
#print axioms periodTwo_fibre
#print axioms real_interval_same_coordinates
#print axioms root_of_joint_collision
#print axioms comparison_on_periodTwo
#print axioms comparison_at_half_root
#print axioms HalfRootChecks.comparison_at_minus_one
#print axioms HalfRootChecks.both_coordinates_needed
#print axioms HalfRootChecks.distinct_with_same_coordinates

#print axioms Function.minimalPeriod_eq_prime
#print axioms MLC.Foundations.Form.hasDerivAt_fc
#print axioms IsClopen.eq_univ
#print axioms mem_mandelbrot_of_real
#print axioms isCompact_mandelbrot
#print axioms isConnected_mandelbrot_set
#print axioms mem_mandelbrot_of_attracting
#print axioms exists_cycle_continuation
#print axioms eventually_minimalPeriod
#print axioms cycleRoot_cycleMap
#print axioms CycleRoot.iterate
#print axioms CycleRoot.unique
#print axioms CycleRoot.pow_eq_one
#print axioms CycleRoot.norm_sub_le
#print axioms CycleRoot.exists_ray
#print axioms cycleMap_of_le
#print axioms cycleMap_eventually_eq
#print axioms rayTurn_spec
#print axioms ray_period_of_pow_eq_one
#print axioms tendsto_dynRay_add_int
#print axioms tendsto_dynRay_double
#print axioms paramOfMultiplier_mem
#print axioms paramOfMultiplier_mult
#print axioms mult_paramOfMultiplier
#print axioms continuous_paramOfMultiplier
#print axioms alpha_fixed
#print axioms deriv_iterate_one_alpha
#print axioms continuous_cardioidMap
#print axioms cardioidMap_of_le
#print axioms cardioidMap_eventually_eq
#print axioms LevelTower.modulus_eq
