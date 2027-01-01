import Mlc.Research.PhaseSatelliteDistance

open Set Metric Topology Filter MeasureTheory MLC.Quadratic MLC.Research
open MLC.Quadratic.SatelliteLimits MLC.Foundations.Form.PhaseDisk

namespace SatelliteDistanceChecks

/-- The explicit radius gives a whole relative ball in the actual cut. -/
theorem ball_in_cut (V : Window) :
    ball V.A.base V.safeRadius ⊆ V.A.chart.cut V.ρ V.δ :=
  fun _ hx => (V.close_of_dist_lt hx).fits.mem_cut

/-- Check the estimates at the centre, including the collision of the
new cycle with the old one. There is no distinct new point here. -/
theorem at_root (A : Root) :
    dist (A.old A.base) A.central ≤ 0 ∧ dist (A.μ A.base) 1 ≤ 0 := by
  have hd := mem_ball_self (x := (A.base : ℂ)) A.diskRadius_pos
  exact ⟨by simpa using A.old_dist_le hd, by simpa using A.new_dist_le hd⟩

/-- Successful even indices suffice. The statement assumes neither a
limit nor shrinking radii. No information about the limit's cycles is used. -/
theorem even_steps (W : ℕ → Window) (hc : ∀ k, (W k).A.Child (W (k+1)).A)
    (hs : ∀ k, Window.jump W k + (W (k+1)).ρ ≤ (W k).ρ)
    (he : ∀ k, Window.jump W (2*k) + (W (2*k+1)).ρ < (W (2*k)).safeRadius) :
    ∃ x : MandelbrotSet, Tendsto (fun i => (W i).A.base) atTop (𝓝 x) ∧
      ∀ L : LevelTower, ∃ N : ConnectedNest MandelbrotSet x, ∀ k,
        (∃ i ≥ k, (W i).Fits x ∧ (W i).Piece (N.piece k)) ∧
        closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) :=
  Window.comparison_of_children hc hs (frequently_atTop.mpr fun k => ⟨2*k, by omega, he k⟩)

/-- Start at the fixed point of multiplier −1. Each step is strictly
small enough, and the entire summable tail passes the distance test.
Recover the comparison from just the adjacent data via even_steps. -/
theorem minus_three_quarters {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : ℕ → Window) (x : MandelbrotSet), ((W 0).A.base : ℂ) = -3 / 4 ∧
      dist (x : ℂ) (-3 / 4) < ε ∧ AllRepelling x ∧ ChildChain W x ∧
      Summable (Window.jump W) ∧ (∀ i, Window.tailLength W i < (W i).safeRadius) ∧
      ∀ L : LevelTower, ∃ N : ConnectedNest MandelbrotSet x, ∀ k,
        (∃ i ≥ k, (W i).Fits x ∧ (W i).Piece (N.piece k)) ∧
        closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  have hf : Function.IsFixedPt (fc (-3 / 4)) (-1 / 2) := by
    change (-1 / 2 : ℂ) ^ 2 + -3 / 4 = -1 / 2
    ring
  have hm : deriv ((fc (-3 / 4))^[1]) (-1 / 2) = -1 := by
    rw [Function.iterate_one, (MLC.Foundations.Form.hasDerivAt_fc _ _).deriv]
    ring
  have hu : IsPrimitiveRoot (deriv ((fc (-3 / 4))^[1]) (-1 / 2)) 2 := by
    rw [hm]
    exact IsPrimitiveRoot.neg_one 0 (by decide)
  obtain ⟨A, ha, _, _⟩ := root_of_cycle le_rfl le_rfl
    (Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hf) hu
  obtain ⟨W, x, hw, hx, _, hc, hr, hs⟩ := A.exists_chain_of_small_steps (fun k => k) hε
  have hb := Window.budget_of_steps hs
  obtain ⟨y, hy, hcomp⟩ := even_steps W hc.child hb.step (fun k => hs (2*k))
  have he := tendsto_nhds_unique hy hc.tendsto
  subst y
  refine ⟨W, x, by rw [hw, ha], ?_, hr, hc, hb.summable,
    fun i => (hb.tail_le i).trans_lt (hs i), hcomp⟩
  rw [← ha]
  exact hx

/-- In particular an order-two child cannot satisfy even the first
displacement requirement, irrespective of the selected threshold. -/
theorem doubling_excluded {W : ℕ → Window} {i : ℕ}
    (hc : (W i).A.Child (W (i+1)).A) (hq : (W (i+1)).A.q = 2) :
    (W i).safeRadius ≤ Window.jump W i := by
  by_contra! h
  have ho := Window.order_of_jump hc h
  have hn := (W (i+1)).A.hn
  omega

end SatelliteDistanceChecks

#print axioms Root.exists_chain_with
#print axioms Root.exists_chain
#print axioms closure_chain_limits
#print axioms multiplier_bound
#print axioms Root.diskRadius
#print axioms Root.diskRadius_pos
#print axioms Root.factor
#print axioms Root.factor_pos
#print axioms Root.old_dist_le
#print axioms Root.new_dist_le
#print axioms primitive_dist_lower
#print axioms Window.order_of_close_child
#print axioms Window.order_of_jump
#print axioms Window.jump_le_tail
#print axioms Window.tail_obstruction
#print axioms SatelliteDistanceChecks.doubling_excluded
#print axioms IsPrimitiveRoot.geom_sum_eq_zero
#print axioms geom_sum_mul
#print axioms norm_sum_le
#print axioms Window.safeRadius
#print axioms Window.safeRadius_pos
#print axioms Window.safeRadius_le
#print axioms Window.safeRadius_le_period
#print axioms Window.close_of_dist_lt
#print axioms Window.jump
#print axioms Window.tailLength
#print axioms Window.close_of_tail
#print axioms Window.comparison_of_tail
#print axioms Window.Budget
#print axioms Window.Budget.summable
#print axioms Window.Budget.tail_le
#print axioms Window.Budget.exists_limit
#print axioms Window.Budget.comparison
#print axioms Window.budget_of_steps
#print axioms Window.radii_of_children
#print axioms Window.comparison_of_children
#print axioms Root.exists_chain_of_small_steps
#print axioms SatelliteDistanceChecks.ball_in_cut
#print axioms SatelliteDistanceChecks.at_root
#print axioms SatelliteDistanceChecks.even_steps
#print axioms SatelliteDistanceChecks.minus_three_quarters
#print axioms Complex.dist_le_div_mul_dist_of_mapsTo_ball
#print axioms Function.IsPeriodicPt.apply_iterate
#print axioms summable_of_sum_range_le
#print axioms Real.tsum_le_of_sum_range_le
#print axioms dist_le_tsum_dist_of_tendsto
#print axioms cauchySeq_of_summable_dist
#print axioms MLC.Foundations.Form.deriv_iterate_fc
#print axioms CriticalReturn.periodic_bound
#print axioms Window.Close.fits
#print axioms Window.comparison_at
#print axioms Window.comparison
#print axioms analyticAt_multiplier
#print axioms exists_satellite
#print axioms CycleRoot.norm_sub_le
#print axioms Satellite.newMap_eq
#print axioms ParaPt.repelling
