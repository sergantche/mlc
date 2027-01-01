import Mlc.Research.PhaseSatelliteMultipliers

open Set Metric Topology Filter MeasureTheory MLC.Quadratic MLC.Research
open MLC.Quadratic.SatelliteLimits MLC.Foundations.Form.PhaseDisk

namespace SatelliteMultiplierChecks

variable {W : Window} {x : MandelbrotSet}

/-- No estimate for the new multiplier outside the attached limb. -/
theorem outside (hx : dist (x : ℂ) W.A.base < W.ρ)
    (ht : x ∉ limbSet W.A.base W.A.z W.A.n W.A.ζ W.A.r)
    (ho : 32 * (W.A.n : ℝ) * dist (W.A.old x) W.A.central < W.δ ^ 2) :
    x ∈ W.A.chart.cut W.ρ W.δ := by
  apply Window.Fits.mem_cut
  exact ⟨hx, fun _ => cost_lt W.A.hn W.A.norm_one W.hδ ho, fun h => (ht h).elim⟩

/-- No estimate for the old multiplier on the attached limb. -/
theorem inside (hx : dist (x : ℂ) W.A.base < W.ρ)
    (ht : x ∈ limbSet W.A.base W.A.z W.A.n W.A.ζ W.A.r)
    (hm : 32 * ((W.A.n * W.A.q : ℕ) : ℝ) * dist (W.A.μ x) 1 < W.δ ^ 2) :
    W.A.Gap W.ρ x := by
  apply Window.Fits.gap (W := W)
  exact ⟨hx, fun h => (h ht).elim, fun _ =>
    cost_lt (Nat.mul_pos W.A.hn (by have := W.A.hq; omega)) norm_one W.hδ hm⟩

/-- At the root neither unit multiplier incurs an error. -/
theorem at_root (V : Window) : V.Close V.A.base :=
  V.eventually_close.self_of_nhds

/-- Start at the period-two doubling. Demand exponential lower bounds
on the next orders. The same limit lies outside the closed period-two
disk, is distinct from every root and works for every tower. -/
theorem doubling {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : ℕ → Window) (y : MandelbrotSet), ((S 0).A.base : ℂ) = -5 / 4 ∧
      dist (y : ℂ) (-5 / 4) < ε ∧ 1 < ‖PeriodTwo.multiplier y‖ ∧
      (∀ k, 2 ^ k < (S (k+1)).A.q) ∧ ChildChain S y ∧ AllRepelling y ∧
      (∀ A : Root, y ≠ A.base) ∧ Tendsto (fun k => (S k).A.base) atTop (𝓝 y) ∧
      ∀ L : LevelTower, ∃ N : ConnectedNest MandelbrotSet y, ∀ k,
        (∃ i ≥ k, (S i).Fits y ∧ (S i).Piece (N.piece k)) ∧
        closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  have hm : PeriodTwo.multiplier (-5 / 4) = -1 := by unfold PeriodTwo.multiplier; ring
  have hp := PeriodTwo.period (PeriodTwo.point_eq (-5 / 4)) (by rw [hm]; norm_num)
  have hpr : IsPrimitiveRoot (deriv ((fc (-5 / 4))^[2]) (PeriodTwo.point (-5 / 4))) 2 := by
    rw [PeriodTwo.deriv_eq (PeriodTwo.point_eq _), hm]
    exact IsPrimitiveRoot.neg_one 0 (by decide)
  obtain ⟨A, ha, _, _⟩ := root_of_cycle (by decide) le_rfl hp hpr
  obtain ⟨S, y, h0, hy, hb, hc, hr⟩ := A.exists_chain (fun k => 2 ^ k) hε
  refine ⟨S, y, by rw [h0, ha], ?_, ?_, hb, hc, hr, hr.ne_root, hc.tendsto, hc.comparison⟩
  · rw [← ha]
    exact hy
  · rw [← PeriodTwo.deriv_eq (PeriodTwo.point_eq _)]
    exact hr 2 (by decide) _ (PeriodTwo.fixed (PeriodTwo.point_eq _))

end SatelliteMultiplierChecks

#print axioms Root.Child
#print axioms Root.exists_child_near
#print axioms Root.exists_near
#print axioms isOpen_repelling_on_ball
#print axioms Root.lift_cut
#print axioms root_of_cycle
#print axioms RecurrentCuts.exists_piece
#print axioms cost
#print axioms cycleMap_lt
#print axioms cost_lt
#print axioms Root.central
#print axioms Root.old
#print axioms Root.RawBound
#print axioms Root.offset_lt
#print axioms Window
#print axioms Root.exists_window
#print axioms Window.Fits
#print axioms Window.Close
#print axioms Window.Close.fits
#print axioms Window.Fits.mem_cut
#print axioms Window.Fits.gap
#print axioms Window.eventually_close
#print axioms Window.Piece
#print axioms Window.comparison_at
#print axioms Window.comparison
#print axioms ChildChain
#print axioms ChildChain.radii
#print axioms ChildChain.tendsto
#print axioms ChildChain.recurrent
#print axioms ChildChain.comparison
#print axioms Root.exists_chain
#print axioms closure_chain_limits
#print axioms SatelliteMultiplierChecks.outside
#print axioms SatelliteMultiplierChecks.inside
#print axioms SatelliteMultiplierChecks.at_root
#print axioms SatelliteMultiplierChecks.doubling
#print axioms Real.sqrt_lt'
#print axioms Real.log_le_sub_one_of_pos
#print axioms IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
#print axioms CriticalReturn.periodic_bound
#print axioms Satellite.isolating_radii
#print axioms Satellite.exists_threshold
#print axioms Satellite.cut_of_barrier
#print axioms comparison_of_pieces
#print axioms closure_roots_eq_frontier
#print axioms CycleRoot.norm_sub_le
#print axioms cycleRoot_cycleMap
#print axioms cycleMap_of_le
#print axioms Satellite.newMap_eq
#print axioms Satellite.not_mem_self
#print axioms analyticAt_multiplier
#print axioms continuous_iterate_joint
#print axioms exists_satellite
#print axioms ParaPt.repelling
