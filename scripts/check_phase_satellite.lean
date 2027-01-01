import Mlc.Research.PhaseSatelliteComparison

/-! Focused checks for the relative multiplier cuts at satellite roots. -/

open Set Metric MeasureTheory MLC.Foundations.Form.PhaseDisk MLC.Quadratic MLC.Research

namespace SatelliteChecks

/-- Every selected piece at -5/4 contains a parameter on the old
collapsed real interval where the new coordinate differs from 1. -/
theorem distinguishes_inside {ζ μ : ℂ → ℂ} {r R ε : ℝ}
    {S : Satellite (-5 / 4) (PeriodTwo.point (-5 / 4)) 2 2 ζ μ r R}
    {U : Set ℂ} (hu : IsOpen U) (hc : -5 / 4 ∈ U) (h : S.IsCutPiece ε U) :
    ∃ x : MandelbrotSet, (x : ℂ) ∈ U ∧ cardioidMap x = -1 ∧
      PeriodTwo.coord x = -1 ∧ S.tau x ≠ 1 := by
  obtain ⟨ρ, δ, _, hr, _, _, _, hi, he, _⟩ := h
  obtain ⟨b, hb, hsub⟩ := Metric.isOpen_iff.mp hu _ hc
  obtain ⟨d, hd, hlt⟩ := exists_between (lt_min hb (by norm_num : (0 : ℝ) < 3 / 4))
  let t : ℝ := -5 / 4 - d
  have ht : t ∈ Icc (-2 : ℝ) (-5 / 4) :=
    ⟨by unfold t; linarith [(lt_min_iff.mp hlt).2], sub_le_self _ hd.le⟩
  let x : MandelbrotSet := ⟨t, mem_mandelbrot_of_real ht.1 (ht.2.trans (by norm_num))⟩
  have hx : dist (x : ℂ) (-5 / 4) = d := by
    change dist (t : ℂ) (-5 / 4) = d
    rw [dist_eq_norm, show (t : ℂ) - -5 / 4 = -(d : ℂ) by unfold t; push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have hxu : (x : ℂ) ∈ U := hsub (mem_ball.mpr (hx.trans_lt (lt_min_iff.mp hlt).1))
  have hx' : x ∈ S.cut ρ δ := by rw [← he]; exact hxu
  have hne : (x : ℂ) ≠ -5 / 4 := dist_pos.mp (hd.trans_eq hx.symm)
  obtain ⟨ha, hp⟩ := real_interval_same_coordinates x ht rfl
  exact ⟨x, hxu, ha, hp, Satellite.tau_ne_one_of_periodTwo hi hr x hx'.1.le hne hp⟩

theorem comparison_and_separation (L : LevelTower) :
    ∃ (ζ μ : ℂ → ℂ) (r R : ℝ)
      (S : Satellite (-5 / 4) (PeriodTwo.point (-5 / 4)) 2 2 ζ μ r R)
      (N : ConnectedNest MandelbrotSet (-5 / 4)), ∀ k,
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) ∧
      ∃ x : MandelbrotSet, (x : ℂ) ∈ N.piece k ∧ cardioidMap x = -1 ∧
        PeriodTwo.coord x = -1 ∧ S.tau x ≠ 1 := by
  obtain ⟨ζ, μ, r, R, S, N, h⟩ :=
    comparison_at_period_doubling (fun k => 1 / (k + 1 : ℝ)) (by intro k; positivity) L
  exact ⟨ζ, μ, r, R, S, N, fun k => ⟨(h k).2.1, (h k).2.2,
    distinguishes_inside (N.open_piece k) (N.contains k) (h k).1⟩⟩

/-- The closed-disk statement also handles the order-four multiplier. -/
example (L : LevelTower) :
    ∃ N : ConnectedNest MandelbrotSet (PeriodTwo.param Complex.I), ∀ k,
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) :=
  comparison_on_closed_periodTwo (by rw [PeriodTwo.multiplier_param, Complex.norm_I]) L

end SatelliteChecks

#print axioms Scales.exists_nest_between_with
#print axioms Scales.exists_nest_between
#print axioms comparison_of_pieces
#print axioms CompatibleLevels.comparison_at
#print axioms Satellite.Isolates
#print axioms Satellite.cut
#print axioms Satellite.cutEdge
#print axioms Satellite.small_cuts
#print axioms exists_open_connected_of_satellite
#print axioms Satellite.IsCutPiece
#print axioms Satellite.exists_piece
#print axioms Satellite.comparison_at
#print axioms Satellite.tau_ne_one_of_periodTwo
#print axioms comparison_of_satellite
#print axioms comparison_at_period_doubling
#print axioms comparison_on_closed_periodTwo
#print axioms SatelliteChecks.distinguishes_inside
#print axioms SatelliteChecks.comparison_and_separation
#print axioms comparison_on_periodTwo
#print axioms real_interval_same_coordinates
#print axioms PeriodTwo.coord_eq_cycleMap
#print axioms PeriodTwo.period
#print axioms PeriodTwo.deriv_eq
#print axioms LevelTower.modulus_eq
#print axioms Convex.openSegment_closure_interior_subset_interior
#print axioms segment_subset_closure_openSegment
#print axioms IsPrimitiveRoot.neg_one
#print axioms IsPrimitiveRoot.orderOf
#print axioms exists_satellite
#print axioms Satellite.eventually_not_both
#print axioms Satellite.newMap_eq
#print axioms Satellite.isOpen_limbSet
#print axioms Satellite.continuousAt_sigma
#print axioms Satellite.continuousAt_tau
#print axioms Satellite.sigma_eventually_eq
#print axioms Satellite.tau_eventually_eq
#print axioms isOpen_image_multiplier
#print axioms mem_mandelbrot_of_attracting
#print axioms isPreconnected_of_fibres
#print axioms subset_of_openMap
