import Mlc.Research.PhaseCuspComparison
import Mlc.Research.PhaseWakeObstruction

/-! Apply both results to the same formal dictionary at the same cusp. -/

open Set MeasureTheory MLC.Foundations.Form.PhaseDisk MLC.Quadratic MLC.Research

theorem cusp_comparison_without_singleton_cuts :
    ∃ L : LevelTower, formalVirtual.vlevels (1 / 4) = some L ∧
      (¬ ∃ D : Scales (1 / 4),
        (∀ k, Real.exp (2 * Real.pi / L.width k) ≤ D.outer k / D.inner k) ∧
        ∀ k, SeparatingCuts MandelbrotSet (D.domain k) (Metric.ball (1 / 4) (D.radius k))) ∧
      ∃ N : ConnectedNest MandelbrotSet (1 / 4), ∀ k,
        closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  obtain ⟨_, _, _, T, hT, _, hno⟩ := formal_virtual_without_cuts
  rw [formalVirtual.vtower_eq] at hT
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hT
  exact ⟨L, hL, hno, comparison_at_quarter L⟩

#print axioms isCompact_mandelbrot
#print axioms isConnected_mandelbrot_set
#print axioms continuous_paramOfMultiplier
#print axioms paramOfMultiplier_mem
#print axioms mult_paramOfMultiplier
#print axioms paramOfMultiplier_mult
#print axioms continuousAt_mult
#print axioms continuous_cardioidMap
#print axioms cardioidMap_of_le
#print axioms cardioidMap_eventually_eq
#print axioms norm_cardioidMap_le
#print axioms cardioidMap_ne_one
#print axioms LevelTower.modulus_eq
#print axioms interior_of_disk_multiplier
#print axioms cardioid_cut_frontier
#print axioms comparison_at_quarter
#print axioms cusp_comparison_without_singleton_cuts
