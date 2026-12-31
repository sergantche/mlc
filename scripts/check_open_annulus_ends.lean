import Mlc.Foundations.FQcOpenAnnulusEnds

/-! A chart with discontinuous boundary assignments. The only chart data
supplied to the two estimates are holomorphicity, injectivity and the image. -/

open Set Metric MeasureTheory MLC.Research MLC.Foundations.Qc

namespace OpenAnnulusEndsChecks

noncomputable section

private abbrev A := openRoundAnnulus 1 2
private abbrev K := closedBall (0 : ℂ) 1
private abbrev O := ball (0 : ℂ) 2
private def f : ℂ → ℂ := A.indicator id

example : f 1 = 0 ∧ f 2 = 0 := by
  norm_num [f, A, openRoundAnnulus]

theorem boundary_assigned_zero_both :
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) ≤
      ENNReal.ofReal (Real.log 2 / (2 * Real.pi)) ∧
    extWidth volume (loopFamily (O \ K) K O) =
      ENNReal.ofReal (Real.log 2 / (2 * Real.pi)) := by
  have agrees : EqOn f id A := fun _ hz => indicator_of_mem hz _
  have him : f '' A = O \ K := by
    rw [agrees.image_eq, image_id]
    exact (TauCeti.Complex.ball_diff_closedBall_eq_preimage 1 2).symm
  have hne : K.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  simpa only [div_one] using
    (openRoundAnnulus_join_le_and_loop_eq (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2) (isCompact_closedBall _ _) hne isOpen_ball
      isBounded_ball (closedBall_subset_ball (by norm_num)) (differentiableOn_id.congr agrees)
      ((injOn_id A).congr agrees.symm) him)

end

end OpenAnnulusEndsChecks

-- External annulus facts and the main topological ingredients.
#print axioms TauCeti.Complex.ball_diff_closedBall_eq_preimage
#print axioms TauCeti.Complex.isPreconnected_ball_diff_closedBall
#print axioms exists_open_between_and_isCompact_closure
#print axioms IsPreconnected.subset_or_subset
#print axioms IsPreconnected.image
#print axioms nonempty_frontier_iff
#print axioms IsOpen.inter_closure
#print axioms IsCompact.exists_isMinOn
#print axioms IsCompact.exists_isMaxOn
#print axioms IsCompact.image_of_continuousOn

-- The two conversions, automatic correspondence and both consumers.
#print axioms MLC.Foundations.Qc.mapsRingEnd_frontier_iff
#print axioms MLC.Foundations.Qc.mapsRingEnd_pair_frontier_iff
#print axioms MLC.Foundations.Qc.mapsRingEnd_openRoundAnnulus
#print axioms MLC.Foundations.Riem.exists_holomorphic_inverse
#print axioms MLC.Foundations.Qc.extLength_joinFamily_openRoundAnnulus_le
#print axioms MLC.Research.extWidth_loopFamily_openRing_eq
#print axioms MLC.Research.extWidth_loopFamily_round_open
#print axioms MLC.Foundations.Qc.openRoundAnnulus_join_le_and_loop_eq
#print axioms OpenAnnulusEndsChecks.boundary_assigned_zero_both
