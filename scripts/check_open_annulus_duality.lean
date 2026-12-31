import Mlc.Foundations.FQcOpenAnnulusDuality

/-! Test the identity and z ↦ 2 / z on 1 < |z| < 2. Both are assigned zero
outside the open annulus. The second exchanges the ends. -/

open Set Metric MeasureTheory MLC.Research MLC.Foundations.Qc

namespace OpenAnnulusDualityChecks

noncomputable section

private abbrev A := openRoundAnnulus 1 2
private abbrev K := closedBall (0 : ℂ) 1
private abbrev O := ball (0 : ℂ) 2
private def f : ℂ → ℂ := A.indicator fun z => 2 / z

example : f 1 = 0 ∧ f 2 = 0 := by
  norm_num [f, A, openRoundAnnulus]

private lemma check_chart {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F A)
    (hi : InjOn F A) (him : F '' A = A) :
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) =
      extWidth volume (loopFamily (O \ K) K O) ∧
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) =
      ENNReal.ofReal (Real.log 2 / (2 * Real.pi)) := by
  have hA : A = O \ K := (TauCeti.Complex.ball_diff_closedBall_eq_preimage 1 2).symm
  have hne : K.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hko : K ⊆ O := closedBall_subset_ball (by norm_num)
  have heq := extLength_joinFamily_eq_extWidth_openRoundAnnulus zero_lt_one
    (by norm_num : (1 : ℝ) < 2) (isCompact_closedBall _ _) hne isOpen_ball isBounded_ball
    hko hf hi (him.trans hA)
  refine ⟨heq, heq.trans ?_⟩
  simpa only [div_one] using
    (extWidth_loopFamily_round_open (c := (0 : ℂ)) zero_lt_one (by norm_num : (1 : ℝ) < 2))

theorem identity_duality :
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) =
      extWidth volume (loopFamily (O \ K) K O) ∧
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) =
      ENNReal.ofReal (Real.log 2 / (2 * Real.pi)) := by
  have agrees : EqOn (A.indicator id) id A := fun _ hz => indicator_of_mem hz _
  exact check_chart (differentiableOn_id.congr agrees) ((injOn_id A).congr agrees.symm)
    (by rw [agrees.image_eq, image_id])

theorem inversion_duality :
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) =
      extWidth volume (loopFamily (O \ K) K O) ∧
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) =
      ENNReal.ofReal (Real.log 2 / (2 * Real.pi)) := by
  have agrees : EqOn f (fun z => 2 / z) A := fun _ hz => indicator_of_mem hz _
  have hpos (z : ℂ) (hz : z ∈ A) : 0 < ‖z‖ := zero_lt_one.trans hz.1
  have hf : DifferentiableOn ℂ f A :=
    ((differentiableOn_const (2 : ℂ)).div differentiableOn_id
      (fun z hz => norm_pos_iff.mp (hpos z hz))).congr agrees
  have hmap : MapsTo f A A := by
    intro z hz
    have he : ‖f z‖ = 2 / ‖z‖ := by
      rw [agrees hz, norm_div]
      norm_num
    change 1 < ‖f z‖ ∧ ‖f z‖ < 2
    rw [he]
    exact ⟨(one_lt_div (hpos z hz)).mpr hz.2,
      (div_lt_iff₀ (hpos z hz)).mpr (by linarith [hz.1])⟩
  have hinv : LeftInvOn f f A := by
    intro z hz
    have h1 : f (f z) = 2 / f z := agrees (hmap hz)
    have h2 : f z = 2 / z := agrees hz
    rw [h1, h2, div_div_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)]
  exact check_chart hf hinv.injOn
    (hmap.image_subset.antisymm fun y hy => ⟨f y, hmap hy, hinv hy⟩)

end

end OpenAnnulusDualityChecks

#print axioms MLC.Foundations.Qc.exists_pullback_weight
#print axioms MLC.Foundations.Qc.le_extLength_joinFamily_openRoundAnnulus
#print axioms MLC.Foundations.Qc.extLength_joinFamily_eq_extWidth_openRoundAnnulus
#print axioms MLC.Research.separates_circle
#print axioms MLC.Research.Separates.image_openRing
#print axioms MLC.Foundations.Qc.hausdorffMeasure_image_le_lintegral
#print axioms MLC.Foundations.Qc.norm_fderiv_logNorm_le
#print axioms MLC.Research.rhoArea_annulusMetric
#print axioms OpenAnnulusDualityChecks.identity_duality
#print axioms OpenAnnulusDualityChecks.inversion_duality
