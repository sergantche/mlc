import Mlc.Foundations.FQcRadialCrossing

/-! On the open annulus this map is the identity. Its assigned values on both
boundary circles are zero. The joining arc uses the limits from inside the annulus. -/

open Set Metric MeasureTheory MLC.Research MLC.Foundations.Qc

namespace RadialCrossingChecks

noncomputable section

private abbrev A := openRoundAnnulus 1 2
private abbrev E := closedBall (0 : ℂ) 1
private abbrev F := (ball (0 : ℂ) 2)ᶜ


private def f : ℂ → ℂ := A.indicator id

private lemma agrees : EqOn f id A := fun _ hz => indicator_of_mem hz _

private lemma ends (S : Set ℂ) : MapsRingEnd f A S S := by
  intro B hB
  rw [(agrees.mono hB).image_eq, image_id]

example : ∀ᵐ θ ∂volume.restrict (Ioo (-Real.pi) Real.pi),
    ∃ γ δ : ℝ → ℂ, EqOn γ (fun s => f (pol (s, θ))) (Ioo 1 2) ∧
      δ ∈ joinFamily (γ '' Icc 1 2) E F ∧ IsRectifiable δ ∧
      δ 0 = γ 1 ∧ δ 1 = γ 2 := by
  have hsub : A ⊆ ball 0 2 := fun z hz => by simpa only [mem_ball, dist_zero_right] using hz.2
  have harea : volume (f '' A) ≠ ⊤ := by
    rw [agrees.image_eq, image_id]
    exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub)
  have havoid : MapsTo f A (E ∪ F)ᶜ := by
    intro z hz
    rw [agrees hz]
    change z ∉ E ∪ F
    rintro (hin | hout)
    · exact hz.1.not_ge (by simpa only [E, mem_closedBall, dist_zero_right] using hin)
    · exact hout (hsub hz)
  filter_upwards [ae_radial_continuous_completion (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) (differentiableOn_id.congr agrees) ((injOn_id A).congr agrees.symm)
    harea] with θ hθ
  obtain ⟨γ, heq, hc, hfin⟩ := hθ
  obtain ⟨δ, hjoin, hrect, -, h₀, h₁⟩ := exists_joining_arc_of_radial_completion
    (by norm_num) (by norm_num) heq hc hfin (ends E) (ends F) havoid
    (disjoint_compl_right_iff_subset.mpr (closedBall_subset_ball (by norm_num)))
  exact ⟨γ, δ, heq, hjoin, hrect, h₀, h₁⟩

end

end RadialCrossingChecks

#print axioms MLC.Foundations.Qc.openRoundAnnulus
#print axioms MLC.Foundations.Qc.ae_radial_deriv_lintegral_lt_top
#print axioms MLC.Foundations.Qc.ae_radial_continuous_completion
#print axioms MLC.Foundations.Qc.exists_joining_arc_of_radial_completion
