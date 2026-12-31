import Mlc.Foundations.FQcOpenAnnulusBound
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! The sharp bound on the actual joining family of the round annulus.
The chart agrees with the identity inside, but is assigned zero on both boundary
circles. The test supplies the marked-frontier hypotheses from interior contact.
-/

open Set Metric MeasureTheory MLC.Research MLC.Foundations.Qc

namespace OpenAnnulusBoundChecks

noncomputable section

private abbrev A := openRoundAnnulus 1 2
private abbrev K := closedBall (0 : ℂ) 1
private abbrev O := ball (0 : ℂ) 2
private def f : ℂ → ℂ := A.indicator id

private lemma agrees : EqOn f id A := fun _ hz => indicator_of_mem hz _

private lemma inner_end : MapsRingEnd f A K (frontier K) := by
  intro B hB
  rw [(agrees.mono hB).image_eq, image_id]
  have hcl : closure B ⊆ {z : ℂ | 1 ≤ ‖z‖} :=
    closure_minimal (fun _ hz => (hB hz).1.le)
      (isClosed_le continuous_const continuous_norm)
  constructor
  · rintro ⟨z, hz, hk⟩
    refine ⟨z, hz, ?_⟩
    change z ∈ frontier (closedBall (0 : ℂ) 1)
    rw [frontier_closedBall _ one_ne_zero]
    have hu : ‖z‖ ≤ 1 := by
      simpa only [K, mem_closedBall, dist_zero_right] using hk
    simpa only [mem_sphere, dist_zero_right] using hu.antisymm (hcl hz)
  · rintro ⟨z, hz, hk⟩
    exact ⟨z, hz, (show IsClosed K from isClosed_closedBall).frontier_subset hk⟩

private lemma outer_end : MapsRingEnd f A Oᶜ (frontier O) := by
  intro B hB
  rw [(agrees.mono hB).image_eq, image_id]
  have hcl : closure B ⊆ closedBall (0 : ℂ) 2 := by
    refine closure_minimal ?_ isClosed_closedBall
    intro z hz
    simpa only [mem_closedBall, dist_zero_right] using (hB hz).2.le
  constructor
  · rintro ⟨z, hz, ho⟩
    refine ⟨z, hz, ?_⟩
    change z ∈ frontier (ball (0 : ℂ) 2)
    rw [frontier_ball _ (by norm_num : (2 : ℝ) ≠ 0)]
    have hu : ‖z‖ ≤ 2 := by
      simpa only [mem_closedBall, dist_zero_right] using hcl hz
    have hl : ¬‖z‖ < 2 := by
      simpa only [O, mem_compl_iff, mem_ball, dist_zero_right] using ho
    simpa only [mem_sphere, dist_zero_right] using hu.antisymm (le_of_not_gt hl)
  · rintro ⟨z, hz, ho⟩
    exact ⟨z, hz, ((show IsOpen O from isOpen_ball).frontier_eq ▸ ho).2⟩

example : f 1 = 0 ∧ f 2 = 0 := by
  norm_num [f, A, openRoundAnnulus]

theorem boundary_assigned_zero_bound :
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) ≤
      ENNReal.ofReal (Real.log 2 / (2 * Real.pi)) := by
  have hsub : A ⊆ O := fun _ hz => by
    simpa only [O, mem_ball, dist_zero_right] using hz.2
  have harea : volume (f '' A) ≠ ⊤ := by
    rw [agrees.image_eq, image_id]
    exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub)
  have hmap : MapsTo f A (O \ K) := by
    intro z hz
    rw [agrees hz]
    change z ∈ O \ K
    refine ⟨hsub hz, fun hk => hz.1.not_ge ?_⟩
    simpa only [K, mem_closedBall, dist_zero_right] using hk
  simpa only [div_one] using
    (extLength_joinFamily_openRoundAnnulus_le (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2) (differentiableOn_id.congr agrees)
      ((injOn_id A).congr agrees.symm) harea isClosed_closedBall isOpen_ball
      (closedBall_subset_ball (by norm_num)) hmap (Or.inl ⟨inner_end, outer_end⟩))

end

end OpenAnnulusBoundChecks

#print axioms OpenAnnulusBoundChecks.boundary_assigned_zero_bound
