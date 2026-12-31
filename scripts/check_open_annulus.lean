import Mlc.Foundations.FQcOpenAnnulus
import Mlc.Foundations.FRiemInverse

/-! Open-ring transport with a boundary critical point and with exchanged ends. -/

open Set Metric MeasureTheory Filter MLC.Research
open scoped Topology

namespace OpenAnnulusChecks

noncomputable section

private abbrev O := ball (1 : ℂ) 1
private abbrev K := closedBall (1 : ℂ) (1 / 2)
private abbrev A := O \ K
private abbrev C := closedBall (1 : ℂ) 1
private abbrev sqMap (z : ℂ) := z ^ 2

private theorem nested : K ⊆ O := closedBall_subset_ball (by norm_num)

-- On this closed disk the only pair z, -z both in the disk is the pair at zero.
private theorem sq_inj : InjOn sqMap C := by
  intro x hx y hy hxy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with h | h
  · exact h
  subst x
  have hm := mem_closedBall_iff_norm.mp hy
  have hp : ‖y + 1‖ ≤ 1 := by
    rw [← norm_neg (y + 1), show -(y + 1) = -y - 1 by ring]
    exact mem_closedBall_iff_norm.mp hx
  have h := parallelogram_law_with_norm ℝ y (1 : ℂ)
  rw [norm_one] at h
  have hzero : ‖y‖ = 0 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg _) hm, mul_self_le_mul_self (norm_nonneg _) hp]
  simp [norm_eq_zero.mp hzero]

private theorem identity_end (E : Set ℂ) : MapsRingEnd id A E E := by
  intro B _
  rw [image_id]

example : extWidth volume (loopFamily A K O) = extWidth volume (loopFamily A K O) :=
  extWidth_loopFamily_openRing_eq isClosed_closedBall isOpen_ball nested isClosed_closedBall
    isOpen_ball nested differentiableOn_id differentiableOn_id (mapsTo_id _) (mapsTo_id _)
    (leftInvOn_id _) (leftInvOn_id _) (Or.inl ⟨identity_end _, identity_end _⟩)

-- The image of the outer circle under squaring has a cusp at zero.
private theorem cusp_width : extWidth volume (loopFamily ((sqMap '' O) \ (sqMap '' K))
    (sqMap '' K) (sqMap '' O)) = extWidth volume (loopFamily A K O) := by
  have hO : O ⊆ C := ball_subset_closedBall
  have hA : A ⊆ C := sdiff_subset.trans hO
  have hi := sq_inj.mono hO
  have hsq : Differentiable ℂ sqMap := differentiable_id.pow 2
  have hopen := MLC.Foundations.Riem.isOpen_image_of_injOn isOpen_ball hsq.differentiableOn hi
    isOpen_ball (Subset.rfl : O ⊆ O)
  have hclosed : IsClosed (sqMap '' K) := (isCompact_closedBall .. |>.image hsq.continuous).isClosed
  have him : sqMap '' A = (sqMap '' O) \ (sqMap '' K) := hi.image_sdiff_subset nested
  obtain ⟨_, g, hg, hgmap, hgf, hfg⟩ := MLC.Foundations.Riem.exists_holomorphic_inverse
    (isOpen_ball.sdiff isClosed_closedBall : IsOpen A) hsq.differentiableOn (sq_inj.mono hA)
  rw [him] at hg hgmap hfg
  apply extWidth_loopFamily_openRing_eq isClosed_closedBall isOpen_ball nested hclosed hopen
    (image_mono nested) hsq.differentiableOn hg (mapsTo_iff_image_subset.mpr him.le) hgmap hgf hfg
  left
  exact ⟨mapsRingEnd_of_compact (isCompact_closedBall ..) hA hsq.continuous.continuousOn
      (fun _ hz => (sq_inj.mem_image_iff (nested.trans hO) hz).symm),
    mapsRingEnd_of_compact (isCompact_closedBall ..) hA hsq.continuous.continuousOn
      (fun _ hz => not_congr (sq_inj.mem_image_iff hO hz).symm)⟩

example : extWidth volume (loopFamily ((sqMap '' O) \ (sqMap '' K)) (sqMap '' K) (sqMap '' O)) =
    ENNReal.ofReal (Real.log 2 / (2 * Real.pi)) := by
  rw [cusp_width, extWidth_loopFamily_round_open (by norm_num) (by norm_num)]
  norm_num

-- Every extension agreeing with the inverse on the open image fails complex
-- differentiability at the cusp. The derivative of g(z²) would be both zero and one.
example (g : ℂ → ℂ) (hinv : LeftInvOn g sqMap A) : ¬ DifferentiableAt ℂ g 0 := by
  intro hg
  have h0 : (0 : ℂ) ∈ closure A := by
    apply isClosed_closedBall.isOpen_compl.closure_inter
    constructor
    · rw [closure_ball _ one_ne_zero]
      norm_num [mem_closedBall, dist_eq_norm]
    · norm_num [mem_closedBall, dist_eq_norm]
  have hnot : (0 : ℂ) ∉ A := fun hz => by
    have := hz.1
    norm_num [mem_ball, dist_eq_norm] at this
  have hdiff : A \ {0} = A := sdiff_eq_left.mpr (disjoint_singleton_right.mpr hnot)
  haveI : (𝓝[A] (0 : ℂ)).NeBot := mem_closure_iff_clusterPt.mp h0
  have huniq : UniqueDiffWithinAt ℂ A 0 := by
    rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin, hdiff]
    infer_instance
  have hsq : HasDerivAt sqMap 0 0 := by simpa [sqMap] using hasDerivAt_pow 2 (0 : ℂ)
  have hg' : DifferentiableAt ℂ g (sqMap 0) := by simpa [sqMap] using hg
  have hcomp : HasDerivAt (g ∘ sqMap) 0 0 := by simpa using hg'.hasDerivAt.comp 0 hsq
  have he : EqOn (g ∘ sqMap) id A := fun _ hz => hinv hz
  have hz : (g ∘ sqMap) 0 = id 0 := tendsto_nhds_unique_of_eventuallyEq
    hcomp.continuousAt.continuousWithinAt continuousWithinAt_id (he.eventuallyEq_of_mem self_mem_nhdsWithin)
  have hwrong : HasDerivWithinAt id (0 : ℂ) A 0 :=
    hcomp.hasDerivWithinAt.congr (fun z h => (he h).symm) hz.symm
  exact zero_ne_one (hwrong.derivWithin huniq |>.symm.trans ((hasDerivAt_id (0 : ℂ)).hasDerivWithinAt.derivWithin huniq))

private abbrev I₀ := closedBall (0 : ℂ) (1 / 2)
private abbrev U₀ := ball (0 : ℂ) 2
private abbrev ring₀ := U₀ \ I₀
private abbrev collar := closedBall (0 : ℂ) 2 \ ball 0 (1 / 2)

private theorem inv_ends_and_width :
    extWidth volume (loopFamily ring₀ I₀ U₀) = extWidth volume (loopFamily ring₀ I₀ U₀) := by
  have hsub : ring₀ ⊆ collar := sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
  have hne : collar ⊆ ({0} : Set ℂ)ᶜ := by
    rintro z ⟨-, h⟩ (rfl : z = 0)
    exact h (mem_ball_self (by norm_num))
  have hmap : MapsTo Inv.inv ring₀ ring₀ := by
    intro z hz
    simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le, norm_inv] at hz ⊢
    rw [← one_div, div_lt_iff₀ (by linarith : 0 < ‖z‖), lt_div_iff₀ (by linarith : 0 < ‖z‖)]
    constructor <;> linarith [hz.1, hz.2]
  have hhol : DifferentiableOn ℂ Inv.inv ring₀ := fun _ hz =>
    (differentiableAt_inv (hne (hsub hz))).differentiableWithinAt
  have hc : IsCompact collar := (isCompact_closedBall ..).inter_right isOpen_ball.isClosed_compl
  apply extWidth_loopFamily_openRing_eq isClosed_closedBall isOpen_ball (closedBall_subset_ball (by norm_num))
    isClosed_closedBall isOpen_ball (closedBall_subset_ball (by norm_num)) hhol hhol
    hmap hmap (fun z _ => inv_inv z) (fun z _ => inv_inv z)
  right
  constructor <;> apply mapsRingEnd_of_compact hc hsub (continuousOn_inv₀.mono hne) <;> intro z hz
  all_goals
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr (hne hz)
    simp only [mem_compl_iff, mem_closedBall, mem_ball, dist_zero_right, norm_inv, not_lt]
    rw [← one_div]
  · rw [le_div_iff₀ hp]
    constructor <;> intro <;> linarith
  · rw [div_le_iff₀ hp]
    constructor <;> intro <;> linarith

#print axioms MLC.Research.MapsRingEnd
#print axioms MLC.Research.MapsRingEnd.symm
#print axioms MLC.Research.mapsRingEnd_of_compact
#print axioms MLC.Research.Separates.image_openRing
#print axioms MLC.Research.extWidth_loopFamily_openRing_eq

end

end OpenAnnulusChecks
