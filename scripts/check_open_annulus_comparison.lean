import Mlc.Foundations.FQcOpenAnnulusComparison

/-! The square on 1 < |z| < 2, set to zero elsewhere, attains the bound.
The inclusion into the same target shows why the end behaviour matters. -/

open Set Metric MeasureTheory MLC.Research MLC.Foundations MLC.Foundations.Qc
open scoped ENNReal

namespace OpenAnnulusComparisonChecks

noncomputable section

private abbrev K := closedBall (0 : ℂ) 1
private abbrev O (R : ℝ) := ball (0 : ℂ) R
private abbrev D (R : ℝ) := O R \ K
private abbrev W (R : ℝ) := extWidth volume (loopFamily (D R) K (O R))
private def f : ℂ → ℂ := (D 2).indicator fun z => z ^ 2

private def roundChart (R : ℝ) (hr : 1 < R) : OpenRoundAnnulusChart K (O R) where
  compact_inner := isCompact_closedBall _ _
  nonempty_inner := ⟨0, mem_closedBall_self zero_le_one⟩
  isOpen_outer := isOpen_ball
  bounded_outer := isBounded_ball
  inner_subset_outer := closedBall_subset_ball hr
  r := 1
  R := R
  inner_pos := zero_lt_one
  inner_lt_outer := hr
  chart := id
  holomorphic := differentiableOn_id
  injOn := injOn_id _
  image_ring := by
    rw [image_id]
    exact (TauCeti.Complex.ball_diff_closedBall_eq_preimage 1 R).symm

example : f 1 = 0 ∧ f 2 = 0 := by
  norm_num [f, D, K, O, mem_ball, mem_closedBall]

private theorem square_proper : Form.ProperHolomorphic f (D 2) (D 4) := by
  have h : EqOn f (fun z => z ^ 2) (D 2) := fun _ hz => indicator_of_mem hz _
  refine ⟨isOpen_ball.sdiff isClosed_closedBall, isOpen_ball.sdiff isClosed_closedBall,
    ?_, ((differentiable_id.pow 2).differentiableOn).congr h, ?_⟩
  · intro z hz
    rw [h hz]
    refine ⟨Form.properHolomorphic_sq.mapsTo hz.1, ?_⟩
    intro hK
    have hz' := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz.2)
    have hle := mem_closedBall_zero_iff.mp hK
    rw [norm_pow] at hle
    nlinarith
  · intro C hC hc
    have heq : D 2 ∩ f ⁻¹' C = O 2 ∩ (fun z : ℂ => z ^ 2) ⁻¹' C := by
      ext z
      constructor
      · intro hz
        have hh : f z = z ^ 2 := h hz.1
        exact ⟨hz.1.1, show z ^ 2 ∈ C by rw [← hh]; exact hz.2⟩
      · rintro ⟨hz, hy⟩
        have hD : z ∈ D 2 := by
          refine ⟨hz, fun hk => (hC hy).2 ?_⟩
          apply mem_closedBall_zero_iff.mpr
          rw [norm_pow]
          nlinarith [mem_closedBall_zero_iff.mp hk, norm_nonneg z]
        exact ⟨hD, show f z ∈ C by rw [h hD]; exact hy⟩
    rw [heq]
    exact Form.properHolomorphic_sq.proper C (hC.trans sdiff_subset) hc

theorem square_bound : W 4 ≤ 2 * W 2 := by
  have h := extWidth_loopFamily_le_of_proper_fibre_bound
    (roundChart 2 (by norm_num)) (roundChart 4 (by norm_num)) square_proper
    (by decide : 0 < 2) (by
      intro w
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
      calc
        _ ≤ ({a, -a} : Set ℂ).encard := by
          apply encard_le_encard
          intro z hz
          have heq : z ^ 2 = w := (indicator_of_mem hz.1 (fun t : ℂ => t ^ 2)).symm.trans hz.2
          exact sq_eq_sq_iff_eq_or_eq_neg.mp (heq.trans ha.symm)
        _ ≤ ({-a} : Set ℂ).encard + 1 := encard_insert_le _ _
        _ = _ := by simp only [encard_singleton, one_add_one_eq_two, Nat.cast_ofNat])
  simpa using h

private theorem width_eq (R : ℝ) (hr : 1 < R) :
    W R = ENNReal.ofReal (Real.log R / (2 * Real.pi)) := by
  simpa only [div_one] using
    (extWidth_loopFamily_round_open (c := (0 : ℂ)) zero_lt_one hr)

theorem square_sharp : W 4 = 2 * W 2 := by
  rw [width_eq 4 (by norm_num), width_eq 2 (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, mul_div_assoc,
    ENNReal.ofReal_mul (by positivity)]
  norm_num

theorem inclusion_fails :
    MapsTo id (D 2) (D 4) ∧ InjOn id (D 2) ∧ DifferentiableOn ℂ id (D 2) ∧ ¬ W 4 ≤ W 2 := by
  refine ⟨fun _ h => ⟨ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) h.1, h.2⟩,
    injOn_id _, differentiableOn_id, ?_⟩
  rw [not_le, width_eq 4 (by norm_num), width_eq 2 (by norm_num)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) (by positivity))

end

end OpenAnnulusComparisonChecks

#print axioms MLC.Foundations.Form.areaMultiplicity_of_fibre_bound
#print axioms MLC.Foundations.Form.ProperHolomorphic.not_eventuallyEq_const
#print axioms AnalyticAt.eventually_constant_or_nhds_le_map_nhds
#print axioms TauCeti.Complex.isPreconnected_ball_diff_closedBall
#print axioms TauCeti.Complex.ball_diff_closedBall_eq_preimage
#print axioms ae_radial_deriv_lintegral_lt_top
#print axioms ae_radial_continuous_completion
#print axioms ae_weighted_radial_joining_arc
#print axioms exists_pullback_weight
#print axioms extLength_joinFamily_openRoundAnnulus_le
#print axioms fibre_bound_one
#print axioms ae_radial_deriv_lintegral_lt_top_of_fibre_bound
#print axioms ae_radial_continuous_completion_of_fibre_bound
#print axioms ae_weighted_radial_joining_arc_of_fibre_bound
#print axioms exists_pullback_weight_of_fibre_bound
#print axioms extLength_joinFamily_openRoundAnnulus_le_of_fibre_bound
#print axioms isCompact_preimage_of_inverse
#print axioms mapsRingEnd_openRoundAnnulus_of_proper
#print axioms extLength_joinFamily_le_of_fibre_bound
#print axioms extWidth_loopFamily_le_of_fibre_bound
#print axioms OpenRoundAnnulusChart.extLength_joinFamily_eq_extWidth
#print axioms extWidth_loopFamily_openChart_le_of_fibre_bound
#print axioms extWidth_loopFamily_le_of_proper_fibre_bound
#print axioms OpenAnnulusComparisonChecks.square_bound
#print axioms OpenAnnulusComparisonChecks.square_sharp
#print axioms OpenAnnulusComparisonChecks.inclusion_fails
