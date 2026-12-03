import Mlc.Foundations.FFormProperDegree

/-! Regular-fibre checks for the identity and the branched square map. -/

open Set Metric MeasureTheory MLC.Foundations.Form MLC.Research

private abbrev disk := ball (0 : ℂ) 2

private lemma proper_id : ProperHolomorphic id disk disk := by
  refine ⟨isOpen_ball, isOpen_ball, fun _ hx => hx, differentiableOn_id, ?_⟩
  intro K hK hc
  simpa only [preimage_id, inter_eq_right.mpr hK] using hc

example : AreaMultiplicity (volume.restrict disk) volume id (fun _ => 1) 1 := by
  have h1 : (1 : ℂ) ∈ disk := by norm_num [disk, mem_ball]
  have hf : {z : ℂ | z ∈ disk ∧ id z = 1} = {1} := by
    ext z
    simp only [id_eq, mem_setOf_eq, mem_singleton_iff, and_iff_right_iff_imp]
    rintro rfl
    exact h1
  have h := proper_id.areaMultiplicity_of_regular_value isBounded_ball (convex_ball _ _).isPreconnected
    h1 (fun _ _ _ => by simp)
  rw [hf, ncard_singleton] at h
  simpa using h

private lemma square_regular : ∀ z ∈ disk, z ^ 2 = (1 : ℂ) → deriv (fun t : ℂ => t ^ 2) z ≠ 0 := by
  intro z _ he
  have hz : z ≠ 0 := by
    rintro rfl
    norm_num at he
  simp [hz]

private lemma square_base : {z : ℂ | z ∈ disk ∧ z ^ 2 = 1}.ncard = 2 := by
  have hf : {z : ℂ | z ∈ disk ∧ z ^ 2 = 1} = {1, -1} := by
    ext z
    simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hz
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hz.2 : z ^ 2 = (1 : ℂ) ^ 2)
    · rintro (rfl | rfl) <;> norm_num [disk, mem_ball]
  rw [hf, ncard_pair (by norm_num : (1 : ℂ) ≠ -1)]

example : AreaMultiplicity (volume.restrict disk) volume (fun z : ℂ => z ^ 2)
    (fun z => ENNReal.ofReal ‖deriv (fun t : ℂ => t ^ 2) z‖) 2 := by
  have h := properHolomorphic_sq.areaMultiplicity_of_regular_value isBounded_ball
    (convex_ball _ _).isPreconnected (by norm_num [mem_ball] : (1 : ℂ) ∈ ball 0 4) square_regular
  simpa only [square_base, Nat.cast_ofNat] using h

example : (0 : ℂ) ∈ disk ∧ deriv (fun z : ℂ => z ^ 2) 0 = 0 ∧
    {z : ℂ | z ∈ disk ∧ z ^ 2 = 0}.encard = 1 ∧
    {z : ℂ | z ∈ disk ∧ z ^ 2 = 0}.encard ≤ 2 := by
  have hf : {z : ℂ | z ∈ disk ∧ z ^ 2 = 0} = {0} := by
    ext z
    constructor
    · intro hz
      exact mem_singleton_iff.mpr (sq_eq_zero_iff.mp hz.2)
    · rintro rfl
      exact ⟨by norm_num [disk, mem_ball], by norm_num⟩
  have h := properHolomorphic_sq.fibre_bound_of_regular_value isBounded_ball
    (convex_ball _ _).isPreconnected (by norm_num [mem_ball] : (1 : ℂ) ∈ ball 0 4) square_regular 0
  exact ⟨by simp [disk], by simp, by rw [hf, encard_singleton], by
    simpa only [square_base, Nat.cast_ofNat] using h⟩

example : analyticOrderAt (𝕜 := ℂ) (fun z : ℂ => z ^ 2) 0 = 2 := by
  change analyticOrderAt ((id : ℂ → ℂ) ^ 2) 0 = 2
  simp [analyticOrderAt_pow analyticAt_id]

#print axioms MLC.Foundations.Form.ProperHolomorphic.sum_divisor_eq_of_mem
#print axioms MLC.Foundations.Form.ProperHolomorphic.fibre_bound_of_regular_value
#print axioms MLC.Foundations.Form.ProperHolomorphic.areaMultiplicity_of_regular_value
