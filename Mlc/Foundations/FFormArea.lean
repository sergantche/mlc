import Mlc.Research.AreaMultiplicity.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Area multiplicity from the number of distinct preimages

For the area estimate in R236, a uniform bound on the fibres in an open source
suffices. No properness or regularity outside the source is needed.
-/

namespace MLC.Foundations.Form

open Filter MeasureTheory Set Topology MLC.Research
open scoped ENNReal

/-- Disjoint Borel pieces of injectivity covering all regular points in the open set.
The cover may also contain critical points. -/
private lemma exists_injective_pieces {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    ∃ S : ℕ → Set ℂ, (∀ i, MeasurableSet (S i) ∧ S i ⊆ U ∧ InjOn f (S i)) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      ∀ z ∈ U, deriv f z ≠ 0 → z ∈ ⋃ i, S i := by
  classical
  let good := {s ∈ TopologicalSpace.countableBasis ℂ | s ⊆ U ∧ InjOn f s}
  have hc : good.Countable := (TopologicalSpace.countable_countableBasis ℂ).mono
    fun _ hs => hs.1
  obtain ⟨B, hB⟩ := (hc.insert ∅).exists_eq_range (insert_nonempty ∅ good)
  have hBprop (i) : IsOpen (B i) ∧ B i ⊆ U ∧ InjOn f (B i) := by
    have hi : B i ∈ insert ∅ good := hB ▸ mem_range_self i
    rcases hi with he | hg
    · simp [he]
    · exact ⟨TopologicalSpace.isOpen_of_mem_countableBasis hg.1, hg.2⟩
  refine ⟨disjointed B, fun i => ⟨MeasurableSet.disjointed
    (fun j => (hBprop j).1.measurableSet) i,
    (disjointed_le B i).trans (hBprop i).2.1, (hBprop i).2.2.mono (disjointed_le B i)⟩,
    disjoint_disjointed B, ?_⟩
  intro z hz hreg
  have hl := (hf.analyticOnNhd hU z hz).hasStrictDerivAt.eventually_left_inverse hreg
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp hl
  obtain ⟨s, hs, hzs, hsUV⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open
    (show z ∈ U ∩ V from ⟨hz, hzV⟩) (hU.inter hVo)
  have hsg : s ∈ good := ⟨hs, hsUV.trans inter_subset_left, fun x hx y hy he =>
    (hV (hsUV hx).2).symm.trans ((congrArg _ he).trans (hV (hsUV hy).2))⟩
  obtain ⟨i, rfl⟩ := hB ▸ (mem_insert_of_mem ∅ hsg)
  rw [iUnion_disjointed]
  exact mem_iUnion.2 ⟨i, hzs⟩

/-- The holomorphic area formula with bounded multiplicity (R236). Only distinct
preimages in `U` are counted. The derivative vanishes on the omitted critical points. -/
theorem areaMultiplicity_of_fibre_bound {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {d : ℕ}
    (hcard : ∀ w : ℂ, {z : ℂ | z ∈ U ∧ f z = w}.encard ≤ d) :
    AreaMultiplicity (volume.restrict U) volume f (fun z => ENNReal.ofReal ‖deriv f z‖) d := by
  classical
  obtain ⟨S, hS, hdisj, hcover⟩ := exists_injective_pieces hU hf
  let J := fun z => ENNReal.ofReal ‖deriv f z‖ ^ 2
  have hm := MeasurableSet.iUnion fun i => (hS i).1
  have hsub : (⋃ i, S i) ⊆ U := iUnion_subset fun i => (hS i).2.1
  -- Removing points outside the cover preserves the weighted source measure.
  have hsource : (volume.restrict U).withDensity J =
      Measure.sum (fun i => (volume.restrict (S i)).withDensity J) := by
    rw [← withDensity_sum, ← Measure.restrict_iUnion hdisj (fun i => (hS i).1),
      ← withDensity_indicator hU.measurableSet, ← withDensity_indicator hm]
    congr 1
    funext z
    by_cases hz : z ∈ ⋃ i, S i
    · simp [hz, hsub hz]
    · by_cases hzu : z ∈ U
      · have hcrit : deriv f z = 0 := Classical.byContradiction fun h => hz (hcover z hzu h)
        simp [hz, hzu, J, hcrit]
      · simp [hz, hzu]
  have hdiff (i) (z) (hz : z ∈ S i) :
      HasFDerivWithinAt f (mulCLM (deriv f z)) (S i) z := by
    have hzU := hU.mem_nhds ((hS i).2.1 hz)
    exact (hf.differentiableAt hzU).hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt.restrictScalars ℝ
  have hpiece (i) : ((volume.restrict (S i)).withDensity J).map f =
      volume.restrict (f '' S i) := by
    simpa only [J, det_mulCLM, abs_sq,
      ENNReal.ofReal_pow (norm_nonneg _)] using
      map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure ℂ)
        (hS i).1.nullMeasurableSet (hdiff i) (hS i).2.2
  -- Each image containing w supplies a distinct point of its fibre.
  have hover (w : ℂ) : {i | w ∈ f '' S i}.encard ≤ d := by
    let pre (i : ℕ) := Function.invFunOn f (S i) w
    have hpre (i) (hi : w ∈ f '' S i) : pre i ∈ S i ∧ f (pre i) = w :=
      ⟨Function.invFunOn_mem hi, Function.invFunOn_eq hi⟩
    refine (encard_le_encard_of_injOn (f := pre) (t := {z | z ∈ U ∧ f z = w})
      (fun i hi => ⟨(hS i).2.1 (hpre i hi).1, (hpre i hi).2⟩) ?_).trans (hcard w)
    intro i hi j hj he
    by_contra hij
    exact (Set.disjoint_left.1 (hdisj hij)) (hpre i hi).1 (he ▸ (hpre j hj).1)
  have hmeas : AEMeasurable f ((volume.restrict U).withDensity J) :=
    (hf.continuousOn.aemeasurable hU.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ J)
  change ((volume.restrict U).withDensity J).map f ≤ (d : ℝ≥0∞) • volume
  rw [hsource] at hmeas ⊢
  rw [Measure.map_sum hmeas]
  simp_rw [hpiece]
  have h := Measure.sum_restrict_le (μ := (volume : Measure ℂ))
    (fun i => measurable_image_of_fderivWithin (hS i).1 (hdiff i) (hS i).2.2) hover
  exact h.trans (by
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
    exact Measure.le_iff'.2 fun t => by
      simpa only [Measure.smul_apply, smul_eq_mul] using
        mul_le_mul_right (Measure.le_iff'.1 Measure.restrict_le_self t) (d : ℝ≥0∞))

end MLC.Foundations.Form
