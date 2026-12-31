import Mlc.Foundations.FFormArea
import Mlc.Foundations.FQcOpenAnnulus
import Mlc.Foundations.FQcSubarc
import Mlc.Research.AnnulusModulus
import Mathlib.Analysis.Complex.RealDeriv

/-! # Finite-length radial crossings of an open annulus -/

namespace MLC.Foundations.Qc

open MeasureTheory Set ENNReal Filter Metric Topology MLC.Research
open scoped Interval

noncomputable section

/-- A univalent chart has multiplicity at most one, including off its image. -/
lemma fibre_bound_one {A : Set ℂ} {f : ℂ → ℂ} (hi : InjOn f A) (w : ℂ) :
    {z : ℂ | z ∈ A ∧ f z = w}.encard ≤ (1 : ℕ) := by
  apply encard_le_one_iff.mpr
  intro z v hz hv
  exact hi hz.1 hv.1 (hz.2.trans hv.2.symm)

private lemma energy_le_image_area_mul {d : ℕ} {A : Set ℂ} (hA : IsOpen A) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f A)
    (hcard : ∀ w : ℂ, {z : ℂ | z ∈ A ∧ f z = w}.encard ≤ d) :
    ∫⁻ z in A, ENNReal.ofReal ‖deriv f z‖ ^ 2 ≤ d * volume (f '' A) := by
  let μ := (volume.restrict A).withDensity (fun z => ENNReal.ofReal ‖deriv f z‖ ^ 2)
  have hm : AEMeasurable f μ := (hf.continuousOn.aemeasurable hA.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)
  have hmap : μ.map f ≤ (d : ℝ≥0∞) • volume :=
    Form.areaMultiplicity_of_fibre_bound hA hf hcard
  let V := toMeasurable volume (f '' A)
  calc
    _ = μ A := by simp [μ, withDensity_apply _ hA.measurableSet,
        Measure.restrict_restrict hA.measurableSet]
    _ ≤ μ (f ⁻¹' V) := measure_mono (fun z hz => subset_toMeasurable volume _
      (mem_image_of_mem f hz))
    _ = μ.map f V := (Measure.map_apply_of_aemeasurable hm (measurableSet_toMeasurable _ _)).symm
    _ ≤ ((d : ℝ≥0∞) • (volume : Measure ℂ)) V := hmap _
    _ = _ := by simp only [smul_apply, smul_eq_mul, V, measure_toMeasurable]

variable {r R : ℝ} {f : ℂ → ℂ}

/-- The open round annulus with inner radius `r` and outer radius `R`. -/
def openRoundAnnulus (r R : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < R}

/-- With bounded fibres, finite image area still gives integrable radial speed. -/
theorem ae_radial_deriv_lintegral_lt_top_of_fibre_bound {d : ℕ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (openRoundAnnulus r R))
    (hcard : ∀ w : ℂ, {z : ℂ | z ∈ openRoundAnnulus r R ∧ f z = w}.encard ≤ d)
    (harea : volume (f '' openRoundAnnulus r R) ≠ ⊤) :
    ∀ᵐ θ ∂volume.restrict (Ioo (-Real.pi) Real.pi),
      (∫⁻ s in Ioo r R, ENNReal.ofReal ‖deriv f (pol (s, θ))‖) < ⊤ := by
  classical
  have hA : IsOpen (openRoundAnnulus r R) := isOpen_Ioo.preimage continuous_norm
  let ρ := (openRoundAnnulus r R).indicator (fun z => ENNReal.ofReal ‖deriv f z‖)
  have hρ : Measurable ρ := (measurable_deriv f).norm.ennreal_ofReal.indicator hA.measurableSet
  have henergy : (∫⁻ z, ρ z ^ 2) ≤ d * volume (f '' openRoundAnnulus r R) := by
    calc
      _ = ∫⁻ z, (openRoundAnnulus r R).indicator (fun w => ENNReal.ofReal ‖deriv f w‖ ^ 2) z :=
        lintegral_congr fun z => by
          by_cases hz : z ∈ openRoundAnnulus r R <;> simp [ρ, hz]
      _ = _ := lintegral_indicator hA.measurableSet _
      _ ≤ _ := energy_le_image_area_mul hA hf hcard
  let F := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * ρ (pol p) ^ 2
  have hF : Measurable F := (ENNReal.measurable_ofReal.comp measurable_fst).mul
    ((hρ.comp measurable_pol).pow_const 2)
  have hpolar : (∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ s in Ioc r R, F (s, θ)) ≤
      d * volume (f '' openRoundAnnulus r R) := calc
    _ ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ s in Ioi (0 : ℝ), F (s, θ) :=
      lintegral_mono fun _ => lintegral_mono_set
        (show Ioc r R ⊆ Ioi (0 : ℝ) from fun _ hs => hr.trans hs.1)
    _ = ∫⁻ z, ρ z ^ 2 := (lintegral_polar_rectangle F hF).symm.trans
      (lintegral_polar fun z => ρ z ^ 2)
    _ ≤ _ := henergy
  filter_upwards [ae_lt_top (hF.lintegral_prod_left' (μ := volume.restrict (Ioc r R)))
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) harea) hpolar)] with θ hθ
  have hcs := radial_cs hr hrR.le (hρ.comp (measurable_pol_left θ))
  have hsq := hcs.trans_lt (ENNReal.mul_lt_top hθ ofReal_lt_top)
  have hlen : (∫⁻ s in Ioc r R, ρ (pol (s, θ))) < ⊤ := by
    by_contra! h
    simp [top_unique h] at hsq
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_)
    ((lintegral_mono_set Ioo_subset_Ioc_self).trans_lt hlen)
  have hz : pol (s, θ) ∈ openRoundAnnulus r R := by
    simpa only [openRoundAnnulus, mem_ofPred_eq, mem_Ioo, norm_pol (hr.trans hs.1).le] using hs
  simp [ρ, hz]

/-- Finite image area gives an integrable complex derivative along almost every open ray. -/
theorem ae_radial_deriv_lintegral_lt_top (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (openRoundAnnulus r R)) (hi : InjOn f (openRoundAnnulus r R))
    (harea : volume (f '' openRoundAnnulus r R) ≠ ⊤) :
    ∀ᵐ θ ∂volume.restrict (Ioo (-Real.pi) Real.pi),
      (∫⁻ s in Ioo r R, ENNReal.ofReal ‖deriv f (pol (s, θ))‖) < ⊤ := by
  exact ae_radial_deriv_lintegral_lt_top_of_fibre_bound hr hrR hf (fibre_bound_one hi) harea

/-- On each ray with finite speed integral, the primitive of the radial velocity
completes the curve across both endpoints. -/
private lemma radial_completion_of_lintegral_lt_top (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (openRoundAnnulus r R)) (θ : ℝ)
    (hlen : (∫⁻ s in Ioo r R, ENNReal.ofReal ‖deriv f (pol (s, θ))‖) < ⊤) :
    ∃ γ : ℝ → ℂ, EqOn γ (fun s => f (pol (s, θ))) (Ioo r R) ∧
      ContinuousOn γ (Icc r R) ∧ μH[1] (γ '' Icc r R) ≠ ⊤ := by
  let u : ℂ := Real.cos θ + Real.sin θ * Complex.I
  let c := fun s : ℝ => f (pol (s, θ))
  let v := fun s : ℝ => deriv f (pol (s, θ)) * u
  have hu : ‖u‖ = 1 := by simp [u]
  have hA : IsOpen (openRoundAnnulus r R) := isOpen_Ioo.preimage continuous_norm
  have hmem : MapsTo (fun s : ℝ => pol (s, θ)) (Ioo r R) (openRoundAnnulus r R) := by
    intro s hs
    simpa only [openRoundAnnulus, mem_ofPred_eq, mem_Ioo, norm_pol (hr.trans hs.1).le] using hs
  have hv (s) (hs : s ∈ Ioo r R) : HasDerivAt c (v s) s := by
    have hlin : HasDerivAt (fun z : ℂ => z * u) u (s : ℂ) := by
      simpa using (hasDerivAt_id (s : ℂ)).mul_const u
    have hd := (hf.differentiableAt (hA.mem_nhds (hmem hs))).hasDerivAt
    exact (hd.comp (s : ℂ) hlin).comp_ofReal
  have hvint : IntegrableOn v (Ioo r R) := by
    have hm : Measurable v := ((measurable_deriv f).comp (measurable_pol_left θ)).mul measurable_const
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    simpa only [v, norm_mul, hu, mul_one] using hlen
  obtain ⟨m, hm⟩ := exists_between hrR
  have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hrR.le).2 hvint
  have hm' : m ∈ uIcc r R := Icc_subset_uIcc ⟨hm.1.le, hm.2.le⟩
  let γ := fun s => c m + ∫ t in m..s, v t
  have heq : EqOn γ c (Ioo r R) := by
    intro s hs
    have hsub := ordConnected_Ioo.uIcc_subset (show m ∈ Ioo r R from hm) hs
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hv t (hsub ht))
      (hI.mono_set (uIcc_subset_uIcc hm' (Icc_subset_uIcc (Ioo_subset_Icc_self hs))))
    simp [γ, hFTC]
  have hc : ContinuousOn γ (Icc r R) := by
    exact (continuousOn_const.add
      (intervalIntegral.continuousOn_primitive_interval' hI hm')).mono Icc_subset_uIcc
  have hpol : ContDiff ℝ 1 (fun s : ℝ => pol (s, θ)) := by
    change ContDiff ℝ 1 (fun s : ℝ => (s : ℂ) * u)
    exact Complex.ofRealCLM.contDiff.mul (contDiff_const (c := u))
  have hC : ContDiffOn ℝ 1 c (Ioo r R) :=
    ((hf.contDiffOn hA).restrict_scalars ℝ).comp hpol.contDiffOn hmem
  have htrace := hausdorffMeasure_image_le_lintegral isOpen_Ioo hC measurableSet_Ioo
    (Subset.rfl) (by rw [hausdorffMeasure_real, Real.volume_Ioo]; exact ofReal_ne_top)
  rw [hausdorffMeasure_real] at htrace
  have hopen : μH[1] (c '' Ioo r R) < ⊤ := htrace.trans_lt (lt_of_eq_of_lt
    (setLIntegral_congr_fun measurableSet_Ioo fun s hs => by
      simp only [← norm_deriv_eq_norm_fderiv, (hv s hs).deriv, v, norm_mul, hu, mul_one]) hlen)
  refine ⟨γ, heq, hc, ?_⟩
  have := Measure.nullSingletonClass_hausdorff ℂ (zero_lt_one : (0 : ℝ) < 1)
  rw [← insert_left_Ioc hrR.le, ← insert_right_Ioo hrR, image_insert_eq, image_insert_eq,
    measure_congr (insert_ae_eq_self _ _), measure_congr (insert_ae_eq_self _ _), heq.image_eq]
  exact hopen.ne

/-- Finite-area maps with bounded fibres admit continuous rectifiable radial
completions almost everywhere. No boundary values are required. -/
theorem ae_radial_continuous_completion_of_fibre_bound {d : ℕ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (openRoundAnnulus r R))
    (hcard : ∀ w : ℂ, {z : ℂ | z ∈ openRoundAnnulus r R ∧ f z = w}.encard ≤ d)
    (harea : volume (f '' openRoundAnnulus r R) ≠ ⊤) :
    ∀ᵐ θ ∂volume.restrict (Ioo (-Real.pi) Real.pi),
      ∃ γ : ℝ → ℂ, EqOn γ (fun s => f (pol (s, θ))) (Ioo r R) ∧
        ContinuousOn γ (Icc r R) ∧ μH[1] (γ '' Icc r R) ≠ ⊤ := by
  filter_upwards [ae_radial_deriv_lintegral_lt_top_of_fibre_bound hr hrR hf hcard harea] with θ hθ
  exact radial_completion_of_lintegral_lt_top hr hrR hf θ hθ

/-- Almost every radial image of a finite-area univalent annulus has a continuous
completion on the closed radial interval with finite one-dimensional Hausdorff measure. -/
theorem ae_radial_continuous_completion (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (openRoundAnnulus r R)) (hi : InjOn f (openRoundAnnulus r R))
    (harea : volume (f '' openRoundAnnulus r R) ≠ ⊤) :
    ∀ᵐ θ ∂volume.restrict (Ioo (-Real.pi) Real.pi),
      ∃ γ : ℝ → ℂ, EqOn γ (fun s => f (pol (s, θ))) (Ioo r R) ∧
        ContinuousOn γ (Icc r R) ∧ μH[1] (γ '' Icc r R) ≠ ⊤ := by
  exact ae_radial_continuous_completion_of_fibre_bound hr hrR hf (fibre_bound_one hi) harea

/-- Marked ends turn a completed ray into a rectifiable arc in its trace. The order of
the target marks is the order prescribed by the two end identifications. -/
theorem exists_joining_arc_of_radial_completion {θ : ℝ} {γ : ℝ → ℂ} {E F : Set ℂ}
    (hr : 0 < r) (hrR : r < R)
    (heq : EqOn γ (fun s => f (pol (s, θ))) (Ioo r R)) (hc : ContinuousOn γ (Icc r R))
    (hfin : μH[1] (γ '' Icc r R) ≠ ⊤)
    (hin : MapsRingEnd f (openRoundAnnulus r R) (closedBall 0 r) E)
    (hout : MapsRingEnd f (openRoundAnnulus r R) (ball 0 R)ᶜ F)
    (hmap : MapsTo f (openRoundAnnulus r R) (E ∪ F)ᶜ) (hEF : Disjoint E F) :
    ∃ δ ∈ joinFamily (γ '' Icc r R) E F, IsRectifiable δ ∧ InjOn δ (Icc 0 1) ∧
      δ 0 = γ r ∧ δ 1 = γ R := by
  let p := fun s : ℝ => pol (s, θ)
  have hp : Continuous p := continuous_pol.comp (continuous_id.prodMk continuous_const)
  have hmark {a : ℝ} (ha : a ∈ Icc r R) {S T : Set ℂ} (hS : p a ∈ S)
      (hT : T ⊆ E ∪ F) (hends : MapsRingEnd f (openRoundAnnulus r R) S T) : γ a ∈ T := by
    obtain ⟨s, hs, hsa⟩ := mem_closure_iff_seq_limit.mp (closure_Ioo hrR.ne ▸ ha :
      a ∈ closure (Ioo r R))
    let B := range (p ∘ s)
    have hB : B ⊆ openRoundAnnulus r R := by
      rintro _ ⟨n, rfl⟩
      simpa only [Function.comp_apply, p, openRoundAnnulus, mem_ofPred_eq, mem_Ioo,
        norm_pol (hr.trans (hs n).1).le] using hs n
    have hcl : p a ∈ closure B := mem_closure_of_tendsto ((hp.tendsto a).comp hsa)
      (.of_forall (fun n => mem_range_self n))
    obtain ⟨y, hy, hyT⟩ := (hends B hB).mp ⟨p a, hcl, hS⟩
    have hγs := (hc a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hsa, .of_forall (fun n => Ioo_subset_Icc_self (hs n))⟩)
    have him : f '' B = range (γ ∘ s) := by
      rw [← range_comp]
      exact congrArg range (funext fun n => (heq (hs n)).symm)
    have hscl := closure_minimal (subset_insert (γ a) (range (γ ∘ s)))
      hγs.isCompact_insert_range.isClosed
    rw [him] at hy
    rcases hscl hy with he | ⟨n, rfl⟩
    · exact he ▸ hyT
    · change γ (s n) ∈ T at hyT
      rw [heq (hs n)] at hyT
      exact False.elim (hmap (hB (mem_range_self n)) (hT hyT))
  have hin' : γ r ∈ E := hmark (left_mem_Icc.mpr hrR.le)
    (by simp [p, mem_closedBall, dist_zero_right, norm_pol hr.le]) subset_union_left hin
  have hout' : γ R ∈ F := hmark (right_mem_Icc.mpr hrR.le)
    (by simp [p, mem_ball, dist_zero_right, norm_pol (hr.trans hrR).le]) subset_union_right hout
  let l := AffineMap.lineMap r R (k := ℝ)
  have hl : l '' Icc 0 1 = Icc r R :=
    (segment_eq_image_lineMap ℝ r R).symm.trans (segment_eq_Icc hrR.le)
  have htrace : trace (γ ∘ l) = γ '' Icc r R := by rw [trace, image_comp, hl]
  have hcont : ContinuousOn (γ ∘ l) (Icc 0 1) := hc.comp AffineMap.lineMap_continuous.continuousOn
    (mapsTo_iff_image_subset.mpr hl.subset)
  have hne : γ r ≠ γ R := fun h => disjoint_left.mp hEF hin' (h.symm ▸ hout')
  obtain ⟨δ, hδ, hi, h₀, h₁, hsub⟩ := exists_rectifiable_simple_subarc hcont (htrace ▸ hfin)
    (htrace ▸ mem_image_of_mem γ (left_mem_Icc.mpr hrR.le))
    (htrace ▸ mem_image_of_mem γ (right_mem_Icc.mpr hrR.le))
    hne
  refine ⟨δ, ⟨hδ.1, htrace ▸ hsub, ⟨δ 0, ⟨0, by simp, rfl⟩, h₀ ▸ hin'⟩,
    ⟨δ 1, ⟨1, by simp, rfl⟩, h₁ ▸ hout'⟩⟩, hδ, hi, h₀, h₁⟩

end

end MLC.Foundations.Qc
