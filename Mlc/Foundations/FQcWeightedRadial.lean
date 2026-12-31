import Mlc.Foundations.FQcRadialCrossing

/-!
# Weighted lengths on completed radial traces

Both endpoint images are null for one-dimensional Hausdorff measure. On the open
radial interval we use a measurable representative of the chart to push forward
the speed measure. Values of the chart outside the annulus play no role.
-/

namespace MLC.Foundations.Qc

open MeasureTheory Set ENNReal Filter Metric Topology MLC.Research

variable {r R : ℝ} {f : ℂ → ℂ}

private lemma rhoLength_le_of_radial_trace {θ : ℝ} {γ δ : ℝ → ℂ}
    (hr : 0 < r) (hrR : r < R) (hf : DifferentiableOn ℂ f (openRoundAnnulus r R))
    (heq : EqOn γ (fun s => f (pol (s, θ))) (Ioo r R))
    (hsub : trace δ ⊆ γ '' Icc r R) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    rhoLength ρ (curveMeasure δ) ≤
      ∫⁻ s in Ioo r R, ρ (f (pol (s, θ))) * ENNReal.ofReal ‖deriv f (pol (s, θ))‖ := by
  have hA : IsOpen (openRoundAnnulus r R) := isOpen_Ioo.preimage continuous_norm
  have hmem : MapsTo (fun s : ℝ => pol (s, θ)) (Ioo r R) (openRoundAnnulus r R) := by
    intro s hs
    simpa only [openRoundAnnulus, mem_ofPred_eq, mem_Ioo, norm_pol (hr.trans hs.1).le] using hs
  let c := fun s : ℝ => extendByZero (openRoundAnnulus r R) f (pol (s, θ))
  have hm : Measurable c :=
    (measurable_extendByZero hA hf.continuousOn).comp (measurable_pol_left θ)
  have hc : EqOn c (fun s => f (pol (s, θ))) (Ioo r R) :=
    fun _ hs => extendByZero_eq (hmem hs)
  have htrace : μH[1].restrict (γ '' Icc r R) = μH[1].restrict (c '' Ioo r R) := by
    have := Measure.nullSingletonClass_hausdorff ℂ (zero_lt_one : (0 : ℝ) < 1)
    apply Measure.restrict_congr_set
    rw [← insert_left_Ioc hrR.le, ← insert_right_Ioo hrR, image_insert_eq, image_insert_eq,
      heq.image_eq, hc.image_eq]
    exact (insert_ae_eq_self _ _).trans (insert_ae_eq_self _ _)
  let u : ℂ := Real.cos θ + Real.sin θ * Complex.I
  have hu : ‖u‖ = 1 := by simp [u]
  have hpol : ContDiff ℝ 1 (fun s : ℝ => pol (s, θ)) := by
    change ContDiff ℝ 1 (fun s : ℝ => (s : ℂ) * u)
    exact Complex.ofRealCLM.contDiff.mul (contDiff_const (c := u))
  have hC : ContDiffOn ℝ 1 c (Ioo r R) :=
    (((hf.contDiffOn hA).restrict_scalars ℝ).comp hpol.contDiffOn hmem).congr fun _ hs => hc hs
  have hbound := restrict_image_le_map_withDensity isOpen_Ioo hC hm measurableSet_Ioo
    (Subset.rfl) (by rw [hausdorffMeasure_real, Real.volume_Ioo]; exact ofReal_ne_top)
  simp only [hausdorffMeasure_real, ← norm_deriv_eq_norm_fderiv] at hbound
  have hle : curveMeasure δ ≤ μH[1].restrict (c '' Ioo r R) := by
    rw [← htrace]
    exact Measure.restrict_mono_set _ hsub
  refine (rhoLength_mono (hle.trans hbound) ρ).trans_eq ?_
  have hρc : Measurable fun s => ρ (c s) := hρ.comp hm
  rw [rhoLength, lintegral_map hρ hm,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_deriv c).norm.ennreal_ofReal hρc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hd : HasDerivAt c (deriv f (pol (s, θ)) * u) s := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hc.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs))
    have hlin : HasDerivAt (fun z : ℂ => z * u) u (s : ℂ) := by
      simpa using (hasDerivAt_id (s : ℂ)).mul_const u
    have hdf := (hf.differentiableAt (hA.mem_nhds (hmem hs))).hasDerivAt
    exact (hdf.comp (s : ℂ) hlin).comp_ofReal
  change ENNReal.ofReal ‖deriv c s‖ * ρ (c s) = _
  rw [hd.deriv, norm_mul, hu, mul_one, hc hs, mul_comm]

/-- Almost every completed radial trace contains a simple rectifiable marked arc
whose weighted length is bounded by the open-ray integral. The weight may be
infinite at individual points and its area need not be positive or finite. -/
theorem ae_weighted_radial_joining_arc_of_fibre_bound {d : ℕ} {E F : Set ℂ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (openRoundAnnulus r R))
    (hcard : ∀ w : ℂ, {z : ℂ | z ∈ openRoundAnnulus r R ∧ f z = w}.encard ≤ d)
    (harea : volume (f '' openRoundAnnulus r R) ≠ ⊤)
    (hin : MapsRingEnd f (openRoundAnnulus r R) (closedBall 0 r) E)
    (hout : MapsRingEnd f (openRoundAnnulus r R) (ball 0 R)ᶜ F)
    (hmap : MapsTo f (openRoundAnnulus r R) (E ∪ F)ᶜ) (hEF : Disjoint E F)
    {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    ∀ᵐ θ ∂volume.restrict (Ioo (-Real.pi) Real.pi),
      ∃ γ : ℝ → ℂ, EqOn γ (fun s => f (pol (s, θ))) (Ioo r R) ∧
        ContinuousOn γ (Icc r R) ∧ μH[1] (γ '' Icc r R) ≠ ⊤ ∧
        ∃ δ ∈ joinFamily (γ '' Icc r R) E F, IsRectifiable δ ∧ InjOn δ (Icc 0 1) ∧
          δ 0 = γ r ∧ δ 1 = γ R ∧ rhoLength ρ (curveMeasure δ) ≤
            ∫⁻ s in Ioo r R, ρ (f (pol (s, θ))) * ENNReal.ofReal ‖deriv f (pol (s, θ))‖ := by
  filter_upwards [ae_radial_continuous_completion_of_fibre_bound hr hrR hf hcard harea]
    with θ hθ
  obtain ⟨γ, heq, hc, hfin⟩ := hθ
  obtain ⟨δ, hδ, hrect, hinj, h₀, h₁⟩ :=
    exists_joining_arc_of_radial_completion hr hrR heq hc hfin hin hout hmap hEF
  exact ⟨γ, heq, hc, hfin, δ, hδ, hrect, hinj, h₀, h₁,
    rhoLength_le_of_radial_trace hr hrR hf heq hδ.2.1 hρ⟩

/-- The univalent case of weighted radial completion. -/
theorem ae_weighted_radial_joining_arc {E F : Set ℂ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (openRoundAnnulus r R)) (hi : InjOn f (openRoundAnnulus r R))
    (harea : volume (f '' openRoundAnnulus r R) ≠ ⊤)
    (hin : MapsRingEnd f (openRoundAnnulus r R) (closedBall 0 r) E)
    (hout : MapsRingEnd f (openRoundAnnulus r R) (ball 0 R)ᶜ F)
    (hmap : MapsTo f (openRoundAnnulus r R) (E ∪ F)ᶜ) (hEF : Disjoint E F)
    {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    ∀ᵐ θ ∂volume.restrict (Ioo (-Real.pi) Real.pi),
      ∃ γ : ℝ → ℂ, EqOn γ (fun s => f (pol (s, θ))) (Ioo r R) ∧
        ContinuousOn γ (Icc r R) ∧ μH[1] (γ '' Icc r R) ≠ ⊤ ∧
        ∃ δ ∈ joinFamily (γ '' Icc r R) E F, IsRectifiable δ ∧ InjOn δ (Icc 0 1) ∧
          δ 0 = γ r ∧ δ 1 = γ R ∧ rhoLength ρ (curveMeasure δ) ≤
            ∫⁻ s in Ioo r R, ρ (f (pol (s, θ))) * ENNReal.ofReal ‖deriv f (pol (s, θ))‖ :=
  ae_weighted_radial_joining_arc_of_fibre_bound hr hrR hf (fibre_bound_one hi) harea hin hout hmap hEF hρ

end MLC.Foundations.Qc
