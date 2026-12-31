import Mlc.Foundations.FQcWeightedRadial
import Mlc.Foundations.FQcAnnulusComparison

/-!
# A sharp joining-family bound from an open annular chart

The chart is only used on the open annulus. We average an almost-everywhere
bound on the infimum of lengths in the actual marked family. No measurable
selection of completed rays or joining arcs is needed.
-/

namespace MLC.Foundations.Qc

open MeasureTheory Set ENNReal Filter Metric MLC.Research

variable {r R : ℝ} {f : ℂ → ℂ} {K O : Set ℂ}

/-- Pulling back a weight multiplies its area by at most the fibre bound.
The measurable representative agrees pointwise on the chart domain, including
on planar null sets that a curve may follow. -/
lemma exists_pullback_weight_of_fibre_bound {d : ℕ} {A : Set ℂ} (hA : IsOpen A)
    (hf : DifferentiableOn ℂ f A)
    (hcard : ∀ w : ℂ, {z : ℂ | z ∈ A ∧ f z = w}.encard ≤ d) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    ∃ σ : ℂ → ℝ≥0∞, Measurable σ ∧
      EqOn σ (fun z => ρ (f z) * ENNReal.ofReal ‖deriv f z‖) A ∧
      rhoArea volume σ ≤ d * rhoArea volume ρ := by
  let F := extendByZero A f
  let J := fun z => ENNReal.ofReal ‖deriv f z‖
  have hF : Measurable F := measurable_extendByZero hA hf.continuousOn
  have hJ : Measurable J := (measurable_deriv f).norm.ennreal_ofReal
  let μ := (volume.restrict A).withDensity (fun z => J z ^ 2)
  have hmap : μ.map F ≤ (d : ℝ≥0∞) • volume := by
    have heq : F =ᵐ[μ] f := by
      have hac : μ ≪ volume.restrict A := withDensity_absolutelyContinuous _ _
      filter_upwards [hac.ae_le (ae_restrict_mem hA.measurableSet)] with z hz
      exact extendByZero_eq hz
    rw [Measure.map_congr heq]
    exact Form.areaMultiplicity_of_fibre_bound hA hf hcard
  let g := fun z => ρ (F z) * J z
  have hρF : Measurable fun z => ρ (F z) := hρ.comp hF
  refine ⟨A.indicator g, (hρF.mul hJ).indicator hA.measurableSet, ?_, ?_⟩
  · intro z hz
    rw [indicator_of_mem hz]
    simp only [g, F, extendByZero_eq hz, J]
  calc
    _ = ∫⁻ z, A.indicator (fun w => g w ^ 2) z := by
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ A <;> simp [hz]
    _ = ∫⁻ z in A, g z ^ 2 := lintegral_indicator hA.measurableSet _
    _ = ∫⁻ w, ρ w ^ 2 ∂μ.map F := by
      rw [lintegral_map (hρ.pow_const 2) hF]
      dsimp only [μ]
      rw [lintegral_withDensity_eq_lintegral_mul _ (hJ.pow_const 2) (hρF.pow_const 2)]
      exact lintegral_congr fun z => by simp only [Pi.mul_apply, g, mul_pow, mul_comm]
    _ ≤ ∫⁻ w, ρ w ^ 2 ∂((d : ℝ≥0∞) • (volume : Measure ℂ)) := lintegral_mono' hmap le_rfl
    _ = _ := by rw [lintegral_smul_measure]; rfl

/-- Pull a weight back by a univalent chart on an open set without increasing
its area. The measurable representative agrees pointwise on the chart domain,
including on planar null sets that a curve may follow. -/
lemma exists_pullback_weight {A : Set ℂ} (hA : IsOpen A)
    (hf : DifferentiableOn ℂ f A) (hi : InjOn f A) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    ∃ σ : ℂ → ℝ≥0∞, Measurable σ ∧
      EqOn σ (fun z => ρ (f z) * ENNReal.ofReal ‖deriv f z‖) A ∧
      rhoArea volume σ ≤ rhoArea volume ρ := by
  simpa only [Nat.cast_one, one_mul] using
    exists_pullback_weight_of_fibre_bound hA hf (fibre_bound_one hi) hρ

-- An a.e. version of the averaging step in ratio_radialFamily_le. Keeping
-- the target area on the right avoids dividing by a possibly zero source area.
private lemma ratio_le_of_ae_radial_bound (hr : 0 < r) (hrR : r < R)
    {σ : ℂ → ℝ≥0∞} (hσ : Measurable σ) {L B : ℝ≥0∞} (harea : rhoArea volume σ ≤ B)
    (hlen : ∀ᵐ θ ∂volume.restrict (Ioo (-Real.pi) Real.pi),
      L ≤ ∫⁻ s in Ioo r R, σ (pol (s, θ))) :
    L ^ 2 / B ≤ ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi)) := by
  let P := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * σ (pol p) ^ 2
  have hP : Measurable P := (ENNReal.measurable_ofReal.comp measurable_fst).mul
    ((hσ.comp measurable_pol).pow_const 2)
  have hpolar : (∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ s in Ioc r R, P (s, θ)) ≤ B := by
    calc
      _ ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ s in Ioi (0 : ℝ), P (s, θ) :=
        lintegral_mono fun _ => lintegral_mono_set
        (show Ioc r R ⊆ Ioi (0 : ℝ) from fun _ hs => hr.trans hs.1)
      _ = rhoArea volume σ := (lintegral_polar_rectangle P hP).symm.trans
        (lintegral_polar fun z => σ z ^ 2)
      _ ≤ B := harea
  have havg : ENNReal.ofReal (2 * Real.pi) * L ^ 2 ≤
      ENNReal.ofReal (Real.log (R / r)) * B := by
    calc
      _ = ∫⁻ _ in Ioo (-Real.pi) Real.pi, L ^ 2 := by
        rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
        congr 2
        ring
      _ ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi, (∫⁻ s in Ioc r R, P (s, θ)) *
          ENNReal.ofReal (Real.log (R / r)) := by
        apply lintegral_mono_ae
        filter_upwards [hlen] with θ hθ
        have hle : L ≤ ∫⁻ s in Ioc r R, σ (pol (s, θ)) :=
          hθ.trans (lintegral_mono_set Ioo_subset_Ioc_self)
        exact (pow_le_pow_left' hle 2).trans (radial_cs hr hrR.le (hσ.comp (measurable_pol_left θ)))
      _ = (∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ s in Ioc r R, P (s, θ)) *
          ENNReal.ofReal (Real.log (R / r)) := lintegral_mul_const' _ _ ofReal_ne_top
      _ ≤ B * ENNReal.ofReal (Real.log (R / r)) := by gcongr
      _ = _ := mul_comm _ _
  -- This one-way division lemma works also at B = 0, where havg forces L² = 0.
  apply ENNReal.div_le_of_le_mul
  have hπ : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by simp [Real.pi_pos]
  refine (ENNReal.mul_le_mul_iff_right hπ ofReal_ne_top).mp (havg.trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity)]

/-- Both endpoints of any continuous completion lie in the marked closed ring
by contact from the open interval. No endpoint value of the chart is used. -/
theorem radial_completion_image_subset {θ : ℝ} {γ : ℝ → ℂ}
    (hr : 0 < r) (hrR : r < R) (hmap : MapsTo f (openRoundAnnulus r R) (O \ K))
    (heq : EqOn γ (fun s => f (pol (s, θ))) (Ioo r R)) (hc : ContinuousOn γ (Icc r R)) :
    γ '' Icc r R ⊆ closure O \ interior K := by
  have hopen : MapsTo γ (Ioo r R) (O \ K) := by
    intro s hs
    rw [heq hs]
    apply hmap
    simpa only [openRoundAnnulus, mem_ofPred_eq, mem_Ioo, norm_pol (hr.trans hs.1).le] using hs
  have hcl : MapsTo γ (Icc r R) (closure (O \ K)) := by
    rw [← closure_Ioo hrR.ne]
    apply hopen.closure_of_continuousOn
    rwa [closure_Ioo hrR.ne]
  exact hcl.image_subset.trans fun _ hz =>
    ⟨closure_mono sdiff_subset hz,
      by simpa only [closure_compl, mem_compl_iff] using closure_mono (sdiff_subset_compl O K) hz⟩

/-- With fibre bound `d`, the sharp radial upper bound acquires a factor `d`.
Only the open annulus is used for both the fibre count and holomorphicity. -/
theorem extLength_joinFamily_openRoundAnnulus_le_of_fibre_bound {d : ℕ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (openRoundAnnulus r R)) (hdpos : 0 < d)
    (hcard : ∀ w : ℂ, {z : ℂ | z ∈ openRoundAnnulus r R ∧ f z = w}.encard ≤ d)
    (harea : volume (f '' openRoundAnnulus r R) ≠ ⊤)
    (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hmap : MapsTo f (openRoundAnnulus r R) (O \ K))
    (hends :
      (MapsRingEnd f (openRoundAnnulus r R) (closedBall 0 r) (frontier K) ∧
       MapsRingEnd f (openRoundAnnulus r R) (ball 0 R)ᶜ (frontier O)) ∨
      (MapsRingEnd f (openRoundAnnulus r R) (closedBall 0 r) (frontier O) ∧
       MapsRingEnd f (openRoundAnnulus r R) (ball 0 R)ᶜ (frontier K))) :
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) ≤
      d * ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi)) := by
  have hdis : Disjoint (frontier K) (frontier O) := by
    refine disjoint_left.mpr fun z hi ho => ?_
    exact (show z ∉ O from (hO.frontier_eq ▸ ho).2) (hKO (hK.frontier_subset hi))
  have havoid : MapsTo f (openRoundAnnulus r R) (frontier K ∪ frontier O)ᶜ := by
    intro z hz h
    rcases h with hk | ho
    · exact (hmap hz).2 (hK.frontier_subset hk)
    · exact (show f z ∉ O from (hO.frontier_eq ▸ ho).2) (hmap hz).1
  refine extLength_le fun ρ hρ _ => ?_
  have hA : IsOpen (openRoundAnnulus r R) := isOpen_Ioo.preimage continuous_norm
  obtain ⟨σ, hσ, heqσ, hareaσ⟩ := exists_pullback_weight_of_fibre_bound hA hf hcard hρ
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hdpos.ne'
  suffices h : minLength ρ (joinFamilyMeasures (closure O \ interior K)
      (frontier K) (frontier O)) ^ 2 / (d * rhoArea volume ρ) ≤
      ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi)) by
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (d : ℝ≥0∞) from bot_le)
    rw [← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hd0 (by simp)] at h'
    exact h'
  apply ratio_le_of_ae_radial_bound hr hrR hσ hareaσ
  have compare {E F : Set ℂ}
      (hin : MapsRingEnd f (openRoundAnnulus r R) (closedBall 0 r) E)
      (hout : MapsRingEnd f (openRoundAnnulus r R) (ball 0 R)ᶜ F)
      (ha : MapsTo f (openRoundAnnulus r R) (E ∪ F)ᶜ) (hd : Disjoint E F) :
      ∀ᵐ θ ∂volume.restrict (Ioo (-Real.pi) Real.pi),
        minLength ρ (joinFamilyMeasures (closure O \ interior K) E F) ≤
          ∫⁻ s in Ioo r R, σ (pol (s, θ)) := by
    filter_upwards [ae_weighted_radial_joining_arc_of_fibre_bound hr hrR hf hcard harea
      hin hout ha hd hρ]
      with θ hθ
    obtain ⟨γ, heq, hc, _, δ, hδ, hrδ, _, _, _, hlen⟩ := hθ
    have hsub := radial_completion_image_subset hr hrR hmap heq hc
    have hmem : curveMeasure δ ∈ joinFamilyMeasures (closure O \ interior K) E F :=
      ⟨δ, ⟨⟨hδ.1, hδ.2.1.trans hsub, hδ.2.2⟩, hrδ⟩, rfl⟩
    refine ((minLength_le_rhoLength hmem).trans hlen).trans_eq ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => (heqσ ?_).symm
    simpa only [openRoundAnnulus, mem_ofPred_eq, mem_Ioo, norm_pol (hr.trans hs.1).le] using hs
  rcases hends with ⟨hin, hout⟩ | ⟨hin, hout⟩
  · exact compare hin hout havoid hdis
  · simpa only [joinFamilyMeasures, joinFamily_comm _ (frontier O) (frontier K)] using
      compare hin hout (by rwa [union_comm]) hdis.symm

/-- A finite-area univalent chart of the open annulus gives the sharp upper
bound on the extremal length of the full marked joining family. Either
correspondence of the ends is allowed. -/
theorem extLength_joinFamily_openRoundAnnulus_le (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (openRoundAnnulus r R)) (hi : InjOn f (openRoundAnnulus r R))
    (harea : volume (f '' openRoundAnnulus r R) ≠ ⊤)
    (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hmap : MapsTo f (openRoundAnnulus r R) (O \ K))
    (hends :
      (MapsRingEnd f (openRoundAnnulus r R) (closedBall 0 r) (frontier K) ∧
       MapsRingEnd f (openRoundAnnulus r R) (ball 0 R)ᶜ (frontier O)) ∨
      (MapsRingEnd f (openRoundAnnulus r R) (closedBall 0 r) (frontier O) ∧
       MapsRingEnd f (openRoundAnnulus r R) (ball 0 R)ᶜ (frontier K))) :
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) ≤
      ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi)) := by
  simpa only [Nat.cast_one, one_mul] using
    extLength_joinFamily_openRoundAnnulus_le_of_fibre_bound hr hrR hf Nat.one_pos
      (fibre_bound_one hi) harea hK hO hKO hmap hends

end MLC.Foundations.Qc
