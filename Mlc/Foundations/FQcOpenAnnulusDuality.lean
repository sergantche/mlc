import Mlc.Foundations.FQcOpenAnnulusEnds

/-!
# Joining length and separating loop width on an open annular chart

A joining trace meets the image of every intermediate circle. Consequently
the logarithm of the inverse radius covers the entire open interval between
the two log radii on the part of the trace inside the open ring. Its derivative
is bounded by the pullback of the round annulus metric. This gives the lower
bound even if a joining curve spends positive length on the frontiers.
-/

namespace MLC.Foundations.Qc

open MeasureTheory Set Metric ENNReal MLC.Research

variable {r R : ℝ} {K O : Set ℂ} {f g : ℂ → ℂ} {γ : ℝ → ℂ}

-- The marked points need not be the endpoints, or occur in parameter order.
private lemma trace_hits_separator {G : Set ℂ} {q : ℝ → ℂ}
    (hk : IsClosed K) (ho : IsOpen O) (hs : Separates q K O)
    (hγ : γ ∈ joinFamily G (frontier K) (frontier O)) :
    ∃ t, q t ∈ trace γ := by
  obtain ⟨_, ⟨a, ha, rfl⟩, hka⟩ := hγ.2.2.1
  obtain ⟨_, ⟨b, hb, rfl⟩, hob⟩ := hγ.2.2.2
  let l := AffineMap.lineMap a b (k := ℝ)
  have hl : MapsTo l (Icc 0 1) (Icc 0 1) :=
    fun _ ht => (convex_Icc _ _).lineMap_mem ha hb ht
  have hc : Continuous l := by simp only [l]; fun_prop
  obtain ⟨u, hu, t, ht⟩ := hs _ (hk.frontier_subset hka) _ (ho.frontier_eq ▸ hob).2
    0 1 (γ ∘ l) zero_le_one (hγ.1.1.comp hc.continuousOn hl)
    (by simp [l]) (by simp [l])
  exact ⟨t, l u, hl hu, ht⟩

-- Only interior circles are used. The markings may be exchanged by the chart.
private lemma separates_image_circle (hr : 0 < r) (hk : IsClosed K) (ho : IsOpen O)
    (hko : K ⊆ O) (hg : ContinuousOn g (O \ K)) (hfg : RightInvOn g f (O \ K))
    (hends :
      (MapsRingEnd g (O \ K) K (closedBall 0 r) ∧ MapsRingEnd g (O \ K) Oᶜ (ball 0 R)ᶜ) ∨
      (MapsRingEnd g (O \ K) K (ball 0 R)ᶜ ∧ MapsRingEnd g (O \ K) Oᶜ (closedBall 0 r)))
    {s : ℝ} (hs : s ∈ Ioo r R) : Separates (f ∘ circleLoop s) K O := by
  have sep : Separates (circleLoop s) (closedBall 0 r) (ball 0 R) := by
    have h := separates_circle (c := (0 : ℂ)) (s := s)
      (K := closedBall 0 r) (O := ball 0 R)
      (fun z hz => (mem_closedBall_iff_norm.mp hz).trans hs.1.le)
      (fun w hw => hs.2.le.trans (le_of_not_gt (mt mem_ball_iff_norm.mpr hw)))
    simpa only [zero_add] using h
  have he : range (circleLoop s) = sphere (0 : ℂ) s := by
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨t, rfl⟩
      exact norm_pol (hr.trans hs.1).le _
    · exact exists_circleLoop_of_norm
  apply sep.image_openRing _ _ hk ho hko hg hfg hends
  · rw [he]
    exact isClosed_sphere
  · rw [he]
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_ball_zero_iff.mpr (hz.trans_lt hs.2),
      fun h => hs.1.not_ge (hz ▸ mem_closedBall_zero_iff.mp h)⟩

-- A measurable part of the trace suffices for the Hausdorff estimate.
-- No nullity of the intersection of the trace with the frontiers is assumed.
private lemma log_le_inverse_length {D : Set ℂ} {σ : ℂ → ℝ≥0∞}
    (hr : 0 < r) (hrR : r < R) (hd : IsOpen D) (hg : DifferentiableOn ℂ g D)
    (hn : MapsTo g D (openRoundAnnulus r R))
    (hw : EqOn σ (fun z => annulusMetric r R (g z) * ENNReal.ofReal ‖deriv g z‖) D)
    (hγ : IsRectifiable γ)
    (hcover : Ioo (Real.log r) (Real.log R) ⊆
      (fun z => Real.log ‖g z‖) '' (trace γ ∩ D)) :
    ENNReal.ofReal (Real.log (R / r)) ≤ rhoLength σ (curveMeasure γ) := by
  let L : ℂ → ℝ := fun z => Real.log ‖z‖
  have hnz : MapsTo g D {0}ᶜ := by
    intro z hz
    exact norm_pos_iff.mp (hr.trans (hn hz).1)
  have hc : ContDiffOn ℝ 1 (L ∘ g) D :=
    contDiffOn_logNorm.comp ((hg.contDiffOn hd).restrict_scalars ℝ) hnz
  have hm := (measurableSet_trace hγ.1.1).inter hd.measurableSet
  have hfinite : μH[1] (trace γ ∩ D) ≠ ⊤ :=
    ne_top_of_le_ne_top hγ.2 (measure_mono inter_subset_left)
  have hder (z : ℂ) (hz : z ∈ D) :
      ENNReal.ofReal ‖fderiv ℝ (L ∘ g) z‖ ≤ σ z := by
    have dg := hg.differentiableAt (hd.mem_nhds hz)
    have dL : DifferentiableAt ℝ L (g z) :=
      (contDiffOn_logNorm.differentiableOn one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds (hnz hz))
    have hwz : σ z = annulusMetric r R (g z) * ENNReal.ofReal ‖deriv g z‖ := hw hz
    rw [hwz, annulusMetric, ite_eq_left ⟨(hn hz).1, (hn hz).2.le⟩,
      ← ENNReal.ofReal_mul (by positivity), fderiv_comp z dL (dg.restrictScalars ℝ)]
    apply ENNReal.ofReal_le_ofReal
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [fderiv_eq_mulCLM dg, norm_mulCLM]
    exact mul_le_mul_of_nonneg_right (norm_fderiv_logNorm_le (hnz hz)) (norm_nonneg _)
  rw [rhoLength_curveMeasure]
  calc
    _ = μH[1] (Ioo (Real.log r) (Real.log R)) := by
      rw [hausdorffMeasure_real, Real.volume_Ioo, Real.log_div (hr.trans hrR).ne' hr.ne']
    _ ≤ μH[1] ((L ∘ g) '' (trace γ ∩ D)) := measure_mono hcover
    _ ≤ ∫⁻ z in trace γ ∩ D, ENNReal.ofReal ‖fderiv ℝ (L ∘ g) z‖ ∂μH[1] :=
      hausdorffMeasure_image_le_lintegral hd hc hm inter_subset_right hfinite
    _ ≤ ∫⁻ z in trace γ ∩ D, σ z ∂μH[1] := setLIntegral_mono' hm fun z hz => hder z hz.2
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono_set _ inter_subset_left) le_rfl

/-- Sharp lower bound for the actual joining family from an open univalent
parametrization. The chart and its inverse need no prescribed boundary values. -/
theorem le_extLength_joinFamily_openRoundAnnulus (hr : 0 < r) (hrR : r < R)
    (hk : IsCompact K) (hne : K.Nonempty) (ho : IsOpen O)
    (hb : Bornology.IsBounded O) (hko : K ⊆ O)
    (hf : DifferentiableOn ℂ f (openRoundAnnulus r R))
    (hi : InjOn f (openRoundAnnulus r R)) (him : f '' openRoundAnnulus r R = O \ K) :
    ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi)) ≤
      extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) := by
  have ha : IsOpen (openRoundAnnulus r R) :=
    isOpen_Ioo.preimage continuous_norm
  have hd := ho.sdiff hk.isClosed
  have hm : MapsTo f (openRoundAnnulus r R) (O \ K) :=
    fun z hz => him.subset ⟨z, hz, rfl⟩
  obtain ⟨_, g, hg, hn, hgf, hfg⟩ := MLC.Foundations.Riem.exists_holomorphic_inverse ha hf hi
  rw [him] at hg hn hfg
  have ends := mapsRingEnd_openRoundAnnulus hr hrR hk hne ho hb hko
    hf.continuousOn hg.continuousOn hm hn hgf hfg
  have marks := (mapsRingEnd_pair_frontier_iff hk.isClosed ho hm).mp ends
  have hsep : ∀ s ∈ Ioo r R, Separates (f ∘ circleLoop s) K O := by
    intro s hs
    refine separates_image_circle hr hk.isClosed ho hko hg.continuousOn hfg ?_ hs
    rcases marks with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁.symm hn hfg, h₂.symm hn hfg⟩
    · exact Or.inr ⟨h₂.symm hn hfg, h₁.symm hn hfg⟩
  have hgi : InjOn g (O \ K) := (show LeftInvOn f g (O \ K) from hfg).injOn
  obtain ⟨σ, hσ, hw, harea⟩ := exists_pullback_weight hd hg hgi (measurable_annulusMetric r R)
  rw [rhoArea_annulusMetric hr hrR.le] at harea
  let Γ := joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)
  have hmin : ENNReal.ofReal (Real.log (R / r)) ≤ minLength σ Γ := by
    apply le_minLength
    rintro _ ⟨γ, ⟨hγ, hrect⟩, rfl⟩
    apply log_le_inverse_length hr hrR hd hg hn hw hrect
    intro u hu
    have hs : Real.exp u ∈ Ioo r R :=
      ⟨(Real.log_lt_iff_lt_exp hr).mp hu.1, (Real.lt_log_iff_exp_lt (hr.trans hrR)).mp hu.2⟩
    obtain ⟨t, ht⟩ := trace_hits_separator hk.isClosed ho (hsep _ hs) hγ
    have hnorm : ‖circleLoop (Real.exp u) t‖ = Real.exp u := norm_pol (Real.exp_pos u).le _
    have hz : circleLoop (Real.exp u) t ∈ openRoundAnnulus r R :=
      ⟨hs.1.trans_eq hnorm.symm, hnorm.trans_lt hs.2⟩
    refine ⟨f (circleLoop (Real.exp u) t), ⟨ht, hm hz⟩, ?_⟩
    simp only [hgf hz, hnorm, Real.log_exp]
  have hlog := Real.log_pos ((one_lt_div hr).mpr hrR)
  calc
    _ = ENNReal.ofReal (Real.log (R / r)) ^ 2 /
        (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (Real.log (R / r))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hlog.le,
        ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      field_simp
    _ ≤ minLength σ Γ ^ 2 / rhoArea volume σ := by gcongr
    _ ≤ _ := ratio_le_extLength hσ
      (harea.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))

/-- Duality for a bounded ring with a holomorphic bijection from an open round
annulus. The joining curves live in the closed ring and the loops in the open ring. -/
theorem extLength_joinFamily_eq_extWidth_openRoundAnnulus (hr : 0 < r) (hrR : r < R)
    (hk : IsCompact K) (hne : K.Nonempty) (ho : IsOpen O)
    (hb : Bornology.IsBounded O) (hko : K ⊆ O)
    (hf : DifferentiableOn ℂ f (openRoundAnnulus r R))
    (hi : InjOn f (openRoundAnnulus r R)) (him : f '' openRoundAnnulus r R = O \ K) :
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) =
      extWidth volume (loopFamily (O \ K) K O) := by
  obtain ⟨hu, hw⟩ := openRoundAnnulus_join_le_and_loop_eq hr hrR hk hne ho hb hko hf hi him
  exact (hu.antisymm
    (le_extLength_joinFamily_openRoundAnnulus hr hrR hk hne ho hb hko hf hi him)).trans hw.symm

end MLC.Foundations.Qc
