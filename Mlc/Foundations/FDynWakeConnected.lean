import Mlc.Foundations.FDynPunctured
import Mlc.Foundations.FWindSep
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Removing finitely many points from an open connected planar set

An open connected subset of the plane stays connected after the removal of a point, hence of a finite
set. This is used to remove the finite exceptional set of parameters in the connectedness of a wake off
two parameter rays.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

/-! ## A ray from infinity to a landing point is an arc after an inversion -/

/-- A curve `g : (1, ∞) → ℂ` that is continuous and injective, runs off to infinity, and lands at `x`
which it does not meet. -/
structure RayToInfty (g : ℝ → ℂ) (x : ℂ) : Prop where
  cont : ContinuousOn g (Ioi 1)
  inj : InjOn g (Ioi 1)
  infty : Tendsto (fun r => ‖g r‖) atTop atTop
  land : Tendsto g (𝓝[>] 1) (𝓝 x)
  ne : ∀ r, 1 < r → g r ≠ x

/-- The inversion `z ↦ 1/(z - a)`, taking `a` to `∞` and `∞` to `0`. -/
def invAt (a z : ℂ) : ℂ := (z - a)⁻¹

lemma invAt_injective (a : ℂ) : Function.Injective (invAt a) := fun z w h => by
  exact sub_left_inj.mp (inv_inj.mp h)

/-- The ray, parametrised by `s ∈ [0, 1]` through `r = 1/s`, after the inversion: the arc from `0`
(infinity) to the image of the landing point. -/
def rayArc (a : ℂ) (g : ℝ → ℂ) (x : ℂ) (s : ℝ) : ℂ :=
  if s ≤ 0 then 0 else if 1 ≤ s then invAt a x else invAt a (g (1 / s))

namespace RayToInfty

variable {g : ℝ → ℂ} {x : ℂ}

lemma tendsto_invAt (h : RayToInfty g x) (a : ℂ) :
    Tendsto (fun r => invAt a (g r)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r => ‖g r‖ - ‖a‖) atTop atTop :=
    tendsto_atTop_add_const_right _ _ h.infty
  have h2 : Tendsto (fun r => ‖invAt a (g r)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_
      (tendsto_inv_atTop_zero.comp h1)
    filter_upwards [h1.eventually_gt_atTop 0] with r hr
    rw [invAt, norm_inv]
    exact inv_anti₀ hr (by
      have := norm_sub_norm_le (g r) a
      simpa using this)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h2

lemma continuousOn_rayArc (h : RayToInfty g x) (a : ℂ) (hxa : x ≠ a) (ha : ∀ r, 1 < r → g r ≠ a) :
    ContinuousOn (rayArc a g x) (Icc 0 1) := by
  intro s hs
  by_cases h0 : s = 0
  · subst h0
    have hz : rayArc a g x 0 = 0 := by simp [rayArc]
    rw [ContinuousWithinAt, hz, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp (h.tendsto_invAt a) ε hε)
    have hev : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), t < 1 / max R 1 := by
      refine mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ?_)
      positivity
    filter_upwards [hev] with t ht
    by_cases ht0 : t ≤ 0
    · simp [rayArc, ht0, hε]
    · have hpos : 0 < t := lt_of_not_ge ht0
      have h1 : t < 1 := lt_of_lt_of_le ht (by
        rw [div_le_one (by positivity)]; exact le_max_right _ _)
      have h2 : ¬ 1 ≤ t := not_le.mpr h1
      have h3 : max R 1 < 1 / t := by
        rw [lt_div_iff₀ hpos]
        calc max R 1 * t < max R 1 * (1 / max R 1) :=
              mul_lt_mul_of_pos_left ht (by positivity)
          _ = 1 := by field_simp
      have := hR (1 / t) (le_trans (le_max_left _ _) h3.le)
      simpa [rayArc, ht0, h2, dist_eq_norm] using this
  · by_cases h1 : s = 1
    · subst h1
      have hxz : rayArc a g x 1 = invAt a x := by simp [rayArc]
      have hci : ContinuousAt (invAt a) x := by
        unfold invAt
        exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hxa)
      let G : ℝ → ℂ := fun t => if 1 ≤ t then x else g (1 / t)
      have hG : Tendsto G (𝓝[Icc 0 1] (1 : ℝ)) (𝓝 x) := by
        have hsub : 𝓝[Icc 0 1] (1 : ℝ) ≤ 𝓝[Iio 1] 1 ⊔ pure 1 := by
          rw [← nhdsWithin_singleton, ← nhdsWithin_union]
          exact nhdsWithin_mono _ (fun t ht => by
            rcases (ht.2).lt_or_eq with h | h
            · exact Or.inl h
            · exact Or.inr h)
        refine Tendsto.mono_left (Tendsto.sup ?_ ?_) hsub
        · have h1 : Tendsto (fun t : ℝ => 1 / t) (𝓝[Iio 1] 1) (𝓝[>] 1) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have : ContinuousAt (fun t : ℝ => 1 / t) 1 := by fun_prop (disch := norm_num)
              simpa using this.tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
              exact (one_lt_div ht.1).mpr ht.2
          refine (h.land.comp h1).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have : ¬ 1 ≤ t := not_le.mpr ht
          simp [G, this]
        · rw [tendsto_pure_left]
          intro U hU
          simpa [G] using mem_of_mem_nhds hU
      rw [ContinuousWithinAt, hxz]
      refine (hci.tendsto.comp hG).congr' ?_
      have hev : ∀ᶠ t in 𝓝[Icc 0 1] (1 : ℝ), 0 < t :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
      filter_upwards [hev] with t ht
      have : ¬ t ≤ 0 := not_le.mpr ht
      by_cases h1t : 1 ≤ t <;> simp [rayArc, G, this, h1t]
    · have hs0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      have hs1 : s < 1 := lt_of_le_of_ne hs.2 h1
      refine ContinuousAt.continuousWithinAt ?_
      have hgc : ContinuousAt g (1 / s) :=
        h.cont.continuousAt (Ioi_mem_nhds ((one_lt_div hs0).mpr hs1))
      have hc : ContinuousAt (fun t : ℝ => invAt a (g (1 / t))) s := by
        have hinv : ContinuousAt (invAt a) (g (1 / s)) := by
          unfold invAt
          refine (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr ?_)
          exact ha _ ((one_lt_div hs0).mpr hs1)
        have hq : ContinuousAt (fun t : ℝ => 1 / t) s := by fun_prop (disch := exact hs0.ne')
        exact ContinuousAt.comp (f := fun t : ℝ => g (1 / t)) hinv (hgc.comp hq)
      refine hc.congr ?_
      filter_upwards [Ioo_mem_nhds hs0 hs1] with t ht
      have h1 : ¬ t ≤ 0 := not_le.mpr ht.1
      have h2 : ¬ 1 ≤ t := not_le.mpr ht.2
      simp [rayArc, h1, h2]

/-- The arc from `∞` to the landing point, after the inversion. -/
def arc (h : RayToInfty g x) (a : ℂ) (hxa : x ≠ a) (ha : ∀ r, 1 < r → g r ≠ a) : C(unitInterval, ℂ) :=
  ⟨fun s => rayArc a g x s, (h.continuousOn_rayArc a hxa ha).domRestrict⟩

lemma rayArc_ne_zero (a : ℂ) (hxa : x ≠ a) (ha : ∀ r, 1 < r → g r ≠ a) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) : rayArc a g x s ≠ 0 := by
  have hs0 : ¬ s ≤ 0 := not_le.mpr hs
  unfold rayArc
  rw [ite_eq_right hs0]
  split_ifs with h1
  · exact inv_ne_zero (sub_ne_zero.mpr hxa)
  · exact inv_ne_zero (sub_ne_zero.mpr (ha _ ((one_lt_div hs).mpr (lt_of_le_of_ne hs1
      (fun e => h1 (e ▸ le_refl _))))))

lemma arc_injective (h : RayToInfty g x) (a : ℂ) (hxa : x ≠ a) (ha : ∀ r, 1 < r → g r ≠ a) :
    Function.Injective (h.arc a hxa ha) := by
  rintro ⟨s, hs⟩ ⟨t, ht⟩ hst
  have hst' : rayArc a g x s = rayArc a g x t := hst
  apply Subtype.ext
  show s = t
  by_cases hs0 : s ≤ 0
  · have hs0' : s = 0 := le_antisymm hs0 hs.1
    by_cases ht0 : t ≤ 0
    · exact hs0'.trans (le_antisymm hs.1 hs0 |>.symm ▸ (le_antisymm ht0 ht.1).symm)
    · exfalso
      refine rayArc_ne_zero a hxa ha (lt_of_not_ge ht0) ht.2 ?_
      rw [← hst']; simp [rayArc, hs0]
  · by_cases ht0 : t ≤ 0
    · exfalso
      refine rayArc_ne_zero a hxa ha (lt_of_not_ge hs0) hs.2 ?_
      rw [hst']; simp [rayArc, ht0]
    · have hs1 := hs.2
      have ht1 := ht.2
      simp only [rayArc, hs0, ht0, ite_false] at hst'
      by_cases h1 : 1 ≤ s <;> by_cases h2 : 1 ≤ t
      · exact le_antisymm hs1 h1 ▸ (le_antisymm ht1 h2).symm
      · exfalso
        simp only [h1, h2, ite_true, ite_false] at hst'
        exact h.ne _ ((one_lt_div (lt_of_not_ge ht0)).mpr (lt_of_le_of_ne ht1
          (fun e => h2 (e ▸ le_refl _)))) (invAt_injective a hst').symm
      · exfalso
        simp only [h1, h2, ite_true, ite_false] at hst'
        exact h.ne _ ((one_lt_div (lt_of_not_ge hs0)).mpr (lt_of_le_of_ne hs1
          (fun e => h1 (e ▸ le_refl _)))) (invAt_injective a hst')
      · simp only [h1, h2, ite_false] at hst'
        have h3 := h.inj ((one_lt_div (lt_of_not_ge hs0)).mpr (lt_of_le_of_ne hs1
          (fun e => h1 (e ▸ le_refl _)))) ((one_lt_div (lt_of_not_ge ht0)).mpr
          (lt_of_le_of_ne ht1 (fun e => h2 (e ▸ le_refl _)))) (invAt_injective a hst')
        have := one_div_one_div s ▸ one_div_one_div t ▸ congrArg (fun r => 1 / r) h3
        simpa using this

lemma mem_range_arc (h : RayToInfty g x) (a : ℂ) (hxa : x ≠ a) (ha : ∀ r, 1 < r → g r ≠ a)
    (w : ℂ) : w ∈ range (h.arc a hxa ha) ↔
      w = 0 ∨ ∃ z ∈ g '' Ioi 1 ∪ {x}, w = invAt a z := by
  constructor
  · rintro ⟨⟨s, hs⟩, rfl⟩
    by_cases hs0 : s ≤ 0
    · left; simp [arc, rayArc, hs0]
    · right
      have hs0' : 0 < s := lt_of_not_ge hs0
      by_cases hs1 : 1 ≤ s
      · exact ⟨x, Or.inr rfl, by simp [arc, rayArc, hs0, hs1]⟩
      · refine ⟨g (1 / s), Or.inl ⟨1 / s, (one_lt_div hs0').mpr (not_le.mp hs1), rfl⟩, ?_⟩
        simp [arc, rayArc, hs0, hs1]
  · rintro (rfl | ⟨z, hz | hz, rfl⟩)
    · exact ⟨⟨0, by simp⟩, by simp [arc, rayArc]⟩
    · obtain ⟨r, hr, rfl⟩ := hz
      have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
      have h1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact (mem_Ioi.mp hr).le
      have h2 : 1 / r < 1 := by rw [div_lt_one hr0]; exact mem_Ioi.mp hr
      refine ⟨⟨1 / r, by positivity, h1⟩, ?_⟩
      have h3 : ¬ 1 ≤ r⁻¹ := not_le.mpr (by simpa using h2)
      simp [arc, rayArc, not_le.mpr hr0, h3]
    · rw [mem_singleton_iff.mp hz]
      exact ⟨⟨1, by simp⟩, by simp [arc, rayArc]⟩

end RayToInfty

/-- The ray together with its landing point. -/
def rayWithLanding (g : ℝ → ℂ) (x : ℂ) : Set ℂ := g '' Ioi 1 ∪ {x}

lemma RayToInfty.ne_of_not_mem {g : ℝ → ℂ} {x a : ℂ} (ha : a ∉ rayWithLanding g x) :
    x ≠ a ∧ ∀ r, 1 < r → g r ≠ a :=
  ⟨fun h => ha (Or.inr h.symm), fun r hr h => ha (Or.inl ⟨r, hr, h⟩)⟩

lemma isCompact_inverted_complement {Ω : Set ℂ} (hO : IsOpen Ω) {a : ℂ} (haΩ : a ∈ Ω) :
    IsCompact {w : ℂ | w = 0 ∨ a + w⁻¹ ∉ Ω} := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO a haΩ
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [← isOpen_compl_iff]
    have hAc : {w : ℂ | w = 0 ∨ a + w⁻¹ ∉ Ω}ᶜ = {w : ℂ | w ≠ 0} ∩ (fun w : ℂ => a + w⁻¹) ⁻¹' Ω := by
      ext w; simp [not_or]
    rw [hAc]
    have : ContinuousOn (fun w : ℂ => a + w⁻¹) {w : ℂ | w ≠ 0} :=
      continuousOn_const.add continuousOn_inv₀
    exact this.isOpen_inter_preimage isOpen_ne hO
  · refine isBounded_iff_forall_norm_le.mpr ⟨1 / ε, fun w hw => ?_⟩
    rcases hw with rfl | hw
    · simp; positivity
    · have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact hw haΩ
      have h1 : ε ≤ ‖w⁻¹‖ := by
        by_contra hlt
        exact hw (hball (by simpa [dist_eq_norm] using not_le.mp hlt))
      rw [norm_inv] at h1
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      rw [le_div_iff₀ hε]
      calc ‖w‖ * ε ≤ ‖w‖ * ‖w‖⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hwpos.ne'

/-- **Two rays to infinity landing inside a domain do not disconnect it.** Let `Ω` be open and
connected, and `R₁, R₂` two disjoint arcs from infinity (each a ray with its landing point) inside `Ω`.
Then `Ω` minus the two arcs and one further point `a ∈ Ω` is connected. The proof inverts at `a` and
applies Janiszewski's theorem to the compact set made of the inverted complement of `Ω` and `0`, and the
two inverted arcs. -/
theorem isPreconnected_diff_two_rays {Ω : Set ℂ} (hO : IsOpen Ω) (hc : IsPreconnected Ω)
    {g₁ g₂ : ℝ → ℂ} {x₁ x₂ a : ℂ} (h₁ : RayToInfty g₁ x₁) (h₂ : RayToInfty g₂ x₂) (haΩ : a ∈ Ω)
    (hR₁ : rayWithLanding g₁ x₁ ⊆ Ω) (hR₂ : rayWithLanding g₂ x₂ ⊆ Ω)
    (ha₁ : a ∉ rayWithLanding g₁ x₁) (ha₂ : a ∉ rayWithLanding g₂ x₂)
    (hdisj : Disjoint (rayWithLanding g₁ x₁) (rayWithLanding g₂ x₂)) :
    IsPreconnected (Ω \ (rayWithLanding g₁ x₁ ∪ rayWithLanding g₂ x₂ ∪ {a})) := by
  obtain ⟨hx₁, hg₁⟩ := RayToInfty.ne_of_not_mem ha₁
  obtain ⟨hx₂, hg₂⟩ := RayToInfty.ne_of_not_mem ha₂
  set A : Set ℂ := {w | w = 0 ∨ a + w⁻¹ ∉ Ω} with hA
  set B₁ : Set ℂ := range (h₁.arc a hx₁ hg₁) with hB₁
  set B₂ : Set ℂ := range (h₂.arc a hx₂ hg₂) with hB₂
  have hAcImg : Aᶜ = invAt a '' (Ω \ {a}) := by
    ext w
    simp only [hA, mem_compl_iff, mem_ofPred_eq, not_or, not_not, mem_image, Set.mem_sdiff,
      mem_singleton_iff]
    constructor
    · rintro ⟨hw0, hw⟩
      refine ⟨a + w⁻¹, ⟨hw, ?_⟩, ?_⟩
      · simpa using inv_ne_zero hw0
      · simp [invAt]
    · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
      have : z - a ≠ 0 := sub_ne_zero.mpr hza
      refine ⟨inv_ne_zero this, ?_⟩
      simpa [invAt] using hz
  have hAconn : IsPreconnected Aᶜ := by
    rw [hAcImg]
    refine (IsPreconnected.diff_singleton_of_isOpen hO hc a).image _ ?_
    intro z hz
    unfold invAt
    exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hz.2) |>.continuousWithinAt
  have h0A : (0 : ℂ) ∈ A := Or.inl rfl
  have h0B₁ : (0 : ℂ) ∈ B₁ := (h₁.mem_range_arc a hx₁ hg₁ 0).mpr (Or.inl rfl)
  have h0B₂ : (0 : ℂ) ∈ B₂ := (h₂.mem_range_arc a hx₂ hg₂ 0).mpr (Or.inl rfl)
  -- a point of the inverted arc is `0` or the inverse of a point of the ray
  have hBmem₁ : ∀ w ∈ B₁, w = 0 ∨ ∃ z ∈ rayWithLanding g₁ x₁, w = invAt a z := fun w hw =>
    (h₁.mem_range_arc a hx₁ hg₁ w).mp hw
  have hBmem₂ : ∀ w ∈ B₂, w = 0 ∨ ∃ z ∈ rayWithLanding g₂ x₂, w = invAt a z := fun w hw =>
    (h₂.mem_range_arc a hx₂ hg₂ w).mp hw
  have hAB : ∀ {R : Set ℂ}, R ⊆ Ω → a ∉ R → ∀ w ∈ A,
      (w = 0 ∨ ∃ z ∈ R, w = invAt a z) → w = 0 := by
    intro R hR haR w hw hw'
    rcases hw' with h | ⟨z, hz, rfl⟩
    · exact h
    · exfalso
      rcases hw with h | h
      · have : z - a = 0 := by simpa [invAt] using h
        exact haR (sub_eq_zero.mp this ▸ hz)
      · apply h
        have : a + (invAt a z)⁻¹ = z := by simp [invAt]
        rw [this]; exact hR hz
  have hB₁B₂ : ∀ w ∈ B₁, w ∈ B₂ → w = 0 := by
    intro w hw1 hw2
    rcases hBmem₁ w hw1 with h | ⟨z₁, hz₁, rfl⟩
    · exact h
    · rcases hBmem₂ _ hw2 with h | ⟨z₂, hz₂, h⟩
      · exact h
      · exact absurd (invAt_injective a h ▸ hz₂) (Set.disjoint_left.mp hdisj hz₁)
  have hA₁ : A ∩ B₁ = {0} := by
    refine Subset.antisymm (fun w hw => hAB hR₁ ha₁ w hw.1 (hBmem₁ w hw.2)) ?_
    rintro w rfl; exact ⟨h0A, h0B₁⟩
  have hA₂ : A ∩ B₂ = {0} := by
    refine Subset.antisymm (fun w hw => hAB hR₂ ha₂ w hw.1 (hBmem₂ w hw.2)) ?_
    rintro w rfl; exact ⟨h0A, h0B₂⟩
  have hAB₂ : (A ∪ B₁) ∩ B₂ = {0} := by
    refine Subset.antisymm ?_ ?_
    · rintro w ⟨hw | hw, hw2⟩
      · exact hA₂.subset ⟨hw, hw2⟩
      · exact hB₁B₂ w hw hw2
    · rintro w rfl; exact ⟨Or.inl h0A, h0B₂⟩
  have hcA := isCompact_inverted_complement hO haΩ
  have hcB₁ : IsCompact B₁ := isCompact_range (h₁.arc a hx₁ hg₁).continuous
  have hcB₂ : IsCompact B₂ := isCompact_range (h₂.arc a hx₂ hg₂).continuous
  -- the complement of the union is preconnected
  have hU : IsPreconnected (A ∪ B₁ ∪ B₂)ᶜ := by
    refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    refine ⟨connectedComponentIn (A ∪ B₁ ∪ B₂)ᶜ x, connectedComponentIn_subset _ _,
      mem_connectedComponentIn hx, ?_, isPreconnected_connectedComponentIn⟩
    have hxA : x ∉ A := fun h => hx (Or.inl (Or.inl h))
    have hxB₁ : x ∉ B₁ := fun h => hx (Or.inl (Or.inr h))
    have hxB₂ : x ∉ B₂ := fun h => hx (Or.inr h)
    have hyA : y ∉ A := fun h => hy (Or.inl (Or.inl h))
    have hyB₁ : y ∉ B₁ := fun h => hy (Or.inl (Or.inr h))
    have hyB₂ : y ∉ B₂ := fun h => hy (Or.inr h)
    have hAx : y ∈ connectedComponentIn Aᶜ x :=
      hAconn.subset_connectedComponentIn hxA (fun _ h => h) hyA
    have hB₁x : y ∈ connectedComponentIn B₁ᶜ x := MLC.Foundations.Wind.arc_not_separates _ (h₁.arc_injective a hx₁ hg₁) hxB₁ hyB₁
    have hB₂x : y ∈ connectedComponentIn B₂ᶜ x := MLC.Foundations.Wind.arc_not_separates _ (h₂.arc_injective a hx₂ hg₂) hxB₂ hyB₂
    have step1 := MLC.Foundations.Wind.janiszewski hcA hcB₁ (by rw [hA₁]; exact isPreconnected_singleton) hxA hxB₁ hyA
      hyB₁ hAx hB₁x
    exact MLC.Foundations.Wind.janiszewski (hcA.union hcB₁) hcB₂ (by rw [hAB₂]; exact isPreconnected_singleton)
      (fun h => h.elim hxA hxB₁) hxB₂ (fun h => h.elim hyA hyB₁) hyB₂ step1 hB₂x
  have hne0 : ∀ w ∈ (A ∪ B₁ ∪ B₂)ᶜ, w ≠ 0 := fun w hw h => hw (Or.inl (Or.inl (h ▸ h0A)))
  have hcont : ContinuousOn (fun w : ℂ => a + w⁻¹) (A ∪ B₁ ∪ B₂)ᶜ :=
    (continuousOn_const.add continuousOn_inv₀).mono (fun w hw => hne0 w hw)
  have himg : Ω \ (rayWithLanding g₁ x₁ ∪ rayWithLanding g₂ x₂ ∪ {a}) =
      (fun w : ℂ => a + w⁻¹) '' (A ∪ B₁ ∪ B₂)ᶜ := by
    ext z
    constructor
    · rintro ⟨hz, hzR⟩
      have hza : z ≠ a := fun e => hzR (Or.inr e)
      have hz1 : z ∉ rayWithLanding g₁ x₁ := fun h => hzR (Or.inl (Or.inl h))
      have hz2 : z ∉ rayWithLanding g₂ x₂ := fun h => hzR (Or.inl (Or.inr h))
      refine ⟨invAt a z, ?_, by simp [invAt]⟩
      have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
      rintro ((h | h) | h)
      · rcases h with h | h
        · exact hza' (by simpa [invAt] using h)
        · exact h (by simpa [invAt] using hz)
      · rcases hBmem₁ _ h with h | ⟨z', hz', hzz'⟩
        · exact hza' (by simpa [invAt] using h)
        · exact hz1 (invAt_injective a hzz' ▸ hz')
      · rcases hBmem₂ _ h with h | ⟨z', hz', hzz'⟩
        · exact hza' (by simpa [invAt] using h)
        · exact hz2 (invAt_injective a hzz' ▸ hz')
    · rintro ⟨w, hw, rfl⟩
      have hw0 := hne0 w hw
      have hwA : w ∉ A := fun h => hw (Or.inl (Or.inl h))
      have hzΩ : a + w⁻¹ ∈ Ω := by
        by_contra h; exact hwA (Or.inr h)
      have hinv : invAt a (a + w⁻¹) = w := by simp [invAt]
      refine ⟨hzΩ, ?_⟩
      rintro ((h | h) | h)
      · exact hw (Or.inl (Or.inr ((h₁.mem_range_arc a hx₁ hg₁ w).mpr (Or.inr ⟨_, h, hinv.symm⟩))))
      · exact hw (Or.inr ((h₂.mem_range_arc a hx₂ hg₂ w).mpr (Or.inr ⟨_, h, hinv.symm⟩)))
      · have : w⁻¹ = 0 := by simpa using h
        exact hw0 (inv_eq_zero.mp this)
  rw [himg]
  exact hU.image _ hcont

namespace RayToInfty

variable {g : ℝ → ℂ} {x : ℂ}

/-- The ray continued by the landing point at `r = 1`. -/
lemma continuousOn_ext (h : RayToInfty g x) :
    ContinuousOn (fun r => if r ≤ 1 then x else g r) (Ici 1) := by
  intro r hr
  rcases (mem_Ici.mp hr).lt_or_eq with h1 | h1
  · refine ContinuousAt.continuousWithinAt ?_
    refine ((h.cont.continuousAt (Ioi_mem_nhds h1))).congr ?_
    filter_upwards [Ioi_mem_nhds h1] with t ht
    simp [not_le.mpr (mem_Ioi.mp ht)]
  · subst h1
    rw [ContinuousWithinAt, ite_eq_left le_rfl]
    have hI : Ici (1 : ℝ) = insert 1 (Ioi 1) := by
      ext t; simp [le_iff_lt_or_eq, eq_comm]
    rw [hI, nhdsWithin_insert]
    refine Tendsto.sup ?_ ?_
    · rw [tendsto_pure_left]
      intro U hU
      simpa using mem_of_mem_nhds hU
    
    refine h.land.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [not_le.mpr (mem_Ioi.mp ht)]

/-- A ray together with its landing point is a closed subset of the plane. -/
theorem isClosed_rayWithLanding (h : RayToInfty g x) : IsClosed (rayWithLanding g x) := by
  set G : ℝ → ℂ := fun r => if r ≤ 1 then x else g r with hG
  have hR : rayWithLanding g x = G '' Ici 1 := by
    ext z
    constructor
    · rintro (⟨r, hr, rfl⟩ | rfl)
      · exact ⟨r, mem_Ici.mpr (le_of_lt hr), by simp [hG, not_le.mpr (mem_Ioi.mp hr)]⟩
      · exact ⟨1, mem_Ici.mpr le_rfl, by simp [hG]⟩
    · rintro ⟨r, hr, rfl⟩
      rcases (mem_Ici.mp hr).lt_or_eq with h1 | h1
      · exact Or.inl ⟨r, h1, by simp [hG, not_le.mpr h1]⟩
      · subst h1; exact Or.inr (by simp [hG])
  rw [hR]
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp ((h.infty.eventually_gt_atTop (‖w‖ + 1)))
  have hK : IsCompact (G '' Icc 1 (max r₀ 1)) :=
    (isCompact_Icc).image_of_continuousOn (h.continuousOn_ext.mono Icc_subset_Ici_self)
  have hsub : G '' Ici 1 ∩ ball w 1 ⊆ G '' Icc 1 (max r₀ 1) := by
    rintro z ⟨⟨r, hr, rfl⟩, hz⟩
    refine ⟨r, ⟨hr, ?_⟩, rfl⟩
    by_contra hlt
    have hr1 : max r₀ 1 < r := not_le.mp hlt
    have hgt := hr₀ r (le_trans (le_max_left _ _) hr1.le)
    have hrr : ¬ r ≤ 1 := not_le.mpr (lt_of_le_of_lt (le_max_right _ _) hr1)
    simp only [hG, hrr, ite_false] at hz
    have := norm_le_norm_add_norm_sub' (g r) w
    rw [mem_ball, dist_eq_norm] at hz
    linarith [norm_sub_norm_le (g r) w]
  have hwcl : w ∈ closure (G '' Ici 1 ∩ ball w 1) := by
    rw [mem_closure_iff_nhds] at hw ⊢
    intro t ht
    obtain ⟨z, hzt, hzG⟩ := hw (t ∩ ball w 1) (Filter.inter_mem ht (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
    exact ⟨z, hzt.1, hzG, hzt.2⟩
  have := closure_mono hsub hwcl
  rw [hK.isClosed.closure_eq] at this
  obtain ⟨r, hr, hrw⟩ := this
  exact ⟨r, mem_Ici.mpr hr.1, hrw⟩

end RayToInfty

/-- **A domain minus two disjoint rays to infinity landing inside it, and a finite set, is connected.**
`Ω` is open and connected, `R₁, R₂` are two disjoint rays with their landing points inside `Ω`, and
`Ω ⊄ R₁ ∪ R₂` (automatic in practice, as the rays have empty interior). -/
theorem isPreconnected_diff_two_rays_finite {Ω : Set ℂ} (hO : IsOpen Ω) (hc : IsPreconnected Ω)
    {g₁ g₂ : ℝ → ℂ} {x₁ x₂ : ℂ} (h₁ : RayToInfty g₁ x₁) (h₂ : RayToInfty g₂ x₂)
    (hR₁ : rayWithLanding g₁ x₁ ⊆ Ω) (hR₂ : rayWithLanding g₂ x₂ ⊆ Ω)
    (hdisj : Disjoint (rayWithLanding g₁ x₁) (rayWithLanding g₂ x₂))
    (hex : ∃ a ∈ Ω, a ∉ rayWithLanding g₁ x₁ ∪ rayWithLanding g₂ x₂) {S : Set ℂ} (hS : S.Finite) :
    IsPreconnected (Ω \ (rayWithLanding g₁ x₁ ∪ rayWithLanding g₂ x₂ ∪ S)) := by
  obtain ⟨a, haΩ, haR⟩ := hex
  have hR : IsClosed (rayWithLanding g₁ x₁ ∪ rayWithLanding g₂ x₂) :=
    h₁.isClosed_rayWithLanding.union h₂.isClosed_rayWithLanding
  have hV₀ := isPreconnected_diff_two_rays hO hc h₁ h₂ haΩ hR₁ hR₂ (fun h => haR (Or.inl h))
    (fun h => haR (Or.inr h)) hdisj
  have hOpen : IsOpen (Ω \ (rayWithLanding g₁ x₁ ∪ rayWithLanding g₂ x₂)) := hO.sdiff hR
  have hconn : IsPreconnected (Ω \ (rayWithLanding g₁ x₁ ∪ rayWithLanding g₂ x₂)) := by
    refine hV₀.subset_closure (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩) ?_
    intro z hz
    rw [mem_closure_iff_nhds]
    intro t ht
    by_cases hza : z = a
    · subst hza
      have h1 : t ∩ (Ω \ (rayWithLanding g₁ x₁ ∪ rayWithLanding g₂ x₂)) ∈ 𝓝 z :=
        Filter.inter_mem ht (hOpen.mem_nhds hz)
      have h2 : ∀ᶠ w in 𝓝[≠] z, w ∈ t ∩ (Ω \ (rayWithLanding g₁ x₁ ∪ rayWithLanding g₂ x₂)) :=
        mem_nhdsWithin_of_mem_nhds h1
      obtain ⟨w, hw, hwz⟩ := (h2.and eventually_mem_nhdsWithin).exists
      exact ⟨w, hw.1, hw.2.1, fun h => by
        rcases h with h | h
        · exact hw.2.2 h
        · exact hwz h⟩
    · exact ⟨z, mem_of_mem_nhds ht, hz.1, fun h => by
        rcases h with h | h
        · exact hz.2 h
        · exact hza h⟩
  have := IsPreconnected.diff_finite_of_isOpen hOpen hconn hS
  rwa [Set.sdiff_sdiff] at this

end

end MLC.Quadratic
