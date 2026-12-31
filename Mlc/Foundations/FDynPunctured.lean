import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.Basic

/-!
# Removing finitely many points from an open connected planar set

Extracted from `FDynWakeConnected` for use before introducing parameter rays.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

/-- A punctured disc is preconnected: it is the image of `(0, ε) × ℝ` under polar coordinates. -/
lemma isPreconnected_ball_diff_center (a : ℂ) {ε : ℝ} (_hε : 0 < ε) :
    IsPreconnected (ball a ε \ {a}) := by
  have hc : IsPreconnected ((fun p : ℝ × ℝ => a + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) ''
      (Ioo 0 ε ×ˢ (univ : Set ℝ))) :=
    (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  convert hc using 1
  ext z
  simp only [Set.mem_sdiff, mem_ball, dist_eq_norm, mem_singleton_iff, mem_image, mem_prod, mem_Ioo,
    mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨h1, h2⟩
    have hz : z - a ≠ 0 := sub_ne_zero.mpr h2
    refine ⟨‖z - a‖, Complex.arg (z - a), ⟨norm_pos_iff.mpr hz, h1⟩, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I (z - a)
    rw [this]; ring
  · rintro ⟨t, s, ⟨h0, h1⟩, rfl⟩
    have hn : ‖(t : ℂ) * Complex.exp ((s : ℂ) * I)‖ = t := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos h0, mul_one]
    refine ⟨by simpa [abs_of_pos h0] using h1, ?_⟩
    intro h
    have : (t : ℂ) * Complex.exp ((s : ℂ) * I) = 0 := by simpa using h
    rw [this, norm_zero] at hn
    linarith

/-- An open connected subset of the plane minus a point is connected. -/
theorem IsPreconnected.diff_singleton_of_isOpen {Ω : Set ℂ} (hO : IsOpen Ω) (hc : IsPreconnected Ω)
    (a : ℂ) : IsPreconnected (Ω \ {a}) := by
  by_cases ha : a ∈ Ω
  swap
  · rwa [sdiff_singleton_eq_self ha]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO a ha
  have hpc := isPreconnected_ball_diff_center a hε
  have hBsub : ball a ε \ {a} ⊆ Ω \ {a} := sdiff_subset_sdiff_left hball
  have hamem : a ∈ ball a ε := mem_ball_self hε
  -- the punctured disc accumulates at `a`
  have hacc : ∀ w : Set ℂ, IsOpen w → a ∈ w → ∃ z ∈ ball a ε \ {a}, z ∈ w := by
    intro w hw haw
    have h1 : ∀ᶠ y in 𝓝[≠] a, y ∈ ball a ε :=
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hamem)
    have h2 : ∀ᶠ y in 𝓝[≠] a, y ∈ w := mem_nhdsWithin_of_mem_nhds (hw.mem_nhds haw)
    obtain ⟨z, hz1, hz2, hz3⟩ := (h1.and (h2.and eventually_mem_nhdsWithin)).exists
    exact ⟨z, ⟨hz1, hz3⟩, hz2⟩
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → Ω \ {a} ⊆ u ∪ v →
      (∀ z ∈ Ω \ {a}, z ∈ u → z ∈ v → False) → (Ω \ {a} ∩ u).Nonempty →
      (Ω \ {a} ∩ v).Nonempty → ball a ε \ {a} ⊆ u → False := by
    intro u v hu hv hsub hdis ⟨x, hxU, hxu⟩ ⟨y, hyU, hyv⟩ hBu
    obtain ⟨z, hzΩ, hzu', hzv⟩ := hc (u ∪ ball a ε) v (hu.union isOpen_ball) hv
      (fun z hz => by
        by_cases hza : z = a
        · exact Or.inl (Or.inr (hza ▸ hamem))
        · rcases hsub ⟨hz, hza⟩ with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h)
      ⟨x, hxU.1, Or.inl hxu⟩ ⟨y, hyU.1, hyv⟩
    by_cases hza : z = a
    · subst hza
      obtain ⟨w, hw, hwv⟩ := hacc v hv hzv
      exact hdis w (hBsub hw) (hBu hw) hwv
    · refine hdis z ⟨hzΩ, hza⟩ ?_ hzv
      rcases hzu' with h | h
      · exact h
      · exact hBu ⟨h, hza⟩
  intro u v hu hv hsub hxu hyv
  by_contra hno
  have hdis : ∀ z ∈ Ω \ {a}, z ∈ u → z ∈ v → False := fun z hz h1 h2 =>
    hno ⟨z, hz, h1, h2⟩
  have hpart : ball a ε \ {a} ⊆ u ∨ ball a ε \ {a} ⊆ v := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨⟨p, hp, hpu⟩, ⟨q, hq, hqv⟩⟩ := And.intro (not_subset.mp hcon.1) (not_subset.mp hcon.2)
    have hpv : p ∈ v := (hsub (hBsub hp)).resolve_left hpu
    have hqu : q ∈ u := (hsub (hBsub hq)).resolve_right hqv
    obtain ⟨z, hz, hzu, hzv⟩ := hpc u v hu hv (fun z hz => hsub (hBsub hz)) ⟨q, hq, hqu⟩
      ⟨p, hp, hpv⟩
    exact hdis z (hBsub hz) hzu hzv
  rcases hpart with h | h
  · exact key u v hu hv hsub hdis hxu hyv h
  · exact key v u hv hu (by rwa [union_comm]) (fun z hz h1 h2 => hdis z hz h2 h1) hyv hxu h

/-- An open connected set minus a finite set is connected. -/
theorem IsPreconnected.diff_finite_of_isOpen {Ω : Set ℂ} (hO : IsOpen Ω) (hc : IsPreconnected Ω)
    {S : Set ℂ} (hS : S.Finite) : IsPreconnected (Ω \ S) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simpa using hc
  | insert ha hs ih =>
    rename_i a S
    have h := IsPreconnected.diff_singleton_of_isOpen (hO.sdiff hs.isClosed) ih a
    have e : Ω \ insert a S = (Ω \ S) \ {a} := by
      ext z; simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
    rwa [e]

end

end MLC.Quadratic
