import Mlc.Foundations.FQcAnnularChart
import Mlc.Foundations.FQcSmooth

/-!
# Transport of separating loops on open rings

An end is marked by a complementary set. A subset of the open ring approaches that
end when its closure meets the mark. This condition compares ends without assigning
a boundary value to the chart at any point.
-/

namespace MLC.Research

open Set MeasureTheory

/-- The chart identifies contact with two marked sets, tested only on subsets of its
open domain. Distinct approaches to an end may have different cluster points. -/
def MapsRingEnd (f : ℂ → ℂ) (A E E' : Set ℂ) : Prop :=
  ∀ B ⊆ A, (closure B ∩ E).Nonempty ↔ (closure (f '' B) ∩ E').Nonempty

theorem MapsRingEnd.symm {f g : ℂ → ℂ} {A A' E E' : Set ℂ}
    (h : MapsRingEnd f A E E') (hg : MapsTo g A' A) (hfg : RightInvOn g f A') :
    MapsRingEnd g A' E' E := by
  intro B hB
  have him : f '' (g '' B) = B := (hfg.mono hB).image_image
  simpa only [him] using (h _ ((image_mono hB).trans hg.image_subset)).symm

/-- One way to check end contact: a continuous representative on a compact set
containing the ring detects the mark there. No boundary injectivity is required. -/
theorem mapsRingEnd_of_compact {f : ℂ → ℂ} {A C E E' : Set ℂ} (hC : IsCompact C)
    (hA : A ⊆ C) (hf : ContinuousOn f C) (hmark : ∀ z ∈ C, z ∈ E ↔ f z ∈ E') :
    MapsRingEnd f A E E' := by
  intro B hB
  have hc := closure_minimal (hB.trans hA) hC.isClosed
  have him : f '' closure B = closure (f '' B) := by
    apply (hf.mono hc).image_closure.antisymm
    exact closure_minimal (image_mono subset_closure)
      (((hC.of_isClosed_subset isClosed_closure hc).image_of_continuousOn (hf.mono hc)).isClosed)
  rw [← him]
  constructor
  · rintro ⟨z, hz, he⟩
    exact ⟨f z, ⟨z, hz, rfl⟩, (hmark z (hc hz)).mp he⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
    exact ⟨z, hz, (hmark z (hc hz)).mpr he⟩

private theorem hit_of_end_contacts {γ : ℝ → ℂ} {K O B : Set ℂ}
    (hsep : Separates γ K O) (hc : IsClosed (range γ)) (hγ : range γ ⊆ O \ K)
    (hB : IsPreconnected B) (hi : (closure B ∩ K).Nonempty) (ho : (closure B ∩ Oᶜ).Nonempty) :
    (B ∩ range γ).Nonempty := by
  by_contra hmiss
  obtain ⟨x, hx, hxK⟩ := hi
  obtain ⟨y, hy, hyO⟩ := ho
  let P := insert x (insert y B)
  have hxP : x ∈ P := mem_insert _ _
  have hyP : y ∈ P := mem_insert_of_mem _ (mem_insert _ _)
  have hp : IsPreconnected P := hB.subset_closure
    ((subset_insert _ _).trans (subset_insert _ _))
    (insert_subset hx (insert_subset hy subset_closure))
  have hsub : P ⊆ (range γ)ᶜ := by
    refine insert_subset (fun h => (hγ h).2 hxK) (insert_subset (fun h => hyO (hγ h).1) ?_)
    exact fun z hz h => hmiss ⟨z, hz, h⟩
  let D := connectedComponentIn (range γ)ᶜ x
  have hD := hp.subset_connectedComponentIn hxP hsub
  have hpc : IsPathConnected D := (hc.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected).mp
    (isConnected_connectedComponentIn_iff.mpr (hsub hxP))
  obtain ⟨p, hpath⟩ := hpc.joinedIn x (hD hxP) y (hD hyP)
  obtain ⟨t, ht, s, hs⟩ := hsep x hxK y hyO 0 1 p.extend zero_le_one
    p.continuous_extend.continuousOn p.extend_zero p.extend_one
  exact (connectedComponentIn_subset _ _ (hpath ⟨t, ht⟩))
    ⟨s, hs.symm.trans (p.extend_apply ht)⟩

/-- Separation transport using only the inverse on the open target ring and the end
contacts of subsets there. Both orders of the marks are allowed. -/
theorem Separates.image_openRing {γ : ℝ → ℂ} {K O K' O' : Set ℂ} {f g : ℂ → ℂ}
    (hsep : Separates γ K O) (hc : IsClosed (range γ)) (hγ : range γ ⊆ O \ K)
    (hK' : IsClosed K') (hO' : IsOpen O') (hKO' : K' ⊆ O')
    (hg : ContinuousOn g (O' \ K')) (hfg : RightInvOn g f (O' \ K'))
    (hends : (MapsRingEnd g (O' \ K') K' K ∧ MapsRingEnd g (O' \ K') O'ᶜ Oᶜ) ∨
      (MapsRingEnd g (O' \ K') K' Oᶜ ∧ MapsRingEnd g (O' \ K') O'ᶜ K)) :
    Separates (f ∘ γ) K' O' := by
  rintro _ hz _ hw a b p hab hp rfl rfl
  obtain ⟨u, v, hau, huv, hvb, hu, hv, hopen, -⟩ :=
    exists_annular_subinterval hK' hO' hKO' hab hp hz hw
  let B := p '' Ioo u v
  have hB : B ⊆ O' \ K' := hopen.image_subset
  have hcont : ContinuousOn p (closure (Ioo u v)) := by
    rw [closure_Ioo huv.ne]
    exact hp.mono (Icc_subset_Icc hau hvb)
  have hcl : p '' Icc u v ⊆ closure B := by
    simpa only [closure_Ioo huv.ne] using hcont.image_closure
  have hi : (closure B ∩ K').Nonempty :=
    ⟨p u, hcl ⟨u, left_mem_Icc.mpr huv.le, rfl⟩, hK'.frontier_subset hu⟩
  have ho : (closure B ∩ O'ᶜ).Nonempty :=
    ⟨p v, hcl ⟨v, right_mem_Icc.mpr huv.le, rfl⟩, (hO'.frontier_eq ▸ hv).2⟩
  have hpc : IsPreconnected (g '' B) := (isPreconnected_Ioo.image p
    (hcont.mono subset_closure)).image g (hg.mono hB)
  have hit : ((g '' B) ∩ range γ).Nonempty := by
    rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hit_of_end_contacts hsep hc hγ hpc ((h₁ B hB).mp hi) ((h₂ B hB).mp ho)
    · exact hit_of_end_contacts hsep hc hγ hpc ((h₂ B hB).mp ho) ((h₁ B hB).mp hi)
  obtain ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, s, hs⟩ := hit
  exact ⟨t, ⟨hau.trans ht.1.le, ht.2.le.trans hvb⟩, s, (hfg (hopen ht)).symm.trans (congrArg f hs.symm)⟩

private theorem width_openRing_le {K O K' O' : Set ℂ} {f g : ℂ → ℂ}
    (qf : QcEmbedding (O \ K) f 1) (hf : MapsTo f (O \ K) (O' \ K'))
    (hK' : IsClosed K') (hO' : IsOpen O') (hKO' : K' ⊆ O')
    (hg : ContinuousOn g (O' \ K')) (hfg : RightInvOn g f (O' \ K'))
    (hends : (MapsRingEnd g (O' \ K') K' K ∧ MapsRingEnd g (O' \ K') O'ᶜ Oᶜ) ∨
      (MapsRingEnd g (O' \ K') K' Oᶜ ∧ MapsRingEnd g (O' \ K') O'ᶜ K)) :
    extWidth volume (loopFamily (O \ K) K O) ≤ extWidth volume (loopFamily (O' \ K') K' O') := by
  let F := Foundations.Qc.extendByZero (O \ K) f
  have qF : QcEmbedding (O \ K) F 1 := Foundations.Qc.qcEmbedding_extendByZero qf
  have hm : Measurable F := Foundations.Qc.measurable_extendByZero qf.isOpen qf.contDiffOn.continuousOn
  refine (extWidth_le_of_qcEmbedding (ΓY := loopFamily (O' \ K') K' O') qF one_pos hm ?_ ?_).trans
    (by simp)
  · rintro _ ⟨γ, hγ, hA, -, rfl⟩
    exact loopMeasure_compl_eq_zero hγ qf.isOpen.measurableSet hA
  · rintro _ ⟨γ, hγ, hA, hs, rfl⟩
    have hr : range γ = γ '' Icc 0 1 := by
      refine subset_antisymm ?_ (image_subset_range ..)
      rintro _ ⟨t, rfl⟩
      exact hγ.exists_mem_Icc t
    have hc : IsClosed (range γ) := hr ▸ (isCompact_Icc.image hγ.continuous).isClosed
    have him := hs.image_openRing hc (range_subset_iff.mpr hA) hK' hO' hKO' hg hfg hends
    have heq : F ∘ γ = f ∘ γ := funext fun t => Foundations.Qc.extendByZero_eq (hA t)
    exact ⟨loopMeasure (F ∘ γ),
      ⟨F ∘ γ, hγ.comp_contDiffOn qF.contDiffOn hA, fun t => heq ▸ hf (hA t), heq ▸ him, rfl⟩,
      loopMeasure_comp_le qF.isOpen qF.contDiffOn hm hγ hA⟩

/-- A biholomorphism of the open rings preserves their actual separating loop widths
when it identifies the two marked ends, in either order, by closure contact. -/
theorem extWidth_loopFamily_openRing_eq {K O K' O' : Set ℂ} {f g : ℂ → ℂ}
    (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hK' : IsClosed K') (hO' : IsOpen O') (hKO' : K' ⊆ O')
    (hf : DifferentiableOn ℂ f (O \ K)) (hg : DifferentiableOn ℂ g (O' \ K'))
    (hfmap : MapsTo f (O \ K) (O' \ K')) (hgmap : MapsTo g (O' \ K') (O \ K))
    (hgf : LeftInvOn g f (O \ K)) (hfg : RightInvOn g f (O' \ K'))
    (hends : (MapsRingEnd f (O \ K) K K' ∧ MapsRingEnd f (O \ K) Oᶜ O'ᶜ) ∨
      (MapsRingEnd f (O \ K) K O'ᶜ ∧ MapsRingEnd f (O \ K) Oᶜ K')) :
    extWidth volume (loopFamily (O' \ K') K' O') = extWidth volume (loopFamily (O \ K) K O) := by
  obtain ⟨qf, qg⟩ := Foundations.Hyp.qcEmbedding_one_of_biholomorphic (hO.sdiff hK) (hO'.sdiff hK')
    hf hg hfmap hgmap hgf hfg
  apply le_antisymm
  · exact width_openRing_le qg hgmap hK hO hKO hf.continuousOn hgf hends
  · apply width_openRing_le qf hfmap hK' hO' hKO' hg.continuousOn hfg
    exact hends.imp (fun h => ⟨h.1.symm hgmap hfg, h.2.symm hgmap hfg⟩)
      (fun h => ⟨h.2.symm hgmap hfg, h.1.symm hgmap hfg⟩)

end MLC.Research
