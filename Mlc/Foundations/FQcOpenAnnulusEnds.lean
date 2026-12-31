import Mlc.Foundations.FQcOpenAnnulusBound
import Mlc.Foundations.FRiemInverse
import Mlc.Research.RoundAnnulus
import TauCeti.Analysis.Complex.Annulus.Basic

/-!
# Automatic end correspondence for an open round annulus

The compact separator is inspired by Kaarel Kurik's proof of
MLC.Funnel.modGE_of_isMod (mandelbrot-mlc, MLC/Funnel.lean, Apache-2.0).
We use properness to pull it back and use preconnectedness of open annuli
from the Tau Ceti contributors (Annulus/Basic.lean, Apache-2.0).
Relative compactness on each side detects end contact for arbitrary subsets.
The map is only evaluated on the open annulus.
-/

namespace MLC.Foundations.Qc

open MeasureTheory Set Metric MLC.Research

variable {f g : ℂ → ℂ} {A D K O : Set ℂ} {r R : ℝ}

/-- For images avoiding a closed mark, contact with it is exactly contact
with its frontier. This also applies to the closed complement of an open set. -/
theorem mapsRingEnd_frontier_iff {E T : Set ℂ} (hT : IsClosed T) (hm : MapsTo f A Tᶜ) :
    MapsRingEnd f A E (frontier T) ↔ MapsRingEnd f A E T := by
  have contact (B : Set ℂ) (hB : B ⊆ A) :
      (closure (f '' B) ∩ frontier T).Nonempty ↔ (closure (f '' B) ∩ T).Nonempty := by
    have hc : closure (f '' B) ⊆ (interior T)ᶜ := by
      rw [← closure_compl]
      exact closure_mono ((image_mono hB).trans hm.image_subset)
    constructor
    · rintro ⟨z, hz, ht⟩
      exact ⟨z, hz, hT.frontier_subset ht⟩
    · rintro ⟨z, hz, ht⟩
      exact ⟨z, hz, subset_closure ht, hc hz⟩
  exact ⟨fun h B hB => (h B hB).trans (contact B hB),
    fun h B hB => (h B hB).trans (contact B hB).symm⟩

-- A subset whose closure stays inside the bounded domain has compact closure
-- there. Apply this in both directions, even when the subset is not closed.
private lemma closure_image_inside {S : Set ℂ} (hb : Bornology.IsBounded A)
    (hf : ContinuousOn f A) (hm : MapsTo f A D) (hs : closure S ⊆ A) :
    closure (f '' S) ⊆ D := by
  have hc : IsCompact (closure S) := (hb.subset (subset_closure.trans hs)).isCompact_closure
  have hi := (hc.image_of_continuousOn (hf.mono hs)).isClosed
  exact (closure_minimal (image_mono subset_closure) hi).trans
    ((image_mono hs).trans hm.image_subset)

-- Split a test set B into a part S that can escape only at E and a
-- remainder covered by Q that cannot approach E.
private lemma contact_iff_escape {B S Q E : Set ℂ} (hs : S ⊆ B) (hcover : B ⊆ S ∪ Q)
    (ha : Disjoint A E) (hp : closure S ⊆ A ∪ E) (hq : Disjoint (closure Q) E) :
    (closure B ∩ E).Nonempty ↔ ¬ closure S ⊆ A := by
  constructor
  · rintro ⟨z, hz, he⟩ hin
    have h := closure_mono hcover hz
    rw [closure_union] at h
    rcases h with h | h
    · exact disjoint_left.mp ha (hin h) he
    · exact disjoint_left.mp hq h he
  · intro h
    by_contra hn
    apply h
    intro z hz
    rcases hp hz with h | h
    · exact h
    · exact (hn ⟨z, closure_mono hs hz, h⟩).elim

private lemma mapsRingEnd_of_cover {P Q E T : Set ℂ}
    (ha : Bornology.IsBounded A) (hd : Bornology.IsBounded D)
    (hf : ContinuousOn f A) (hm : MapsTo f A D)
    (hpull : ∀ C ⊆ D, IsCompact C → IsCompact (A ∩ f ⁻¹' C))
    (hcover : A ⊆ P ∪ Q) (he : Disjoint A E) (ht : Disjoint D T)
    (hp : closure P ⊆ A ∪ E) (hfp : closure (f '' P) ⊆ D ∪ T)
    (hq : Disjoint (closure Q) E) (hfq : Disjoint (closure (f '' Q)) T) :
    MapsRingEnd f A E T := by
  intro B hB
  have hs : B ∩ P ⊆ B := inter_subset_left
  have hc : B ⊆ (B ∩ P) ∪ Q := by
    intro z hz
    rcases hcover (hB hz) with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr h
  have hfc : f '' B ⊆ f '' (B ∩ P) ∪ f '' Q := by
    rw [← image_union]
    exact image_mono hc
  rw [contact_iff_escape hs hc he ((closure_mono inter_subset_right).trans hp) hq,
    contact_iff_escape (image_mono hs) hfc ht
      ((closure_mono (image_mono inter_subset_right)).trans hfp) hfq]
  apply not_congr
  refine ⟨closure_image_inside ha hf hm, fun h => ?_⟩
  have hcompact := hpull _ h (hd.subset (subset_closure.trans h)).isCompact_closure
  have hsub : B ∩ P ⊆ A ∩ f ⁻¹' closure (f '' (B ∩ P)) :=
    fun _ hz => ⟨hB hz.1, subset_closure (mem_image_of_mem f hz)⟩
  exact (closure_minimal hsub hcompact.isClosed).trans inter_subset_left

private lemma round_as_diff (r R : ℝ) :
    openRoundAnnulus r R = ball (0 : ℂ) R \ closedBall 0 r :=
  (TauCeti.Complex.ball_diff_closedBall_eq_preimage r R).symm

-- The target has points of contact with both of its marks, even when the
-- inner compact set has empty interior or the outer boundary is irregular.
private lemma ring_contacts (hk : IsCompact K) (hne : K.Nonempty)
    (ho : IsOpen O) (hb : Bornology.IsBounded O) (hko : K ⊆ O) :
    (closure (O \ K) ∩ K).Nonempty ∧ (closure (O \ K) ∩ Oᶜ).Nonempty := by
  constructor
  · obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hne, hk.ne_univ⟩
    have hxk := hk.isClosed.frontier_subset hx
    have hxc : x ∈ closure Kᶜ := by
      rw [closure_compl]
      exact hx.2
    refine ⟨x, ?_, hxk⟩
    change x ∈ closure (O ∩ Kᶜ)
    exact ho.inter_closure ⟨hko hxk, hxc⟩
  · have hnu : O ≠ univ := fun h => hb.isCompact_closure.ne_univ (by rw [h, closure_univ])
    obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hne.mono hko, hnu⟩
    rw [ho.frontier_eq] at hx
    refine ⟨x, ?_, hx.2⟩
    change x ∈ closure (O ∩ Kᶜ)
    rw [inter_comm]
    exact hk.isClosed.isOpen_compl.inter_closure ⟨fun h => hx.2 (hko h), hx.1⟩

-- Enclose the inverse image of the shell in a compact middle band. The two
-- collars can be arbitrarily thin and are disjoint from that inverse image.
private lemma round_collars (hr : 0 < r) {C : Set ℂ} (hc : IsCompact C)
    (hne : C.Nonempty) (hca : C ⊆ openRoundAnnulus r R) :
    ∃ L H M : Set ℂ, IsCompact M ∧ M ⊆ openRoundAnnulus r R ∧
      openRoundAnnulus r R ⊆ (L ∪ M) ∪ (H ∪ M) ∧
      (L ⊆ openRoundAnnulus r R ∧ IsPreconnected L ∧ Disjoint L C ∧
        closure L ⊆ openRoundAnnulus r R ∪ closedBall 0 r) ∧
      (H ⊆ openRoundAnnulus r R ∧ IsPreconnected H ∧ Disjoint H C ∧
        closure H ⊆ openRoundAnnulus r R ∪ (ball 0 R)ᶜ) := by
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
  have hxA := hca hx
  have hyA := hca hy
  let M := closedBall (0 : ℂ) ‖y‖ \ ball 0 ‖x‖
  refine ⟨openRoundAnnulus r ‖x‖, openRoundAnnulus ‖y‖ R, M,
    (isCompact_closedBall (0 : ℂ) ‖y‖).diff isOpen_ball, ?_, ?_,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    exact ⟨hxA.1.trans_le (le_of_not_gt (fun h => hz.2 (mem_ball_zero_iff.mpr h))),
      (mem_closedBall_zero_iff.mp hz.1).trans_lt hyA.2⟩
  · intro z hz
    rcases lt_or_ge ‖z‖ ‖x‖ with h | h
    · exact Or.inl (Or.inl ⟨hz.1, h⟩)
    rcases lt_or_ge ‖y‖ ‖z‖ with h' | h'
    · exact Or.inr (Or.inl ⟨h', hz.2⟩)
    exact Or.inl (Or.inr ⟨mem_closedBall_zero_iff.mpr h',
      fun hlt => h.not_gt (mem_ball_zero_iff.mp hlt)⟩)
  · exact fun _ hz => ⟨hz.1, hz.2.trans hxA.2⟩
  · rw [round_as_diff]
    exact TauCeti.Complex.isPreconnected_ball_diff_closedBall hr.le _
  · exact disjoint_left.mpr fun _ hz hc => hz.2.not_ge (hmin hc)
  · have hsub : openRoundAnnulus r ‖x‖ ⊆ closedBall 0 ‖x‖ :=
      fun _ hz => mem_closedBall_zero_iff.mpr hz.2.le
    intro z hz
    have hle := mem_closedBall_zero_iff.mp (closure_minimal hsub isClosed_closedBall hz)
    rcases lt_or_ge r ‖z‖ with h | h
    · exact Or.inl ⟨h, hle.trans_lt hxA.2⟩
    · exact Or.inr (mem_closedBall_zero_iff.mpr h)
  · exact fun _ hz => ⟨hyA.1.trans hz.1, hz.2⟩
  · rw [round_as_diff]
    exact TauCeti.Complex.isPreconnected_ball_diff_closedBall (norm_nonneg y) _
  · exact disjoint_left.mpr fun _ hz hc => hz.1.not_ge (hmax hc)
  · have hsub : openRoundAnnulus ‖y‖ R ⊆ (ball 0 ‖y‖)ᶜ :=
      fun _ hz h => hz.1.le.not_gt (mem_ball_zero_iff.mp h)
    intro z hz
    have hle : ‖y‖ ≤ ‖z‖ := le_of_not_gt fun h =>
      closure_minimal hsub isOpen_ball.isClosed_compl hz (mem_ball_zero_iff.mpr h)
    rcases lt_or_ge ‖z‖ R with h | h
    · exact Or.inl ⟨hyA.1.trans_le hle, h⟩
    · exact Or.inr fun hz => h.not_gt (mem_ball_zero_iff.mp hz)

-- The two connected collars miss the shell, hence each image stays on
-- one side. Adding the compact middle band back introduces no end contact.
private lemma collar_image {U L M : Set ℂ}
    (hu : IsOpen U) (hku : K ⊆ U) (huo : closure U ⊆ O)
    (hf : ContinuousOn f A) (hm : MapsTo f A (O \ K))
    (hmc : IsCompact M) (hma : M ⊆ A) (hla : L ⊆ A) (hl : IsPreconnected L)
    (hmiss : Disjoint L (A ∩ f ⁻¹' (closure U \ U))) :
    closure (f '' (L ∪ M)) ⊆ (O \ K) ∪ K ∨
      closure (f '' (L ∪ M)) ⊆ (O \ K) ∪ Oᶜ := by
  have hsub : f '' L ⊆ U ∪ (closure U)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases h : f z ∈ U
    · exact Or.inl h
    · exact Or.inr fun hc => disjoint_left.mp hmiss hz ⟨hla hz, hc, h⟩
  have hdis : Disjoint U (closure U)ᶜ :=
    disjoint_left.mpr fun _ hz hn => hn (subset_closure hz)
  have hmid : f '' M ⊆ O \ K := (image_mono hma).trans hm.image_subset
  rw [image_union, closure_union, (hmc.image_of_continuousOn (hf.mono hma)).isClosed.closure_eq]
  rcases (hl.image f (hf.mono hla)).subset_or_subset hu isClosed_closure.isOpen_compl
      hdis hsub with hi | ho
  · left
    refine union_subset ?_ (hmid.trans subset_union_left)
    intro z hz
    by_cases h : z ∈ K
    · exact Or.inr h
    · exact Or.inl ⟨huo (closure_mono hi hz), h⟩
  · right
    refine union_subset ?_ (hmid.trans subset_union_left)
    have hc : closure (f '' L) ⊆ Uᶜ :=
      closure_minimal (fun _ hz hu => ho hz (subset_closure hu)) hu.isClosed_compl
    intro z hz
    by_cases h : z ∈ O
    · exact Or.inl ⟨h, fun hk => hc hz (hku hk)⟩
    · exact Or.inr h

private lemma misses_other_mark {X Y Z T : Set ℂ}
    (hx : X ⊆ Y ∪ Z) (hy : Disjoint Y T) (hz : Disjoint Z T) : Disjoint X T := by
  refine disjoint_left.mpr fun x h ht => ?_
  rcases hx h with h | h
  · exact disjoint_left.mp hy h ht
  · exact disjoint_left.mp hz h ht

-- Both target marks are approached. Surjectivity therefore rules out
-- assigning both collars to the same mark.
private lemma match_collars {P Q E F I J : Set ℂ}
    (ha : Bornology.IsBounded A) (hd : Bornology.IsBounded D)
    (hf : ContinuousOn f A) (hm : MapsTo f A D)
    (hpull : ∀ C ⊆ D, IsCompact C → IsCompact (A ∩ f ⁻¹' C))
    (hsurj : SurjOn f A D)
    (he : Disjoint A E) (hF : Disjoint A F) (hef : Disjoint E F)
    (hi : Disjoint D I) (hj : Disjoint D J) (hij : Disjoint I J)
    (hdi : (closure D ∩ I).Nonempty) (hdj : (closure D ∩ J).Nonempty)
    (hc : A ⊆ P ∪ Q) (hp : closure P ⊆ A ∪ E) (hq : closure Q ⊆ A ∪ F)
    (hfp : closure (f '' P) ⊆ D ∪ I ∨ closure (f '' P) ⊆ D ∪ J)
    (hfq : closure (f '' Q) ⊆ D ∪ I ∨ closure (f '' Q) ⊆ D ∪ J) :
    (MapsRingEnd f A E I ∧ MapsRingEnd f A F J) ∨
      (MapsRingEnd f A E J ∧ MapsRingEnd f A F I) := by
  have hfull : closure D ⊆ closure (f '' P) ∪ closure (f '' Q) := by
    rw [← closure_union, ← image_union]
    exact closure_mono (Subset.trans hsurj (image_mono hc))
  have pair {X Y : Set ℂ} (hx : Disjoint D X) (hy : Disjoint D Y) (hxy : Disjoint X Y)
      (hp' : closure (f '' P) ⊆ D ∪ X) (hq' : closure (f '' Q) ⊆ D ∪ Y) :
      MapsRingEnd f A E X ∧ MapsRingEnd f A F Y :=
    ⟨mapsRingEnd_of_cover ha hd hf hm hpull hc he hx hp hp'
      (misses_other_mark hq he hef.symm) (misses_other_mark hq' hx hxy.symm),
     mapsRingEnd_of_cover ha hd hf hm hpull (hc.trans (union_comm P Q).subset) hF hy hq hq'
      (misses_other_mark hp hF hef) (misses_other_mark hp' hy hxy)⟩
  rcases hfp with hp' | hp' <;> rcases hfq with hq' | hq'
  · obtain ⟨z, hz, hzj⟩ := hdj
    exact (disjoint_left.mp (misses_other_mark (hfull.trans (union_subset hp' hq')) hj hij)
      hz hzj).elim
  · exact Or.inl (pair hi hj hij hp' hq')
  · exact Or.inr (pair hj hi hij.symm hp' hq')
  · obtain ⟨z, hz, hzi⟩ := hdi
    exact (disjoint_left.mp (misses_other_mark (hfull.trans (union_subset hp' hq')) hi hij.symm)
      hz hzi).elim

/-- Translate both possible orderings of the frontier marks to the complementary
marks used for separating loops. The source marks need no change. -/
theorem mapsRingEnd_pair_frontier_iff {E F : Set ℂ} (hk : IsClosed K) (ho : IsOpen O)
    (hm : MapsTo f A (O \ K)) :
    ((MapsRingEnd f A E (frontier K) ∧ MapsRingEnd f A F (frontier O)) ∨
      (MapsRingEnd f A E (frontier O) ∧ MapsRingEnd f A F (frontier K))) ↔
    ((MapsRingEnd f A E K ∧ MapsRingEnd f A F Oᶜ) ∨
      (MapsRingEnd f A E Oᶜ ∧ MapsRingEnd f A F K)) := by
  have hmk : MapsTo f A Kᶜ := fun _ h => (hm h).2
  have hmo : MapsTo f A (Oᶜ)ᶜ := fun _ h => fun hn => hn (hm h).1
  have outer_contact (X : Set ℂ) : MapsRingEnd f A X (frontier O) ↔ MapsRingEnd f A X Oᶜ := by
    simpa only [frontier_compl] using
      (mapsRingEnd_frontier_iff (E := X) ho.isClosed_compl hmo)
  exact or_congr (and_congr (mapsRingEnd_frontier_iff hk hmk) (outer_contact F))
    (and_congr (outer_contact E) (mapsRingEnd_frontier_iff hk hmk))

/-- A proper continuous surjection from the open annulus matches its ends in
one of the two orders. The preimage of a compact separator controls both
collars, and properness detects escape for arbitrary subsets of either collar. -/
theorem mapsRingEnd_openRoundAnnulus_of_proper (hr : 0 < r) (hrR : r < R)
    (hk : IsCompact K) (hne : K.Nonempty) (ho : IsOpen O)
    (hb : Bornology.IsBounded O) (hko : K ⊆ O)
    (hf : ContinuousOn f (openRoundAnnulus r R))
    (hm : MapsTo f (openRoundAnnulus r R) (O \ K))
    (hsurj : SurjOn f (openRoundAnnulus r R) (O \ K))
    (hpull : ∀ C ⊆ O \ K, IsCompact C → IsCompact (openRoundAnnulus r R ∩ f ⁻¹' C)) :
    (MapsRingEnd f (openRoundAnnulus r R) (closedBall 0 r) (frontier K) ∧
     MapsRingEnd f (openRoundAnnulus r R) (ball 0 R)ᶜ (frontier O)) ∨
    (MapsRingEnd f (openRoundAnnulus r R) (closedBall 0 r) (frontier O) ∧
     MapsRingEnd f (openRoundAnnulus r R) (ball 0 R)ᶜ (frontier K)) := by
  apply (mapsRingEnd_pair_frontier_iff hk.isClosed ho hm).mpr
  obtain ⟨U, hu, hku, huo, huc⟩ := exists_open_between_and_isCompact_closure hk ho hko
  have hs : closure U \ U ⊆ O \ K := fun _ h => ⟨huo h.1, fun hk => h.2 (hku hk)⟩
  have hsc : IsCompact (closure U \ U) := huc.diff hu
  have hsn : (closure U \ U).Nonempty := by
    rw [← hu.frontier_eq]
    exact nonempty_frontier_iff.mpr ⟨hne.mono hku,
      fun h => huc.ne_univ (by rw [h, closure_univ])⟩
  obtain ⟨L, H, M, hmc, hma, hcov, ⟨hla, hl, hlc, hle⟩, ⟨hha, hh, hhc, hhf⟩⟩ :=
    round_collars hr (hpull _ hs hsc) (by
      obtain ⟨y, hy⟩ := hsn
      obtain ⟨z, hz, rfl⟩ := hsurj (hs hy)
      exact ⟨z, hz, hy⟩) inter_subset_left
  have hadd {P E : Set ℂ} (hp : closure P ⊆ openRoundAnnulus r R ∪ E) :
      closure (P ∪ M) ⊆ openRoundAnnulus r R ∪ E := by
    rw [closure_union, hmc.isClosed.closure_eq]
    exact union_subset hp (hma.trans subset_union_left)
  have ha : Bornology.IsBounded (openRoundAnnulus r R) := by
    rw [round_as_diff]
    exact (isBounded_ball (x := (0 : ℂ)) (r := R)).subset sdiff_subset
  obtain ⟨hi, hj⟩ := ring_contacts hk hne ho hb hko
  refine match_collars ha (hb.subset sdiff_subset) hf hm hpull hsurj ?_ ?_ ?_ ?_ ?_ ?_
    hi hj hcov (hadd hle) (hadd hhf)
    (collar_image hu hku huo hf hm hmc hma hla hl hlc)
    (collar_image hu hku huo hf hm hmc hma hha hh hhc)
  · exact disjoint_left.mpr fun _ hz h => hz.1.not_ge (mem_closedBall_zero_iff.mp h)
  · exact disjoint_left.mpr fun _ hz h => h (mem_ball_zero_iff.mpr hz.2)
  · exact disjoint_left.mpr fun _ hz h => h (closedBall_subset_ball hrR hz)
  · exact disjoint_left.mpr fun _ hz h => hz.2 h
  · exact disjoint_left.mpr fun _ hz h => h hz.1
  · exact disjoint_left.mpr fun _ hz h => h (hko hz)

/-- The relative preimage of a compact set under a homeomorphism of subsets
is the image of that set under the continuous inverse. -/
lemma isCompact_preimage_of_inverse (hg : ContinuousOn g D) (hn : MapsTo g D A)
    (hgf : LeftInvOn g f A) (hfg : RightInvOn g f D)
    (C : Set ℂ) (hC : C ⊆ D) (hc : IsCompact C) : IsCompact (A ∩ f ⁻¹' C) := by
  have heq : A ∩ f ⁻¹' C = g '' C := by
    ext z
    constructor
    · intro hz
      exact ⟨f z, hz.2, hgf hz.1⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hn (hC hy), show f (g y) ∈ C by rwa [hfg (hC hy)]⟩
  rw [heq]
  exact hc.image_of_continuousOn (hg.mono hC)

/-- A homeomorphism of the open rings identifies the ends, possibly exchanging
them. The inverse identities are required only on the respective open sets.
Connectedness of K is unnecessary. -/
theorem mapsRingEnd_openRoundAnnulus (hr : 0 < r) (hrR : r < R)
    (hk : IsCompact K) (hne : K.Nonempty) (ho : IsOpen O)
    (hb : Bornology.IsBounded O) (hko : K ⊆ O)
    (hf : ContinuousOn f (openRoundAnnulus r R)) (hg : ContinuousOn g (O \ K))
    (hm : MapsTo f (openRoundAnnulus r R) (O \ K))
    (hn : MapsTo g (O \ K) (openRoundAnnulus r R))
    (hgf : LeftInvOn g f (openRoundAnnulus r R)) (hfg : RightInvOn g f (O \ K)) :
    (MapsRingEnd f (openRoundAnnulus r R) (closedBall 0 r) (frontier K) ∧
     MapsRingEnd f (openRoundAnnulus r R) (ball 0 R)ᶜ (frontier O)) ∨
    (MapsRingEnd f (openRoundAnnulus r R) (closedBall 0 r) (frontier O) ∧
     MapsRingEnd f (openRoundAnnulus r R) (ball 0 R)ᶜ (frontier K)) :=
  mapsRingEnd_openRoundAnnulus_of_proper hr hrR hk hne ho hb hko hf hm
    (fun y hy => ⟨g y, hn hy, hfg hy⟩) (isCompact_preimage_of_inverse hg hn hgf hfg)

/-- A holomorphic bijection onto the ring supplies both the joining bound
and the exact loop width. Boundedness gives finite area, and univalence
gives the holomorphic inverse. No marked-end data are inputs. -/
theorem openRoundAnnulus_join_le_and_loop_eq (hr : 0 < r) (hrR : r < R)
    (hk : IsCompact K) (hne : K.Nonempty) (ho : IsOpen O)
    (hb : Bornology.IsBounded O) (hko : K ⊆ O)
    (hf : DifferentiableOn ℂ f (openRoundAnnulus r R))
    (hi : InjOn f (openRoundAnnulus r R)) (him : f '' openRoundAnnulus r R = O \ K) :
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) ≤
      ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi)) ∧
    extWidth volume (loopFamily (O \ K) K O) =
      ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi)) := by
  have ha : IsOpen (openRoundAnnulus r R) := by
    rw [round_as_diff]
    exact isOpen_ball.sdiff isClosed_closedBall
  have hm : MapsTo f (openRoundAnnulus r R) (O \ K) := fun z hz =>
    him.subset ⟨z, hz, rfl⟩
  obtain ⟨_, g, hg, hn, hgf, hfg⟩ := MLC.Foundations.Riem.exists_holomorphic_inverse ha hf hi
  rw [him] at hg hn hfg
  have ends := mapsRingEnd_openRoundAnnulus hr hrR hk hne ho hb hko
    hf.continuousOn hg.continuousOn hm hn hgf hfg
  constructor
  · have harea : volume (f '' openRoundAnnulus r R) ≠ ⊤ := by
      rw [him]
      exact (hb.measure_lt_top.trans_le' (measure_mono sdiff_subset)).ne
    exact extLength_joinFamily_openRoundAnnulus_le hr hrR hf hi harea hk.isClosed ho hko hm ends
  · have marks := (mapsRingEnd_pair_frontier_iff hk.isClosed ho hm).mp ends
    rw [round_as_diff] at hf hm hn hgf marks
    exact (extWidth_loopFamily_openRing_eq isClosed_closedBall isOpen_ball
      (closedBall_subset_ball hrR) hk.isClosed ho hko hf hg hm hn hgf hfg marks).trans
        (extWidth_loopFamily_round_open (c := (0 : ℂ)) hr hrR)

end MLC.Foundations.Qc
