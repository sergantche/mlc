import Mlc.Foundations.FQcOpenAnnulusDuality
import Mlc.Foundations.FFormProperFibre

/-!
# Bounded multiplicity on rings with open annular charts

For a proper map between the open rings, compact preimages supply the
end correspondence. For a map on a neighbourhood carrying the closed
ring and its marks into the target, the joining-family comparison applies
directly. Neither argument needs boundary values of the charts.
-/

namespace MLC.Foundations.Qc

open Set Metric MeasureTheory Filter Topology MLC.Research
open scoped ENNReal

/-- A holomorphic parametrization of a bounded marked ring. All analytic
data live on the open annulus. -/
structure OpenRoundAnnulusChart (K O : Set ℂ) where
  compact_inner : IsCompact K
  nonempty_inner : K.Nonempty
  isOpen_outer : IsOpen O
  bounded_outer : Bornology.IsBounded O
  inner_subset_outer : K ⊆ O
  r : ℝ
  R : ℝ
  inner_pos : 0 < r
  inner_lt_outer : r < R
  chart : ℂ → ℂ
  holomorphic : DifferentiableOn ℂ chart (openRoundAnnulus r R)
  injOn : InjOn chart (openRoundAnnulus r R)
  image_ring : chart '' openRoundAnnulus r R = O \ K

namespace OpenRoundAnnulusChart

variable {K O : Set ℂ} (S : OpenRoundAnnulusChart K O)
include S

/-- Duality for the open chart, with the actual marked joining family. -/
theorem extLength_joinFamily_eq_extWidth :
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) =
      extWidth volume (loopFamily (O \ K) K O) :=
  extLength_joinFamily_eq_extWidth_openRoundAnnulus S.inner_pos S.inner_lt_outer
    S.compact_inner S.nonempty_inner S.isOpen_outer S.bounded_outer S.inner_subset_outer
    S.holomorphic S.injOn S.image_ring

private lemma preconnected : IsPreconnected (O \ K) := by
  rw [← S.image_ring]
  apply IsPreconnected.image _ S.chart S.holomorphic.continuousOn
  rw [← show ball (0 : ℂ) S.R \ closedBall 0 S.r = openRoundAnnulus S.r S.R from
    TauCeti.Complex.ball_diff_closedBall_eq_preimage S.r S.R]
  exact TauCeti.Complex.isPreconnected_ball_diff_closedBall S.inner_pos.le _

private lemma proper (C : Set ℂ) (hC : C ⊆ O \ K) (hc : IsCompact C) :
    IsCompact (openRoundAnnulus S.r S.R ∩ S.chart ⁻¹' C) := by
  have ha : IsOpen (openRoundAnnulus S.r S.R) := isOpen_Ioo.preimage continuous_norm
  obtain ⟨_, g, hg, hn, hgf, hfg⟩ :=
    Riem.exists_holomorphic_inverse ha S.holomorphic S.injOn
  rw [S.image_ring] at hg hn hfg
  exact isCompact_preimage_of_inverse hg.continuousOn hn hgf hfg C hC hc

end OpenRoundAnnulusChart

-- The image is open by the open mapping theorem. Over each closed ball
-- inside V it is relatively closed because the preimage is compact.
private lemma surjOn_of_proper {U V : Set ℂ} {f : ℂ → ℂ} (H : Form.ProperHolomorphic f U V)
    (hb : Bornology.IsBounded U) (hne : U.Nonempty) (hv : IsPreconnected V) :
    SurjOn f U V := by
  have hopen : IsOpen (f '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rcases (H.analyticOnNhd x hx).eventually_constant_or_nhds_le_map_nhds with h | h
    · exact (H.not_eventuallyEq_const hb hx h).elim
    exact h (image_mem_map (H.isOpen_dom.mem_nhds hx))
  have hcover : V ⊆ (f '' U) ∪ (closure (f '' U))ᶜ := by
    intro y hy
    by_cases h : y ∈ closure (f '' U)
    · left
      obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.mp (H.isOpen_cod.mem_nhds hy)
      have hc := (H.proper _ hrV (isCompact_closedBall _ _)).image_of_continuousOn
        (H.holo.continuousOn.mono inter_subset_left)
      have hs : ball y r ∩ f '' U ⊆ f '' (U ∩ f ⁻¹' closedBall y r) := by
        rintro _ ⟨hw, x, hx, rfl⟩
        exact ⟨x, ⟨hx, ball_subset_closedBall hw⟩, rfl⟩
      exact image_mono inter_subset_left (closure_minimal hs hc.isClosed
        (isOpen_ball.inter_closure ⟨mem_ball_self hr, h⟩))
    · exact Or.inr h
  rcases hv.subset_or_subset hopen isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun _ h hn => hn (subset_closure h)) hcover with h | h
  · exact h
  obtain ⟨x, hx⟩ := hne
  exact (h (H.mapsTo hx) (subset_closure (mem_image_of_mem f hx))).elim

variable {Ks Os Kt Ot : Set ℂ} {f : ℂ → ℂ} {d : ℕ}

/-- A proper holomorphic map of bounded marked rings increases separating
loop width by at most its fibre bound. No global measurability, end data,
boundary values or surjectivity are required. -/
theorem extWidth_loopFamily_le_of_proper_fibre_bound
    (S : OpenRoundAnnulusChart Ks Os) (T : OpenRoundAnnulusChart Kt Ot)
    (H : Form.ProperHolomorphic f (Os \ Ks) (Ot \ Kt))
    (hd : 0 < d) (hcard : ∀ w : ℂ, {z ∈ Os \ Ks | f z = w}.encard ≤ d) :
    extWidth volume (loopFamily (Ot \ Kt) Kt Ot) ≤
      d * extWidth volume (loopFamily (Os \ Ks) Ks Os) := by
  let A := openRoundAnnulus S.r S.R
  let F := f ∘ S.chart
  have hm : MapsTo S.chart A (Os \ Ks) := fun z hz => S.image_ring.subset ⟨z, hz, rfl⟩
  have hF : Form.ProperHolomorphic F A (Ot \ Kt) := by
    refine ⟨isOpen_Ioo.preimage continuous_norm, H.isOpen_cod, H.mapsTo.comp hm,
      H.holo.comp S.holomorphic hm, ?_⟩
    intro C hC hc
    have heq : A ∩ F ⁻¹' C = A ∩ S.chart ⁻¹' ((Os \ Ks) ∩ f ⁻¹' C) := by
      exact Subset.antisymm (fun _ h => ⟨h.1, hm h.1, h.2⟩) (fun _ h => ⟨h.1, h.2.2⟩)
    rw [heq]
    exact S.proper _ inter_subset_left (H.proper C hC hc)
  have hbound : Bornology.IsBounded A :=
    (isBounded_ball (x := (0 : ℂ)) (r := S.R)).subset fun _ hz => mem_ball_zero_iff.mpr hz.2
  have hne : A.Nonempty := by
    obtain ⟨s, hs, hs'⟩ := exists_between S.inner_lt_outer
    refine ⟨(s : ℂ), ?_⟩
    simpa only [A, openRoundAnnulus, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (S.inner_pos.trans hs)] using And.intro hs hs'
  have hsurj := surjOn_of_proper hF hbound hne T.preconnected
  have hends := mapsRingEnd_openRoundAnnulus_of_proper S.inner_pos S.inner_lt_outer
    T.compact_inner T.nonempty_inner T.isOpen_outer T.bounded_outer T.inner_subset_outer
    hF.holo.continuousOn hF.mapsTo hsurj hF.proper
  have harea : volume (F '' A) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (hF.mapsTo.image_subset.trans sdiff_subset))
      T.bounded_outer.measure_lt_top).ne
  have hcount (w : ℂ) : {z ∈ A | F z = w}.encard ≤ d := by
    let B := {z ∈ A | F z = w}
    have hinj : InjOn S.chart B := S.injOn.mono fun _ hz => hz.1
    have hsub : S.chart '' B ⊆ {z ∈ Os \ Ks | f z = w} := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hm hz.1, hz.2⟩
    exact hinj.encard_image.symm.trans_le ((encard_le_encard hsub).trans (hcard w))
  have hw := (openRoundAnnulus_join_le_and_loop_eq S.inner_pos S.inner_lt_outer
    S.compact_inner S.nonempty_inner S.isOpen_outer S.bounded_outer S.inner_subset_outer
    S.holomorphic S.injOn S.image_ring).2
  rw [← T.extLength_joinFamily_eq_extWidth, hw]
  exact extLength_joinFamily_openRoundAnnulus_le_of_fibre_bound S.inner_pos S.inner_lt_outer
    hF.holo hd hcount harea T.compact_inner.isClosed T.isOpen_outer T.inner_subset_outer
    hF.mapsTo hends

/-- The closed-ring map comparison also works with charts defined only on
the open rings. Here the map itself carries the two frontiers to their marks. -/
theorem extWidth_loopFamily_openChart_le_of_fibre_bound {U : Set ℂ}
    (S : OpenRoundAnnulusChart Ks Os) (T : OpenRoundAnnulusChart Kt Ot)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hfm : Measurable f)
    (hGU : closure Os \ interior Ks ⊆ U)
    (hG : MapsTo f (closure Os \ interior Ks) (closure Ot \ interior Kt))
    (hends : (MapsTo f (frontier Ks) (frontier Kt) ∧ MapsTo f (frontier Os) (frontier Ot)) ∨
      (MapsTo f (frontier Ks) (frontier Ot) ∧ MapsTo f (frontier Os) (frontier Kt)))
    (hd : 0 < d) (hcard : ∀ w : ℂ, {z ∈ U | f z = w}.encard ≤ d) :
    extWidth volume (loopFamily (Ot \ Kt) Kt Ot) ≤
      d * extWidth volume (loopFamily (Os \ Ks) Ks Os) := by
  rw [← T.extLength_joinFamily_eq_extWidth, ← S.extLength_joinFamily_eq_extWidth]
  exact extLength_joinFamily_le_of_fibre_bound T.compact_inner.isClosed T.isOpen_outer
    T.inner_subset_outer hU hf hfm hGU hG hends hd hcard

end MLC.Foundations.Qc
