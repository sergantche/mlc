import Mlc.Foundations.FFormProperFibre
import Mlc.Foundations.FFormArea
import Mlc.Foundations.FWindHurwitz

/-!
# Fibre bounds for proper holomorphic maps

Rouché's theorem preserves the total zero order in small disjoint disks around a fibre.
Properness ensures these disks contain the entire fibre over every nearby value.
-/

namespace MLC.Foundations.Form.ProperHolomorphic

open Set Metric Filter Topology MeasureTheory MLC.Research

variable {f : ℂ → ℂ} {U V : Set ℂ}

/-- Total zero order of `f - w` on a set, expressed in the divisor convention of
`Wind.rouche_disc`. For the sets used below the divisor has finite support. -/
private noncomputable def zeroCount (f : ℂ → ℂ) (S : Set ℂ) (w : ℂ) : ℤ :=
  ∑ᶠ z, MeromorphicOn.divisor (fun t => f t - w) S z

private lemma analyticOnNhd_sub_const (h : ProperHolomorphic f U V) (w : ℂ) :
    AnalyticOnNhd ℂ (fun z => f z - w) U :=
  h.analyticOnNhd.sub analyticOnNhd_const

private lemma zeroCount_eq_sum (h : ProperHolomorphic f U V) {w : ℂ}
    {T : Finset ℂ} (hT : ∀ z ∈ U, f z = w → z ∈ T) {S : Set ℂ} (hS : S ⊆ U) :
    zeroCount f S w = ∑ z ∈ T, MeromorphicOn.divisor (fun t => f t - w) S z := by
  classical
  apply finsum_eq_sum_of_support_subset
  intro z hz
  have hzS := (MeromorphicOn.divisor _ S).supportWithinDomain hz
  apply hT z (hS hzS)
  by_contra hne
  have ha := (h.analyticOnNhd_sub_const w).mono hS
  apply hz
  rw [MeromorphicOn.divisor_apply ha.meromorphicOn hzS, (ha z hzS).meromorphicOrderAt_eq,
    (ha z hzS).analyticOrderAt_eq_zero.2 (sub_ne_zero.mpr hne)]
  rfl

/-- Properness excludes other preimages after taking an open neighbourhood of the whole fibre. -/
private lemma eventually_fibre_subset (h : ProperHolomorphic f U V) {w : ℂ} (hw : w ∈ V)
    {O : Set ℂ} (hO : IsOpen O) (hc : U ∩ f ⁻¹' {w} ⊆ O) :
    ∀ᶠ v in 𝓝 w, U ∩ f ⁻¹' {v} ⊆ O := by
  obtain ⟨r, hr, hK⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen_cod.mem_nhds hw)
  let A := (U ∩ f ⁻¹' closedBall w r) \ O
  have hA : IsCompact A := (h.proper _ hK (isCompact_closedBall _ _)).diff hO
  have him := hA.image_of_continuousOn (h.holo.continuousOn.mono (show A ⊆ U from
    fun _ hx => hx.1.1))
  have hwA : w ∉ f '' A := by
    rintro ⟨z, hz, hzw⟩
    exact hz.2 (hc ⟨hz.1.1, hzw⟩)
  filter_upwards [closedBall_mem_nhds w hr, him.isClosed.isOpen_compl.mem_nhds hwA] with v hv hvA
  intro z hz
  by_contra hno
  have he : f z = v := hz.2
  have hzK : f z ∈ closedBall w r := he.symm ▸ hv
  exact hvA ⟨z, ⟨⟨hz.1, hzK⟩, hno⟩, he⟩

/-- Sum the zero counts on disjoint pieces covering this fibre. -/
private lemma zeroCount_partition (h : ProperHolomorphic f U V) (hU : Bornology.IsBounded U)
    {w : ℂ} (I : Finset ℂ) (D : ℂ → Set ℂ) (hDU : ∀ i ∈ I, D i ⊆ U)
    (hdisj : (I : Set ℂ).PairwiseDisjoint D)
    (hcover : U ∩ f ⁻¹' {w} ⊆ ⋃ i ∈ I, D i) :
    zeroCount f U w = ∑ i ∈ I, zeroCount f (D i) w := by
  classical
  let T := (h.finite_fibre hU w).toFinset
  have hT : ∀ z ∈ U, f z = w → z ∈ T := fun z hz he =>
    (h.finite_fibre hU w).mem_toFinset.2 ⟨hz, he⟩
  rw [h.zeroCount_eq_sum hT Subset.rfl]
  calc
    _ = ∑ z ∈ T, ∑ i ∈ I, MeromorphicOn.divisor (fun t => f t - w) (D i) z := by
      apply Finset.sum_congr rfl
      intro z hz
      have hzF : z ∈ U ∩ f ⁻¹' {w} := (h.finite_fibre hU w).mem_toFinset.1 hz
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hcover hzF)
      rw [Finset.sum_eq_single_of_mem i hi]
      · have ha := h.analyticOnNhd_sub_const w
        rw [MeromorphicOn.divisor_apply ha.meromorphicOn hzF.1,
          MeromorphicOn.divisor_apply (ha.mono (hDU i hi)).meromorphicOn hzi]
      · intro j hj hji
        exact (MeromorphicOn.divisor _ _).apply_eq_zero_of_notMem
          (fun hzj => (Set.disjoint_left.1 (hdisj hj hi hji)) hzj hzi)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i hi => (h.zeroCount_eq_sum hT (hDU i hi)).symm

private lemma eventually_zeroCount_disk {c w : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ f (closedBall c r)) (hs : ∀ z ∈ sphere c r, f z ≠ w) :
    ∀ᶠ v in 𝓝 w, zeroCount f (closedBall c r) v = zeroCount f (closedBall c r) w := by
  have hg := ha.sub (analyticOnNhd_const (v := w))
  obtain ⟨p, hp, hmin⟩ := (isCompact_sphere c r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) (hg.continuousOn.mono sphere_subset_closedBall).norm
  have hpos : 0 < ‖f p - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hs p hp))
  filter_upwards [ball_mem_nhds w hpos] with v hv
  apply Wind.rouche_disc hr (ha.sub analyticOnNhd_const) hg
  intro z hz
  change ‖f z - v - (f z - w)‖ < ‖f z - w‖
  rw [show f z - v - (f z - w) = w - v by ring, norm_sub_rev]
  exact (show dist v w < _ from hv).trans_le (hmin hz)

private lemma eventually_zeroCount_eq (h : ProperHolomorphic f U V) (hU : Bornology.IsBounded U)
    {w : ℂ} (hw : w ∈ V) : ∀ᶠ v in 𝓝 w, zeroCount f U v = zeroCount f U w := by
  classical
  have hF := h.finite_fibre hU w
  let I := hF.toFinset
  obtain ⟨B, hB, hd⟩ := hF.t2_separation
  have disks (i) (hi : i ∈ I) : ∃ r : ℝ, 0 < r ∧ closedBall i r ⊆ B i ∩ U :=
    nhds_basis_closedBall.mem_iff.1 (((hB i).2.inter h.isOpen_dom).mem_nhds
      ⟨(hB i).1, (hF.mem_toFinset.1 hi).1⟩)
  choose! r hr hsub using disks
  let D i := closedBall i (r i)
  let O := ⋃ i ∈ I, ball i (r i)
  have hDU (i) (hi : i ∈ I) : D i ⊆ U := (hsub i hi).trans inter_subset_right
  have hdisj : (I : Set ℂ).PairwiseDisjoint D := by
    intro i hi j hj hij
    exact (hd (hF.mem_toFinset.1 hi) (hF.mem_toFinset.1 hj) hij).mono
      ((hsub i hi).trans inter_subset_left) ((hsub j hj).trans inter_subset_left)
  have hFO : U ∩ f ⁻¹' {w} ⊆ O := fun z hz => mem_iUnion₂.2 ⟨z, hF.mem_toFinset.2 hz,
    mem_ball_self (hr _ (hF.mem_toFinset.2 hz))⟩
  have hOD : O ⊆ ⋃ i ∈ I, D i := iUnion₂_mono fun _ _ => ball_subset_closedBall
  have hs (i) (hi : i ∈ I) : ∀ z ∈ sphere i (r i), f z ≠ w := by
    intro z hz he
    have hzD := sphere_subset_closedBall hz
    have hzI : z ∈ I := hF.mem_toFinset.2 ⟨hDU i hi hzD, he⟩
    have hzi : z ≠ i := by
      rintro rfl
      exact (hr _ hi).ne' (by simpa using (mem_sphere.1 hz).symm)
    exact (Set.disjoint_left.1 (hdisj hzI hi hzi)) (mem_closedBall_self (hr _ hzI).le) hzD
  have heach := I.eventually_all.2 fun i hi =>
    eventually_zeroCount_disk (hr i hi) (h.analyticOnNhd.mono (hDU i hi)) (hs i hi)
  filter_upwards [heach, h.eventually_fibre_subset hw (isOpen_biUnion fun _ _ => isOpen_ball) hFO]
    with v hv hcov
  rw [h.zeroCount_partition hU I D hDU hdisj (hcov.trans hOD),
    h.zeroCount_partition hU I D hDU hdisj (hFO.trans hOD)]
  exact Finset.sum_congr rfl hv

/-- The sum of the zero orders on the source is the same over any two target
values, including critical values. -/
theorem sum_divisor_eq_of_mem (h : ProperHolomorphic f U V) (hU : Bornology.IsBounded U)
    (hV : IsPreconnected V) {v w : ℂ} (hv : v ∈ V) (hw : w ∈ V) :
    ∑ᶠ z, MeromorphicOn.divisor (fun t => f t - v) U z =
      ∑ᶠ z, MeromorphicOn.divisor (fun t => f t - w) U z :=
  hV.constant (f := zeroCount f U) (fun _ hu =>
    (Filter.EventuallyEq.continuousAt (h.eventually_zeroCount_eq hU hu)).continuousWithinAt) hv hw

/-- For a proper holomorphic map with bounded source and preconnected target, the
number of distinct preimages is at most the size of any regular fibre. -/
theorem fibre_bound_of_regular_value (h : ProperHolomorphic f U V)
    (hU : Bornology.IsBounded U) (hV : IsPreconnected V) {w₀ : ℂ} (hw₀ : w₀ ∈ V)
    (hreg : ∀ z ∈ U, f z = w₀ → deriv f z ≠ 0) :
    ∀ w : ℂ, {z : ℂ | z ∈ U ∧ f z = w}.encard ≤
      ({z : ℂ | z ∈ U ∧ f z = w₀}.ncard : ℕ∞) := by
  classical
  let F (w : ℂ) := (h.finite_fibre hU w).toFinset
  have hmem (w z : ℂ) : z ∈ F w ↔ z ∈ U ∧ f z = w := (h.finite_fibre hU w).mem_toFinset
  have hsum (w) := h.zeroCount_eq_sum (T := F w) (fun z hz he => (hmem w z).2 ⟨hz, he⟩)
    (S := U) Subset.rfl
  have hsimple : zeroCount f U w₀ = (F w₀).card := by
    rw [hsum]
    calc
      _ = ∑ _z ∈ F w₀, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        obtain ⟨hu, he⟩ := (hmem _ _).1 hz
        have ho := (h.analyticOnNhd z hu).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
          (hreg z hu he)
        rw [he] at ho
        have ha := h.analyticOnNhd_sub_const w₀
        rw [MeromorphicOn.divisor_apply ha.meromorphicOn hu, (ha z hu).meromorphicOrderAt_eq, ho]
        rfl
      _ = _ := by simp
  intro w
  by_cases hw : w ∈ V
  · have hconst : zeroCount f U w = zeroCount f U w₀ := h.sum_divisor_eq_of_mem hU hV hw hw₀
    have hle : ((F w).card : ℤ) ≤ zeroCount f U w := by
      rw [hsum]
      calc
        _ = ∑ _z ∈ F w, (1 : ℤ) := by simp
        _ ≤ _ := by
          refine Finset.sum_le_sum fun z hz => ?_
          obtain ⟨hu, he⟩ := (hmem _ _).1 hz
          have ha := h.analyticOnNhd_sub_const w
          apply Wind.divisor_pos_of_eq_zero ha hu (sub_eq_zero.mpr he)
          rw [(ha z hu).meromorphicOrderAt_eq, ne_eq, ENat.map_eq_top_iff]
          intro ht
          exact h.not_eventuallyEq_const hU hu ((analyticOrderAt_eq_top.mp ht).mono
            fun t ht => (sub_eq_zero.mp ht).trans he.symm)
    rw [hconst, hsimple] at hle
    change (U ∩ f ⁻¹' {w}).encard ≤ ((U ∩ f ⁻¹' {w₀}).ncard : ℕ∞)
    rw [(h.finite_fibre hU w).encard_eq_coe_toFinset_card,
      ncard_eq_toFinset_card _ (h.finite_fibre hU w₀)]
    exact_mod_cast hle
  · have hempty : {z : ℂ | z ∈ U ∧ f z = w} = ∅ := eq_empty_iff_forall_notMem.2
      fun z hz => hw (hz.2 ▸ h.mapsTo hz.1)
    rw [hempty, encard_empty]
    exact zero_le _

/-- The sharp area factor supplied by a single regular fibre. -/
theorem areaMultiplicity_of_regular_value (h : ProperHolomorphic f U V)
    (hU : Bornology.IsBounded U) (hV : IsPreconnected V) {w₀ : ℂ} (hw₀ : w₀ ∈ V)
    (hreg : ∀ z ∈ U, f z = w₀ → deriv f z ≠ 0) :
    AreaMultiplicity (volume.restrict U) volume f (fun z => ENNReal.ofReal ‖deriv f z‖)
      {z : ℂ | z ∈ U ∧ f z = w₀}.ncard :=
  areaMultiplicity_of_fibre_bound h.isOpen_dom h.holo (h.fibre_bound_of_regular_value hU hV hw₀ hreg)

end MLC.Foundations.Form.ProperHolomorphic
