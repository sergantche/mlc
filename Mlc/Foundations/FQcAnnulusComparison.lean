import Mlc.Foundations.FQcAnnularChart
import Mlc.Foundations.FQcAnnulus
import Mlc.Foundations.FQcCrossing
import Mlc.Foundations.FQcSmooth

/-!
# Crossing length and separating loop width on conformally parametrized annuli

On a marked ring with a supplied conformal chart, the crossing length on the closed ring
equals the separating loop width on the open ring. A holomorphic map of marked rings with
at most `d` preimages in its domain therefore increases loop width by at most a factor `d`.
-/

namespace MLC.Foundations.Qc

open Set Metric MeasureTheory MLC.Research
open scoped ENNReal

/-- A biholomorphic parametrization of a neighbourhood of a marked closed ring by a
neighbourhood of a nondegenerate round ring. Either correspondence of the ends is allowed. -/
structure RoundAnnulusChart (K O : Set ℂ) where
  isClosed_inner : IsClosed K
  isOpen_outer : IsOpen O
  inner_subset_outer : K ⊆ O
  r : ℝ
  R : ℝ
  inner_pos : 0 < r
  inner_lt_outer : r < R
  chart : OpenPartialHomeomorph ℂ ℂ
  holomorphic : DifferentiableOn ℂ chart chart.source
  holomorphic_inv : DifferentiableOn ℂ chart.symm chart.target
  measurable : Measurable chart
  measurable_inv : Measurable chart.symm
  ring_subset : closedAnnulus r R ⊆ chart.source
  image_ring : chart '' closedAnnulus r R = closure O \ interior K
  image_ends :
    (chart '' sphere 0 r = frontier K ∧ chart '' sphere 0 R = frontier O) ∨
    (chart '' sphere 0 r = frontier O ∧ chart '' sphere 0 R = frontier K)

/-- The marked closed ring for two concentric disks. -/
theorem closedAnnulus_eq_closure_diff_interior {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    closedAnnulus r R = closure (ball (0 : ℂ) R) \ interior (closedBall 0 r) := by
  rw [closure_ball _ (hr.trans hrR).ne', interior_closedBall _ hr.ne']
  ext z
  simp [closedAnnulus, and_comm]

/-- A joining trace meets both marked sets, independently of their order. -/
theorem joinFamily_comm (G E F : Set ℂ) : joinFamily G E F = joinFamily G F E := by
  ext γ
  simp only [joinFamily, mem_ofPred_eq, and_comm (a := (trace γ ∩ E).Nonempty)]

/-- The extremal length of the full marked crossing family on the closed ring equals the
extremal width of the actual separating C¹ loop family on its open ring. -/
theorem RoundAnnulusChart.extLength_joinFamily_eq_extWidth {K O : Set ℂ} (C : RoundAnnulusChart K O) :
    extLength volume (joinFamilyMeasures (closure O \ interior K) (frontier K) (frontier O)) =
      extWidth volume (loopFamily (O \ K) K O) := by
  let e := C.chart
  have hqc := IsQCOn.of_holomorphic e.open_source e.open_target C.holomorphic C.holomorphic_inv
    e.mapsTo e.symm.mapsTo (fun _ => e.left_inv) (fun _ => e.right_inv)
  have hi : sphere (0 : ℂ) C.r ⊆ e.source := fun z hz =>
    C.ring_subset ⟨(mem_sphere_zero_iff_norm.mp hz).ge, (mem_sphere_zero_iff_norm.mp hz).le.trans
      C.inner_lt_outer.le⟩
  have ho : sphere (0 : ℂ) C.R ⊆ e.source := fun z hz =>
    C.ring_subset ⟨C.inner_lt_outer.le.trans (mem_sphere_zero_iff_norm.mp hz).ge,
      (mem_sphere_zero_iff_norm.mp hz).le⟩
  have transport {E F : Set ℂ} (hE : e '' sphere 0 C.r = E) (hF : e '' sphere 0 C.R = F) :
      modulus (joinFamily (closure O \ interior K) E F) = modulus (annulusFamily C.r C.R) := by
    apply le_antisymm
    · have h := hqc.modulus_joinFamily_image_le C.ring_subset hi ho C.image_ring hE hF
      rw [ENNReal.coe_one, one_mul] at h
      exact h
    · have h := hqc.modulus_joinFamily_le_image C.ring_subset hi ho C.image_ring hE hF
      rw [ENNReal.coe_one, one_mul] at h
      exact h
  have hm : modulus (joinFamily (closure O \ interior K) (frontier K) (frontier O)) =
      modulus (annulusFamily C.r C.R) := by
    rcases C.image_ends with ⟨hE, hF⟩ | ⟨hE, hF⟩
    · exact transport hE hF
    · rw [joinFamily_comm]
      exact transport hE hF
  rw [modulus_annulusFamily C.inner_pos C.inner_lt_outer] at hm
  have hc := congrArg Inv.inv hm
  change ((extLength volume (joinFamilyMeasures _ _ _))⁻¹)⁻¹ = _ at hc
  have hlog := Real.log_pos ((one_lt_div C.inner_pos).2 C.inner_lt_outer)
  rw [inv_inv, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div] at hc
  have hround := closedAnnulus_eq_closure_diff_interior C.inner_pos C.inner_lt_outer
  have htarget : closure O \ interior K ⊆ e.target :=
    C.image_ring ▸ (e.mapsTo.mono_left C.ring_subset).image_subset
  rw [extWidth_loopFamily_annular_eq isClosed_closedBall isOpen_ball
    (closedBall_subset_ball C.inner_lt_outer) C.isClosed_inner C.isOpen_outer C.inner_subset_outer
    e.open_source e.open_target (hround ▸ C.ring_subset) htarget C.holomorphic C.holomorphic_inv
    C.measurable C.measurable_inv e.mapsTo e.symm.mapsTo e.leftInvOn e.rightInvOn
    (hround ▸ C.image_ring) (by
      simpa only [frontier_closedBall _ C.inner_pos.ne',
        frontier_ball _ (C.inner_pos.trans C.inner_lt_outer).ne'] using C.image_ends),
    extWidth_loopFamily_round_open C.inner_pos C.inner_lt_outer]
  exact hc

/-- The closed-ring comparison for joining families only uses the map on a
neighbourhood of the source. Neither ring needs a parametrization. -/
theorem extLength_joinFamily_le_of_fibre_bound {Ks Os Kt Ot U : Set ℂ} {f : ℂ → ℂ} {d : ℕ}
    (hk : IsClosed Kt) (ho : IsOpen Ot) (hko : Kt ⊆ Ot)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hfm : Measurable f)
    (hGU : closure Os \ interior Ks ⊆ U)
    (hG : MapsTo f (closure Os \ interior Ks) (closure Ot \ interior Kt))
    (hends : (MapsTo f (frontier Ks) (frontier Kt) ∧ MapsTo f (frontier Os) (frontier Ot)) ∨
      (MapsTo f (frontier Ks) (frontier Ot) ∧ MapsTo f (frontier Os) (frontier Kt)))
    (hd : 0 < d) (hcard : ∀ w : ℂ, {z ∈ U | f z = w}.encard ≤ d) :
    extLength volume (joinFamilyMeasures (closure Ot \ interior Kt) (frontier Kt) (frontier Ot)) ≤
      d * extLength volume (joinFamilyMeasures (closure Os \ interior Ks)
        (frontier Ks) (frontier Os)) := by
  have hdis : Disjoint (frontier Kt) (frontier Ot) := by
    refine disjoint_left.mpr fun z hi hz => ?_
    exact (show z ∉ Ot from (ho.frontier_eq ▸ hz).2)
      (hko (hk.frontier_subset hi))
  have compare {E F : Set ℂ} (he : MapsTo f (frontier Ks) E) (ho : MapsTo f (frontier Os) F)
      (hef : Disjoint E F) :
      extLength volume (joinFamilyMeasures (closure Ot \ interior Kt) E F) ≤
        d * extLength volume (joinFamilyMeasures (closure Os \ interior Ks) (frontier Ks) (frontier Os)) := by
    apply le_trans ?_ (extLength_joinFamily_image_le hU hf hfm hGU
      (hef.mono he.image_subset ho.image_subset) hd hcard)
    apply extLength_mono
    rintro μ ⟨γ, ⟨⟨hs, htrace, hE, hF⟩, hr⟩, rfl⟩
    exact ⟨curveMeasure γ, ⟨γ, ⟨⟨hs, htrace.trans hG.image_subset,
      hE.mono (inter_subset_inter_right _ he.image_subset),
      hF.mono (inter_subset_inter_right _ ho.image_subset)⟩, hr⟩, rfl⟩, le_rfl⟩
  rcases hends with ⟨he, ho⟩ | ⟨he, ho⟩
  · exact compare he ho hdis
  · simpa only [joinFamilyMeasures, joinFamily_comm _ (frontier Ot) (frontier Kt)] using
      compare he ho hdis.symm

/-- A map of charted marked annuli with at most `d` distinct preimages in its holomorphic
domain increases the separating loop width by at most `d`. Ring and end inclusions suffice. -/
theorem extWidth_loopFamily_le_of_fibre_bound {Ks Os Kt Ot U : Set ℂ} {f : ℂ → ℂ} {d : ℕ}
    (S : RoundAnnulusChart Ks Os) (T : RoundAnnulusChart Kt Ot)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hfm : Measurable f)
    (hGU : closure Os \ interior Ks ⊆ U)
    (hG : MapsTo f (closure Os \ interior Ks) (closure Ot \ interior Kt))
    (hends : (MapsTo f (frontier Ks) (frontier Kt) ∧ MapsTo f (frontier Os) (frontier Ot)) ∨
      (MapsTo f (frontier Ks) (frontier Ot) ∧ MapsTo f (frontier Os) (frontier Kt)))
    (hd : 0 < d) (hcard : ∀ w : ℂ, {z ∈ U | f z = w}.encard ≤ d) :
    extWidth volume (loopFamily (Ot \ Kt) Kt Ot) ≤
      d * extWidth volume (loopFamily (Os \ Ks) Ks Os) := by
  rw [← T.extLength_joinFamily_eq_extWidth, ← S.extLength_joinFamily_eq_extWidth]
  exact extLength_joinFamily_le_of_fibre_bound T.isClosed_inner T.isOpen_outer
    T.inner_subset_outer hU hf hfm hGU hG hends hd hcard

end MLC.Foundations.Qc
