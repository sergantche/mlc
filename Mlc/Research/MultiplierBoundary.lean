import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A boundary criterion for an open multiplier

Suppose the multiplier has a continuous rotation coordinate on a compact
parameter set. The coordinate agrees with the multiplier on the unit circle
and is locally constant on the repelling side. A parameter with unit
multiplier cannot be interior if the multiplier is analytic and open nearby.
The proof allows branching at the parameter.
-/

open Set Metric Filter Topology
open scoped Real

namespace MLC.Research.MultiplierBoundary

private theorem nearby_unit {l : ℂ} (hl : ‖l‖ = 1) {V : Set ℂ} (hv : V ∈ 𝓝 l) :
    ∃ w ∈ V, ‖w‖ = 1 ∧ w ≠ l := by
  have ht : Tendsto (fun q : ℕ => Complex.exp (2 * π * Complex.I / q)) atTop (𝓝 1) := by
    have hd : Tendsto (fun q : ℕ => (2 * π * Complex.I / q : ℂ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp hd
  have hu := ht.const_mul l
  rw [mul_one] at hu
  obtain ⟨q, hq, h2⟩ := ((hu.eventually hv).and (eventually_ge_atTop 2)).exists
  have hp := Complex.isPrimitiveRoot_exp q (by omega)
  refine ⟨_, hq, ?_, fun he => hp.ne_one (by omega) ?_⟩
  · rw [norm_mul, hl, one_mul]
    exact Complex.norm_eq_one_of_pow_eq_one hp.pow_eq_one (by omega)
  · have hne : l ≠ 0 := norm_pos_iff.mp (by rw [hl]; exact one_pos)
    exact mul_left_cancel₀ hne (he.trans (mul_one l).symm)

/-- For arbitrarily small neighbourhoods of l there is an exterior point
z such that every relatively clopen exterior set containing z must accumulate
at two different points of the unit circle. We use a closed ambient set J
whose exterior points in the neighbourhood are interior points of J. -/
private theorem two_contacts {l : ℂ} (hl : ‖l‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ ball l δ, ∀ J : Set ℂ, IsClosed J → z ∈ J →
      (∀ y ∈ J, y ∈ ball l δ → 1 < ‖y‖ → y ∈ interior J) →
      ∃ w ∈ J, ‖w‖ = 1 ∧ w ≠ l ∧ l ∈ J := by
  let t := δ / 4
  have ht : 0 < t := by unfold t; positivity
  have htδ : t + t + t < δ := by unfold t; linarith
  let F (w : ℂ) := (1 + t) • w
  have hn (w : ℂ) (hw : ‖w‖ = 1) : ‖F w‖ = 1 + t := by
    unfold F
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hw, mul_one]
  have hd (w : ℂ) (hw : ‖w‖ = 1) : dist (F w) w = t := by
    unfold F
    rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, hw, mul_one]
  refine ⟨F l, mem_ball.mpr ((hd l hl).trans_lt (by linarith)), ?_⟩
  intro J hJ hz ho
  have hzi := ho _ hz (mem_ball.mpr ((hd l hl).trans_lt (by linarith)))
    (by rw [hn l hl]; linarith)
  -- The open disk centred at F w with radius t touches the circle at w.
  have hit (w : ℂ) (hw : ‖w‖ = 1) (h : F l ∈ ball (F w) t) : w ∈ J := by
    have hsub : ball (F w) t ⊆ interior J := by
      refine (convex_ball (F w) t).isPreconnected.subset_of_closure_inter_subset
        isOpen_interior ⟨F l, h, hzi⟩ ?_
      rintro y ⟨hy, hyb⟩
      refine ho y (closure_minimal interior_subset hJ hy) ?_ ?_
      · apply mem_ball.mpr
        have hdist := mem_ball.mp hyb
        have hnear := mem_ball.mp h
        rw [dist_comm] at hnear
        linarith [dist_triangle y (F w) (F l), dist_triangle y (F l) l, hd l hl]
      · have hdist := mem_ball.mp hyb
        have hle := dist_triangle (F w) y 0
        rw [dist_zero_right, dist_comm (F w) y, dist_zero_right, hn w hw] at hle
        linarith
    apply closure_minimal (hsub.trans interior_subset) hJ
    rw [closure_ball _ ht.ne', mem_closedBall, dist_comm, hd w hw]
  have hc : Continuous F := (show Continuous (id : ℂ → ℂ) from continuous_id).const_smul (1 + t)
  obtain ⟨w, hw, hnw, hne⟩ := nearby_unit hl (hc.continuousAt.preimage_mem_nhds (ball_mem_nhds (F l) ht))
  exact ⟨w, hit w hnw (by rw [mem_ball, dist_comm]; exact hw), hnw, hne,
    hit l hl (mem_ball_self ht)⟩

/-- An open analytic map cannot have a continuous rotation coordinate
of this kind in a full neighbourhood of a unit multiplier. -/
theorem mem_frontier {S : Set ℂ} (hS : IsCompact S) {c : ℂ} (hc : c ∈ S)
    {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hl : ‖f c‖ = 1)
    (ha : ∀ x ∈ ball c r, AnalyticAt ℂ f x)
    (ho : ∀ U ⊆ ball c r, IsOpen U → IsOpen (f '' U))
    (σ : S → ℂ) (hs : ∀ x : S, (x : ℂ) ∈ ball c r → ContinuousAt σ x)
    (he : ∀ x : S, (x : ℂ) ∈ ball c r → ‖f x‖ = 1 → σ x = f x)
    (hk : ∀ x : S, (x : ℂ) ∈ ball c r → 1 < ‖f x‖ → ∀ᶠ y in 𝓝 x, σ y = σ x) :
    c ∈ frontier S := by
  refine ⟨subset_closure hc, fun hi => ?_⟩
  have hiso : ∀ᶠ x in 𝓝[≠] c, f x ≠ f c := by
    refine ((ha c (mem_ball_self hr)).eventually_eq_or_eventually_ne
      (analyticAt_const (v := f c))).resolve_left ?_
    intro h
    obtain ⟨b, hb, hsub⟩ := Metric.eventually_nhds_iff_ball.mp h
    have hU := ho (ball c (min r b)) (ball_subset_ball (min_le_left _ _)) isOpen_ball
    have hmem := hU.mem_nhds (mem_image_of_mem f (mem_ball_self (lt_min hr hb)))
    obtain ⟨_, ⟨x, hx, rfl⟩, hne⟩ :=
      (infinite_of_mem_nhds _ hmem).exists_notMem_finite (finite_singleton (f c))
    exact hne (hsub x ((ball_subset_ball (min_le_right _ _)) hx))
  rw [eventually_nhdsWithin_iff] at hiso
  obtain ⟨b, hb, hsub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hiso.and (show ∀ᶠ x in 𝓝 c, x ∈ S from mem_interior_iff_mem_nhds.mp hi))
  obtain ⟨ρ, hρ, hlt⟩ := exists_between (lt_min hr hb)
  obtain ⟨hρr, hρb⟩ := lt_min_iff.mp hlt
  have hin : closedBall c ρ ⊆ ball c r := closedBall_subset_ball hρr
  have hfc : ContinuousOn f (closedBall c ρ) :=
    fun y hy => (ha y (hin hy)).continuousAt.continuousWithinAt
  -- Keep the multiplier neighbourhood away from the image of the cutoff sphere.
  have hcl := ((isCompact_sphere c ρ).image_of_continuousOn
    (hfc.mono sphere_subset_closedBall)).isClosed
  have hout : f c ∉ f '' sphere c ρ := by
    rintro ⟨x, hx, heq⟩
    have hd := mem_sphere.mp hx
    exact (hsub x (hd.trans_lt hρb)).1 (dist_pos.mp (hρ.trans_eq hd.symm)) heq
  have hU := ho (ball c ρ) (ball_subset_ball hρr.le) isOpen_ball
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds (mem_image_of_mem f (mem_ball_self hρ))) (hcl.isOpen_compl.mem_nhds hout))
  obtain ⟨z, hz, htest⟩ := two_contacts hl hδ
  obtain ⟨a, haρ, haz⟩ := (hδs hz).1
  have hM : ball c ρ ⊆ S := fun x hx => (hsub x (ball_subset_ball hρb.le hx)).2
  let v := σ ⟨a, hM haρ⟩
  let K := (Subtype.val ⁻¹' closedBall c ρ : Set S)
  let J := (fun x : S => f x) '' {x ∈ K | σ x = v}
  have hJ : IsClosed J := by
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
    have hK : IsClosed K := isClosed_closedBall.preimage continuous_subtype_val
    have hσ : ContinuousOn σ K := fun x hx => (hs x (hin hx)).continuousWithinAt
    exact ((hK.isClosed_eq hσ continuousOn_const).isCompact.image_of_continuousOn
      ((hfc.comp continuous_subtype_val.continuousOn (mapsTo_preimage _ _)).mono
        (fun _ h => h.1))).isClosed
  have hzJ : z ∈ J := ⟨⟨a, hM haρ⟩, ⟨ball_subset_closedBall haρ, rfl⟩, haz⟩
  -- On the exterior the chosen rotation fibre has open multiplier image.
  have hlocal (y : ℂ) (hy : y ∈ J) (hyδ : y ∈ ball (f c) δ) (hy1 : 1 < ‖y‖) :
      y ∈ interior J := by
    obtain ⟨x, ⟨hx, hxv⟩, rfl⟩ := hy
    have hxρ : (x : ℂ) ∈ ball c ρ := lt_of_le_of_ne (mem_closedBall.mp hx) fun e =>
      (hδs hyδ).2 ⟨x, mem_sphere.mpr e, rfl⟩
    obtain ⟨V, hv, hV⟩ := (mem_nhds_subtype S x _).mp (hk x (hin hx) hy1)
    obtain ⟨U, hUV, hu, hxu⟩ := _root_.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds hxρ) hv)
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((ho U (hUV.trans (inter_subset_left.trans (ball_subset_ball hρr.le))) hu).mem_nhds
        (mem_image_of_mem f hxu)) ?_)
    rintro _ ⟨u, hu', rfl⟩
    obtain ⟨huρ, huv⟩ := hUV hu'
    let p : S := ⟨u, hM huρ⟩
    have hp : σ p = σ x := hV (show p ∈ Subtype.val ⁻¹' V from huv)
    exact ⟨p, ⟨ball_subset_closedBall huρ, hp.trans hxv⟩, rfl⟩
  have unique (y : ℂ) (hy : y ∈ J) (hy1 : ‖y‖ = 1) : y = v := by
    obtain ⟨x, ⟨hx, hxv⟩, rfl⟩ := hy
    exact (he x (hin hx) hy1).symm.trans hxv
  obtain ⟨w, hw, hw1, hne, hlJ⟩ := htest J hJ hzJ hlocal
  exact hne ((unique w hw hw1).trans (unique _ hlJ hl).symm)

end MLC.Research.MultiplierBoundary
