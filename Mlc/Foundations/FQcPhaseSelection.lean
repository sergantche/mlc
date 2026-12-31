import Mlc.Foundations.FQcPhaseWake
import Mlc.Foundations.FDynPunctured

/-!
# Choosing critical-orbit scales after separating parameters

A cut need only miss a relative neighbourhood of c, with no prescribed
size. Compactness gives a common gap at each chosen radius. Fit the outer
phase disk to that gap and its inner radius to the level width. Conversely
a uniform upper bound on widths forces geometric decay of the radii.
-/

open Set Metric Filter Topology MeasureTheory MLC.Research
open scoped ENNReal

namespace MLC.Foundations.Form.PhaseDisk

variable {S : Set ℂ} {c : ℂ} {P : ℝ → Set ℂ → Prop}

/-- At arbitrarily small radii, separate the exterior point by point.
P specifies which open sets are allowed at the chosen radius. -/
def SmallSeparations (S : Set ℂ) (c : ℂ) (P : ℝ → Set ℂ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧
    ∀ x ∈ S \ ball c r, ∃ L, P r L ∧ IsOpen L ∧ x ∈ L ∧ c ∉ closure (L ∩ S)

/-- The selected sets avoid the entire protected trace on S. -/
def Scales.Separates (D : Scales c) (S : Set ℂ) (P : ℝ → Set ℂ → Prop) : Prop :=
  ∀ k, ∀ x ∈ S \ ball c (D.radius k), ∃ L, P (D.radius k) L ∧ IsOpen L ∧
    x ∈ L ∧ Disjoint L (D.domain k ∩ S)

/-- A finite cover supplies a common positive gap. No relation between
the gap and the exterior radius is assumed. -/
theorem SmallSeparations.common_gap (h : SmallSeparations S c P) (hs : IsCompact S)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r d : ℝ, 0 < r ∧ r < ε ∧ 0 < d ∧ d ≤ r ∧
      ∀ x ∈ S \ ball c r, ∃ L, P r L ∧ IsOpen L ∧ x ∈ L ∧ Disjoint L (ball c d ∩ S) := by
  classical
  obtain ⟨r, hr, hlt, hsep⟩ := h ε hε
  choose L hL using fun x : ↥(S \ ball c r) => hsep x x.property
  obtain ⟨t, ht⟩ := (hs.diff isOpen_ball).elim_finite_subcover L
    (fun i => (hL i).2.1) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hL ⟨x, hx⟩).2.2.1⟩)
  have ho : IsOpen (⋃ i ∈ t, closure (L i ∩ S))ᶜ :=
    (isClosed_biUnion_finset fun _ _ => isClosed_closure).isOpen_compl
  obtain ⟨δ, hd, hδ⟩ := Metric.isOpen_iff.mp ho c (by
    intro hc
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hc
    exact (hL i).2.2.2 hi)
  refine ⟨r, min δ r, hr, hlt, lt_min hd hr, min_le_right _ _, fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
  refine ⟨L i, (hL i).1, (hL i).2.1, hxi, disjoint_left.mpr fun z hz hzs => ?_⟩
  exact hδ (ball_subset_ball (min_le_left _ _) hzs.1)
    (mem_iUnion₂.mpr ⟨i, hi, subset_closure ⟨hz, hzs.2⟩⟩)

/-- The derivative recurrence prevents two consecutive critical times.
This selection does not impose a dynamical return condition. -/
theorem exists_regular_times (c : ℂ) :
    ∃ time : ℕ → ℕ, StrictMono time ∧ ∀ k, 2*k ≤ time k ∧ time k ≤ 2*k+1 ∧
      slope c (time k) ≠ 0 := by
  have h (k : ℕ) : ∃ n : ℕ, 2*k ≤ n ∧ n ≤ 2*k+1 ∧ slope c n ≠ 0 := by
    by_cases hz : slope c (2*k) = 0
    · exact ⟨2*k+1, by omega, le_rfl, by simp [slope, hz]⟩
    · exact ⟨2*k, le_rfl, by omega, hz⟩
  choose time ht using h
  refine ⟨time, fun i j hij => ?_, ht⟩
  exact (ht i).2.1.trans_lt ((show 2*i+1 < 2*j by omega).trans_le (ht j).1)

/-- The orbit pullback fits inside the gap chosen after fixing the radius. -/
theorem Scales.domain_subset_gap (D : Scales c) (k : ℕ) {d : ℝ} (hd' : 0 < d)
    (hb : D.outer k = ‖slope c (D.time k)‖ * d / 4)
    (he : error c (D.radius k) (D.time k) < ‖slope c (D.time k)‖ / 2) :
    D.domain k ⊆ ball c d := by
  apply (D.domain_subset_ball k).trans
  refine ball_subset_ball ((div_le_iff₀ (sub_pos.mpr (D.slope_gt k))).mpr ?_)
  rw [hb]
  nlinarith only [mul_lt_mul_of_pos_right he hd', mul_pos ((error_nonneg c (D.pos k).le _).trans_lt (D.slope_gt k)) hd']

/-- Match any prescribed ratios at the selected noncritical times. -/
theorem SmallSeparations.select (h : SmallSeparations S c P) (hs : IsCompact S)
    (time : ℕ → ℕ) (hne : ∀ k, slope c (time k) ≠ 0)
    (q : ℕ → ℝ) (hq : ∀ k, 1 < q k) :
    ∃ D : Scales c, D.time = time ∧ D.Separates S P ∧ ∀ k, D.outer k / D.inner k = q k := by
  obtain ⟨D, ht, hd⟩ := exists_scales_within time hne q hq
    (fun _ r d => ∀ x ∈ S \ ball c r, ∃ L, P r L ∧ IsOpen L ∧ x ∈ L ∧
      Disjoint L (ball c d ∩ S)) (fun _ => h.common_gap hs)
  refine ⟨D, ht, ?_, fun k => (hd k).1⟩
  intro k x hx
  obtain ⟨d, hd', hp, hb, he⟩ := (hd k).2
  obtain ⟨L, hL, ho, hxL, hdis⟩ := hp x hx
  refine ⟨L, hL, ho, hxL, hdis.mono_right (inter_subset_inter ?_ Subset.rfl)⟩
  exact D.domain_subset_gap k hd' (by rw [ht]; exact hb) (by rw [ht]; exact he)

namespace Scales

variable (D : Scales c)

/-- A lower bound q on the radius ratios contracts the parameter disks
by at least the factor q. -/
theorem radius_step {q : ℝ} (k : ℕ) (hq : 0 < q) (h : q ≤ D.outer k / D.inner k) :
    q * D.radius (k+1) < D.radius k := by
  have he := error_nonneg c (D.pos k).le (D.time k)
  refine lt_of_mul_lt_mul_left ?_ (sub_pos.mpr (D.slope_gt k)).le
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (show ‖slope c (D.time k)‖ - error c (D.radius k) (D.time k) ≤
      ‖slope c (D.time k)‖ + error c (D.radius k) (D.time k) by linarith only [he])
    (D.pos (k+1)).le).trans (D.step k)) hq.le).trans_lt
      (((le_div_iff₀ (D.inner_pos k)).mp h).trans_lt (D.cover k))

theorem radius_tendsto_zero {q : ℝ} (hq : 1 < q)
    (h : ∀ k, q ≤ D.outer k / D.inner k) : Tendsto D.radius atTop (𝓝 0) := by
  have hpos := zero_lt_one.trans hq
  have hb (k : ℕ) : D.radius k ≤ (q⁻¹)^k * D.radius 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (le_inv_mul_iff₀ hpos).mpr ((D.radius_step k hpos (h k)).le.trans ih)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpos.le)
    (inv_lt_one_of_one_lt₀ hq)).mul_const (D.radius 0)
  rw [zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k => (D.pos k).le) hb

theorem smallSeparations_of_tendsto (h : D.Separates S P)
    (ht : Tendsto D.radius atTop (𝓝 0)) : SmallSeparations S c P := by
  intro ε hε
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨D.radius k, D.pos k, hk, fun x hx => ?_⟩
  obtain ⟨L, hp, ho, hL, hd⟩ := h k x hx
  refine ⟨L, hp, ho, hL, ?_⟩
  intro hcl
  obtain ⟨z, hz, hzL, hzS⟩ := mem_closure_iff_nhds.mp hcl (D.domain k)
    ((D.domain_open k).mem_nhds (D.mem_domain k))
  exact disjoint_left.mp hd hzL ⟨hz, hzS⟩

end Scales

/-- For bounded positive degeneration, pointwise separation at arbitrarily
small radii is exactly what the choice of compatible scales requires.
The reverse implication uses only the scale estimates. -/
theorem smallSeparations_iff_scales (hs : IsCompact S)
    (time : ℕ → ℕ) (hne : ∀ k, slope c (time k) ≠ 0)
    {w : ℕ → ℝ} (hw : ∀ k, 0 < w k) {B : ℝ} (hb : ∀ k, w k ≤ B) :
    SmallSeparations S c P ↔ ∃ D : Scales c, D.time = time ∧ D.Separates S P ∧
      ∀ k, Real.exp (2 * Real.pi / w k) ≤ D.outer k / D.inner k := by
  constructor
  · intro h
    obtain ⟨D, ht, hd, he⟩ := h.select hs time hne (fun k => Real.exp (2 * Real.pi / w k))
      (fun k => Real.one_lt_exp_iff.mpr (div_pos (by positivity) (hw k)))
    exact ⟨D, ht, hd, fun k => (he k).ge⟩
  · rintro ⟨D, _, hd, he⟩
    have hB := (hw 0).trans_le (hb 0)
    exact D.smallSeparations_of_tendsto hd (D.radius_tendsto_zero
      (q := Real.exp (2 * Real.pi / B)) (Real.one_lt_exp_iff.mpr (by positivity))
      (fun k => (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left
        (by positivity) (hw k) (hb k))).trans (he k)))

/-- A ratio of exp(2π/w) suffices for the reciprocal of the prescribed
degeneration w. This uses the width itself and needs no chart of the level. -/
theorem Scales.reciprocal_le_of_ratio (D : Scales c) (k : ℕ) {w : ℝ} (hw : 0 < w)
    (h : Real.exp (2 * Real.pi / w) ≤ D.outer k / D.inner k) :
    (ENNReal.ofReal w)⁻¹ ≤
      ENNReal.ofReal (Real.log (D.outer k / D.inner k) / (2 * Real.pi)) := by
  rw [← ENNReal.ofReal_inv_of_pos hw]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity : 0 < 2 * Real.pi), mul_comm, ← div_eq_mul_inv]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h

/-- With the cut conditions at the selected scales, the comparison
holds for any positive sequence of level degenerations, even unbounded. -/
theorem SmallSeparations.comparison (h : SmallSeparations S c P) (hs : IsCompact S)
    (hconn : IsPreconnected S) (hc : c ∈ S)
    (hcuts : ∀ D : Scales c, D.Separates S P →
      ∀ k, SeparatingCuts S (D.domain k) (ball c (D.radius k)))
    (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) :
    ∃ N : ConnectedNest S c, ∀ k, closure (N.piece (k+1)) ⊆ N.piece k ∧
      (ENNReal.ofReal (w k))⁻¹ ≤ extWidth volume (N.loops k) := by
  obtain ⟨time, _, ht⟩ := exists_regular_times c
  obtain ⟨D, _, hd, he⟩ := h.select hs time (fun k => (ht k).2.2)
    (fun k => Real.exp (2 * Real.pi / w k))
    (fun k => Real.one_lt_exp_iff.mpr (div_pos (by positivity) (hw k)))
  obtain ⟨N, hn⟩ := D.exists_nest_of_cuts hs hconn hc (hcuts D hd)
  exact ⟨N, fun k => ⟨(hn k).2.2.1,
    (D.reciprocal_le_of_ratio k (hw k) (he k).ge).trans (hn k).2.2.2⟩⟩

/-- A one-point cut cannot separate an open connected subset of S
whose closure contains the centre. -/
theorem SeparatingCuts.subset_of_open {A B U : Set ℂ} (h : SeparatingCuts S A B)
    (ha : IsOpen A) (hc : c ∈ A) (hu : IsOpen U) (hus : U ⊆ S)
    (hconn : IsPreconnected U) (hcl : c ∈ closure U) : U ⊆ B := by
  apply h.subset_of_punctured_preconnected hus hconn
    (MLC.Quadratic.IsPreconnected.diff_singleton_of_isOpen hu hconn)
  obtain ⟨z, hz⟩ := mem_closure_iff_nhds.mp hcl A (ha.mem_nhds hc)
  have hev : ∀ᶠ w in 𝓝[≠] z, w ∈ A ∩ U :=
    mem_nhdsWithin_of_mem_nhds ((ha.inter hu).mem_nhds hz)
  obtain ⟨w, hw, hwz⟩ := (hev.and eventually_mem_nhdsWithin).exists
  exact ⟨w, hw, z, hz, hwz⟩

/-- Test case for the cusp. Every ambient set containing the open quarter
disk fails the cut criterion at 1/4 as soon as the radius is at most 1/4. -/
theorem not_separatingCuts_quarter (hs : ball (0 : ℂ) (1 / 4) ⊆ S)
    (D : Scales (1 / 4)) (k : ℕ) (hk : D.radius k ≤ 1 / 4) :
    ¬ SeparatingCuts S (D.domain k) (ball (1 / 4) (D.radius k)) := by
  intro h
  have hcl : (1 / 4 : ℂ) ∈ closure (ball (0 : ℂ) (1 / 4)) := by
    rw [closure_ball _ (by norm_num : (1 : ℝ) / 4 ≠ 0), mem_closedBall, dist_zero_right]
    norm_num
  have h0 := h.subset_of_open (D.domain_open k) (D.mem_domain k) isOpen_ball hs (convex_ball _ _).isPreconnected hcl
    (mem_ball_self (by norm_num))
  have he := (mem_ball.mp h0).trans_le hk
  norm_num at he

end MLC.Foundations.Form.PhaseDisk
