import Mlc.Foundations.FQcPhaseSelection

/-! An all-depth test of the moving critical value at the Chebyshev parameter.
The ambient nest is in the plane. This example makes no virtual classification
or relative connectivity claim for the Mandelbrot set. -/

open Set Metric MeasureTheory MLC.Research MLC.Foundations.Form
open MLC.Foundations.Form.PhaseDisk

namespace PhaseNestChecks

noncomputable section

private lemma orbit (k : ℕ) : phase (k+1) (-2) = 2 := by
  induction k with
  | zero => rw [phase_succ, phase_zero]; norm_num
  | succ k ih => rw [phase_succ, ih]; norm_num

private theorem slope_formula (k : ℕ) :
    PhaseDisk.slope (-2) (k+1) = -(((2 * (4 : ℝ) ^ (k+1) + 1) / 3 : ℝ) : ℂ) := by
  induction k with
  | zero => rw [PhaseDisk.slope, PhaseDisk.slope, phase_zero]; norm_num
  | succ k ih =>
    rw [PhaseDisk.slope, orbit, ih]
    push_cast
    ring

private theorem slope_bounds (k : ℕ) :
    2 / 3 * (4 : ℝ) ^ k ≤ ‖PhaseDisk.slope (-2) k‖ ∧ ‖PhaseDisk.slope (-2) k‖ ≤ 4 ^ k := by
  cases k with
  | zero => norm_num [PhaseDisk.slope]
  | succ k =>
    rw [slope_formula, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h : 1 ≤ (4 : ℝ) ^ (k+1) := one_le_pow₀ (by norm_num)
    constructor <;> linarith

private lemma error_bound {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (h : 4 ^ k * r ≤ 1 / 16) :
    error (-2) r k ≤ 4 * ((4 : ℝ) ^ k) ^ 2 * r := by
  induction k with
  | zero => rw [error]; positivity
  | succ k ih =>
    rw [pow_succ (4 : ℝ) k] at h ⊢
    have hsmall : 4 ^ k * r ≤ 1 / 16 := by linarith
    have he := ih hsmall
    have he' : error (-2) r k ≤ 1 / 4 * 4 ^ k := by
      nlinarith only [he, mul_le_mul_of_nonneg_left hsmall
        (show 0 ≤ (4 : ℝ) ^ k by positivity)]
    have ho : ‖phase k (-2)‖ = 2 := by
      cases k with
      | zero => norm_num
      | succ j => rw [orbit]; norm_num
    have hl : ‖PhaseDisk.slope (-2) k‖ + error (-2) r k ≤ 2 * 4 ^ k := by
      linarith [(slope_bounds k).2, show 0 < (4 : ℝ) ^ k by positivity]
    have hn := error_nonneg (-2) hr k
    rw [error, ho]
    calc
      _ ≤ 2 * 2 * (4 * (4 ^ k : ℝ) ^ 2 * r) + 2 * r * (2 * 4 ^ k) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ ((4 : ℝ) ^ k) ^ 2 * r by positivity]

private def rad (k : ℕ) : ℝ := 1 / (16 * 4 ^ k)

private lemma rad_mul (k : ℕ) : 4 ^ k * rad k = 1 / 16 := by
  unfold rad
  field_simp

private lemma error_at_rad (k : ℕ) : error (-2) (rad k) k ≤ 1 / 4 * 4 ^ k := by
  refine (error_bound (by unfold rad; positivity) k (rad_mul k).le).trans_eq ?_
  rw [show 4 * ((4 : ℝ) ^ k) ^ 2 * rad k = 4 * 4 ^ k * (4 ^ k * rad k) by ring, rad_mul]
  ring

/-- The time tends to infinity. Both radii in the phase plane are constant. -/
def scales : Scales (-2) where
  time := id
  radius := rad
  inner := fun _ => 1 / 50
  outer := fun _ => 1 / 40
  pos := by intro k; unfold rad; positivity
  inner_pos := by intro k; norm_num
  gap := by intro k; norm_num
  cover k := by
    simp only [id_eq]
    have hr : 0 < rad k := by unfold rad; positivity
    calc
      (1 : ℝ) / 40 < (2 / 3 * 4 ^ k - 1 / 4 * 4 ^ k) * rad k := by
        rw [sub_mul, mul_assoc, mul_assoc, rad_mul]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (sub_le_sub (slope_bounds k).1 (error_at_rad k)) hr.le
  step k := by
    simp only [id_eq]
    refine (mul_le_mul_of_nonneg_right (add_le_add (slope_bounds k).2 (error_at_rad k))
      (show 0 ≤ rad (k+1) by unfold rad; positivity)).trans ?_
    unfold rad
    rw [pow_succ]
    field_simp
    nlinarith [show 0 < (4 : ℝ) ^ k by positivity]

theorem all_depths (k : ℕ) : InjOn (fun t : ℂ => (fun z : ℂ => z ^ 2 + t)^[k] t)
    (closedBall (-2) (1 / (16 * 4 ^ k))) :=
  injOn_phase (scales.slope_gt k)

def planeNest : ConnectedNest univ (-2) :=
  scales.nest (fun k => by rw [inter_univ]; exact scales.connected_domain k)

theorem plane_width (k : ℕ) :
    ENNReal.ofReal (Real.log (5 / 4) / (2 * Real.pi)) ≤ extWidth volume (planeNest.loops k) := by
  have heq : (5 : ℝ) / 4 = scales.outer k / scales.inner k := by norm_num [scales]
  rw [heq]
  exact scales.le_width _ k

theorem divergent : planeNest.DivergentModuli :=
  planeNest.divergentModuli_of_uniform
    (ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 5 / 4))
      (by positivity))).ne' plane_width

-- A nontrivial cut at every depth on the real parameter interval [-2,0].
-- Connectedness here is relative to this interval, not to the full Mandelbrot set.
private def point (t : ℝ) : ℂ := -2 + (t : ℂ)
def realSlice : Set ℂ := point '' Icc 0 2

private lemma tip_mem : (-2 : ℂ) ∈ realSlice :=
  ⟨0, ⟨le_rfl, by norm_num⟩, by simp [point]⟩

private lemma point_dist {t : ℝ} (ht : 0 ≤ t) : dist (point t) (-2) = t := by
  rw [dist_eq_norm, point, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

private theorem slice_cuts {A : Set ℂ} {d r : ℝ} (hr : 0 < r) (hd : d < r)
    (ha : A ⊆ ball (-2) d) : SeparatingCuts realSlice A (ball (-2) r) := by
  let L := {z : ℂ | d < (z + 2).re}
  have hl : IsOpen L := isOpen_lt continuous_const (by fun_prop)
  have hmem (t : ℝ) : point t ∈ L ↔ d < t := by
    simp [L, point]
  rintro x ⟨⟨t, ht, rfl⟩, hx⟩
  refine ⟨L, point d, (hmem t).mpr (hd.trans_le ?_), hl, ?_, ?_, ?_⟩
  · rw [← point_dist ht.1]
    exact le_of_not_gt (mt mem_ball.mpr hx)
  · refine disjoint_left.mpr ?_
    rintro z hz ⟨ha', u, hu, rfl⟩
    have h := mem_ball.mp (ha ha')
    rw [point_dist hu.1] at h
    exact ((hmem u).mp hz).not_ge h.le
  · rintro z ⟨hfr, u, hu, rfl⟩
    rw [hl.frontier_eq] at hfr
    have hle : closure L ⊆ {z : ℂ | d ≤ (z + 2).re} :=
      closure_minimal (fun w h => (show d < (w + 2).re from h).le)
        (isClosed_le continuous_const (by fun_prop))
    have h1 : d ≤ u := by simpa [point] using (show d ≤ (point u + 2).re from hle hfr.1)
    have h2 : u ≤ d := le_of_not_gt (mt (hmem u).mpr hfr.2)
    exact congrArg point (h2.antisymm h1)
  · intro hy
    refine ⟨ball (-2) r, isOpen_ball, hy.1, Subset.rfl, ?_⟩
    have heq : ball (-2) r ∩ realSlice = point '' (Icc 0 2 ∩ Iio r) := by
      ext z
      constructor
      · rintro ⟨hz, u, hu, rfl⟩
        exact ⟨u, ⟨hu, (point_dist hu.1) ▸ mem_ball.mp hz⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hur⟩, rfl⟩
        exact ⟨mem_ball.mpr ((point_dist hu.1).trans_lt hur), u, hu, rfl⟩
    rw [heq]
    have hc : IsConnected (Icc (0 : ℝ) 2 ∩ Iio r) :=
      ⟨⟨0, ⟨le_rfl, by norm_num⟩, hr⟩, ((convex_Icc _ _).inter (convex_Iio _)).isPreconnected⟩
    exact hc.image point (by unfold point; fun_prop)

/-- The protected set can have disconnected trace. Delete the sphere
of radius 1/4 and use a cut beyond the protected ball to connect the trace. -/
theorem disconnected_trace :
    ∃ A U : Set ℂ, ¬ IsPreconnected (A ∩ realSlice) ∧ IsOpen U ∧
      A ⊆ U ∧ U ⊆ ball (-2) (3 / 2) ∧ IsConnected (U ∩ realSlice) := by
  let P := ball (-2 : ℂ) (1 / 4)
  let Q := (closedBall (-2 : ℂ) (1 / 4))ᶜ
  let A := ball (-2 : ℂ) 1 ∩ (P ∪ Q)
  have ha : IsOpen A := isOpen_ball.inter (isOpen_ball.union isClosed_closedBall.isOpen_compl)
  have ht : (-2 : ℂ) ∈ A ∩ realSlice :=
    ⟨⟨mem_ball_self zero_lt_one, Or.inl (mem_ball_self (by norm_num))⟩, tip_mem⟩
  have hp : Continuous point := by unfold point; fun_prop
  obtain ⟨U, ho, hu, hb, hconn⟩ :=
    (slice_cuts (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (1 : ℝ) < 3 / 2)
      (show A ⊆ ball (-2) 1 from inter_subset_left)).exists_open_between
      (isCompact_Icc.image hp) (isPreconnected_Icc.image point hp.continuousOn)
      ha isOpen_ball (inter_subset_left.trans (ball_subset_ball (by norm_num))) ht
  refine ⟨A, U, ?_, ho, hu, hb, hconn⟩
  intro h
  have hd := point_dist (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hQ : point (1 / 2) ∈ Q :=
    fun h' => (show (1 : ℝ) / 4 < 1 / 2 by norm_num).not_ge (hd ▸ mem_closedBall.mp h')
  have hz : point (1 / 2) ∈ A ∩ realSlice :=
    ⟨⟨mem_ball.mpr (hd.trans_lt (by norm_num)), Or.inr hQ⟩, 1 / 2, by norm_num, rfl⟩
  have dis : Disjoint P Q := disjoint_left.mpr fun _ hx hn => hn (ball_subset_closedBall hx)
  have cover : A ∩ realSlice ⊆ P ∪ Q := fun _ hx => hx.1.2
  rcases h.subset_or_subset isOpen_ball isClosed_closedBall.isOpen_compl dis cover with hP | hQ'
  · exact disjoint_left.mp dis (hP hz) hQ
  · exact hQ' ht (mem_closedBall_self (by norm_num))

theorem real_slice_nest :
    ∃ N : ConnectedNest realSlice (-2), (∀ k, closure (N.piece (k+1)) ⊆ N.piece k) ∧
      N.DivergentModuli := by
  have hc : Continuous point := by unfold point; fun_prop
  have cuts (k : ℕ) : SeparatingCuts realSlice (scales.domain k) (ball (-2) (scales.radius k)) := by
    refine slice_cuts (scales.pos k) ?_ (scales.domain_subset_ball k)
    rw [div_lt_iff₀ (sub_pos.mpr (scales.slope_gt k)), mul_comm]
    exact scales.cover k
  obtain ⟨N, hn⟩ := scales.exists_nest_of_cuts (isCompact_Icc.image hc)
    (isPreconnected_Icc.image point hc.continuousOn) tip_mem cuts
  refine ⟨N, fun k => (hn k).2.2.1, N.divergentModuli_of_uniform
    (w := ENNReal.ofReal (Real.log (5 / 4) / (2 * Real.pi)))
    (ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 5 / 4))
      (by positivity))).ne' ?_⟩
  intro k
  rw [show (5 : ℝ) / 4 = scales.outer k / scales.inner k by norm_num [scales]]
  exact (hn k).2.2.2

/-- Allow all admissible single-point cuts of this interval. -/
private def allowed (r : ℝ) (L : Set ℂ) : Prop :=
  ∃ y : ℂ, frontier L ∩ realSlice ⊆ {y} ∧
    (y ∈ ball (-2) r ∩ realSlice → ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ ball (-2) r ∧
      IsConnected (V ∩ realSlice))

/-- Test the size-free selection on an actual connected set, with any
sequence of positive widths. The phase disks are chosen after the cuts. -/
theorem selected_widths (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) :
    ∃ N : ConnectedNest realSlice (-2), ∀ k, closure (N.piece (k+1)) ⊆ N.piece k ∧
      (ENNReal.ofReal (w k))⁻¹ ≤ extWidth volume (N.loops k) := by
  have hsep : SmallSeparations realSlice (-2) allowed := by
    intro ε hε
    have hr := half_pos hε
    refine ⟨ε / 2, hr, half_lt_self hε, fun x hx => ?_⟩
    obtain ⟨L, y, hxL, ho, hd, hf, hy⟩ := slice_cuts hr (half_lt_self hr) Subset.rfl x hx
    refine ⟨L, ⟨y, hf, hy⟩, ho, hxL, ?_⟩
    intro hcl
    obtain ⟨z, hz, hzL, hzS⟩ := mem_closure_iff_nhds.mp hcl _ (ball_mem_nhds _ (half_pos hr))
    exact disjoint_left.mp hd hzL ⟨hz, hzS⟩
  have hc : Continuous point := by unfold point; fun_prop
  refine hsep.comparison (isCompact_Icc.image hc)
    (isPreconnected_Icc.image point hc.continuousOn) tip_mem ?_ w hw
  intro D hd k x hx
  obtain ⟨L, ⟨y, hf, hy⟩, ho, hxL, hdis⟩ := hd k x hx
  exact ⟨L, y, hxL, ho, hdis, hf, hy⟩

end

end PhaseNestChecks

#print axioms ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse
#print axioms MLC.Foundations.Riem.exists_holomorphic_inverse
#print axioms MLC.Foundations.Hyp.qcEmbedding_one_of_biholomorphic
#print axioms extWidth_loopFamily_le_map
#print axioms phase_zero
#print axioms phase_succ
#print axioms hasDerivAt_phase
#print axioms differentiable_phase
#print axioms error_nonneg
#print axioms secant_error
#print axioms dist_upper
#print axioms dist_lower
#print axioms injOn_phase
#print axioms ball_subset_image
#print axioms proper_pullback
#print axioms round_le_piece
#print axioms Scales.slope_gt
#print axioms Scales.decreases
#print axioms Scales.next_in_inner
#print axioms Scales.strict_nesting
#print axioms Scales.annular_branch
#print axioms Scales.connected_domain
#print axioms Scales.nest
#print axioms Scales.le_width
#print axioms Scales.chart_le_width
#print axioms exists_scales
#print axioms exists_comparison_nest
#print axioms PhaseNestChecks.scales
#print axioms PhaseNestChecks.all_depths
#print axioms PhaseNestChecks.plane_width
#print axioms PhaseNestChecks.divergent
#print axioms MLC.Quadratic.isPreconnected_diff_of_frontier
#print axioms MLC.Quadratic.isPreconnected_diff_biUnion
#print axioms IsCompact.elim_finite_subcover
#print axioms isPreconnected_of_forall
#print axioms Scales.next_ball_in_inner
#print axioms Scales.chart_le_of_bound
#print axioms SeparatingCuts.subset_of_punctured_preconnected
#print axioms SeparatingCuts.exists_open_between
#print axioms Scales.domain_subset_ball
#print axioms Scales.width_between
#print axioms Scales.exists_nest_of_cuts
#print axioms Scales.comparison_of_cuts
#print axioms PhaseNestChecks.real_slice_nest
#print axioms PhaseNestChecks.disconnected_trace
#print axioms MLC.Quadratic.isPreconnected_ball_diff_center
#print axioms MLC.Quadratic.IsPreconnected.diff_singleton_of_isOpen
#print axioms MLC.Quadratic.IsPreconnected.diff_finite_of_isOpen
#print axioms exists_scales_within
#print axioms SmallSeparations.common_gap
#print axioms exists_regular_times
#print axioms SmallSeparations.select
#print axioms Scales.radius_step
#print axioms Scales.radius_tendsto_zero
#print axioms Scales.domain_open
#print axioms Scales.mem_domain
#print axioms Scales.smallSeparations_of_tendsto
#print axioms smallSeparations_iff_scales
#print axioms Scales.reciprocal_le_of_ratio
#print axioms SmallSeparations.comparison
#print axioms SeparatingCuts.subset_of_open
#print axioms not_separatingCuts_quarter
#print axioms PhaseNestChecks.selected_widths
