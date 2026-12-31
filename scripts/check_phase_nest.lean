import Mlc.Foundations.FQcPhaseNest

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
