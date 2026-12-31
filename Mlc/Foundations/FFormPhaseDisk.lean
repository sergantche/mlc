import Mlc.Foundations.FFormProperFibre
import Mlc.Foundations.FRiemInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# A parameter disk for the quadratic critical orbit

For the parameter map P_n(t) = f_t^[n](t), propagate a two-point error
bound using only the orbit at the centre and the parameter radius.
A positive lower slope gives a univalent branch with explicit image size.
The iterate below unfolds directly to the quadratic family, keeping this
estimate independent of the dynamics and programme imports.
-/

namespace MLC.Foundations.Form.PhaseDisk

open Metric Set
open scoped NNReal

noncomputable section

/-- The n-th image of the critical value as a function of the parameter. -/
def phase (n : ℕ) (t : ℂ) : ℂ := (fun z : ℂ => z ^ 2 + t)^[n] t

@[simp] theorem phase_zero (t : ℂ) : phase 0 t = t := rfl

theorem phase_succ (n : ℕ) (t : ℂ) : phase (n + 1) t = phase n t ^ 2 + t :=
  Function.iterate_succ_apply' _ _ _

/-- Parameter derivative, including the contribution from varying the map. -/
def slope (c : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => 2 * phase n c * slope c n + 1

theorem hasDerivAt_phase (n : ℕ) (c : ℂ) : HasDerivAt (phase n) (slope c n) c := by
  induction n with
  | zero => exact hasDerivAt_id c
  | succ n ih =>
    rw [show phase (n + 1) = fun z => phase n z ^ 2 + z from funext (phase_succ n)]
    simpa [slope] using! (ih.pow 2).add (hasDerivAt_id c)

theorem differentiable_phase (n : ℕ) : Differentiable ℂ (phase n) :=
  fun c => (hasDerivAt_phase n c).differentiableAt

/-- Error in the secant slope over the closed disk of radius r about c. -/
def error (c : ℂ) (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * ‖phase n c‖ * error c r n + 2 * r * (‖slope c n‖ + error c r n) ^ 2

variable {c x y : ℂ} {r : ℝ} {n : ℕ}

theorem error_nonneg (c : ℂ) (hr : 0 ≤ r) (n : ℕ) : 0 ≤ error c r n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [error]; positivity

private lemma upper_of_error {u v a : ℂ} {e : ℝ}
    (h : ‖u - v - a * (x - y)‖ ≤ e * ‖x - y‖) :
    ‖u - v‖ ≤ (‖a‖ + e) * ‖x - y‖ := by
  have htri := norm_add_le (u - v - a * (x - y)) (a * (x - y))
  rw [sub_add_cancel, norm_mul] at htri
  rw [add_mul, add_comm]
  exact htri.trans (add_le_add_left h _)

/-- A bound on every secant, including secants that do not pass through c. -/
theorem secant_error (n : ℕ) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    ‖phase n x - phase n y - slope c n * (x - y)‖ ≤ error c r n * ‖x - y‖ := by
  have hr : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp hx)
  induction n generalizing x y with
  | zero => simp [error, slope]
  | succ n ih =>
    let L := ‖slope c n‖ + error c r n
    have hL : 0 ≤ L := add_nonneg (norm_nonneg _) (error_nonneg c hr n)
    have shift (z : ℂ) (hz : z ∈ closedBall c r) : ‖phase n z - phase n c‖ ≤ L * r :=
      (upper_of_error (ih hz (mem_closedBall_self hr))).trans
        (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact mem_closedBall.mp hz) hL)
    have hsum := (norm_add_le (phase n x - phase n c) (phase n y - phase n c)).trans
      (add_le_add (shift x hx) (shift y hy))
    rw [phase_succ, phase_succ, slope, error]
    rw [show phase n x ^ 2 + x - (phase n y ^ 2 + y) -
        (2 * phase n c * slope c n + 1) * (x - y) =
        2 * phase n c * (phase n x - phase n y - slope c n * (x - y)) +
        (phase n x - phase n c + (phase n y - phase n c)) * (phase n x - phase n y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ 2 * ‖phase n c‖ * (error c r n * ‖x - y‖) +
          (L * r + L * r) * (L * ‖x - y‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih hx hy) (by positivity))
          (mul_le_mul hsum (upper_of_error (ih hx hy)) (norm_nonneg _) (by positivity))
      _ = _ := by unfold L; ring

theorem dist_upper (n : ℕ) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    dist (phase n x) (phase n y) ≤ (‖slope c n‖ + error c r n) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact upper_of_error (secant_error n hx hy)

theorem dist_lower (n : ℕ) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    (‖slope c n‖ - error c r n) * dist x y ≤ dist (phase n x) (phase n y) := by
  rw [dist_eq_norm, dist_eq_norm, sub_mul]
  have ht := norm_sub_le (phase n x - phase n y)
    (phase n x - phase n y - slope c n * (x - y))
  rw [sub_sub_cancel, norm_mul] at ht
  exact sub_le_iff_le_add.mpr (ht.trans (add_le_add_right (secant_error n hx hy) _))

/-- The number of sheets is one on the whole certified disk, independently of n. -/
theorem injOn_phase (h : error c r n < ‖slope c n‖) :
    InjOn (phase n) (closedBall c r) := by
  intro x hx y hy he
  by_contra hne
  have hh := dist_lower n hx hy
  rw [he, dist_self] at hh
  exact (mul_pos (sub_pos.mpr h) (dist_pos.mpr hne)).not_ge hh

/-- A disk of explicit radius lies in the image of the open parameter disk. -/
theorem ball_subset_image (hr : 0 < r) (h : error c r n < ‖slope c n‖) :
    ball (phase n c) ((‖slope c n‖ - error c r n) * r) ⊆ phase n '' ball c r := by
  let a := slope c n
  have ha : a ≠ 0 := norm_pos_iff.mp ((error_nonneg c hr.le n).trans_lt h)
  let L : ℂ →L[ℂ] ℂ := a • ContinuousLinearMap.id ℂ ℂ
  let inv : L.NonlinearRightInverse :=
    { toFun := fun z => a⁻¹ * z
      nnNorm := ‖a⁻¹‖₊
      bound' := fun z => (norm_mul _ _).le
      right_inv' := fun z => show a * (a⁻¹ * z) = z from mul_inv_cancel_left₀ ha z }
  have happ : ApproximatesLinearOn (phase n) L (closedBall c r)
      ⟨error c r n, error_nonneg c hr.le n⟩ :=
    fun _ hx _ hy => secant_error n hx hy
  have hs := happ.surjOn_closedBall_of_nonlinearRightInverse inv hr.le Subset.rfl
  change SurjOn _ _ (closedBall _ ((‖a⁻¹‖⁻¹ - error c r n) * r)) at hs
  rw [norm_inv, inv_inv] at hs
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hs (ball_subset_closedBall hy)
  refine ⟨x, mem_ball.mpr ?_, rfl⟩
  exact lt_of_mul_lt_mul_left
    ((dist_lower n hx (mem_closedBall_self hr.le)).trans_lt (mem_ball.mp hy)) (sub_pos.mpr h).le

end

end MLC.Foundations.Form.PhaseDisk
