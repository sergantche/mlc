import Mlc.MandelbrotCompact
import Mlc.Foundations.FFormIterate
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax

/-!
# Attracting parameters near the Mandelbrot boundary

An exponentially small critical return gives a contracting return disk.
In a parameter disk without attracting cycles this bounds the reciprocal
of each critical orbit polynomial. Apply the maximum modulus principle
on an annulus centred at a nearby escaping parameter.
-/

open Set Metric Filter Topology MLC.Foundations.Form
open scoped NNReal

namespace MLC.Quadratic.CriticalReturn

variable {c z : ℂ} {n : ℕ}

private theorem growth (hc : ‖c‖ ≤ 3) (hz : 3 ≤ ‖z‖) :
    2 * ‖z‖ ≤ ‖fc c z‖ := by
  have h := norm_sub_norm_le (z ^ 2) (-c)
  rw [norm_neg, sub_neg_eq_add, norm_pow] at h
  unfold fc
  nlinarith

private theorem grow_iterates (hc : ‖c‖ ≤ 3) (hz : 3 ≤ ‖z‖) (k : ℕ) :
    2 ^ k * ‖z‖ ≤ ‖orbit c z k‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : ‖z‖ ≤ ‖orbit c z k‖ := le_trans
      (le_mul_of_one_le_left (norm_nonneg z) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) ih
    rw [orbit_succ, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (growth hc (hz.trans hle))

theorem periodic_bound (hc : ‖c‖ ≤ 3) (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) :
    ‖z‖ ≤ 3 := by
  by_contra! h
  have he : orbit c z n = z := hz
  have hg := grow_iterates hc h.le n
  rw [he] at hg
  exact (lt_mul_of_one_lt_left (by linarith : 0 < ‖z‖)
    (one_lt_pow₀ (by norm_num) (by omega))).not_ge hg

private theorem small_disk (hc : ‖c‖ ≤ 3) (hret : ‖orbit c 0 n‖ < 1)
    {r : ℝ} (hr : 0 < r) (hrn : 8 ^ n * r = 1 / 4) (hz : ‖z‖ ≤ r) :
    ∀ k ≤ n, ‖orbit c z k‖ ≤ 4 := by
  have hb (k : ℕ) (hk : k ≤ n) : ‖orbit c 0 k‖ ≤ 3 := by
    by_contra! h
    have hg := grow_iterates hc h.le (n - k)
    have he : orbit c (orbit c 0 k) (n - k) = orbit c 0 n := by
      unfold orbit
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
    rw [he] at hg
    have := (le_mul_of_one_le_left (norm_nonneg (orbit c 0 k))
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hg
    linarith
  have bound (k : ℕ) (hk : k ≤ n) (h : ‖orbit c z k - orbit c 0 k‖ ≤ 8 ^ k * r) :
      ‖orbit c z k‖ ≤ 4 := by
    have hm := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hk) hr.le
    linarith [hb k hk, norm_sub_norm_le (orbit c z k) (orbit c 0 k)]
  have hd (k : ℕ) (hk : k ≤ n) : ‖orbit c z k - orbit c 0 k‖ ≤ 8 ^ k * r := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      have hkn := Nat.le_of_succ_le hk
      have h := ih hkn
      have hs : ‖orbit c z k + orbit c 0 k‖ ≤ 8 := by
        linarith [norm_add_le (orbit c z k) (orbit c 0 k), bound k hkn h, hb k hkn]
      rw [orbit_succ, orbit_succ, fc, fc, add_sub_add_right_eq_sub, sq_sub_sq, norm_mul,
        pow_succ', mul_assoc]
      exact mul_le_mul hs h (norm_nonneg _) (by norm_num)
  exact fun k hk => bound k hk (hd k hk)

private theorem return_deriv (hc : ‖c‖ ≤ 3) (hn : 1 ≤ n) (hret : ‖orbit c 0 n‖ < 1)
    {r : ℝ} (hr : 0 < r) (hrn : 8 ^ n * r = 1 / 4) (hz : ‖z‖ ≤ r) :
    ‖deriv ((fc c)^[n]) z‖ ≤ 1 / 2 := by
  have hb := small_disk hc hret hr hrn hz
  have hd (k : ℕ) (hk : k + 1 ≤ n) :
      ‖deriv ((fc c)^[k+1]) z‖ ≤ 8 ^ k * (2 * r) := by
    induction k with
    | zero =>
      rw [Function.iterate_one, (hasDerivAt_fc c z).deriv, norm_mul, Complex.norm_ofNat, pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_left hz (by norm_num)
    | succ k ih =>
      have hkn := Nat.le_of_succ_le hk
      have hf := (hasDerivAt_iterate_fc c z (k+1)).differentiableAt.hasDerivAt
      rw [Function.iterate_succ', ((hasDerivAt_fc c _).comp z hf).deriv,
        norm_mul, norm_mul, Complex.norm_ofNat, pow_succ', mul_assoc (8 : ℝ)]
      exact mul_le_mul (by change 2 * ‖orbit c z (k+1)‖ ≤ 8; linarith [hb _ hkn])
        (ih hkn) (norm_nonneg _) (by norm_num)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [pow_succ, mul_assoc] at hrn
  exact (hd k le_rfl).trans (by nlinarith [show 0 ≤ 8 ^ k * r by positivity])

/-- At a parameter with no attracting fixed point of the n-th iterate,
a critical return of length n cannot be smaller than 64^(-n). -/
theorem return_lower (hc : ‖c‖ ≤ 3) (hn : 1 ≤ n)
    (hrep : ∀ y, (fc c)^[n] y = y → 1 ≤ ‖deriv ((fc c)^[n]) y‖) :
    1 ≤ 64 ^ n * ‖orbit c 0 n‖ := by
  by_contra! h
  let r := 1 / (4 * 8 ^ n : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hrn : 8 ^ n * r = 1 / 4 := by unfold r; field_simp
  have h8 : (8 : ℝ) ≤ 8 ^ n := le_self_pow₀ (by norm_num) (by omega)
  have hs : ‖orbit c 0 n‖ < r / 2 := by
    have hm : (8 : ℝ) * 8 ^ n ≤ 64 ^ n := by
      rw [show (64 : ℝ) = 8 * 8 by norm_num, mul_pow]
      exact mul_le_mul_of_nonneg_right h8 (by positivity)
    have hlt := (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans_lt h
    unfold r
    field_simp
    linarith
  have hret : ‖orbit c 0 n‖ < 1 := by nlinarith
  let D := closedBall (0 : ℂ) r
  let F := (fc c)^[n]
  have hd (x : ℂ) (hx : x ∈ D) : ‖deriv F x‖ ≤ 1 / 2 :=
    return_deriv hc hn hret hr hrn (mem_closedBall_zero_iff.mp hx)
  have hl : LipschitzOnWith (1 / 2 : ℝ≥0) F D := by
    refine (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_deriv_le
      (𝕜 := ℂ) (fun x _ => (hasDerivAt_iterate_fc c x n).differentiableAt) fun x hx => ?_
    exact_mod_cast hd x hx
  have h0 : (0 : ℂ) ∈ D := mem_closedBall_self hr.le
  have hF : MapsTo F D D := by
    intro x hx
    have hlip := hl.dist_le_mul x hx 0 h0
    rw [dist_eq_norm, dist_zero_right, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hlip
    apply mem_closedBall_zero_iff.mpr
    have hx' := mem_closedBall_zero_iff.mp hx
    change ‖F 0‖ < r / 2 at hs
    linarith [norm_sub_norm_le (F x) (F 0)]
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (hF.restrict F D D) :=
    ⟨by norm_num, hl.mapsToRestrict hF⟩
  obtain ⟨y, hy, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hF hcon h0 (edist_ne_top _ _)
  exact (hrep y hfix).not_gt ((hd y hy).trans_lt (by norm_num))

/-- Once the orbit is large, each further step can be required to
multiply its norm by any prescribed factor. -/
private theorem grow_fast (hc : ‖c‖ ≤ 3) (hz : 3 ≤ ‖z‖) {B : ℝ}
    (hB : 1 ≤ B) (hbig : B + 1 ≤ ‖z‖) (k : ℕ) :
    2 * B ^ k < ‖orbit c z k‖ := by
  induction k with
  | zero => simp only [pow_zero, mul_one, orbit_zero]; linarith
  | succ k ih =>
    have hle : ‖z‖ ≤ ‖orbit c z k‖ :=
      (le_mul_of_one_le_left (norm_nonneg z)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (grow_iterates hc hz k)
    have hs := norm_sub_norm_le (orbit c z k ^ 2) (-c)
    rw [norm_neg, sub_neg_eq_add, norm_pow] at hs
    rw [orbit_succ, fc, pow_succ, ← mul_assoc]
    refine (mul_lt_mul_of_pos_right ih (by linarith : 0 < B)).trans_le ?_
    nlinarith [mul_le_mul_of_nonneg_left (hbig.trans hle) (norm_nonneg (orbit c z k))]

/-- The small inner circle is fixed before choosing the growth rate.
After m steps to reach that rate, another m steps suffice. -/
private theorem escaping_circle {b : ℂ} (hb : b ∉ MandelbrotSet)
    {d : ℝ} (hd : 0 < d) :
    ∃ e ∈ Ioo 0 d, ∃ n : ℕ, 1 ≤ n ∧ ∀ x : ℂ, dist x b = e → ‖x‖ ≤ 3 →
      2 * (d / e) ^ (8 * n) < ‖orbit x 0 n‖ := by
  obtain ⟨N, hN⟩ : ∃ N, 3 < ‖orbit b 0 N‖ := by
    by_contra! h
    exact hb ⟨3, h⟩
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff_ball.mp
    ((continuous_parameter_orbit N).norm.continuousAt (x := b) |>.eventually
      (lt_mem_nhds hN))
  obtain ⟨e, he0, hel⟩ := exists_between (lt_min hd hε)
  obtain ⟨hed, heε⟩ := lt_min_iff.mp hel
  let B := (d / e) ^ 16
  have hB : 1 ≤ B := one_le_pow₀ ((one_le_div he0).mpr hed.le)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B + 1) (by norm_num : (1 : ℝ) < 2)
  let m := j + N + 1
  refine ⟨e, ⟨he0, hed⟩, m + m, by unfold m; omega, ?_⟩
  intro x hx hxc
  have hN' : 3 < ‖orbit x 0 N‖ := he x (hx.trans_lt heε)
  have hg := grow_iterates hxc hN'.le (j+1)
  have hshift : orbit x (orbit x 0 N) (j+1) = orbit x 0 m := by
    unfold orbit
    rw [← Function.iterate_add_apply, show j + 1 + N = m by unfold m; omega]
  rw [hshift] at hg
  have hbig : B + 1 ≤ ‖orbit x 0 m‖ := by
    rw [pow_succ] at hg
    nlinarith [show (0 : ℝ) ≤ 2 ^ j by positivity]
  have h3 : 3 ≤ ‖orbit x 0 m‖ := by
    exact hN'.le.trans ((le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hg)
  have hf := grow_fast hxc h3 hB hbig m
  unfold orbit B at hf
  rw [← Function.iterate_add_apply, ← pow_mul] at hf
  rw [show 8 * (m + m) = 16 * m by omega]
  exact hf

/-- Apply maximum modulus to the reciprocal on a closed annulus. -/
private theorem annulus_min {b : ℂ} {e d : ℝ} (he : 0 < e) (hed : e < d)
    (hcb : dist c b = d) {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hnz : ∀ x : ℂ, e ≤ dist x b → dist x b ≤ 2 * d → F x ≠ 0) :
    ∃ x : ℂ, (dist x b = e ∨ dist x b = 2 * d) ∧ ‖F x‖ ≤ ‖F c‖ := by
  let U := {x : ℂ | e ≤ dist x b ∧ dist x b ≤ 2 * d}
  have hcl : IsClosed U :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have hb : Bornology.IsBounded U :=
    (isBounded_closedBall (x := b) (r := 2 * d)).subset (fun _ h => h.2)
  have hc : c ∈ U := ⟨by linarith, by linarith⟩
  have hne : ∀ x ∈ U, F x ≠ 0 := fun x hx => hnz x hx.1 hx.2
  have hd : DiffContOnCl ℂ (fun x => (F x)⁻¹) U :=
    hcl.diffContOnCl_iff.mpr (hf.differentiableOn.inv hne)
  obtain ⟨x, hx, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb ⟨c, hc⟩ hd
  have hxU : x ∈ U := hcl.closure_eq ▸ hx.1
  have hm : ‖(F c)⁻¹‖ ≤ ‖(F x)⁻¹‖ := hmax (subset_closure hc)
  rw [norm_inv, norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (hne _ hc))
    (norm_pos_iff.mpr (hne _ hxU))] at hm
  refine ⟨x, ?_, hm⟩
  by_contra! h
  have hoi : IsOpen {y : ℂ | e < dist y b ∧ dist y b < 2 * d} :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hsub : {y : ℂ | e < dist y b ∧ dist y b < 2 * d} ⊆ U :=
    fun _ hy => ⟨hy.1.le, hy.2.le⟩
  exact hx.2 (interior_maximal hsub hoi
    ⟨lt_of_le_of_ne hxU.1 h.1.symm, lt_of_le_of_ne hxU.2 h.2⟩)

private theorem outer_bound {a : ℝ} (hn : 1 ≤ n) (ha : 1 ≤ 64 ^ n * a) :
    2 < 2 ^ (8 * n) * a := by
  have h4 : (2 : ℝ) < 4 ^ n :=
    lt_of_lt_of_le (by norm_num : (2 : ℝ) < 4) (le_self_pow₀ (by norm_num) (by omega))
  rw [pow_mul, show (2 : ℝ) ^ 8 = 4 * 64 by norm_num, mul_pow, mul_assoc]
  exact h4.trans_le (le_mul_of_one_le_right (by positivity) ha)

/-- Each neighbourhood of a boundary parameter meets the attracting
locus. The iterate obtained here need not be the exact period. -/
theorem exists_attracting_near (hc : c ∈ frontier MandelbrotSet)
    {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ ball c r, ∃ n : ℕ, 1 ≤ n ∧ ∃ z : ℂ,
      (fc x)^[n] z = z ∧ ‖deriv ((fc x)^[n]) z‖ < 1 := by
  have hcM : c ∈ MandelbrotSet := isClosed_mandelbrot.closure_eq ▸ hc.1
  have hc2 := mem_closedBall_zero_iff.mp (mandelbrot_subset_closedBall hcM)
  have hcl : c ∈ closure (MandelbrotSet : Set ℂ)ᶜ := by
    rw [closure_compl]
    exact hc.2
  obtain ⟨b, hb, hbr⟩ := Metric.mem_closure_iff.mp hcl (min r 1 / 4) (by positivity)
  let d := dist c b
  have hd : 0 < d := dist_pos.mpr fun h => hb (h ▸ hcM)
  obtain ⟨e, he, n, hn, hg⟩ := escaping_circle hb hd
  have near (x : ℂ) (hx : dist x b ≤ 2 * d) : x ∈ ball c r ∧ ‖x‖ ≤ 3 := by
    have hn' := dist_triangle x b c
    rw [dist_comm b c] at hn'
    change d < min r 1 / 4 at hbr
    change dist x c ≤ dist x b + d at hn'
    have hlt : dist x c < min r 1 := by linarith
    have hu := (lt_min_iff.mp hlt).2
    rw [dist_eq_norm] at hu
    exact ⟨(lt_min_iff.mp hlt).1, by linarith [norm_sub_norm_le x c]⟩
  by_contra! h
  have lower (x : ℂ) (hx : dist x b ≤ 2 * d) : 1 ≤ 64 ^ n * ‖orbit x 0 n‖ :=
    return_lower (near x hx).2 hn (h x (near x hx).1 n hn)
  let F := fun x : ℂ => ((x - b) / (c - b)) ^ (8 * n) * orbit x 0 n
  have hp : Differentiable ℂ (fun x : ℂ => orbit x 0 n) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hk]
    convert differentiable_phaseParameter k using 1
    funext x
    rw [orbit, Function.iterate_succ_apply]
    simp [fc]
  have hf : Differentiable ℂ F :=
    (((differentiable_id.sub_const b).div_const (c - b)).fun_pow (8*n)).mul hp
  have hnz (x : ℂ) (hx : e ≤ dist x b) (hx' : dist x b ≤ 2 * d) : F x ≠ 0 := by
    have hxc := sub_ne_zero.mpr (dist_pos.mp (he.1.trans_le hx))
    have hbc := sub_ne_zero.mpr (dist_pos.mp hd)
    refine mul_ne_zero (pow_ne_zero _ (div_ne_zero hxc hbc)) ?_
    intro ho
    have hlow := lower x hx'
    norm_num [ho] at hlow
  obtain ⟨x, hx, hxF⟩ := annulus_min he.1 he.2 (show dist c b = d from rfl) hf hnz
  have hcF : ‖F c‖ ≤ 2 := by
    simp only [F, div_self (sub_ne_zero.mpr (dist_pos.mp hd)), one_pow, one_mul]
    rw [mandelbrot_eq_inter] at hcM
    exact mem_iInter.mp hcM n
  have hxb : dist x b ≤ 2 * d := hx.elim (fun h => by linarith [he.2]) Eq.le
  refine (hxF.trans hcF).not_gt ?_
  change 2 < ‖((x - b) / (c - b)) ^ (8 * n) * orbit x 0 n‖
  rw [norm_mul, norm_pow, norm_div, ← dist_eq_norm, ← dist_eq_norm]
  change 2 < (dist x b / d) ^ (8 * n) * _
  rcases hx with hin | hout
  · rw [hin, ← inv_div, inv_pow, lt_inv_mul_iff₀ (by have := he.1; positivity), mul_comm]
    exact hg x hin (near x hxb).2
  · rw [hout, mul_div_cancel_right₀ _ hd.ne']
    exact outer_bound hn (lower x hxb)

end MLC.Quadratic.CriticalReturn
