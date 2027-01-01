import Mlc.Research.PhaseSatelliteMultipliers
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Distance estimates for satellite cuts

A Schwarz estimate controls both multipliers on a disk determined by
the chart. The resulting radius uses the actual separating threshold.
The tests below are in parameter space and require no limb decisions.
-/

open Set Metric Topology Filter MeasureTheory MLC.Quadratic MLC.Research
open MLC.Foundations.Form.PhaseDisk

namespace MLC.Quadratic.SatelliteLimits

noncomputable section

/-- The product formula and the escape bound apply throughout the disk,
including parameters outside M. The period need not be minimal. -/
theorem multiplier_bound {c z : ℂ} {p : ℕ} (hc : ‖c‖ ≤ 3) (hp : 1 ≤ p)
    (hz : (fc c)^[p] z = z) : ‖deriv ((fc c)^[p]) z‖ ≤ 6 ^ p := by
  rw [MLC.Foundations.Form.deriv_iterate_fc, norm_prod]
  have hfix : Function.IsPeriodicPt (fc c) p z := hz
  calc
    _ ≤ ∏ _i ∈ Finset.range p, (6 : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      have hi := CriticalReturn.periodic_bound hc hp (hfix.apply_iterate i).eq
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    _ = 6 ^ p := by simp

namespace Root

def diskRadius (A : Root) := min A.r 1

theorem diskRadius_pos (A : Root) : 0 < A.diskRadius := lt_min A.chart.r_pos one_pos

private theorem norm_le_three (A : Root) {c : ℂ}
    (hc : c ∈ ball (A.base : ℂ) A.diskRadius) : ‖c‖ ≤ 3 := by
  have hb := mem_closedBall_zero_iff.mp (mandelbrot_subset_closedBall A.base.property)
  have hd := (lt_min_iff.mp (mem_ball.mp hc)).2
  have ht := dist_triangle c (A.base : ℂ) 0
  rw [dist_zero_right, dist_zero_right] at ht
  linarith

/-- A bound relative to the value at the centre of the chart. -/
def factor (A : Root) (p : ℕ) : ℝ := (6 ^ p + 1) / A.diskRadius

theorem factor_pos (A : Root) (p : ℕ) : 0 < A.factor p :=
  div_pos (by positivity) A.diskRadius_pos

private theorem schwarz (A : Root) {p : ℕ} {g : ℂ → ℂ} {c : ℂ}
    (ha : ∀ y ∈ ball (A.base : ℂ) A.r, AnalyticAt ℂ g y)
    (hu : ‖g A.base‖ = 1)
    (hb : ∀ y ∈ ball (A.base : ℂ) A.r, ‖y‖ ≤ 3 → ‖g y‖ ≤ 6 ^ p)
    (hc : c ∈ ball (A.base : ℂ) A.diskRadius) :
    dist (g c) (g A.base) ≤ A.factor p * dist c A.base := by
  have hs : ball (A.base : ℂ) A.diskRadius ⊆ ball (A.base : ℂ) A.r :=
    ball_subset_ball (min_le_left _ _)
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 6 ^ p + 1)
    (fun y hy => (ha y (hs hy)).differentiableAt.differentiableWithinAt) ?_ hc
  intro y hy
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (hb y (hs hy) (A.norm_le_three hy)) hu.le)

theorem old_dist_le (A : Root) {c : ℂ} (hc : c ∈ ball (A.base : ℂ) A.diskRadius) :
    dist (A.old c) A.central ≤ A.factor A.n * dist c A.base := by
  have he : A.old A.base = A.central := by unfold old; rw [A.chart.zeta]; rfl
  rw [← he]
  exact A.schwarz (g := A.old) (fun y hy => analyticAt_multiplier A.n (A.chart.analytic y hy))
    (by rw [he]; exact A.norm_one)
    (fun y hy h => multiplier_bound h A.hn (A.chart.fixed y hy).1) hc

theorem new_dist_le (A : Root) {c : ℂ} (hc : c ∈ ball (A.base : ℂ) A.diskRadius) :
    dist (A.μ c) 1 ≤ A.factor (A.n * A.q) * dist c A.base := by
  rw [← A.chart.mu_self]
  refine A.schwarz A.chart.mu_analytic (by simp [A.chart.mu_self]) ?_ hc
  intro y hy h
  by_cases he : y = (A.base : ℂ)
  · rw [he, A.chart.mu_self, show ‖(1 : ℂ)‖ = 1 by simp]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨z, hz⟩ := A.chart.exists_pt y hy he
  rw [← A.chart.multiplier y hy he z hz]
  exact multiplier_bound h (Nat.mul_pos A.hn (by have := A.hq; omega)) hz.2.1

end Root

/-- A deliberately coarse chord bound. The q powers sum to zero,
and each is within q times the length of the first chord of 1. -/
theorem primitive_dist_lower {u : ℂ} {q : ℕ} (hu : IsPrimitiveRoot u q) (hq : 2 ≤ q) :
    1 ≤ (q : ℝ) * dist u 1 := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hn : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one (by omega)
  have hb (i : ℕ) : ‖∑ j ∈ Finset.range i, u ^ j‖ ≤ i := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hn]
  have he : ‖∑ i ∈ Finset.range q, (u ^ i - 1)‖ = (q : ℝ) := by
    simp [Finset.sum_sub_distrib, hu.geom_sum_eq_zero hq]
  apply le_of_mul_le_mul_left _ hq'
  calc
    (q : ℝ) * 1 = ‖∑ i ∈ Finset.range q, (u ^ i - 1)‖ := by rw [he, mul_one]
    _ ≤ ∑ i ∈ Finset.range q, ‖u ^ i - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range q, ((q : ℝ) * dist u 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← geom_sum_mul, norm_mul, dist_eq_norm]
      exact mul_le_mul_of_nonneg_right
        ((hb i).trans (by exact_mod_cast (Finset.mem_range.mp hi).le)) (norm_nonneg _)
    _ = (q : ℝ) * (q * dist u 1) := by simp

namespace Window

/-- A sufficient parameter radius. The longer period controls both
errors since the bound p (6^p + 1) is increasing. -/
def safeRadius (W : Window) : ℝ :=
  let p := W.A.n * W.A.q
  min (min W.ρ W.A.diskRadius) (W.δ ^ 2 / (32 * (p : ℝ) * W.A.factor p))

theorem safeRadius_pos (W : Window) : 0 < W.safeRadius := by
  have hp : 0 < W.A.n * W.A.q := Nat.mul_pos W.A.hn (by have := W.A.hq; omega)
  have hf := W.A.factor_pos (W.A.n * W.A.q)
  exact lt_min (lt_min W.hρ W.A.diskRadius_pos) (div_pos (sq_pos_of_pos W.hδ.1) (by positivity))

theorem safeRadius_le (W : Window) : W.safeRadius ≤ W.ρ :=
  (min_le_left _ _).trans (min_le_left _ _)

/-- Useful even without a lower estimate for the separating threshold. -/
theorem safeRadius_le_period (W : Window) :
    W.safeRadius ≤ 1 / ((W.A.n * W.A.q : ℕ) : ℝ) := by
  let p := W.A.n * W.A.q
  have hp : 0 < p := Nat.mul_pos W.A.hn (by have := W.A.hq; omega)
  have hf : 1 ≤ W.A.factor p := by
    apply (one_le_div W.A.diskRadius_pos).mpr
    exact (min_le_right _ _).trans (le_add_of_nonneg_left (by positivity))
  have hd : (p : ℝ) ≤ 32 * (p : ℝ) * W.A.factor p :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 32)).trans
      (le_mul_of_one_le_right (by positivity) hf)
  have hs : W.δ ^ 2 ≤ 1 := by nlinarith [W.hδ.1, W.hδ.2]
  exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right hs
    (le_trans (by positivity : (0 : ℝ) ≤ p) hd)).trans
    (one_div_le_one_div_of_le (by positivity) hd))

/-- The distance test implies both scalar multiplier tests at x. -/
theorem close_of_dist_lt (W : Window) {x : MandelbrotSet}
    (hx : dist x W.A.base < W.safeRadius) : W.Close x := by
  let p := W.A.n * W.A.q
  have hn : W.A.n ≤ p := Nat.le_mul_of_pos_right _ (by have := W.A.hq; omega)
  have hp : 0 < p := lt_of_lt_of_le W.A.hn hn
  have hf := W.A.factor_pos p
  obtain ⟨h, hd⟩ := lt_min_iff.mp hx
  obtain ⟨hr, hc⟩ := lt_min_iff.mp h
  have hc' : (x : ℂ) ∈ ball (W.A.base : ℂ) W.A.diskRadius := hc
  have hb : 32 * (p : ℝ) * (W.A.factor p * dist (x : ℂ) W.A.base) < W.δ ^ 2 := by
    rw [← mul_assoc, mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hd
  refine ⟨hr, lt_of_le_of_lt ?_ hb, lt_of_le_of_lt ?_ hb⟩
  · have he : W.A.factor W.A.n ≤ W.A.factor p := by
      unfold Root.factor
      exact div_le_div_of_nonneg_right
        (add_le_add_left (pow_le_pow_right₀ (by norm_num) hn) _) W.A.diskRadius_pos.le
    exact mul_le_mul (by gcongr)
      ((W.A.old_dist_le hc').trans (mul_le_mul_of_nonneg_right he dist_nonneg))
      dist_nonneg (by positivity)
  · exact mul_le_mul_of_nonneg_left (W.A.new_dist_le hc') (by positivity)

/-- Length of one step and total length remaining from index k.
Use the latter only together with summability. -/
def jump (W : ℕ → Window) (k : ℕ) : ℝ := dist (W k).A.base (W (k+1)).A.base

def tailLength (W : ℕ → Window) (k : ℕ) : ℝ := ∑' j, jump W (k + j)

variable {W : ℕ → Window} {x : MandelbrotSet}

theorem close_of_tail (ht : Tendsto (fun i => (W i).A.base) atTop (𝓝 x))
    (hs : Summable (jump W)) {k : ℕ} (h : tailLength W k < (W k).safeRadius) :
    (W k).Close x := by
  apply close_of_dist_lt
  rw [dist_comm]
  exact (dist_le_tsum_dist_of_tendsto hs ht k).trans_lt h

/-- A child centre passing both tests at its parent must have large
rotation order. This restriction is specific to the sufficient test. -/
theorem order_of_close_child {V : Window} {A : Root} (hc : V.A.Child A)
    (h : V.Close A.base) : 32 * A.n < A.q := by
  have hu : IsPrimitiveRoot (V.A.μ A.base) A.q := by rw [hc.multiplier]; exact A.hroot
  have hl := primitive_dist_lower hu A.hq
  have hh := h.2.2
  rw [← hc.period] at hh
  have hd : V.δ ^ 2 ≤ 1 := by nlinarith [V.hδ.1, V.hδ.2]
  have hq : 0 < (A.q : ℝ) := by exact_mod_cast (by have := A.hq; omega : 0 < A.q)
  have ho : 32 * (A.n : ℝ) < A.q := by
    calc
      _ ≤ 32 * (A.n : ℝ) * (A.q * dist (V.A.μ A.base) 1) :=
        le_mul_of_one_le_right (by positivity) hl
      _ = (32 * (A.n : ℝ) * dist (V.A.μ A.base) 1) * A.q := by ring
      _ < 1 * (A.q : ℝ) := mul_lt_mul_of_pos_right (hh.trans_le hd) hq
      _ = _ := one_mul _
  exact_mod_cast ho

theorem order_of_jump {k : ℕ} (hc : (W k).A.Child (W (k+1)).A)
    (hj : jump W k < (W k).safeRadius) : 32 * (W (k+1)).A.n < (W (k+1)).A.q := by
  apply order_of_close_child hc
  apply close_of_dist_lt
  rw [dist_comm]
  exact hj

theorem jump_le_tail (hs : Summable (jump W)) (k : ℕ) : jump W k ≤ tailLength W k := by
  have ht : Summable (fun i => jump W (k+i)) := hs.comp_injective (add_right_injective k)
  exact ht.le_tsum 0 (fun _ _ => dist_nonneg)

/-- For a prescribed limit and prescribed regular times, only infinitely
many successful tails are needed. No multiplier values at x are inputs. -/
theorem comparison_of_tail (ht : Tendsto (fun i => (W i).A.base) atTop (𝓝 x))
    (hs : Summable (jump W)) (hr : Tendsto (fun i => (W i).ρ) atTop (𝓝 0))
    (h : ∃ᶠ k in atTop, tailLength W k < (W k).safeRadius)
    (time : ℕ → ℕ) (hne : ∀ k, slope x (time k) ≠ 0) (L : LevelTower) :
    ∃ (D : Scales x) (N : ConnectedNest MandelbrotSet x), D.time = time ∧ ∀ k,
      (∃ i ≥ k, (W i).Fits x ∧ (W i).Piece (N.piece k)) ∧
      D.domain k ⊆ N.piece k ∧ N.piece k ⊆ ball (x : ℂ) (D.radius k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) :=
  comparison_at W hr (h.mono fun _ hi => (close_of_tail ht hs hi).fits) time hne L

/-- A nonnegative upper bound for remaining travel, verified one step
at a time. The bounds themselves need not converge to zero. -/
structure Budget (W : ℕ → Window) (B : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ B i
  step : ∀ i, jump W i + B (i+1) ≤ B i

namespace Budget

variable {B : ℕ → ℝ}

private theorem partial_le (h : Budget W B) (i m : ℕ) :
    (∑ j ∈ Finset.range m, jump W (i+j)) + B (i+m) ≤ B i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_succ, add_assoc]
    exact (add_le_add_right (h.step (i+m)) _).trans ih

theorem summable (h : Budget W B) : Summable (jump W) := by
  refine summable_of_sum_range_le (c := B 0) (fun _ => dist_nonneg) fun m => ?_
  have hi := h.partial_le 0 m
  simp only [zero_add] at hi
  exact (le_add_of_nonneg_right (h.nonneg m)).trans hi

/-- Keep the first step explicit, so a strict test at a sparse set of
levels suffices even when the original upper bound is too large. -/
theorem tail_le (h : Budget W B) (i : ℕ) : tailLength W i ≤ jump W i + B (i+1) := by
  have hs : Summable (fun j => jump W (i+j)) := h.summable.comp_injective (add_right_injective i)
  unfold tailLength
  rw [hs.tsum_eq_zero_add, Nat.add_zero]
  apply add_le_add_right
  apply Real.tsum_le_of_sum_range_le (fun _ => dist_nonneg)
  intro m
  have hi := (le_add_of_nonneg_right (h.nonneg (i+1+m))).trans (h.partial_le (i+1) m)
  change (∑ j ∈ Finset.range m, jump W (i + (j+1))) ≤ B (i+1)
  simpa only [Nat.add_assoc, Nat.add_comm 1] using hi

theorem exists_limit (h : Budget W B) :
    ∃ y : MandelbrotSet, Tendsto (fun i => (W i).A.base) atTop (𝓝 y) := by
  let _ : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.mp isCompact_mandelbrot
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h.summable)

/-- A test using adjacent centres and radii. Both the limit and its
nest comparison follow from the data of the supplied sequence. -/
theorem comparison (h : Budget W B) (hr : Tendsto (fun i => (W i).ρ) atTop (𝓝 0))
    (hg : ∃ᶠ k in atTop, jump W k + B (k+1) < (W k).safeRadius) :
    ∃ y : MandelbrotSet, Tendsto (fun i => (W i).A.base) atTop (𝓝 y) ∧
      ∀ L : LevelTower, ∃ N : ConnectedNest MandelbrotSet y, ∀ k,
        (∃ i ≥ k, (W i).Fits y ∧ (W i).Piece (N.piece k)) ∧
        closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  obtain ⟨y, hy⟩ := h.exists_limit
  exact ⟨y, hy, Window.comparison W hr
    (hg.mono fun k hk => close_of_tail hy h.summable ((h.tail_le k).trans_lt hk))⟩

end Budget

/-- The source radii themselves can serve as bounds on the tails. -/
theorem budget_of_steps (h : ∀ k, jump W k + (W (k+1)).ρ < (W k).safeRadius) :
    Budget W (fun k => (W k).ρ) :=
  ⟨fun i => (W i).hρ.le, fun i => (h i).le.trans (W i).safeRadius_le⟩

private theorem period_growth (hc : ∀ k, (W k).A.Child (W (k+1)).A)
    (k : ℕ) : k ≤ (W k).A.n := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [(hc k).period]
    exact Nat.succ_le_of_lt (ih.trans_lt (lt_mul_of_one_lt_right (W k).A.hn (W k).A.hq))

/-- Eventual boundedness of the orders prevents the summable tail test
from succeeding infinitely often, regardless of chart choices. -/
theorem tail_obstruction (hc : ∀ k, (W k).A.Child (W (k+1)).A)
    (hs : Summable (jump W)) {b : ℕ} (hb : ∀ᶠ k in atTop, (W k).A.q ≤ b) :
    ∀ᶠ k in atTop, (W k).safeRadius ≤ tailLength W k := by
  filter_upwards [eventually_ge_atTop b, (tendsto_add_atTop_nat 1).eventually hb] with k hk hq
  by_contra! ht
  have ho := order_of_jump (hc k) ((jump_le_tail hs k).trans_lt ht)
  have hn := period_growth hc (k+1)
  omega

/-- For successive children, the periods grow. Infinitely many strict
steps then force all source radii to shrink, provided the closed
source balls are nested by the non-strict step inequalities. -/
theorem radii_of_children (hc : ∀ k, (W k).A.Child (W (k+1)).A)
    (hs : ∀ k, jump W k + (W (k+1)).ρ ≤ (W k).ρ)
    (hg : ∃ᶠ k in atTop, jump W k + (W (k+1)).ρ < (W k).safeRadius) :
    Tendsto (fun k => (W k).ρ) atTop (𝓝 0) := by
  have hm : Antitone (fun k => (W k).ρ) := antitone_nat_of_succ_le fun k =>
    (le_add_of_nonneg_left dist_nonneg).trans (hs k)
  have hn := period_growth hc
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨i, hi, he⟩ := (hg.and_eventually
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε)).exists
  have hp : (i : ℝ) + 1 ≤ ((W i).A.n * (W i).A.q : ℕ) := by
    rw [← (hc i).period]
    exact_mod_cast hn (i+1)
  filter_upwards [eventually_ge_atTop (i+1)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_pos (W j).hρ]
  exact (hm hj).trans_lt (((le_add_of_nonneg_left dist_nonneg).trans_lt hi).trans_le
    (W i).safeRadius_le_period |>.trans
      ((one_div_le_one_div_of_le (by positivity) hp).trans_lt he))

/-- Local data on a supplied sequence of satellite children suffice.
Convergence, the shrinking radii and the multiplier tests at the limit
are all derived. Successful steps necessarily have large next orders
by `order_of_jump`. -/
theorem comparison_of_children (hc : ∀ k, (W k).A.Child (W (k+1)).A)
    (hs : ∀ k, jump W k + (W (k+1)).ρ ≤ (W k).ρ)
    (hg : ∃ᶠ k in atTop, jump W k + (W (k+1)).ρ < (W k).safeRadius) :
    ∃ y : MandelbrotSet, Tendsto (fun i => (W i).A.base) atTop (𝓝 y) ∧
      ∀ L : LevelTower, ∃ N : ConnectedNest MandelbrotSet y, ∀ k,
        (∃ i ≥ k, (W i).Fits y ∧ (W i).Piece (N.piece k)) ∧
        closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) :=
  Budget.comparison (B := fun k => (W k).ρ) ⟨fun i => (W i).hρ.le, hs⟩
    (radii_of_children hc hs hg) hg

end Window

/-- The one-step test is achievable at every level of an actual chain,
even with arbitrary lower bounds on successive rotation orders. -/
theorem Root.exists_chain_of_small_steps (A : Root) (b : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : ℕ → Window) (x : MandelbrotSet), (W 0).A = A ∧ dist x A.base < ε ∧
      (∀ k, b k < (W (k+1)).A.q) ∧ ChildChain W x ∧ AllRepelling x ∧
      ∀ k, Window.jump W k + (W (k+1)).ρ < (W k).safeRadius :=
  A.exists_chain_with b Window.safeRadius Window.safeRadius_pos hε

end
end MLC.Quadratic.SatelliteLimits
