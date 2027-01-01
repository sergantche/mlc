import Mlc.Research.CyclePortrait
import Mlc.Foundations.FFormIterate
import Mlc.MandelbrotCompact

/-!
# The closed period-two disk

The two roots of z² + z + c + 1 are interchanged by f_c. Their common
multiplier is 4(c+1). We use a square root just to select one point.
Off the disk the root of unity of the dynamical rays is the same at
both points, so a local continuation can replace this selection. At
the collision c = -3/4 the Yoccoz estimate gives continuity directly.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic.PeriodTwo

noncomputable section

variable {c z : ℂ}

def multiplier (c : ℂ) : ℂ := 4 * (c + 1)

def param (u : ℂ) : ℂ := u / 4 - 1

theorem multiplier_param (u : ℂ) : multiplier (param u) = u := by
  unfold multiplier param
  ring

theorem param_multiplier (c : ℂ) : param (multiplier c) = c := by
  unfold multiplier param
  ring

theorem continuous_multiplier : Continuous multiplier := by unfold multiplier; fun_prop

theorem continuous_param : Continuous param := by unfold param; fun_prop

def point (c : ℂ) : ℂ := (-1 + (-3 - 4 * c) ^ (2⁻¹ : ℂ)) / 2

theorem point_eq (c : ℂ) : (point c) ^ 2 + point c + c + 1 = 0 := by
  have h : ((-3 - 4 * c) ^ (2⁻¹ : ℂ)) ^ 2 = -3 - 4 * c := Complex.cpow_ofNat_inv_pow _ 2
  unfold point
  linear_combination (1 / 4 : ℂ) * h

private theorem step (hz : z ^ 2 + z + c + 1 = 0) : fc c z = -1 - z := by
  change z ^ 2 + c = _
  linear_combination hz

theorem fixed (hz : z ^ 2 + z + c + 1 = 0) : (fc c)^[2] z = z := by
  change fc c (fc c z) = z
  rw [step hz]
  change (-1 - z) ^ 2 + c = z
  linear_combination hz

theorem deriv_eq (hz : z ^ 2 + z + c + 1 = 0) : deriv ((fc c)^[2]) z = multiplier c := by
  have hd := (MLC.Foundations.Form.hasDerivAt_fc c (fc c z)).comp z
    (MLC.Foundations.Form.hasDerivAt_fc c z)
  change deriv (fc c ∘ fc c) z = _
  rw [hd.deriv, step hz, multiplier]
  linear_combination -4 * hz

theorem period (hz : z ^ 2 + z + c + 1 = 0) (hne : multiplier c ≠ 1) :
    Function.minimalPeriod (fc c) z = 2 := by
  refine Function.minimalPeriod_eq_prime (fixed hz) ?_
  intro h
  have he : -1 - z = z := (step hz).symm.trans h
  apply hne
  unfold multiplier
  linear_combination 4 * hz + (2 * z + 1) * he

private theorem equation_of_period (hz : (fc c)^[2] z = z)
    (hp : Function.minimalPeriod (fc c) z = 2) : z ^ 2 + z + c + 1 = 0 := by
  have hn : fc c z ≠ z := fun h => by
    have := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h
    omega
  apply (mul_eq_zero.mp (show (fc c z - z) * (z ^ 2 + z + c + 1) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hn)
  change (z ^ 2 + c) ^ 2 + c = z at hz
  unfold fc
  linear_combination hz

theorem param_mem {u : ℂ} (hu : ‖u‖ ≤ 1) : param u ∈ MandelbrotSet := by
  have hm : param '' ball 0 1 ⊆ MandelbrotSet := by
    rintro _ ⟨v, hv, rfl⟩
    refine mem_mandelbrot_of_attracting (by decide) (fixed (point_eq (param v))) ?_
    rw [deriv_eq (point_eq _), multiplier_param]
    exact mem_ball_zero_iff.mp hv
  have h : u ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr hu
  exact closure_minimal hm isClosed_mandelbrot
    (image_closure_subset_closure_image continuous_param (mem_image_of_mem _ h))

/-- Multiplier on the closed disk and ray rotation coordinate off it. -/
def coord : MandelbrotSet → ℂ := cycleMap point 2

variable {x : MandelbrotSet}

theorem coord_of_le (h : ‖multiplier x‖ ≤ 1) : coord x = multiplier x := by
  unfold coord
  rw [cycleMap_of_le, deriv_eq (point_eq _)]
  rwa [deriv_eq (point_eq _)]

private theorem ne_one (h : 1 < ‖multiplier x‖) : multiplier x ≠ 1 :=
  fun he => (lt_irrefl (1 : ℝ)) (by rwa [he, norm_one] at h)

theorem root (h : 1 < ‖multiplier x‖) : CycleRoot x (point x) 2 (coord x) := by
  refine cycleRoot_cycleMap ?_ (fixed (point_eq x)) (period (point_eq x) (ne_one h))
  rwa [deriv_eq (point_eq _)]

/-- A change of the chosen point along the cycle leaves the coordinate unchanged. -/
theorem coord_eq_cycleMap {ζ : ℂ → ℂ} (h : 1 < ‖multiplier x‖)
    (hz : (fc x)^[2] (ζ x) = ζ x) (hp : Function.minimalPeriod (fc x) (ζ x) = 2) :
    coord x = cycleMap ζ 2 x := by
  have he := equation_of_period hz hp
  have hd : 1 < ‖deriv ((fc x)^[2]) (ζ x)‖ := by rwa [deriv_eq he]
  refine CycleRoot.unique x.property hz hd ?_ (cycleRoot_cycleMap hd hz hp)
  have ho : (ζ x - point x) * (ζ x - fc x (point x)) = 0 := by
    rw [step (point_eq _)]
    linear_combination he - point_eq x
  rcases mul_eq_zero.mp ho with e | e
  · rw [sub_eq_zero.mp e]
    exact root h
  · rw [sub_eq_zero.mp e]
    have hd' : 1 < ‖deriv ((fc x)^[2]) (point x)‖ := by rwa [deriv_eq (point_eq _)]
    exact CycleRoot.iterate x.property (fixed (point_eq _)) hd' (root h) 1

theorem coord_eventually_eq (h : 1 < ‖multiplier x‖) :
    ∀ᶠ y in 𝓝 x, coord y = coord x := by
  have hd : 1 < ‖deriv ((fc x)^[2]) (point x)‖ := by rwa [deriv_eq (point_eq _)]
  obtain ⟨ζ, he, ha, hf⟩ := exists_cycle_continuation (fixed (point_eq x))
    (fun e => (ne_one h) ((deriv_eq (point_eq _)).symm.trans e))
  have hp := eventually_minimalPeriod (by decide : 1 ≤ 2) ha.continuousAt
    (by rw [he]; exact period (point_eq x) (ne_one h)) hf
  have hl := cycleMap_eventually_eq (c := x) ha.continuousAt hp (by rwa [he])
  have hu : ∀ᶠ y : MandelbrotSet in 𝓝 x, 1 < ‖multiplier y‖ :=
    continuousAt_const.eventually_lt (continuous_multiplier.comp continuous_subtype_val).norm.continuousAt h
  filter_upwards [hl, hu, (continuous_subtype_val.tendsto x).eventually hp] with y hy hu' hp'
  exact (coord_eq_cycleMap (ζ := ζ) hu' hp'.1 hp'.2).trans
    (hy.trans (coord_eq_cycleMap (ζ := ζ) h hp.self_of_nhds.1 hp.self_of_nhds.2).symm)

/-- The square root selecting the point need not be continuous. The
error bound depends only on the multiplier and vanishes on the disk. -/
theorem continuous_coord : Continuous coord := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases lt_or_ge 1 ‖multiplier x‖ with h | h
  · exact continuousAt_const.congr ((coord_eventually_eq h).mono fun _ e => e.symm)
  have hm : ContinuousAt (fun y : MandelbrotSet => multiplier y) x :=
    (continuous_multiplier.comp continuous_subtype_val).continuousAt
  have hr : ContinuousAt (fun y : MandelbrotSet => rootRadius 2 (multiplier y)) x :=
    Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.mul ((continuousAt_const.max hm.norm).log (by positivity)))
  have hz : rootRadius 2 (multiplier x) = 0 := by simp [rootRadius, max_eq_left h]
  have hb : ∀ᶠ y in 𝓝 x, ‖coord y - multiplier y‖ ≤ 2 * rootRadius 2 (multiplier y) := by
    filter_upwards [hr.eventually_lt continuousAt_const (by rw [hz]; exact one_pos)] with y hy
    rcases lt_or_ge 1 ‖multiplier y‖ with hk | hk
    · rw [← deriv_eq (point_eq y)]
      exact CycleRoot.norm_sub_le y.property (fixed (point_eq y))
        (by rwa [deriv_eq (point_eq y)]) (root hk) (by rw [deriv_eq (point_eq y)]; exact hy.le)
    · rw [coord_of_le hk, sub_self, norm_zero]
      exact mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have he : Tendsto (fun y : MandelbrotSet => coord y - multiplier y) (𝓝 x) (𝓝 0) :=
    squeeze_zero_norm' hb (by have := hr.tendsto.const_mul 2; rwa [hz, mul_zero] at this)
  have hl := he.add hm.tendsto
  rw [zero_add, ← coord_of_le h] at hl
  exact hl.congr fun _ => sub_add_cancel _ _

end

end MLC.Quadratic.PeriodTwo
