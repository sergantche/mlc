import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex

/-! # The area multiplicity predicate and the planar Jacobian -/

namespace MLC.Research

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The map `φ` has area multiplicity at most `d` for the stretching `J`: the area `J² mX`, pushed
forward by `φ`, is at most `d` times `mY`. For a holomorphic map `J = |φ'|` and this is the area
formula with the number of preimages at most `d`; it is the hypothesis `harea` of
`extWidth_pullback_le`. -/
def AreaMultiplicity (mX : Measure α) (mY : Measure β) (φ : α → β) (J : α → ℝ≥0∞) (d : ℝ≥0∞) :
    Prop :=
  (mX.withDensity fun x => J x ^ 2).map φ ≤ d • mY

/-- The multiplication by `w`, as a real-linear map of the plane. -/
def mulCLM (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w).restrictScalars ℝ

/-- The determinant of the multiplication by `w` is `|w|²`. -/
lemma det_mulCLM (w : ℂ) : (mulCLM w).det = ‖w‖ ^ 2 := by
  have h : ((mulCLM w : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = LinearMap.mul ℝ ℂ w := by
    ext z
    simp [mulCLM, mul_comm]
  rw [ContinuousLinearMap.det, h]
  have h2 := Algebra.norm_apply ℝ w
  rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq] at h2
  exact h2.symm

end

/-- The pushforward and the density commute: `(ν.map γ).withDensity J = (ν.withDensity (J ∘ γ)).map γ`. -/
lemma withDensity_map_comp {α : Type*} [MeasurableSpace α] {ν : Measure α} {γ : α → ℂ}
    (hγ : Measurable γ) {J : ℂ → ℝ≥0∞} (hJ : Measurable J) :
    (ν.map γ).withDensity J = (ν.withDensity (J ∘ γ)).map γ := by
  refine Measure.ext fun A hA => ?_
  rw [withDensity_apply _ hA, Measure.map_apply hγ hA, withDensity_apply _ (hγ hA),
    ← lintegral_indicator hA, ← lintegral_indicator (hγ hA), lintegral_map (hJ.indicator hA) hγ]
  refine lintegral_congr fun x => ?_
  by_cases hx : γ x ∈ A <;> simp [Set.indicator, hx]

end MLC.Research
