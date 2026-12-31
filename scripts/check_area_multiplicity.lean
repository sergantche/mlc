import Mlc.Foundations.FFormArea
import Mlc.Research.ExtremalLength
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Application checks for the finite-multiplicity area theorem used in R236. -/

open MeasureTheory Set MLC.Research MLC.Foundations.Form
open scoped ENNReal

example {U : Set ℂ} (hU : IsOpen U) :
    AreaMultiplicity (volume.restrict U) volume id (fun _ => 1) 1 := by
  have h := areaMultiplicity_of_fibre_bound hU (f := id) differentiableOn_id (d := 1) (by
    intro w
    exact (encard_le_encard (s := {z : ℂ | z ∈ U ∧ id z = w}) (t := {w}) (by
      intro z hz
      simpa only [Set.mem_singleton_iff, id_eq] using hz.2)).trans_eq (by simp))
  simpa using h

local notation "D" => Metric.ball (0 : ℂ) 1

private theorem square_area :
    AreaMultiplicity (volume.restrict D) volume (fun z : ℂ => z ^ 2)
      (fun z => ENNReal.ofReal ‖deriv (fun t : ℂ => t ^ 2) z‖) 2 := by
  apply areaMultiplicity_of_fibre_bound Metric.isOpen_ball (differentiable_id.pow 2).differentiableOn
    (d := 2)
  intro w
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  calc
    _ ≤ ({a, -a} : Set ℂ).encard :=
      encard_le_encard (s := {z : ℂ | z ∈ D ∧ z ^ 2 = w}) (by
        intro z hz
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
          sq_eq_sq_iff_eq_or_eq_neg.mp (hz.2.trans ha.symm))
    _ ≤ ({-a} : Set ℂ).encard + 1 := encard_insert_le _ _
    _ = _ := by simp only [encard_singleton, one_add_one_eq_two, Nat.cast_ofNat]

example : (0 : ℂ) ∈ D ∧ deriv (fun z : ℂ => z ^ 2) 0 = 0 := by simp

example (ΓX ΓY : Set (Measure ℂ))
    (hcurve : ∀ μ ∈ ΓX, (μ.withDensity (fun z => ENNReal.ofReal
      ‖deriv (fun t : ℂ => t ^ 2) z‖)).map (fun z : ℂ => z ^ 2) ∈ ΓY) :
    extLength volume ΓY ≤ 2 * extLength (volume.restrict D) ΓX :=
  extLength_pullback_le (by fun_prop : Measurable (fun z : ℂ => z ^ 2)) (measurable_deriv _).norm.ennreal_ofReal
    (by norm_num) (by norm_num) square_area hcurve

#print axioms MLC.Foundations.Form.areaMultiplicity_of_fibre_bound
