import Mlc.Foundations.FQcPhaseSelection
import Mlc.Research.RoundTower
import Mlc.Research.Wave.WDYExamples

/-!
# Why virtual labels and bounded widths do not imply wake separation

The open quarter disk in M reaches its cusp. No cut meeting M at
most once along its frontier can isolate this cusp at small scales.
The example below deliberately uses a formal dictionary assigning
the same class everywhere. It makes no dynamical classification.
-/

open Set Metric Filter Topology MLC.Quadratic MLC.Research

namespace MLC.Foundations.Form.PhaseDisk

/-- A uniform ratio forces a scale at which even abstract one-point cuts
fail at the actual Mandelbrot cusp. -/
theorem no_cuts_quarter (D : Scales (1 / 4)) {q : ℝ} (hq : 1 < q)
    (h : ∀ k, q ≤ D.outer k / D.inner k) :
    ¬ ∀ k, SeparatingCuts MandelbrotSet (D.domain k) (ball (1 / 4) (D.radius k)) := by
  intro hcuts
  obtain ⟨k, hk⟩ := ((D.radius_tendsto_zero hq h).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
  exact not_separatingCuts_quarter ball_quarter_subset_mandelbrot D k
    (le_of_lt hk) (hcuts k)

/-- A constant width tower, realized by actual round annuli. -/
private noncomputable def unitWidths : WidthTower where
  rel _ := 2
  two_le _ := le_rfl
  kind _ := .satellite
  width _ := 1
  width_pos _ := one_pos

/-- Test the information carried by the current definition of LevelGeometry. -/
noncomputable def formalVirtual : LevelGeometry where
  cls _ := .virtualNearNeutral
  tower _ := none
  vtower _ := some unitWidths
  levels _ := none
  vlevels _ := some unitWidths.toLevelTower
  bounded_spec _ h := by cases h
  virtualBounded_spec _ h := by cases h
  unboundedSatellite_spec _ h := by cases h
  tower_eq _ := rfl
  vtower_eq _ := rfl

/-- All the parameter and bounded-tower premises of VirtualComparison
can hold while the sufficient cut criterion fails. This does not refute
VirtualComparison, which allows nests constructed by other means. -/
theorem formal_virtual_without_cuts :
    (1 / 4 : ℂ) ∈ MandelbrotSet ∧ (1 / 4 : ℂ) ∉ interior MandelbrotSet ∧
    formalVirtual.toGeometry.IsVirtual (1 / 4) ∧
    ∃ T : WidthTower, formalVirtual.vtower (1 / 4) = some T ∧ (∀ k, T.width k ≤ 1) ∧
      ¬ ∃ D : Scales (1 / 4),
        (∀ k, Real.exp (2 * Real.pi / T.width k) ≤ D.outer k / D.inner k) ∧
        ∀ k, SeparatingCuts MandelbrotSet (D.domain k) (ball (1 / 4) (D.radius k)) := by
  refine ⟨WDY.quarter_mem_mandelbrotSet, WDY.quarter_mem_frontier.2, Or.inr rfl,
    unitWidths, rfl, fun _ => le_rfl, ?_⟩
  rintro ⟨D, h, hcuts⟩
  exact no_cuts_quarter D (q := Real.exp (2 * Real.pi / 1))
    (Real.one_lt_exp_iff.mpr (by positivity)) h hcuts

end MLC.Foundations.Form.PhaseDisk
