import Mlc.Foundations.FQcPhaseSelection
import Mlc.Research.GoodParameters
import Mlc.Research.PlaneRegions
import Mlc.Research.LevelGeometry

/-!
# Landing wakes at the scales of the moving critical value

This specializes the finite-cut argument to actual parameter rays. The
remaining dynamical hypothesis is the existence of suitable pairs at
the chosen scales. GoodParam is used only at roots inside a parameter
disk, to open the connected remainder near its frontier.
-/

open Set Filter Topology Metric MeasureTheory MLC.Quadratic MLC.Research

namespace MLC.Foundations.Form.PhaseDisk

variable {c : ℂ}

/-- Allowed wakes at radius r. A root lying outside this disk needs
no local connectivity data. -/
def LandingCut (c : ℂ) (r : ℝ) (L : Set ℂ) : Prop :=
  ∃ (a b : ℝ) (y : ℂ), Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y) ∧
    Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y) ∧ L = wake a b y ∧
    (y ∈ ball c r → GoodParam y)

/-- A sufficient pointwise condition with no choice of scales.
The frontier lemma turns non-membership away from the root into a gap. -/
theorem smallSeparations_of_landing (hc : c ∈ MandelbrotSet)
    (h : ∀ x ∈ MandelbrotSet, x ≠ c → ∃ (a b : ℝ) (y : ℂ),
      Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y) ∧
      x ∈ wake a b y ∧ c ∉ wake a b y ∧ c ≠ y ∧ GoodParam y) :
    SmallSeparations MandelbrotSet c (LandingCut c) := by
  intro ε hε
  refine ⟨ε / 2, half_pos hε, half_lt_self hε, ?_⟩
  rintro x ⟨hx, hn⟩
  obtain ⟨a, b, y, ha, hb, hW, hnot, hne, hy⟩ :=
    h x hx (fun he => hn (by rw [he]; exact mem_ball_self (half_pos hε)))
  refine ⟨wake a b y, ⟨a, b, y, ha, hb, rfl, fun _ => hy⟩, isOpen_wake ha hb, hW, ?_⟩
  intro hcl
  exact hne (frontier_wake_inter_mandelbrot ha hb
    ⟨⟨closure_mono inter_subset_left hcl, fun hi => hnot (interior_subset hi)⟩, hc⟩)

namespace Scales

variable (D : Scales c)

/-- Separate each exterior parameter by a wake whose part in the Mandelbrot
set avoids the critical-orbit domain. Only the contact point needs local data. -/
def WakeSeparation : Prop :=
  ∀ k, ∀ x ∈ MandelbrotSet \ ball c (D.radius k), ∃ (a b : ℝ) (y : ℂ),
    Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y) ∧
    x ∈ wake a b y ∧ Disjoint (wake a b y) (D.domain k ∩ MandelbrotSet) ∧
    (y ∈ ball c (D.radius k) → GoodParam y)

theorem wakeSeparation_iff :
    D.WakeSeparation ↔ D.Separates MandelbrotSet (LandingCut c) := by
  constructor
  · intro h k x hx
    obtain ⟨a, b, y, ha, hb, hxW, hd, hy⟩ := h k x hx
    exact ⟨wake a b y, ⟨a, b, y, ha, hb, rfl, hy⟩, isOpen_wake ha hb, hxW, hd⟩
  · intro h k x hx
    obtain ⟨L, ⟨a, b, y, ha, hb, rfl, hy⟩, _, hxW, hd⟩ := h k x hx
    exact ⟨a, b, y, ha, hb, hxW, hd, hy⟩

/-- Two landing rays give one possible frontier point in the Mandelbrot set.
Use the existing root theorem inside the prescribed disk. -/
theorem separatingCuts_of_wakes (h : D.WakeSeparation) (k : ℕ) :
    SeparatingCuts MandelbrotSet (D.domain k) (ball c (D.radius k)) := by
  intro x hx
  obtain ⟨a, b, y, ha, hb, hxW, hd, hy⟩ := h k x hx
  refine ⟨wake a b y, y, hxW, isOpen_wake ha hb, hd,
    frontier_wake_inter_mandelbrot ha hb, ?_⟩
  intro hmem
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (show IsOpen (ball c (D.radius k)) from
    isOpen_ball) y hmem.1
  obtain ⟨V, ho, hv, hc, he⟩ := GoodParam.exists_open_connected (hy hmem.1) ε hε
  exact ⟨V, ho, hv, he.trans hsub, hc⟩

/-- The level-by-level comparison at a parameter, with constant one.
The charts, time and scale estimates, and separating wakes are inputs. -/
theorem comparison_of_wakes (hc : c ∈ MandelbrotSet) (hw : D.WakeSeparation)
    (L : LevelTower) (T : ∀ k, Qc.OpenRoundAnnulusChart (L.filled k) (L.target k))
    (hsize : ∀ k, (T k).R / (T k).r ≤ D.outer k / D.inner k) :
    ∃ N : ConnectedNest MandelbrotSet c, ∀ k, closure (N.piece (k+1)) ⊆ N.piece k ∧
      L.modulus k ≤ extWidth volume (N.loops k) :=
  D.comparison_of_cuts T isCompact_mandelbrot isConnected_mandelbrot_set.isPreconnected
    hc (D.separatingCuts_of_wakes hw) hsize

end Scales

/-- For a bounded level tower, one can prescribe the noncritical times.
The existence of compatible wake scales is then a purely topological question. -/
theorem smallSeparations_iff_wakeSeparation (L : LevelTower)
    {B : ℝ} (hB : ∀ k, L.width k ≤ B)
    (time : ℕ → ℕ) (hne : ∀ k, slope c (time k) ≠ 0) :
    SmallSeparations MandelbrotSet c (LandingCut c) ↔
      ∃ D : Scales c, D.time = time ∧ D.WakeSeparation ∧
        ∀ k, Real.exp (2 * Real.pi / L.width k) ≤ D.outer k / D.inner k := by
  simp only [Scales.wakeSeparation_iff]
  exact smallSeparations_iff_scales isCompact_mandelbrot time hne L.width_pos hB

/-- The comparison uses the actual level modulus via its defining reciprocal.
Only the small-radius separation hypothesis remains at the parameter. -/
theorem comparison_of_smallSeparations (hc : c ∈ MandelbrotSet)
    (h : SmallSeparations MandelbrotSet c (LandingCut c)) (L : LevelTower) :
    ∃ N : ConnectedNest MandelbrotSet c, ∀ k, closure (N.piece (k+1)) ⊆ N.piece k ∧
      L.modulus k ≤ extWidth volume (N.loops k) := by
  obtain ⟨N, hn⟩ := h.comparison isCompact_mandelbrot isConnected_mandelbrot_set.isPreconnected hc
    (fun D hd => D.separatingCuts_of_wakes ((D.wakeSeparation_iff).mpr hd)) L.width L.width_pos
  exact ⟨N, fun k => ⟨(hn k).1, by rw [L.modulus_eq]; exact (hn k).2⟩⟩

/-- Conditional application to the actual comparison in the programme.
The virtual dictionary itself does not supply the separation hypothesis. -/
theorem virtualComparison_of_smallSeparations (LG : LevelGeometry)
    (h : ∀ c ∈ MandelbrotSet, c ∉ interior MandelbrotSet →
      LG.toGeometry.IsVirtual c → SmallSeparations MandelbrotSet c (LandingCut c)) :
    LG.VirtualComparison := by
  rintro c hc hi hv B _ ⟨T, ht, _⟩
  rw [LG.vtower_eq c] at ht
  obtain ⟨L, he, _⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨N, hn⟩ := comparison_of_smallSeparations hc (h c hc hi hv) L
  refine ⟨L, he, N, 1, zero_lt_one, fun k => ?_⟩
  simpa only [ENNReal.ofReal_one, one_mul] using (hn k).2

end MLC.Foundations.Form.PhaseDisk
