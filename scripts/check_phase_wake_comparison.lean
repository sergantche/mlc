import Mlc.Research.PhaseWakeComparison
import Mlc.Research.PhaseWakeObstruction
import Mlc.Research.PrimitiveNhd

/-! The first test takes prescribed charts. The second uses only separating
pairs with a repelling periodic tail at their root. -/

open Set Filter Topology MLC.Quadratic MLC.Research MLC.Foundations MLC.Foundations.Form.PhaseDisk

example (LG : LevelGeometry)
    (h : ∀ c ∈ MandelbrotSet, c ∉ interior MandelbrotSet →
      LG.toGeometry.IsVirtual c → ∀ B : ℝ, 0 < B →
        (∃ T, LG.toGeometry.vtower c = some T ∧ ∀ k, T.width k ≤ B) →
          ∃ L : LevelTower, LG.vlevels c = some L ∧
            ∃ (D : Scales c) (T : ∀ k, Qc.OpenRoundAnnulusChart (L.filled k) (L.target k)),
              D.WakeSeparation ∧ ∀ k, (T k).R / (T k).r ≤ D.outer k / D.inner k) :
    LG.VirtualComparison := by
  intro c hc hi hv B hB ht
  obtain ⟨L, hL, D, T, hw, hs⟩ := h c hc hi hv B hB ht
  obtain ⟨N, hN⟩ := D.comparison_of_wakes hc hw L T hs
  refine ⟨L, hL, N, 1, zero_lt_one, fun k => ?_⟩
  simpa only [ENNReal.ofReal_one, one_mul] using (hN k).2

/-- A preperiodic parameter ray with a repelling landing tail supplies the
root condition. The separating pair itself remains a dynamical input. -/
theorem virtualComparison_of_separating_tails (LG : LevelGeometry)
    (h : ∀ c ∈ MandelbrotSet, c ∉ interior MandelbrotSet → LG.toGeometry.IsVirtual c →
      ∀ x ∈ MandelbrotSet, x ≠ c → ∃ (a b : ℝ) (y : ℂ),
        Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y) ∧
        x ∈ wake a b y ∧ c ∉ wake a b y ∧ c ≠ y ∧
        ∃ (q K : ℕ) (l : ℤ) (α : ℂ), 1 ≤ q ∧
          (2 : ℝ) ^ q * (2 ^ K * a) = 2 ^ K * a + l ∧ Lands y (2 ^ K * a) α ∧
          1 < ‖deriv ((fc y)^[q]) α‖) :
    LG.VirtualComparison := by
  apply virtualComparison_of_smallSeparations
  intro c hc hi hv
  apply smallSeparations_of_landing hc
  intro x hx hne
  obtain ⟨a, b, y, ha, hb, hW, hnot, hcy, q, K, l, α, hq, hl, hα, hr⟩ :=
    h c hc hi hv x hx hne
  exact ⟨a, b, y, ha, hb, hW, hnot, hcy, goodParam_of_tail hq hl ha hα hr⟩

/-- Even the four fields of the current FaithfulDictionary do not constrain
a dictionary whose only class is virtualNearNeutral. -/
theorem formalVirtual_faithful : WDY.FaithfulDictionary formalVirtual := by
  constructor <;> intro c h <;> simp [formalVirtual] at h

theorem no_landing_cuts_at_cusp :
    ¬ SmallSeparations MandelbrotSet (1 / 4) (LandingCut (1 / 4)) := by
  intro h
  obtain ⟨time, _, ht⟩ := exists_regular_times (1 / 4)
  obtain ⟨D, _, hd, he⟩ := h.select isCompact_mandelbrot time (fun k => (ht k).2.2)
    (fun _ => 2) (fun _ => one_lt_two)
  exact no_cuts_quarter D one_lt_two (fun k => (he k).ge)
    (D.separatingCuts_of_wakes ((D.wakeSeparation_iff).mpr hd))

#print axioms MLC.Quadratic.isOpen_wake
#print axioms MLC.Quadratic.frontier_wake_inter_mandelbrot
#print axioms MLC.Quadratic.GoodParam.exists_open_connected
#print axioms MLC.Quadratic.isCompact_mandelbrot
#print axioms MLC.Quadratic.isConnected_mandelbrot_set
#print axioms Scales.separatingCuts_of_wakes
#print axioms Scales.comparison_of_wakes
#print axioms MLC.Quadratic.goodParam_of_tail
#print axioms LevelTower.modulus_eq
#print axioms smallSeparations_of_landing
#print axioms Scales.wakeSeparation_iff
#print axioms smallSeparations_iff_wakeSeparation
#print axioms comparison_of_smallSeparations
#print axioms virtualComparison_of_smallSeparations
#print axioms virtualComparison_of_separating_tails
#print axioms formalVirtual_faithful
#print axioms no_landing_cuts_at_cusp
