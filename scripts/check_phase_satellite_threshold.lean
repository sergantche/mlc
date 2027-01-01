import Mlc.Research.PhaseSatelliteThreshold

open Set Metric Topology Filter MeasureTheory MLC.Quadratic MLC.Research
open MLC.Quadratic.SatelliteLimits MLC.Foundations.Form.PhaseDisk

namespace SatelliteThresholdChecks

variable {W : ℕ → Window} {x : MandelbrotSet}

/-- On the two attached limbs even equality with the angular
threshold precludes membership in the original parent cut. -/
theorem equality_fails (V : Window) (B : Root) (h : V.A.Child B)
    (ha : x ∈ V.A.limb) (hb : x ∈ B.limb)
    (he : |B.central.arg| = Real.arccos (1 - V.δ ^ 2 / 2)) : x ∉ V.cut :=
  fun hx => he.not_lt ((B.chord_lt_iff V.hδ).mp
    (((h.cut_on_limbs ha hb V.ρ V.δ).mp hx).2))

/-- The obstruction concerns the child, even when the initial
root itself has large order. -/
theorem small_child (hc : ∀ k, (W k).A.Child (W (k+1)).A)
    (hn : ∀ k, (W (k+1)).source ⊆ (W k).source)
    (j : ℕ) (hj : (W (j+1)).A.q ≤ 6) :
    ¬ ∃ y : MandelbrotSet, ∀ k, y ∈ (W k).cut ∧ y ∈ (W k).A.limb := by
  rintro ⟨_, hy⟩
  exact hj.not_gt ((ChordChain.of_mem hc hn hy).order j)

/-- The second successor already works with relative closure. -/
theorem two_steps (h : ChordChain W) (k : ℕ) :
    closure (W (k+2)).cut ⊆ (W k).cut ∩ (W (k+1)).A.limb :=
  subset_inter (h.closure_subset_cut (Nat.lt_succ_self _))
    (h.closure_subset_limb (Nat.lt_succ_self _))

/-- Fix the parameter by recurrence, prescribe regular phase times,
and allow only even indices in the chosen sequence. -/
theorem even_windows (h : ChordChain W) (hx : ∃ᶠ k in atTop, x ∈ (W k).source)
    (time : ℕ → ℕ) (hne : ∀ k, slope x (time k) ≠ 0) (L : LevelTower) :
    ∃ (D : Scales x) (N : ConnectedNest MandelbrotSet x) (φ : ℕ → ℕ),
      D.time = time ∧ StrictMono φ ∧ ∀ k, (∃ j, 2 * j = φ k) ∧
        (W (φ k)).Piece (N.piece k) ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  have he : ∃ᶠ i in atTop, i ∈ Set.range (fun j : ℕ => 2 * j) :=
    frequently_atTop.mpr fun k => ⟨2*k, by omega, k, rfl⟩
  obtain ⟨D, N, φ, ht, hm, hs⟩ := h.comparison_at (h.tendsto_iff.mpr hx) he time hne L
  exact ⟨D, N, φ, ht, hm, fun k => ⟨(hs k).1, (hs k).2.1, (hs k).2.2.2.2.2⟩⟩

/-- Starting with order two is possible. Reconstruct the comparison
from the adjacent conditions alone and recover the same limit. -/
theorem near_doubling {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : ℕ → Window) (y : MandelbrotSet), ((W 0).A.base : ℂ) = -3 / 4 ∧
      (W 0).A.q = 2 ∧ dist (y : ℂ) (-3 / 4) < ε ∧ AllRepelling y ∧ ChordChain W ∧
      ∀ L : LevelTower, ∃ (N : ConnectedNest MandelbrotSet y) (φ : ℕ → ℕ), StrictMono φ ∧
        ∀ k, (W (φ k)).Piece (N.piece k) ∧ closure (N.piece (k+1)) ⊆ N.piece k ∧
          L.modulus k ≤ extWidth volume (N.loops k) := by
  have hf : Function.IsFixedPt (fc (-3 / 4)) (-1 / 2) := by
    change (-1 / 2 : ℂ) ^ 2 + -3 / 4 = -1 / 2
    ring
  have hm : deriv ((fc (-3 / 4))^[1]) (-1 / 2) = -1 := by
    rw [Function.iterate_one, (MLC.Foundations.Form.hasDerivAt_fc _ _).deriv]
    ring
  have hu : IsPrimitiveRoot (deriv ((fc (-3 / 4))^[1]) (-1 / 2)) 2 := by
    rw [hm]
    exact IsPrimitiveRoot.neg_one 0 (by decide)
  obtain ⟨A, ha, _, hq⟩ := root_of_cycle le_rfl le_rfl
    (Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hf) hu
  obtain ⟨W, y, hw, hy, _, hc, hr, hl⟩ := A.exists_chain_on_limbs (fun k => k) hε
  have h := hc.toChordChain (fun i => (hl i).1)
  obtain ⟨z, ht, _, hcmp⟩ := h.comparison
  have he := tendsto_nhds_unique ht hc.tendsto
  subst z
  refine ⟨W, y, by rw [hw, ha], by rw [hw, hq], ?_, hr, h, hcmp⟩
  rw [← ha]
  exact hy

end SatelliteThresholdChecks

#print axioms Root.chord_lt_iff
#print axioms Root.angle_lower
#print axioms Root.six_lt_order
#print axioms Window.cut
#print axioms Window.source
#print axioms Window.base_mem_cut
#print axioms Window.cut_preconnected
#print axioms Window.cut_subset_source
#print axioms Window.closure_source_le
#print axioms Window.mem_cut_of_closure
#print axioms ChordChain
#print axioms ChordChain.order
#print axioms ChordChain.sources
#print axioms ChordChain.base_mem_source
#print axioms ChordChain.base_not_mem
#print axioms ChordChain.exists_limit
#print axioms ChordChain.radii
#print axioms ChordChain.next_mem
#print axioms ChordChain.closure_subset_limb
#print axioms ChordChain.closure_subset_cut
#print axioms ChordChain.later_mem
#print axioms ChordChain.at_limit
#print axioms ChordChain.of_mem
#print axioms ChordChain.tendsto_iff
#print axioms ChordChain.tendsto_of_mem
#print axioms ChordChain.iff_unique_target
#print axioms Window.comparison_of_cuts_at
#print axioms ChordChain.index_lt
#print axioms ChordChain.comparison_at
#print axioms ChordChain.comparison
#print axioms ChildChain.toChordChain
#print axioms virtualComparison_of_chordChains
#print axioms SatelliteThresholdChecks.equality_fails
#print axioms SatelliteThresholdChecks.small_child
#print axioms SatelliteThresholdChecks.two_steps
#print axioms SatelliteThresholdChecks.even_windows
#print axioms SatelliteThresholdChecks.near_doubling
#print axioms Complex.norm_sub_one_sq_eq_of_norm_eq_one
#print axioms Complex.norm_mul_cos_arg
#print axioms Complex.norm_mul_exp_arg_mul_I
#print axioms Complex.exp_nat_mul
#print axioms Complex.exp_eq_one_iff
#print axioms Complex.abs_arg_le_pi
#print axioms Real.strictAntiOn_cos
#print axioms Real.cos_arccos
#print axioms Real.arccos_cos
#print axioms Real.cos_pi_div_three
#print axioms IsPrimitiveRoot.ne_one
#print axioms CompactSpace.tendsto_subseq
#print axioms IsPreconnected.closure
#print axioms mem_closure_of_tendsto
#print axioms IsClopen.eq_univ
#print axioms Continuous.closure_preimage_subset
#print axioms tendsto_add_atTop_iff_nat
#print axioms Option.map_eq_some_iff
#print axioms Root.Child.ne_parent
#print axioms Root.Child.limb_iff
#print axioms Root.Child.offset_eq
#print axioms Root.Child.offset_on_limbs
#print axioms Root.lift_cut
#print axioms comparison_of_pieces
#print axioms Root.exists_chain_on_limbs
#print axioms cycleMap_of_le
#print axioms isCompact_mandelbrot
#print axioms isConnected_mandelbrot_set
#print axioms Satellite.cut_of_barrier
#print axioms LevelGeometry.virtualTransfer
