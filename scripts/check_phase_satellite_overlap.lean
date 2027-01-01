import Mlc.Research.PhaseSatelliteOverlap

open Set Metric Topology Filter MeasureTheory MLC.Quadratic MLC.Research
open MLC.Quadratic.SatelliteLimits MLC.Foundations.Form.PhaseDisk

namespace SatelliteOverlapChecks

variable {A B : Root} {x : MandelbrotSet}

/-- At the child centre the new coordinate already equals the
child's unit multiplier. The child centre itself is off its own limb. -/
theorem at_child (h : A.Child B) :
    newMap A.z (A.n * A.q) A.R A.ζ A.μ B.base = B.central ∧ B.base ∉ B.limb := by
  have hl : ‖deriv ((fc B.base)^[B.n]) (B.ζ B.base)‖ ≤ 1 := by
    rw [B.chart.zeta, B.norm_one]
  refine ⟨?_, fun hm => hl.not_gt hm.2.1⟩
  rw [h.newMap_eq h.base_mem, cycleMap_of_le hl, B.chart.zeta]
  rfl

/-- No threshold at most two can include a double-limb target in
the order-two case. This check uses the original cut definition. -/
theorem doubling (h : A.Child B) (hq : B.q = 2) (ha : x ∈ A.limb) (hb : x ∈ B.limb)
    (ρ : ℝ) {δ : ℝ} (hd : δ ≤ 2) : x ∉ A.chart.cut ρ δ :=
  fun hx => (h.offset_of_two ha hb hq).symm.le.not_gt (lt_of_lt_of_le hx.2 hd)

/-- Even lifting the threshold cap does not yield a proper barrier cut. -/
theorem uncapped (h : A.Child B) (hq : B.q = 2) (ha : x ∈ A.limb) (hb : x ∈ B.limb)
    {ρ δ : ℝ} (hr : ρ < A.r)
    (hs : ∀ y : MandelbrotSet, dist (y : ℂ) A.base = ρ → δ < A.chart.offset y)
    (hx : x ∈ A.chart.cut ρ δ) : A.chart.cut ρ δ = univ :=
  A.cut_eq_univ_of_two (h.offset_of_two ha hb hq) hr hs hx

theorem small_gap (h : A.Child B) (hq : B.q = 2) (ha : x ∈ A.limb) (hb : x ∈ B.limb)
    {ρ : ℝ} (hr : ρ < A.r) (hs : ρ ≤ 1) : ¬ A.Gap ρ x :=
  A.not_gap_of_two (h.offset_of_two ha hb hq) hr hs

/-- Start with the fixed point of multiplier −1. The child orders
can be large. One target is on all limbs and passes every genuine cut. -/
theorem chain_at_doubling {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : ℕ → Window) (y : MandelbrotSet), ((W 0).A.base : ℂ) = -3 / 4 ∧
      dist (y : ℂ) (-3 / 4) < ε ∧ AllRepelling y ∧ ChildChain W y ∧
      (∀ k, y ∈ (W k).A.limb ∧ y ∈ (W k).A.chart.cut (W k).ρ (W k).δ ∧
        dist (W (k+1)).A.central 1 < (W k).δ) ∧
      ∀ L : LevelTower, ∃ N : ConnectedNest MandelbrotSet y, ∀ k,
        (∃ i ≥ k, (W i).Fits y ∧ (W i).Piece (N.piece k)) ∧
        closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  have hf : Function.IsFixedPt (fc (-3 / 4)) (-1 / 2) := by
    change (-1 / 2 : ℂ) ^ 2 + -3 / 4 = -1 / 2
    ring
  have hm : deriv ((fc (-3 / 4))^[1]) (-1 / 2) = -1 := by
    rw [Function.iterate_one, (MLC.Foundations.Form.hasDerivAt_fc _ _).deriv]
    ring
  have hu : IsPrimitiveRoot (deriv ((fc (-3 / 4))^[1]) (-1 / 2)) 2 := by
    rw [hm]
    exact IsPrimitiveRoot.neg_one 0 (by decide)
  obtain ⟨A, ha, _, _⟩ := root_of_cycle le_rfl le_rfl
    (Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hf) hu
  obtain ⟨W, y, hw, hy, _, hc, hr, hl⟩ := A.exists_chain_on_limbs (fun k => k) hε
  refine ⟨W, y, by rw [hw, ha], ?_, hr, hc, fun k => ?_, hc.comparison⟩
  · rw [← ha]
    exact hy
  · have h := (hc.close k).fits.mem_cut
    exact ⟨(hl k).1, h, (hl k).2.symm.trans_lt h.2⟩

end SatelliteOverlapChecks

#print axioms Root.overlap
#print axioms Root.limb
#print axioms Root.isOpen_overlap
#print axioms Root.preconnected_overlap
#print axioms Root.Child.base_mem
#print axioms Root.Child.eventually_new
#print axioms Root.Child.multiplier_eq
#print axioms Root.Child.ne_parent
#print axioms Root.Child.exists_new_iterate
#print axioms Root.Child.newMap_eq
#print axioms Root.Child.offset_eq
#print axioms Root.Child.offset_on_limbs
#print axioms Root.Child.cut_on_limbs
#print axioms Root.Child.offset_lower
#print axioms Root.Child.offset_of_two
#print axioms Root.Child.limb_iff
#print axioms Root.offset_le_two
#print axioms Root.gap_iff_of_two
#print axioms Root.cut_eq_univ_of_two
#print axioms Root.not_gap_of_two
#print axioms Root.children_in_limb
#print axioms Root.exists_child_on_limb
#print axioms Root.exists_common_limb
#print axioms Root.children_cuts_in_limb
#print axioms Root.eventually_miss_of_bounded_orders
#print axioms Root.exists_chain_on_limbs
#print axioms SatelliteOverlapChecks.at_child
#print axioms SatelliteOverlapChecks.doubling
#print axioms SatelliteOverlapChecks.uncapped
#print axioms SatelliteOverlapChecks.small_gap
#print axioms SatelliteOverlapChecks.chain_at_doubling
#print axioms AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
#print axioms Function.IsPeriodicPt.iterate_mod_apply
#print axioms Function.minimalPeriod_apply_iterate
#print axioms IsPrimitiveRoot.eq_neg_one_of_two_right
#print axioms IsPreconnected.intermediate_value
#print axioms isPreconnected_iff_subset_of_disjoint
#print axioms IsOpen.inter_closure
#print axioms primitive_dist_lower
#print axioms Root.exists_chain_with
#print axioms Satellite.open_new
#print axioms Satellite.mem_of_new
#print axioms Satellite.cut_of_barrier
#print axioms mem_mandelbrot_of_real
#print axioms CycleRoot.iterate
#print axioms CycleRoot.unique
#print axioms CycleRoot.pow_eq_one
#print axioms cycleMap_of_le
#print axioms cycleRoot_cycleMap
#print axioms Satellite.newMap_eq
#print axioms Satellite.eventually_not_mem
#print axioms Satellite.not_mem_self
#print axioms Satellite.continuousAt_sigma
#print axioms Satellite.sigma_eventually_eq
#print axioms Satellite.isOpen_limbSet
#print axioms ParaPt.repelling
#print axioms inBasin_of_attracting
#print axioms repelling_of_inBasin
#print axioms analyticAt_multiplier
#print axioms continuous_iterate_joint
#print axioms isConnected_mandelbrot_set
