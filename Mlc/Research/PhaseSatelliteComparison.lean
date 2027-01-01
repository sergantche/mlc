import Mlc.Foundations.FQcPhaseCuts
import Mlc.Research.SatelliteRoot
import Mlc.Research.LevelTower
import Mlc.Research.PhaseHalfRootComparison

/-!
# A single local pair of multiplier coordinates for a whole nest

The old cycle and its satellite give local cuts with connected traces.
Use these traces as the actual pieces on M and keep the description of
their relative frontiers. The multiplier functions need not be univalent.
-/

open Set Metric Topology MeasureTheory MLC.Research MLC.Quadratic
open MLC.Foundations.Form.PhaseDisk

namespace MLC.Quadratic.Satellite

variable {c z : ℂ} {n q : ℕ} {ζ μ : ℂ → ℂ} {r R : ℝ}

/-- Record both the exact trace and its relative frontier. The ambient
boundary in the complement of M is unrestricted. -/
def IsCutPiece (S : Satellite c z n q ζ μ r R) (ε : ℝ) (U : Set ℂ) : Prop :=
  ∃ ρ δ : ℝ, 0 < ρ ∧ ρ < r ∧ ρ < ε ∧ 0 < δ ∧ δ < ε ∧ S.Isolates ρ ∧
    Subtype.val ⁻¹' U = S.cut ρ δ ∧
    frontier (Subtype.val ⁻¹' U : Set MandelbrotSet) = S.cutEdge ρ δ

/-- Lift the relative cut to an open set in the plane without changing
its trace or its relative frontier. -/
theorem exists_piece (S : Satellite c z n q ζ μ r R)
    (hn : 1 ≤ n) (hq : 2 ≤ q) (hmin : Function.minimalPeriod (fc c) z = n)
    (hroot : IsPrimitiveRoot (deriv ((fc c)^[n]) z) q) {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) :
    ∃ U : Set ℂ, IsOpen U ∧ c ∈ U ∧ U ⊆ ball c b ∧ IsConnected (U ∩ MandelbrotSet) ∧
      S.IsCutPiece ε U := by
  obtain ⟨ρ, hρ, hlt, hr, hiso, Δ, hd, hs⟩ := S.small_cuts hn hq hmin hroot (lt_min hε hb)
  obtain ⟨hρε, hρb⟩ := lt_min_iff.mp hlt
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hd hε)
  obtain ⟨hδΔ, hδε⟩ := lt_min_iff.mp hδ'
  obtain ⟨ho, hp, ⟨x, hx, hxc⟩, hf⟩ := hs δ ⟨hδ, hδΔ⟩
  obtain ⟨V, hv, he⟩ := isOpen_induced_iff.mp ho
  let U := V ∩ ball c ρ
  have trace : (Subtype.val ⁻¹' U : Set MandelbrotSet) = S.cut ρ δ := by
    ext y
    have hy : (y : ℂ) ∈ V ↔ y ∈ S.cut ρ δ := Set.ext_iff.mp he y
    exact ⟨fun h => hy.mp h.1, fun h => ⟨hy.mpr h, h.1⟩⟩
  have hxU : (x : ℂ) ∈ U := show x ∈ Subtype.val ⁻¹' U by rw [trace]; exact hx
  refine ⟨U, hv.inter isOpen_ball, hxc ▸ hxU, inter_subset_right.trans (ball_subset_ball hρb.le),
    ?_, ρ, δ, hρ, hr, hρε, hδ, hδε, hiso, trace, by rw [trace, hf]⟩
  have him : Subtype.val '' S.cut ρ δ = U ∩ MandelbrotSet := by
    rw [← trace, image_preimage_eq_inter_range, Subtype.range_val]
  rw [← him]
  exact (show IsConnected (S.cut ρ δ) from ⟨⟨x, hx⟩, hp⟩).image _ continuous_subtype_val.continuousOn

/-- At prescribed noncritical times the protected orbit domains fit the
local cuts. Both the source and multiplier radii can be bounded by any
positive sequence, independently of the tower degenerations. -/
theorem comparison_at (S : Satellite c z n q ζ μ r R)
    (hn : 1 ≤ n) (hq : 2 ≤ q) (hmin : Function.minimalPeriod (fc c) z = n)
    (hroot : IsPrimitiveRoot (deriv ((fc c)^[n]) z) q)
    (time : ℕ → ℕ) (hne : ∀ k, slope c (time k) ≠ 0)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (L : LevelTower) :
    ∃ (D : Scales c) (N : ConnectedNest MandelbrotSet c), D.time = time ∧ ∀ k,
      S.IsCutPiece (ε k) (N.piece k) ∧ D.domain k ⊆ N.piece k ∧
      N.piece k ⊆ ball c (D.radius k) ∧ closure (N.piece (k+1)) ⊆ N.piece k ∧
      L.modulus k ≤ extWidth volume (N.loops k) := by
  obtain ⟨D, N, ht, h⟩ := comparison_of_pieces (S := MandelbrotSet)
    (fun k => S.IsCutPiece (ε k)) (fun k _ hb => S.exists_piece hn hq hmin hroot (hε k) hb)
    time hne L.width L.width_pos
  refine ⟨D, N, ht, fun k => ?_⟩
  rw [L.modulus_eq]
  exact h k

/-- At -5/4 the period-four coordinate separates every other nearby
parameter in the old period-two fibre from the centre. -/
theorem tau_ne_one_of_periodTwo {ρ : ℝ}
    {S : Satellite (-5 / 4) (PeriodTwo.point (-5 / 4)) 2 2 ζ μ r R}
    (hi : S.Isolates ρ) (hr : ρ < r) (x : MandelbrotSet)
    (hx : dist (x : ℂ) (-5 / 4) ≤ ρ) (hne : (x : ℂ) ≠ -5 / 4)
    (h : PeriodTwo.coord x = -1) : S.tau x ≠ 1 := by
  have ha : 1 < ‖PeriodTwo.multiplier x‖ := by
    refine lt_of_not_ge fun hle => hne ?_
    rw [PeriodTwo.coord_of_le hle] at h
    rw [← PeriodTwo.param_multiplier x, h]
    unfold PeriodTwo.param
    ring
  have hf := S.fixed x (mem_ball.mpr (hx.trans_lt hr))
  refine fun ht => hne (hi x hx ?_ ht)
  rw [← PeriodTwo.coord_eq_cycleMap (ζ := ζ) ha hf.1 hf.2, h,
    PeriodTwo.deriv_eq (PeriodTwo.point_eq _)]
  unfold PeriodTwo.multiplier
  ring

end MLC.Quadratic.Satellite

namespace MLC.Foundations.Form.PhaseDisk

/-- Use the same local satellite data at every level, with comparison
constant one. The input is the exact old period and a primitive root
of order at least two. -/
theorem comparison_of_satellite {c z : ℂ} {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    (hmin : Function.minimalPeriod (fc c) z = n)
    (hroot : IsPrimitiveRoot (deriv ((fc c)^[n]) z) q)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (L : LevelTower) :
    ∃ (ζ μ : ℂ → ℂ) (r R : ℝ) (S : Satellite c z n q ζ μ r R)
      (N : ConnectedNest MandelbrotSet c), ∀ k, S.IsCutPiece (ε k) (N.piece k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  obtain ⟨ζ, μ, r, R, S⟩ := exists_satellite hn hq hmin hroot
  obtain ⟨time, _, ht⟩ := exists_regular_times c
  obtain ⟨_, N, _, h⟩ := S.comparison_at hn hq hmin hroot time (fun k => (ht k).2.2) ε hε L
  exact ⟨ζ, μ, r, R, S, N, fun k => ⟨(h k).1, (h k).2.2.2⟩⟩

/-- At -5/4 the old two-cycle has multiplier -1. Its satellite has
period four. Its coordinate separates the centre locally inside the
fibre shared by both global coordinates used at -3/4. -/
theorem comparison_at_period_doubling (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (L : LevelTower) :
    ∃ (ζ μ : ℂ → ℂ) (r R : ℝ)
      (S : Satellite (-5 / 4) (PeriodTwo.point (-5 / 4)) 2 2 ζ μ r R)
      (N : ConnectedNest MandelbrotSet (-5 / 4)), ∀ k, S.IsCutPiece (ε k) (N.piece k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  have hm : PeriodTwo.multiplier (-5 / 4) = -1 := by unfold PeriodTwo.multiplier; ring
  refine comparison_of_satellite (by decide) le_rfl
    (PeriodTwo.period (PeriodTwo.point_eq _) (by rw [hm]; norm_num)) ?_ ε hε L
  rw [PeriodTwo.deriv_eq (PeriodTwo.point_eq _), hm]
  exact IsPrimitiveRoot.neg_one 0 (by decide)

/-- The closed period-two disk, including every satellite attachment.
Use the global pair for multiplier 1 and for non-roots of unity. At the
remaining multipliers use the old cycle and its local satellite. -/
theorem comparison_on_closed_periodTwo {c : ℂ} (hc : ‖PeriodTwo.multiplier c‖ ≤ 1)
    (L : LevelTower) :
    ∃ N : ConnectedNest MandelbrotSet c, ∀ k,
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  by_cases h : PeriodTwo.multiplier c = 1 ∨ ∀ m : ℕ, 1 ≤ m → PeriodTwo.multiplier c ^ m ≠ 1
  · have ht := comparison_on_periodTwo ⟨PeriodTwo.multiplier c, mem_closedBall_zero_iff.mpr hc⟩ h L
    rw [← PeriodTwo.param_multiplier c]
    exact ht
  push Not at h
  obtain ⟨hne, m, hm, he⟩ := h
  have hp : 0 < orderOf (PeriodTwo.multiplier c) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, he⟩)
  have hq : orderOf (PeriodTwo.multiplier c) ≠ 1 :=
    fun e => hne (orderOf_eq_one_iff.mp e)
  have hroot : IsPrimitiveRoot (deriv ((fc c)^[2]) (PeriodTwo.point c))
      (orderOf (PeriodTwo.multiplier c)) := by
    rw [PeriodTwo.deriv_eq (PeriodTwo.point_eq _)]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨_, _, _, _, _, N, hn⟩ := comparison_of_satellite (by decide) (by omega)
    (PeriodTwo.period (PeriodTwo.point_eq c) hne) hroot (fun _ => 1) (fun _ => one_pos) L
  exact ⟨N, fun k => (hn k).2⟩

end MLC.Foundations.Form.PhaseDisk
