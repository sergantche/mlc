import Mlc.Research.CriticalReturn
import Mlc.Research.PhaseSatelliteBoundary

/-!
# Satellite roots are dense in the Mandelbrot boundary

Neutral cycles are approximated through the multiplier. A disk meeting
the boundary contains an attracting parameter. For a fixed iterate its
attracting locus is open, and any loss of attraction in its closure
gives a neutral cycle. This supplies the reverse inclusion for the
satellite locus without any assumption on landing maps.
-/

open Set Metric Topology Filter MeasureTheory
open scoped Real
open MLC.Research MLC.Foundations.Form.PhaseDisk

namespace MLC.Quadratic.SatelliteLimits

private theorem root_in_open {u : ℂ} (hu : ‖u‖ = 1) (hne : u ≠ 1)
    {U : Set ℂ} (ho : IsOpen U) (hU : u ∈ U) :
    ∃ w ∈ U, ∃ q : ℕ, 2 ≤ q ∧ IsPrimitiveRoot w q := by
  let g (t : ℝ) := Complex.exp (2 * π * Complex.I * t)
  let t := u.arg / (2 * π)
  have hg : g t = u := by
    have he : 2 * π * Complex.I * (t : ℂ) = (u.arg : ℂ) * Complex.I := by
      unfold t
      push_cast
      field_simp [Real.pi_ne_zero]
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at h
    exact (congrArg Complex.exp he).trans h
  have hgc : Continuous g := Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)
  have hv : g ⁻¹' (U ∩ ({1} : Set ℂ)ᶜ) ∈ 𝓝 t :=
    ((ho.inter isClosed_singleton.isOpen_compl).preimage hgc).mem_nhds
      (by rw [mem_preimage, hg]; exact ⟨hU, hne⟩)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast t r hr
  have hm := hs (mem_ball.mpr ((dist_comm _ _).trans_lt ha))
  have hp : IsPrimitiveRoot (g a) a.den := by
    unfold g
    rw [Complex.ofReal_ratCast]
    exact Complex.isPrimitiveRoot_exp_rat a
  have hd : a.den ≠ 1 := by
    intro e
    have h := hp.pow_eq_one
    rw [e, pow_one] at h
    exact hm.2 h
  exact ⟨_, hm.1, a.den, by have := a.den_nz; omega, hp⟩

/-- This holds also for an irrationally indifferent cycle and for a
nonminimal iterate. The multiplier-one case uses parabolic approximation. -/
theorem neutral_mem_locus {c z : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hz : (fc c)^[n] z = z) (hu : ‖deriv ((fc c)^[n]) z‖ = 1) :
    c ∈ Subtype.val '' locus := by
  rw [image_locus]
  by_cases hne : deriv ((fc c)^[n]) z = 1
  · exact subset_closure ⟨z, n, ⟨hn, hz, hne⟩⟩
  rw [closure_parabolic_eq]
  obtain ⟨ζ, rfl, ha, hf⟩ := exists_cycle_continuation hz hne
  let f (x : ℂ) := deriv ((fc x)^[n]) (ζ x)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (ha.eventually_analyticAt.and hf)
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hsub : ball c (min r ε) ⊆ ball c r := ball_subset_ball (min_le_left _ _)
  have ho : IsOpen (f '' ball c (min r ε)) := isOpen_image_multiplier hn hr
    (fun x hx => (h x hx).1) (fun x hx => (h x hx).2) hu hsub isOpen_ball
  obtain ⟨_, ⟨b, hb, rfl⟩, q, hq, hp⟩ :=
    root_in_open hu hne ho (mem_image_of_mem f (mem_ball_self (lt_min hr hε)))
  obtain ⟨A, he⟩ := root_of_iterate hn (h b (hsub hb)).2 hq hp
  exact ⟨b, ⟨A, he⟩, (dist_comm _ _).trans_lt (lt_min_iff.mp (mem_ball.mp hb)).2⟩

/-- The attracting parameters for the n-th iterate, allowing lower periods. -/
def attracting (n : ℕ) : Set ℂ :=
  {c | ∃ z, (fc c)^[n] z = z ∧ ‖deriv ((fc c)^[n]) z‖ < 1}

theorem isOpen_attracting (n : ℕ) : IsOpen (attracting n) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro c ⟨z, hz, hu⟩
  have hne : deriv ((fc c)^[n]) z ≠ 1 := by
    intro h
    rw [h, norm_one] at hu
    exact lt_irrefl _ hu
  obtain ⟨ζ, rfl, ha, hf⟩ := exists_cycle_continuation hz hne
  have hl := (analyticAt_multiplier n ha).continuousAt.norm.eventually (gt_mem_nhds hu)
  filter_upwards [hf, hl] with b hb h using ⟨ζ b, hb, h⟩

theorem attracting_subset (n : ℕ) (hn : 1 ≤ n) : attracting n ⊆ MandelbrotSet := by
  rintro c ⟨z, hz, hu⟩
  exact mem_mandelbrot_of_attracting hn hz hu

/-- Loss of attraction at fixed iterate length produces a neutral point.
Both the parameter and the periodic point range over fixed compact disks. -/
theorem frontier_attracting_subset {n : ℕ} (hn : 1 ≤ n) :
    frontier (attracting n) ⊆ Subtype.val '' locus := by
  let D := closedBall (0 : ℂ) 3
  let K := {x : ℂ × ℂ | (fc x.1)^[n] x.2 = x.2 ∧ ‖deriv ((fc x.1)^[n]) x.2‖ ≤ 1}
  have hd : Continuous (fun x : ℂ × ℂ => deriv ((fc x.1)^[n]) x.2) := by
    simp_rw [MLC.Foundations.Form.deriv_iterate_fc]
    exact continuous_finsetProd _ fun i _ => continuous_const.mul (continuous_iterate_joint i)
  have hK : IsClosed K := (isClosed_eq (continuous_iterate_joint n) continuous_snd).inter
    (isClosed_le hd.norm continuous_const)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hclosed : IsClosed (Prod.fst '' ((D ×ˢ D) ∩ K)) :=
    (((hD.prod hD).inter_right hK).image continuous_fst).isClosed
  have hsub : attracting n ⊆ Prod.fst '' ((D ×ˢ D) ∩ K) := by
    intro c hc
    have hc2 := mem_closedBall_zero_iff.mp (mandelbrot_subset_closedBall (attracting_subset n hn hc))
    have hc3 : ‖c‖ ≤ 3 := by linarith
    obtain ⟨z, hz, hu⟩ := hc
    exact ⟨(c, z), ⟨⟨mem_closedBall_zero_iff.mpr hc3,
      mem_closedBall_zero_iff.mpr (CriticalReturn.periodic_bound hc3 hn hz)⟩, hz, hu.le⟩, rfl⟩
  intro c hc
  obtain ⟨⟨b, z⟩, ⟨_, hz, hu⟩, rfl⟩ := closure_minimal hsub hclosed hc.1
  refine neutral_mem_locus hn hz (hu.eq_or_lt.resolve_right fun hlt => hc.2 ?_)
  rw [(isOpen_attracting n).interior_eq]
  exact ⟨z, hz, hlt⟩

/-- In a preconnected region avoiding the satellite closure, an attracting
cycle of a fixed iterate persists throughout the region. In particular
the region must be contained in M. -/
theorem attracting_persists {U : Set ℂ} (hu : IsPreconnected U)
    (ha : Disjoint U (Subtype.val '' locus)) {n : ℕ} (hn : 1 ≤ n)
    (h : (U ∩ attracting n).Nonempty) : U ⊆ attracting n := by
  refine hu.subset_of_closure_inter_subset (isOpen_attracting n) h ?_
  rintro x ⟨hx, hxu⟩
  by_contra hne
  exact disjoint_left.mp ha hxu (frontier_attracting_subset hn
    ⟨hx, fun hxi => hne (interior_subset hxi)⟩)

/-- A disk disjoint from the root closure and meeting the boundary
would be free of attracting cycles of every period. -/
theorem no_attracting_on_disk {c : ℂ} {r : ℝ}
    (hb : (ball c r ∩ frontier MandelbrotSet).Nonempty)
    (ha : Disjoint (ball c r) (Subtype.val '' locus)) {n : ℕ} (hn : 1 ≤ n) :
    Disjoint (ball c r) (attracting n) := by
  obtain ⟨b, hbc, hbM⟩ := hb
  refine disjoint_left.mpr fun x hx hu => hbM.2 ?_
  have hsub := attracting_persists (convex_ball c r).isPreconnected ha hn ⟨x, hx, hu⟩
  exact interior_maximal (attracting_subset n hn) (isOpen_attracting n) (hsub hbc)

/-- The satellite closure in the plane is the entire Mandelbrot boundary. -/
theorem image_locus_eq_frontier :
    Subtype.val '' locus = frontier MandelbrotSet := by
  refine Subset.antisymm (image_subset_iff.mpr locus_subset_frontier) ?_
  intro c hc
  by_contra h
  have hclosed : IsClosed (Subtype.val '' locus) := by
    rw [image_locus]
    exact isClosed_closure
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl c h
  obtain ⟨x, hx, n, hn, z, hz, hu⟩ := CriticalReturn.exists_attracting_near hc hr
  have ha : Disjoint (ball c r) (Subtype.val '' locus) :=
    disjoint_left.mpr fun _ hx' => hsub hx'
  exact disjoint_left.mp (no_attracting_on_disk ⟨c, mem_ball_self hr, hc⟩ ha hn)
    hx ⟨z, hz, hu⟩

theorem closure_parabolic_eq_frontier :
    closure {c : ℂ | ∃ z n, ParaPt c z n} = frontier MandelbrotSet := by
  rw [← image_locus, image_locus_eq_frontier]

theorem closure_roots_eq_frontier :
    closure (range fun A : Root => (A.base : ℂ)) = frontier MandelbrotSet := by
  rw [← closure_parabolic_eq, closure_parabolic_eq_frontier]

theorem locus_eq_frontier :
    locus = (Subtype.val ⁻¹' frontier MandelbrotSet : Set MandelbrotSet) := by
  rw [← image_locus_eq_frontier, preimage_image_eq _ Subtype.val_injective]

/-- The parameters with only repelling cycles that pass the cut test
are dense in the whole boundary, with closure taken in the plane. -/
theorem closure_repelling_cuts_eq_frontier :
    closure (Subtype.val '' {x : MandelbrotSet | RecurrentCuts x ∧ AllRepelling x}) =
      frontier MandelbrotSet := by
  rw [isClosed_mandelbrot.isClosedEmbedding_subtypeVal.closure_image_eq,
    closure_repelling_cuts, image_locus_eq_frontier]

/-- The residual set is relative to the whole frontier, viewed inside M.
One set works for all towers. No virtual classification is imposed. -/
theorem residual_frontier_comparison :
    ∀ᶠ x : (Subtype.val ⁻¹' frontier MandelbrotSet : Set MandelbrotSet) in residual _,
      AllRepelling x.val ∧ ∀ L : LevelTower,
        ∃ N : ConnectedNest MandelbrotSet x.val, ∀ k,
          LimitPiece x.val k (N.piece k) ∧ closure (N.piece (k+1)) ⊆ N.piece k ∧
            L.modulus k ≤ extWidth volume (N.loops k) := by
  rw [← locus_eq_frontier]
  exact residual_comparison

end MLC.Quadratic.SatelliteLimits
