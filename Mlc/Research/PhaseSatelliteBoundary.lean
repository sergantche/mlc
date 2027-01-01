import Mlc.Research.MultiplierBoundary
import Mlc.Research.PhaseSatelliteLimits
import Mlc.Research.ParabolicNear

/-!
# The boundary location of satellite limits

Use the old cycle alone to locate each root. The same argument works
at irrationally indifferent cycles. Closedness then places every limit
of these roots on the frontier, without any assumption on cut sizes.
-/

open Set Metric Topology Filter MLC.Research

namespace MLC.Quadratic

/-- At exact period n, every neutral multiplier other than 1 puts
the parameter on the frontier of the Mandelbrot set. -/
theorem mem_frontier_of_neutral_ne_one {c z : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hmin : Function.minimalPeriod (fc c) z = n)
    (hunit : ‖deriv ((fc c)^[n]) z‖ = 1) (hne : deriv ((fc c)^[n]) z ≠ 1) :
    c ∈ frontier MandelbrotSet := by
  have hz : (fc c)^[n] z = z := by rw [← hmin, Function.iterate_minimalPeriod]
  obtain ⟨ζ, rfl, ha, hf⟩ := exists_cycle_continuation hz hne
  let f (x : ℂ) := deriv ((fc x)^[n]) (ζ x)
  have hp := eventually_minimalPeriod hn ha.continuousAt hmin hf
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (ha.eventually_analyticAt.and hp)
  have ho : ∀ U ⊆ ball c r, IsOpen U → IsOpen (f '' U) := fun _ hs hu =>
    isOpen_image_multiplier hn hr (fun x hx => (h x hx).1) (fun x hx => (h x hx).2.1)
      hunit hs hu
  have hc : c ∈ MandelbrotSet := mem_mandelbrot_of_norm_le isOpen_ball ho
    (fun x hx hy => mem_mandelbrot_of_attracting hn (h x hx).2.1 hy) (mem_ball_self hr) hunit.le
  have hper (x : ℂ) (hx : x ∈ ball c r) :
      ∀ᶠ y in 𝓝 x, (fc y)^[n] (ζ y) = ζ y ∧ Function.minimalPeriod (fc y) (ζ y) = n :=
    by filter_upwards [isOpen_ball.mem_nhds hx] with y hy using (h y hy).2
  exact MultiplierBoundary.mem_frontier isCompact_mandelbrot hc hr (f := f) hunit
    (fun x hx => analyticAt_multiplier n (h x hx).1) ho (cycleMap ζ n)
    (fun x hx => continuousAt_cycleMap (h x hx).1.continuousAt (hper x hx))
    (fun _ _ he => cycleMap_of_le he.le)
    (fun x hx => cycleMap_eventually_eq (h x hx).1.continuousAt (hper x hx))

namespace SatelliteLimits

theorem Root.mem_frontier (A : Root) : (A.base : ℂ) ∈ frontier MandelbrotSet :=
  mem_frontier_of_neutral_ne_one A.hn A.hmin A.norm_one (A.hroot.ne_one A.hq)

/-- An iterate with a nontrivial root of unity as multiplier also
gives a satellite at the exact period. Its order may change. -/
theorem root_of_iterate {c z : ℂ} {n q : ℕ} (hn : 1 ≤ n) (hz : (fc c)^[n] z = z)
    (hq : 2 ≤ q) (hroot : IsPrimitiveRoot (deriv ((fc c)^[n]) z) q) :
    ∃ A : Root, (A.base : ℂ) = c := by
  have hp : Function.IsPeriodicPt (fc c) n z := hz
  obtain ⟨k, hk⟩ := hp.minimalPeriod_dvd
  let d := Function.minimalPeriod (fc c) z
  have hd : (fc c)^[d] z = z := Function.iterate_minimalPeriod
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
  let u := deriv ((fc c)^[d]) z
  have he : deriv ((fc c)^[n]) z = u ^ k := by rw [hk, norm_deriv_iterate_mul hd]
  have hne : u ≠ 1 := fun h => hroot.ne_one hq (by rw [he, h, one_pow])
  have hfin : 0 < orderOf u := by
    refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨k * q, Nat.mul_pos hkpos (by omega), ?_⟩)
    rw [pow_mul, ← he, hroot.pow_eq_one]
  have hnot : orderOf u ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
  obtain ⟨A, ha, _⟩ := root_of_cycle (hp.minimalPeriod_pos hn) (by omega) rfl
    (show IsPrimitiveRoot (deriv ((fc c)^[d]) z) (orderOf u) from IsPrimitiveRoot.orderOf u)
  exact ⟨A, ha⟩

/-- The ambient closure includes all parameters with a parabolic point,
including those of multiplier one at the exact period. -/
theorem closure_parabolic_eq :
    closure {c : ℂ | ∃ z n, ParaPt c z n} =
      closure (range fun A : Root => (A.base : ℂ)) := by
  apply Subset.antisymm
  · refine closure_minimal ?_ isClosed_closure
    rintro c ⟨z, n, h⟩
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨b, y, q, hb, _, hq, hy, hu⟩ := exists_root_near h.pos h.fix h.mult hε
    obtain ⟨A, ha⟩ := root_of_iterate h.pos hy hq hu
    exact ⟨b, ⟨A, ha⟩, by rwa [dist_comm, dist_eq_norm]⟩
  · apply closure_mono
    rintro _ ⟨A, rfl⟩
    exact ⟨A.z, A.n * A.q, A.parabolic⟩

theorem closure_parabolic_subset_frontier :
    closure {c : ℂ | ∃ z n, ParaPt c z n} ⊆ frontier MandelbrotSet := by
  rw [closure_parabolic_eq]
  refine closure_minimal ?_ isClosed_frontier
  rintro _ ⟨A, rfl⟩
  exact A.mem_frontier

/-- Passing from the relative closure to the ambient one loses no
parameters since the inclusion of M into the plane is a closed embedding. -/
theorem image_locus :
    Subtype.val '' locus = closure {c : ℂ | ∃ z n, ParaPt c z n} := by
  rw [closure_parabolic_eq, locus,
    ← isClosed_mandelbrot.isClosedEmbedding_subtypeVal.closure_image_eq, ← range_comp']

/-- The closure is taken in M, while the frontier is taken in the plane. -/
theorem locus_subset_frontier :
    locus ⊆ Subtype.val ⁻¹' frontier MandelbrotSet := by
  intro x hx
  apply closure_parabolic_subset_frontier
  rw [← image_locus]
  exact mem_image_of_mem Subtype.val hx

/-- In particular arbitrarily small successful cuts already force the
individual target into the closure of the roots. -/
theorem RecurrentCuts.mem_locus {x : MandelbrotSet} (h : RecurrentCuts x) : x ∈ locus := by
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
  obtain ⟨A, _, _, ρ, hρ, _, hg, _⟩ := h k
  exact ⟨A.base, ⟨A, rfl⟩, hg.1.trans (hρ.2.trans hk)⟩

theorem RecurrentCuts.mem_frontier {x : MandelbrotSet} (h : RecurrentCuts x) :
    (x : ℂ) ∈ frontier MandelbrotSet :=
  locus_subset_frontier h.mem_locus

/-- The all-repelling parameters passing the cut test have exactly the
same relative closure as the roots. -/
theorem closure_repelling_cuts :
    closure {x : MandelbrotSet | RecurrentCuts x ∧ AllRepelling x} = locus := by
  refine Subset.antisymm (closure_minimal (fun x hx => hx.1.mem_locus) isClosed_closure) ?_
  intro x hx
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨y, hy, hc⟩ := Metric.dense_iff.mp dense_limits ⟨x, hx⟩ ε hε
  exact ⟨y.val, hc, (dist_comm _ _).trans_lt hy⟩

end SatelliteLimits

/-- A neutral periodic point puts its parameter on the boundary.
The given iterate need not be the exact period. -/
theorem mem_frontier_of_neutral {c z : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hz : (fc c)^[n] z = z) (hu : ‖deriv ((fc c)^[n]) z‖ = 1) :
    c ∈ frontier MandelbrotSet := by
  by_cases he : deriv ((fc c)^[n]) z = 1
  · exact SatelliteLimits.closure_parabolic_subset_frontier
      (subset_closure ⟨z, n, ⟨hn, hz, he⟩⟩)
  have hp : Function.IsPeriodicPt (fc c) n z := hz
  obtain ⟨k, hk⟩ := hp.minimalPeriod_dvd
  have hd : (fc c)^[Function.minimalPeriod (fc c) z] z = z := Function.iterate_minimalPeriod
  have hk0 : k ≠ 0 := fun h => by rw [h, mul_zero] at hk; omega
  rw [hk, norm_deriv_iterate_mul hd] at hu he
  rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hk0] at hu
  exact mem_frontier_of_neutral_ne_one (hp.minimalPeriod_pos hn) rfl hu
    (fun h => he (by rw [h, one_pow]))

end MLC.Quadratic
