import Mlc.Foundations.FQcPhaseCuts
import Mlc.Research.Cusp
import Mlc.Research.LevelTower

/-!
# A level comparison at the cusp using chords of the main cardioid

The cardioid map is locally constant away from the closed main cardioid.
Thus a level of its real part can cut M only along the corresponding
chord in multiplier coordinates. The no-limb theorem separates 1/4 from
every other parameter. No local connectedness theorem at 1/4 is used.
-/

open Set Metric Topology Filter MeasureTheory MLC.Quadratic MLC.Research MLC.Research.WG1

namespace MLC.Foundations.Form.PhaseDisk

/-- Every point of an open multiplier chord inside the disk gives an
interior parameter. The inverse multiplier maps a neighbourhood back
into the unit disk. -/
theorem interior_of_disk_multiplier {z : ℂ} (hz : ‖z‖ < 1) :
    paramOfMultiplier z ∈ interior MandelbrotSet := by
  have hm : ‖mult (paramOfMultiplier z)‖ < 1 := by rw [mult_paramOfMultiplier hz.le]; exact hz
  have h := continuousAt_mult (paramOfMultiplier_mem hz.le)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h.norm.eventually (gt_mem_nhds hm)] with x hx
  rw [← paramOfMultiplier_mult x]
  exact paramOfMultiplier_mem (le_of_lt hx)

/-- The relative frontier is exactly the closed multiplier chord, including
its endpoints. Even a limb attached at an endpoint contributes no further
frontier points. -/
theorem cardioid_cut_frontier {a : ℝ} (ha : -1 < a) :
    Subtype.val '' frontier {x : MandelbrotSet | (cardioidMap x).re < a} =
      paramOfMultiplier '' {z | ‖z‖ ≤ 1 ∧ z.re = a} := by
  let U := {x : MandelbrotSet | (cardioidMap x).re < a}
  have hc := Complex.continuous_re.comp continuous_cardioidMap
  have ho : IsOpen U := isOpen_lt hc continuous_const
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩
    have he : (cardioidMap x).re = a := frontier_lt_subset_eq hc continuous_const hx
    have hle : ‖mult x‖ ≤ 1 := by
      by_contra! h
      have hloc := cardioidMap_eventually_eq h
      obtain ⟨y, hy, hyU⟩ := mem_closure_iff_nhds.mp hx.1 _ hloc
      change (cardioidMap y).re < a at hyU
      rw [hy, he] at hyU
      exact lt_irrefl _ hyU
    rw [cardioidMap_of_le hle] at he
    exact ⟨mult x, ⟨hle, he⟩, paramOfMultiplier_mult x⟩
  · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
    let p (w : ℂ) (hw : ‖w‖ ≤ 1) : MandelbrotSet := ⟨paramOfMultiplier w, paramOfMultiplier_mem hw⟩
    have hp (w hw) : cardioidMap (p w hw) = w := by
      have hm : mult (p w hw) = w := mult_paramOfMultiplier hw
      rw [cardioidMap_of_le (show ‖mult (p w hw)‖ ≤ 1 by rw [hm]; exact hw), hm]
    refine ⟨p z hz, ?_, rfl⟩
    change p z hz ∈ frontier U
    rw [ho.frontier_eq]
    refine ⟨?_, fun h => ?_⟩
    · rw [_root_.mem_closure_iff]
      intro V hV hv
      obtain ⟨O, ho', rfl⟩ := isOpen_induced_iff.mp hV
      let g (t : ℝ) := (1 - t) • z + t • (-1 : ℂ)
      have hg : Continuous g := by unfold g; fun_prop
      have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), paramOfMultiplier (g t) ∈ O := by
        apply mem_nhdsWithin_of_mem_nhds
        apply (ho'.preimage (continuous_paramOfMultiplier.comp hg)).mem_nhds
        change paramOfMultiplier (g 0) ∈ O
        simpa [g] using (show paramOfMultiplier z ∈ O from hv)
      obtain ⟨t, htO, ht, ht'⟩ := (hn.and (eventually_mem_nhdsWithin.and
        (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)))).exists
      have ht0 : 0 < t := ht
      have ht1 : t < 1 := ht'
      have htB : ‖g t‖ ≤ 1 := mem_closedBall_zero_iff.mp
        (convex_closedBall (0 : ℂ) 1 (mem_closedBall_zero_iff.mpr hz)
          (show (-1 : ℂ) ∈ closedBall 0 1 by simp) (sub_nonneg.mpr ht1.le) ht0.le (by ring))
      refine ⟨p (g t) htB, htO, ?_⟩
      change (cardioidMap (p (g t) htB)).re < a
      rw [hp _ htB]
      have hr : (g t).re = (1 - t) * a - t := by
        simp [g, hza]; ring
      rw [hr]
      nlinarith only [mul_pos ht0 (show 0 < a + 1 by linarith only [ha])]
    · change (cardioidMap (p z hz)).re < a at h
      rw [hp z hz, hza] at h
      exact lt_irrefl _ h

/-- The actual tower modulus is bounded above by the width of the
corresponding annulus of a single strict parameter nest in M at 1/4.
This holds for every level tower, independently of the class label. -/
theorem comparison_at_quarter (L : LevelTower) :
    ∃ N : ConnectedNest MandelbrotSet (1 / 4), ∀ k,
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  let p : ↥(closedBall (0 : ℂ) 1) → MandelbrotSet :=
    fun z => ⟨paramOfMultiplier z, paramOfMultiplier_mem (mem_closedBall_zero_iff.mp z.property)⟩
  have hp : Continuous p :=
    (continuous_paramOfMultiplier.comp continuous_subtype_val).subtype_mk _
  have hinv (z : ↥(closedBall (0 : ℂ) 1)) : cardioidMap (p z) = z := by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    have hm : mult (p z) = z := mult_paramOfMultiplier hz
    rw [cardioidMap_of_le (show ‖mult (p z)‖ ≤ 1 by rw [hm]; exact hz), hm]
  have hin (x : MandelbrotSet) (hx : ‖mult x‖ ≤ 1) :
      p ⟨mult x, by simpa using hx⟩ = x := Subtype.ext (paramOfMultiplier_mult x)
  have hloc (x) (hx : x ∉ range p) : ∀ᶠ y in 𝓝 x, cardioidMap y = cardioidMap x := by
    apply cardioidMap_eventually_eq
    exact lt_of_not_ge fun h => hx ⟨_, hin x h⟩
  let one : ↥(closedBall (0 : ℂ) 1) := ⟨1, by simp⟩
  have hpeak (x : MandelbrotSet) (hx : x ≠ p one) :
      (cardioidMap x).re < (cardioidMap (p one)).re := by
    rw [hinv]
    refine CompatibleLevels.re_lt_one_of_ne (norm_cardioidMap_le x) fun he => ?_
    rcases lt_or_ge 1 ‖mult x‖ with hm | hm
    · exact cardioidMap_ne_one hm he
    · rw [cardioidMap_of_le hm] at he
      exact hx ((hin x hm).symm.trans (congrArg p (Subtype.ext he)))
  have hn := CompatibleLevels.comparison_of_disk continuous_cardioidMap p hp hinv hloc
    isCompact_mandelbrot isConnected_mandelbrot_set.isPreconnected hpeak L.width L.width_pos
  have hc : (p one : ℂ) = 1 / 4 := by
    change paramOfMultiplier 1 = 1 / 4
    norm_num [paramOfMultiplier]
  rw [hc] at hn
  obtain ⟨N, hN⟩ := hn
  exact ⟨N, fun k => ⟨(hN k).1, by rw [L.modulus_eq]; exact (hN k).2⟩⟩

end MLC.Foundations.Form.PhaseDisk
