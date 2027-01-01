import Mlc.Foundations.FQcDiskCoordinates
import Mlc.Research.CardioidRetraction
import Mlc.Research.PeriodTwoDisk
import Mlc.Research.LevelTower
import Mlc.Foundations.FDynMandelbrotConnected

/-!
# Joint separation at the root of the half-limb

The cardioid coordinate collapses the entire period-two disk to -1.
The period-two coordinate collapses the cardioid to 1. Outside both
disks these values cannot occur together, since the two nonfixed
angles invariant under fourfold multiplication form a single orbit.
-/

open Set Metric Topology Filter MeasureTheory MLC.Quadratic MLC.Research MLC.Research.WG1

namespace MLC.Quadratic.PeriodTwo

/-- A ray of exact period two at a fixed point consumes the whole
period-two orbit of angles. No such ray can land at a nonfixed point. -/
private theorem incompatible_rays {c a b : ℂ} (hc : c ∈ MandelbrotSet)
    (ha : fc c a = a) (hb : fc c b ≠ b)
    {θ φ : ℝ} {j k : ℤ} (ht : 4 * θ = θ + j) (hn : ¬ 3 ∣ j)
    (hp : 4 * φ = φ + k) (hl : Lands c θ a) (hr : Lands c φ b) : False := by
  have ht' : Lands c (2 * θ) a := ha ▸ tendsto_dynRay_double hc hl
  have hcases : 3 ∣ k ∨ 3 ∣ k - j ∨ 3 ∣ k - 2 * j := by
    by_cases h₀ : 3 ∣ k
    · exact Or.inl h₀
    right
    by_cases he : k % 3 = j % 3
    · exact Or.inl ⟨k / 3 - j / 3, by omega⟩
    have hj : j % 3 = 1 ∨ j % 3 = 2 := by omega
    exact Or.inr ⟨k / 3 + j / 3 + 1 - j, by rcases hj with h | h <;> omega⟩
  rcases hcases with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
  · have he : 2 * φ = φ + m := by rw [hm] at hp; push_cast at hp; linarith
    exact hb (tendsto_nhds_unique (tendsto_dynRay_double hc hr) (tendsto_dynRay_add_int m he hr))
  · have eq : (k : ℝ) - j = 3 * m := by exact_mod_cast hm
    have he : φ = θ + m := by linarith
    exact hb (by rw [tendsto_nhds_unique hr (tendsto_dynRay_add_int m he hl), ha])
  · have eq : (k : ℝ) - 2 * j = 3 * m := by exact_mod_cast hm
    have he : φ = 2 * θ + m := by linarith
    exact hb (by rw [tendsto_nhds_unique hr (tendsto_dynRay_add_int m he ht'), ha])

private theorem not_both_repelling {c a b : ℂ} (hc : c ∈ MandelbrotSet)
    (ha : (fc c)^[1] a = a) (hb : (fc c)^[2] b = b)
    (hne : fc c b ≠ b) (hra : 1 < ‖deriv ((fc c)^[1]) a‖)
    (hrb : 1 < ‖deriv ((fc c)^[2]) b‖)
    (h₁ : CycleRoot c a 1 (-1)) (h₂ : CycleRoot c b 2 1) : False := by
  obtain ⟨θ, m, w, hm, ht, hmin, hl, hw, he⟩ := h₁
  obtain ⟨j, hj⟩ := ray_period_of_pow_eq_one hc ha hra hm ht hmin hl hw
    (q := 2) (by rw [← he]; norm_num)
  norm_num at hj
  have hn : ¬ 3 ∣ j := by
    rintro ⟨t, rfl⟩
    push_cast at hj
    have hd := hmin 1 ⟨t, by norm_num; linarith⟩
    have hm1 : m = 1 := by simpa using hd
    have hpow := (rayTurn_spec hc ha hra hm ht hmin hl hw).1
    rw [← he, hm1] at hpow
    norm_num at hpow
  obtain ⟨φ, ⟨k, hk⟩, hr⟩ := CycleRoot.exists_ray hc hb hrb h₂ (q := 1) (one_pow _)
  norm_num at hk
  exact incompatible_rays hc ha hne hj hn hk hl hr

/-- The two *global* coordinates distinguish the common root, even
from points off both disks. No local connectivity hypothesis enters. -/
theorem joint_fibre (x : MandelbrotSet) (h₁ : cardioidMap x = -1) (h₂ : coord x = 1) :
    (x : ℂ) = -3 / 4 := by
  rcases le_or_gt ‖mult x‖ 1 with ha | ha
  · rw [cardioidMap_of_le ha] at h₁
    rw [← paramOfMultiplier_mult x, h₁]
    unfold paramOfMultiplier
    ring
  rcases le_or_gt ‖multiplier x‖ 1 with hb | hb
  · rw [coord_of_le hb] at h₂
    rw [← param_multiplier x, h₂]
    unfold param
    ring
  have hra : 1 < ‖deriv ((fc x)^[1]) (mult x / 2)‖ := by rwa [deriv_iterate_one_alpha]
  have hrb : 1 < ‖deriv ((fc x)^[2]) (point x)‖ := by rwa [deriv_eq (point_eq _)]
  have hroot : CycleRoot x (mult x / 2) 1 (cardioidMap x) :=
    cycleRoot_cycleMap (ζ := fun c => mult c / 2) hra (alpha_fixed x).1 (alpha_fixed x).2
  have hroot' := root hb
  rw [h₁] at hroot
  rw [h₂] at hroot'
  have hn : fc x (point x) ≠ point x := by
    intro he
    have hm := period (point_eq x) (show multiplier x ≠ 1 from
      fun e => (lt_irrefl (1 : ℝ)) (by rwa [e, norm_one] at hb))
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt.mpr he] at hm
    omega
  exact (not_both_repelling x.property (alpha_fixed x).1 (fixed (point_eq x))
    hn hra hrb hroot hroot').elim

end MLC.Quadratic.PeriodTwo

namespace MLC.Foundations.Form.PhaseDisk

noncomputable section

def mainDisk : DiskCoordinate MandelbrotSet where
  param z := ⟨paramOfMultiplier z, paramOfMultiplier_mem (mem_closedBall_zero_iff.mp z.property)⟩
  coord := cardioidMap
  param_cont := (continuous_paramOfMultiplier.comp continuous_subtype_val).subtype_mk _
  coord_cont := continuous_cardioidMap
  inverse z := by
    have hz := mem_closedBall_zero_iff.mp z.property
    have hm := mult_paramOfMultiplier hz
    exact (cardioidMap_of_le (by change ‖mult (paramOfMultiplier z)‖ ≤ 1; rwa [hm])).trans hm
  off x hx := by
    apply cardioidMap_eventually_eq
    exact lt_of_not_ge fun h => hx ⟨⟨mult x, mem_closedBall_zero_iff.mpr h⟩,
      Subtype.ext (paramOfMultiplier_mult x)⟩

def periodTwoDisk : DiskCoordinate MandelbrotSet where
  param z := ⟨PeriodTwo.param z, PeriodTwo.param_mem (mem_closedBall_zero_iff.mp z.property)⟩
  coord := PeriodTwo.coord
  param_cont := (PeriodTwo.continuous_param.comp continuous_subtype_val).subtype_mk _
  coord_cont := PeriodTwo.continuous_coord
  inverse z := by
    have hm := PeriodTwo.multiplier_param z
    have hz := mem_closedBall_zero_iff.mp z.property
    exact (PeriodTwo.coord_of_le (by
      change ‖PeriodTwo.multiplier (PeriodTwo.param z)‖ ≤ 1
      rwa [hm])).trans hm
  off x hx := by
    apply PeriodTwo.coord_eventually_eq
    exact lt_of_not_ge fun h => hx ⟨⟨PeriodTwo.multiplier x, mem_closedBall_zero_iff.mpr h⟩,
      Subtype.ext (PeriodTwo.param_multiplier x)⟩

/-- The cardioid lies in Re c ≥ -3/4, with equality only at multiplier
-1. The period-two disk is in the opposite closed half-plane. -/
theorem disk_contact {x : MandelbrotSet} (h : x ∈ range mainDisk.param ∩ range periodTwoDisk.param) :
    (x : ℂ) = -3 / 4 := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  have he : paramOfMultiplier u = PeriodTwo.param v :=
    congrArg Subtype.val (hu.trans hv.symm)
  have h₁ := mem_closedBall_zero_iff.mp u.property
  have h₂ := mem_closedBall_zero_iff.mp v.property
  have hr := (Complex.re_le_norm (u.val ^ 2)).trans (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h₁ : ‖u.val ^ 2‖ ≤ 1)
  have hs := (Complex.re_le_norm v.val).trans h₂
  have he' : 2 * u.val - u.val ^ 2 = v.val - 4 := by
    unfold paramOfMultiplier PeriodTwo.param at he
    linear_combination 4 * he
  have hreal := congrArg Complex.re he'
  norm_num at hreal
  have ho : -u.val = 1 := by
    by_contra hn
    have ht := CompatibleLevels.re_lt_one_of_ne (z := -u.val) (by rwa [norm_neg]) hn
    rw [Complex.neg_re] at ht
    linarith
  rw [← hu]
  change paramOfMultiplier u.val = _
  rw [show u.val = -1 by linear_combination -ho]
  unfold paramOfMultiplier
  ring

private def shared : MandelbrotSet := mainDisk.param ⟨-1, by simp⟩

private theorem shared_val : (shared : ℂ) = -3 / 4 := by
  change paramOfMultiplier (-1) = _
  unfold paramOfMultiplier
  ring

private theorem shared_eq : shared = periodTwoDisk.param ⟨1, by simp⟩ := by
  apply Subtype.ext
  rw [shared_val]
  change -3 / 4 = PeriodTwo.param 1
  unfold PeriodTwo.param
  ring

theorem disk_contact_unique : (range mainDisk.param ∩ range periodTwoDisk.param).Subsingleton :=
  fun _ hx _ hy => Subtype.ext ((disk_contact hx).trans (disk_contact hy).symm)

/-- The main cardioid coordinate loses all distinctions in this disk. -/
theorem cardioid_on_periodTwo (z : ↥(closedBall (0 : ℂ) 1)) :
    cardioidMap (periodTwoDisk.param z) = -1 := by
  have ht := disk_contact_unique
  rw [inter_comm] at ht
  exact (mainDisk.constant_on periodTwoDisk ht z ⟨1, by simp⟩).trans
    (by rw [← shared_eq]; exact mainDisk.inverse ⟨-1, by simp⟩)

theorem periodTwo_on_cardioid (z : ↥(closedBall (0 : ℂ) 1)) :
    PeriodTwo.coord (mainDisk.param z) = 1 := by
  refine (periodTwoDisk.constant_on mainDisk disk_contact_unique z ⟨-1, by simp⟩).trans ?_
  change periodTwoDisk.coord shared = 1
  rw [shared_eq]
  exact periodTwoDisk.inverse _

/-- A joint fibre missing both disks would be clopen in M. The two
alternatives overlap only at -3/4 by `PeriodTwo.joint_fibre`. -/
theorem coordinate_alternative (x : MandelbrotSet) :
    cardioidMap x = -1 ∨ PeriodTwo.coord x = 1 := by
  let _ : PreconnectedSpace MandelbrotSet :=
    isPreconnected_iff_preconnectedSpace.mp isConnected_mandelbrot_set.isPreconnected
  by_contra! h
  let F := {y : MandelbrotSet | cardioidMap y = cardioidMap x ∧ PeriodTwo.coord y = PeriodTwo.coord x}
  have hf : IsClopen F := by
    refine ⟨(isClosed_eq continuous_cardioidMap continuous_const).inter
      (isClosed_eq PeriodTwo.continuous_coord continuous_const), isOpen_iff_mem_nhds.mpr ?_⟩
    rintro y ⟨hy, hy'⟩
    have hm : y ∉ range mainDisk.param := by
      rintro ⟨z, rfl⟩
      exact h.2 (hy'.symm.trans (periodTwo_on_cardioid z))
    have hp : y ∉ range periodTwoDisk.param := by
      rintro ⟨z, rfl⟩
      exact h.1 (hy.symm.trans (cardioid_on_periodTwo z))
    filter_upwards [mainDisk.off y hm, periodTwoDisk.off y hp] with w hw hw'
    exact ⟨hw.trans hy, hw'.trans hy'⟩
  have hs : shared ∈ F := by rw [hf.eq_univ ⟨x, rfl, rfl⟩]; exact mem_univ _
  exact h.1 (hs.1.symm.trans (mainDisk.inverse ⟨-1, by simp⟩))

/-- For each value other than 1, the cardioid coordinate adds no
information to the period-two fibre. -/
theorem periodTwo_fibre {u : ℂ} (hu : u ≠ 1) (x : MandelbrotSet) :
    (cardioidMap x = -1 ∧ PeriodTwo.coord x = u) ↔ PeriodTwo.coord x = u := by
  refine ⟨And.right, fun hx => ⟨(coordinate_alternative x).resolve_right ?_, hx⟩⟩
  exact fun he => hu (hx.symm.trans he)

/-- A whole real interval survives these two coordinates, including
both the tip -2 and the next period-doubling root -5/4. -/
theorem real_interval_same_coordinates (x : MandelbrotSet) {t : ℝ}
    (ht : t ∈ Icc (-2 : ℝ) (-5 / 4)) (hx : (x : ℂ) = t) :
    cardioidMap x = -1 ∧ PeriodTwo.coord x = -1 := by
  let A := Icc (-2 : ℝ) (-5 / 4)
  let Y : Set MandelbrotSet := Subtype.val ⁻¹' (Complex.ofReal '' A)
  let E := {y : MandelbrotSet | ‖PeriodTwo.multiplier y‖ ≤ 1}
  have hy : IsPreconnected Y := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have eq : Subtype.val '' Y = Complex.ofReal '' A := by
      refine Subset.antisymm (image_preimage_subset _ _) ?_
      rintro _ ⟨r, hr, rfl⟩
      have hm := mem_mandelbrot_of_real hr.1 (hr.2.trans (by norm_num))
      exact ⟨⟨r, hm⟩, ⟨r, hr, rfl⟩, rfl⟩
    rw [eq]
    exact isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have endpoint (y : MandelbrotSet) (h : y ∈ Y ∩ E) : (y : ℂ) = -5 / 4 := by
    obtain ⟨⟨r, hr, e⟩, hm⟩ := h
    have hreal := (abs_le.mp ((Complex.abs_re_le_norm _).trans hm)).1
    change (r : ℂ) = y at e
    rw [← e, PeriodTwo.multiplier] at hreal
    norm_num at hreal
    have he : r = -5 / 4 := by linarith [hr.2]
    rw [← e, he]
    norm_num
  have he : (Y ∩ E).Subsingleton :=
    fun a ha b hb => Subtype.ext ((endpoint a ha).trans (endpoint b hb).symm)
  let z : ↥(closedBall (0 : ℂ) 1) := ⟨-1, by simp⟩
  have hz : periodTwoDisk.param z ∈ Y := by
    refine ⟨-5 / 4, ⟨by norm_num, le_rfl⟩, ?_⟩
    change (((-5 / 4 : ℝ)) : ℂ) = PeriodTwo.param (-1)
    unfold PeriodTwo.param
    push_cast
    ring
  have hx' : x ∈ Y := ⟨t, ht, hx.symm⟩
  have hf : Continuous (fun y => ‖PeriodTwo.coord y + 1‖) :=
    (PeriodTwo.continuous_coord.add continuous_const).norm
  have eq := CompatibleLevels.eq_of_single_contact hy he hf
    (fun y h => (PeriodTwo.coord_eventually_eq (lt_of_not_ge h)).mono fun w hw => by rw [hw])
    hx' hz
  have hv : PeriodTwo.coord (periodTwoDisk.param z) = -1 := periodTwoDisk.inverse z
  change ‖PeriodTwo.coord x + 1‖ = ‖PeriodTwo.coord (periodTwoDisk.param z) + 1‖ at eq
  rw [hv, neg_add_cancel, norm_zero] at eq
  exact (periodTwo_fibre (by norm_num : (-1 : ℂ) ≠ 1) x).mpr (eq_neg_of_add_eq_zero_left
    (norm_eq_zero.mp eq))

/-- A point in the same joint fibre as a different disk parameter
forces its multiplier to be a nontrivial root of unity. -/
theorem root_of_joint_collision (u : ↥(closedBall (0 : ℂ) 1)) (x : MandelbrotSet)
    (ha : cardioidMap x = -1) (hb : PeriodTwo.coord x = u) (hne : x ≠ periodTwoDisk.param u) :
    1 < ‖PeriodTwo.multiplier x‖ ∧ u.val ≠ 1 ∧ ∃ m : ℕ, 1 ≤ m ∧ u.val ^ m = 1 := by
  have hr : 1 < ‖PeriodTwo.multiplier x‖ := by
    refine lt_of_not_ge fun h => hne (Subtype.ext ?_)
    rw [PeriodTwo.coord_of_le h] at hb
    exact (PeriodTwo.param_multiplier x).symm.trans (congrArg PeriodTwo.param hb)
  have hn : u.val ≠ 1 := by
    intro he
    have hx := PeriodTwo.joint_fibre x ha (hb.trans he)
    apply hne
    apply Subtype.ext
    change (x : ℂ) = PeriodTwo.param u.val
    rw [hx, he]
    unfold PeriodTwo.param
    ring
  have ht := CycleRoot.pow_eq_one x.property (PeriodTwo.fixed (PeriodTwo.point_eq x))
    (by rwa [PeriodTwo.deriv_eq (PeriodTwo.point_eq _)]) (PeriodTwo.root hr)
  rw [hb] at ht
  exact ⟨hr, hn, ht⟩

/-- This covers the open period-two disk, its irrational boundary
multipliers, and the attachment point at multiplier 1. -/
theorem comparison_on_periodTwo (u : ↥(closedBall (0 : ℂ) 1))
    (hu : u.val = 1 ∨ ∀ m : ℕ, 1 ≤ m → u.val ^ m ≠ 1) (L : LevelTower) :
    ∃ N : ConnectedNest MandelbrotSet (PeriodTwo.param u), ∀ k,
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  let D : Bool → DiskCoordinate MandelbrotSet := fun b => if b then periodTwoDisk else mainDisk
  have ht (i j : Bool) (hne : i ≠ j) :
      (range (D i).param ∩ range (D j).param).Subsingleton := by
    cases i <;> cases j
    · exact (hne rfl).elim
    · exact disk_contact_unique
    · rw [inter_comm]
      exact disk_contact_unique
    · exact (hne rfl).elim
  let c := periodTwoDisk.param u
  have sep (x : MandelbrotSet) (h : ∀ i, (D i).coord x = (D i).coord c) : x = c := by
    by_contra hne
    obtain ⟨_, hn, m, hm, he⟩ := root_of_joint_collision u x
      ((h false).trans (cardioid_on_periodTwo u)) ((h true).trans (periodTwoDisk.inverse u)) hne
    exact (hu.resolve_left hn) m hm he
  obtain ⟨N, hn⟩ := DiskCoordinate.comparison D ht isCompact_mandelbrot
    isConnected_mandelbrot_set.isPreconnected sep L.width L.width_pos
  exact ⟨N, fun k => ⟨(hn k).1, by rw [L.modulus_eq]; exact (hn k).2⟩⟩

/-- Both coordinates are needed at the root of the half-limb. -/
theorem comparison_at_half_root (L : LevelTower) :
    ∃ N : ConnectedNest MandelbrotSet (-3 / 4), ∀ k,
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  have h := comparison_on_periodTwo ⟨1, by simp⟩ (Or.inl rfl) L
  rw [show (-3 / 4 : ℂ) = PeriodTwo.param 1 by unfold PeriodTwo.param; ring]
  exact h

end

end MLC.Foundations.Form.PhaseDisk
