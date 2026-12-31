import Mlc.Research.MisiurewiczRays
import Mlc.Research.PlaneCuts

/-!
# Regions bounded by several pairs of rays

* `isPreconnected_inter_of_union_eq_univ` (unicoherence of the plane): if two connected open sets cover `ℂ`, their intersection is
  connected. So the strip between two nested pairs of rays is connected (`isPreconnected_strip`).
* `isPreconnected_diff_of_frontier`: a connected closed set stays connected when an open set with at most one frontier point in it is
  removed. So `K_c` without the sides of finitely many pairs of rays is connected (`isPreconnected_K_diff_sides`), and so is `M` without
  finitely many wakes (`isPreconnected_mandelbrot_diff_wakes`).
* `PtSide.angle`: if a point on a side is the landing point of a ray, the angle of the ray is in the sector.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-- **Unicoherence of the plane**, for open sets. -/
theorem isPreconnected_inter_of_union_eq_univ {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hUc : IsPreconnected U)
    (hVc : IsPreconnected V) (hUV : U ∪ V = univ) : IsPreconnected (U ∩ V) := by
  classical
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hdisj
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨q, hq, hqu⟩, p, hp, hpv⟩ := hcon
  set P := U ∩ V ∩ u with hP
  have hPo : IsOpen P := (hU.inter hV).inter hu
  set Q := U ∩ V ∩ v with hQ
  have hQo : IsOpen Q := (hU.inter hV).inter hv
  have hpP : p ∈ P := ⟨hp, (hcov hp).resolve_right hpv⟩
  have hqP : q ∉ P := fun h => hqu h.2
  have hPQ : ∀ z ∈ P, z ∉ Q := fun z h1 h2 => by
    have : z ∈ U ∩ V ∩ (u ∩ v) := ⟨h1.1, h1.2, h2.2⟩
    rw [hdisj] at this; exact this
  -- the frontier of `P` misses `U ∩ V`
  have hfr : ∀ z ∈ frontier P, z ∉ U ∩ V := by
    intro z hz hzUV
    rw [hPo.frontier_eq] at hz
    have hzQ : z ∈ Q := ⟨hzUV, (hcov hzUV).resolve_left fun h => hz.2 ⟨hzUV, h⟩⟩
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz.1 Q hQo hzQ
    exact hPQ w hw2 hw1
  obtain ⟨l, hl0, hl1, -⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hU.isClosed_compl
    (disjoint_left.2 fun z h1 h2 => by
      have : z ∈ U ∪ V := by rw [hUV]; trivial
      exact this.elim h2 h1)
  have hlc : Continuous fun z => ((l z : ℝ) : ℂ) := Complex.continuous_ofReal.comp l.continuous
  have hfr' : ∀ z ∈ frontier P, l z = 0 ∨ l z = 1 := fun z hz => by
    have := hfr z hz
    rw [mem_inter_iff, not_and_or] at this
    rcases this with h | h
    · exact Or.inr (hl1 h)
    · exact Or.inl (hl0 h)
  set h : ℂ → ℂ := fun z => if z ∈ P then exp (2 * π * I * l z) else 1 with hh
  have hhc : Continuous h := by
    refine Continuous.if (fun z hz => ?_) (by fun_prop) continuous_const
    rcases hfr' z hz with e | e
    · simp [e]
    · simp [e]
  have hh0 : ∀ z, h z ≠ 0 := fun z => by
    simp only [hh]; split_ifs
    · exact exp_ne_zero _
    · exact one_ne_zero
  obtain ⟨L, hLc, hL⟩ : ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z, exp (L z) = h z := by
    obtain ⟨L, hL1, hL2⟩ := MLC.Foundations.Wind.exists_log_of_loops isOpen_univ isConnected_univ hhc.continuousOn (fun z _ => hh0 z)
      (by
        intro κ q' _ hκ hq'
        let H : C(unitInterval × unitInterval, ℂ) := ⟨fun x => h ((x.2 : ℂ) * κ x.1), by fun_prop⟩
        have := MLC.Foundations.Wind.windingNumber_eq_of_homotopy H (z := 0) (fun x => hh0 _) (fun s => by simp [H, hκ])
          (γ₀ := ContinuousMap.const _ (h 0)) (γ₁ := q') (fun t => by simp [H]) (fun t => by simp [H, hq'])
        rw [← this, MLC.Foundations.Wind.windingNumber_const])
    exact ⟨L, continuousOn_univ.1 hL1, fun z => hL2 z trivial⟩
  -- two integer-valued functions, constant on `U` and on `V`
  have hint : ∀ {W : Set ℂ} {g : ℂ → ℂ}, IsPreconnected W → ContinuousOn g W → (∀ z ∈ W, exp (g z) = 1) →
      ∀ a ∈ W, ∀ b ∈ W, g a = g b := by
    intro W g hW hg h1 a ha b hb
    have hsub : g '' W ⊆ range fun n : ℤ => (n : ℂ) * (2 * π * I) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 z hz)
      exact ⟨n, hn.symm⟩
    exact ((countable_range _).mono hsub).isTotallyDisconnected _ Subset.rfl (hW.image g hg) (mem_image_of_mem g ha)
      (mem_image_of_mem g hb)
  set g₁ : ℂ → ℂ := fun z => L z - if z ∈ P then 2 * π * I * l z else 0 with hg₁
  set g₂ : ℂ → ℂ := fun z => L z - if z ∈ P then 2 * π * I * (l z - 1) else 0 with hg₂
  have c₁ : ContinuousOn g₁ U := by
    refine hLc.continuousOn.sub (ContinuousOn.if (fun z hz => ?_) (by fun_prop) continuousOn_const)
    have : l z = 0 := hl0 fun hV' => hfr z hz.2 ⟨hz.1, hV'⟩
    simp [this]
  have c₂ : ContinuousOn g₂ V := by
    refine hLc.continuousOn.sub (ContinuousOn.if (fun z hz => ?_) (by fun_prop) continuousOn_const)
    have : l z = 1 := hl1 fun hU' => hfr z hz.2 ⟨hU', hz.1⟩
    simp [this]
  have e₁ : ∀ z, exp (g₁ z) = 1 := fun z => by
    simp only [hg₁]; rw [exp_sub, hL]; simp only [hh]
    split_ifs <;> simp [exp_ne_zero]
  have e₂ : ∀ z, exp (g₂ z) = 1 := fun z => by
    simp only [hg₂]; rw [exp_sub, hL]; simp only [hh]
    split_ifs
    · rw [mul_sub, exp_sub, mul_one, exp_two_pi_mul_I, div_one, div_self (exp_ne_zero _)]
    · simp
  have k₁ := hint hUc c₁ (fun z _ => e₁ z) p hp.1 q hq.1
  have k₂ := hint hVc c₂ (fun z _ => e₂ z) p hp.2 q hq.2
  simp only [hg₁, hg₂, hpP, hqP, ite_true, ite_false] at k₁ k₂
  have : (2 * π * I : ℂ) = 0 := by linear_combination k₂ - k₁
  exact two_pi_I_ne_zero this

/-! ## The dynamical plane -/

lemma isClosed_K (_hc : c ∈ MandelbrotSet) : IsClosed (K c) := (filled_julia_set_compact c).isClosed

lemma rayGraph_inter_K (hc : c ∈ MandelbrotSet) {a b : ℝ} {w x : ℂ} (hx : x ∈ rayGraph (psiU c) a b w) (hxK : x ∈ K c) : x = w := by
  have hψ := isInvBottcher_psiU hc
  rcases hx with e | ⟨s, hs, e | e⟩
  · exact e
  · exact (hψ.extRay_not_mem _ hs (e ▸ hxK)).elim
  · exact (hψ.extRay_not_mem _ hs (e ▸ hxK)).elim

/-- The side of a pair of rays, as a set. -/
def sideSet (c : ℂ) (a b : ℝ) (w : ℂ) : Set ℂ := {x | PtSide (psiU c) a b w x}

lemma isOpen_sideSet (hc : c ∈ MandelbrotSet) {a b : ℝ} {w : ℂ} (hab : a < b) (hba : b < a + 1) (ha : Lands c a w) (hb : Lands c b w) :
    IsOpen (sideSet c a b w) :=
  (isInvBottcher_psiU hc).isOpen_ptSide hab hba (tendsto_extRay_of_dynRay ha) (tendsto_extRay_of_dynRay hb)

lemma isPreconnected_sideSet (hc : c ∈ MandelbrotSet) {a b : ℝ} {w : ℂ} (hab : a < b) (hba : b < a + 1) (ha : Lands c a w)
    (hb : Lands c b w) : IsPreconnected (sideSet c a b w) := by
  unfold sideSet
  rw [(isInvBottcher_psiU hc).setOf_ptSide hab hba (tendsto_extRay_of_dynRay ha) (tendsto_extRay_of_dynRay hb)]
  exact isPreconnected_connectedComponentIn

/-- A point off the graph is on one of the two sides. -/
lemma side_or_opposite (hc : c ∈ MandelbrotSet) {a b : ℝ} {w x : ℂ} (hab : a < b) (hba : b < a + 1) (ha : Lands c a w)
    (hb : Lands c b w) (hx : x ∉ rayGraph (psiU c) a b w) : PtSide (psiU c) a b w x ∨ PtSide (psiU c) b (a + 1) w x :=
  (isInvBottcher_psiU hc).ptSide_or_opposite hab hba (tendsto_extRay_of_dynRay ha) (tendsto_extRay_of_dynRay hb) hx

lemma not_side_opposite (hc : c ∈ MandelbrotSet) {a b : ℝ} {w x : ℂ} (hab : a < b) (hba : b < a + 1) (ha : Lands c a w)
    (hb : Lands c b w) (h1 : PtSide (psiU c) a b w x) (h2 : PtSide (psiU c) b (a + 1) w x) : False :=
  (isInvBottcher_psiU hc).not_ptSide_opposite hab hba (tendsto_extRay_of_dynRay ha) (tendsto_extRay_of_dynRay hb) h1 h2

lemma Lands.add_one {a : ℝ} {w : ℂ} (h : Lands c a w) : Lands c (a + 1) w := tendsto_dynRay_add_int 1 (by push_cast; ring) h

lemma landing_mem_K (hc : c ∈ MandelbrotSet) {a : ℝ} {w : ℂ} (h : Lands c a w) : w ∈ K c :=
  (isClosed_K hc).frontier_subset ((isInvBottcher_psiU hc).landing_mem_J (tendsto_extRay_of_dynRay h))

/-- The frontier of a side meets `K_c` only at the landing point. -/
lemma frontier_sideSet_inter_K (hc : c ∈ MandelbrotSet) {a b : ℝ} {w : ℂ} (hab : a < b) (hba : b < a + 1) (ha : Lands c a w)
    (hb : Lands c b w) : frontier (sideSet c a b w) ∩ K c ⊆ {w} := by
  rintro x ⟨hx, hxK⟩
  have ho := isOpen_sideSet hc hab hba ha hb
  rw [ho.frontier_eq] at hx
  by_contra hne
  rcases side_or_opposite hc hab hba ha hb fun h => hne (rayGraph_inter_K hc h hxK) with h | h
  · exact hx.2 h
  · obtain ⟨y, h1, h2⟩ := mem_closure_iff.1 hx.1 _ (isOpen_sideSet hc hba (by linarith) hb ha.add_one) h
    exact not_side_opposite hc hab hba ha hb h2 h1

/-- **`K_c` without the sides of finitely many pairs of rays is connected.** -/
theorem isPreconnected_K_diff_sides {ι : Type*} (hc : c ∈ MandelbrotSet) (S : Finset ι) {a b : ι → ℝ} {w : ι → ℂ}
    (hab : ∀ i ∈ S, a i < b i ∧ b i < a i + 1) (hl : ∀ i ∈ S, Lands c (a i) (w i) ∧ Lands c (b i) (w i)) {p : ℂ} (hp : p ∈ K c)
    (hpS : ∀ i ∈ S, ¬ PtSide (psiU c) (a i) (b i) (w i) p) : IsPreconnected (K c \ ⋃ i ∈ S, sideSet c (a i) (b i) (w i)) :=
  isPreconnected_diff_biUnion (isClosed_K hc) (filled_julia_set_connected_proved hc).isPreconnected S (y := w)
    (fun i hi => isOpen_sideSet hc (hab i hi).1 (hab i hi).2 (hl i hi).1 (hl i hi).2)
    (fun i hi => frontier_sideSet_inter_K hc (hab i hi).1 (hab i hi).2 (hl i hi).1 (hl i hi).2) hp hpS

/-- The angle of a ray that lands on a side is in the sector. -/
theorem PtSide.angle (hc : c ∈ MandelbrotSet) {a b φ : ℝ} {w x : ℂ} (hab : a < b) (hba : b < a + 1) (ha : Lands c a w)
    (hb : Lands c b w) (hx : PtSide (psiU c) a b w x) (hφ : Lands c φ x) : ∃ m : ℤ, a < φ + m ∧ φ + m < b := by
  have hψ := isInvBottcher_psiU hc
  -- normalize the angle to `(a, a + 1]`
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, a < φ + m ∧ φ + m ≤ a + 1 := by
    refine ⟨⌊a - φ⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (a - φ), Int.floor_le (a - φ)]
  refine ⟨m, hm1, ?_⟩
  have hφ' : Lands c (φ + m) x := tendsto_dynRay_add_int m rfl hφ
  have hxw : x ≠ w := fun e => PtSide.not_mem hx (Or.inl e)
  by_contra hcon
  push Not at hcon
  rcases hcon.eq_or_lt with e | h
  · exact hxw (tendsto_nhds_unique hφ' (e ▸ hb))
  rcases hm2.eq_or_lt with e | h'
  · exact hxw (tendsto_nhds_unique hφ' (e ▸ ha.add_one))
  · exact not_side_opposite hc hab hba ha hb hx (hψ.ptSide_of_landing (by linarith) (tendsto_extRay_of_dynRay hb) h h'
      (tendsto_extRay_of_dynRay hφ') hxw)

/-- **The strip between two nested pairs of rays is connected.** -/
theorem isPreconnected_strip (hc : c ∈ MandelbrotSet) {a b a' b' : ℝ} {w w' : ℂ} (haa : a' < a) (hab : a < b) (hbb : b < b')
    (hba' : b' < a' + 1) (ha : Lands c a w) (hb : Lands c b w) (ha' : Lands c a' w') (hb' : Lands c b' w') (hne : w ≠ w') :
    IsPreconnected (sideSet c b (a + 1) w ∩ sideSet c a' b' w') := by
  have hψ := isInvBottcher_psiU hc
  refine isPreconnected_inter_of_union_eq_univ (isOpen_sideSet hc (by linarith) (by linarith) hb ha.add_one)
    (isOpen_sideSet hc (by linarith) hba' ha' hb') (isPreconnected_sideSet hc (by linarith) (by linarith) hb ha.add_one)
    (isPreconnected_sideSet hc (by linarith) hba' ha' hb') (eq_univ_of_forall fun x => ?_)
  by_cases hx : x ∈ rayGraph (psiU c) a b w
  · exact Or.inr (hψ.ptSide_of_mem_rayGraph hba' (tendsto_extRay_of_dynRay ha') ⟨haa, by linarith⟩ ⟨by linarith, hbb⟩
      (tendsto_extRay_of_dynRay ha) hne hx)
  · rcases side_or_opposite hc hab (by linarith) ha hb hx with h | h
    · exact Or.inr (PtSide.mono hψ hc haa hbb hba' (tendsto_extRay_of_dynRay ha) (tendsto_extRay_of_dynRay hb)
        (tendsto_extRay_of_dynRay hb') h)
    · exact Or.inl h

/-! ## The parameter plane -/

lemma frontier_wake_inter_mandelbrot {θ₁ θ₂ : ℝ} {y : ℂ} (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 y))
    (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 y)) : frontier (wake θ₁ θ₂ y) ∩ MandelbrotSet ⊆ {y} := by
  rintro x ⟨hx, hxM⟩
  rcases frontier_wake_subset h₁ h₂ hx with e | ⟨t, ht, e | e⟩
  · exact e
  · exact (paraRay_mem ht (e ▸ hxM)).elim
  · exact (paraRay_mem ht (e ▸ hxM)).elim

/-- **`M` without finitely many wakes is connected.** -/
theorem isPreconnected_mandelbrot_diff_wakes {ι : Type*} (S : Finset ι) {a b : ι → ℝ} {y : ι → ℂ}
    (h₁ : ∀ i ∈ S, Tendsto (paraRay (a i)) (𝓝[>] 1) (𝓝 (y i))) (h₂ : ∀ i ∈ S, Tendsto (paraRay (b i)) (𝓝[>] 1) (𝓝 (y i)))
    {p : ℂ} (hp : p ∈ MandelbrotSet) (hpS : ∀ i ∈ S, p ∉ wake (a i) (b i) (y i)) :
    IsPreconnected (MandelbrotSet \ ⋃ i ∈ S, wake (a i) (b i) (y i)) :=
  isPreconnected_diff_biUnion isClosed_mandelbrot isConnected_mandelbrot_set.isPreconnected S (y := y)
    (fun i hi => isOpen_wake (h₁ i hi) (h₂ i hi)) (fun i hi => frontier_wake_inter_mandelbrot (h₁ i hi) (h₂ i hi)) hp hpS

end

end MLC.Quadratic
