import BetSizing.GapOnly

namespace BetSizing

open Filter Topology
noncomputable section

namespace TiesProof

private def geoSize (B : ℝ) (k i : ℕ) : ℝ := ((1 + 2 * B) ^ ((i : ℝ) / k) - 1) / 2

private def evenSize (B : ℝ) (k i : ℕ) : ℝ := i * B / k

private def geoLoss (B : ℝ) (k : ℕ) : ℝ :=
  1 / 2 * (1 - (1 + 2 * B) ^ (-(1 / (2 * (k : ℝ))))) ^ 2

private def evenFirstLoss (B : ℝ) (k : ℕ) : ℝ :=
  1 / 2 * (1 - (1 + 2 * B / k) ^ (-(1 / 2 : ℝ))) ^ 2

private theorem geoSize_mono {B : ℝ} (hB : 0 < B) {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (geoSize B k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  intro i j hij
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have h := Real.rpow_lt_rpow_of_exponent_lt (show 1 < 1 + 2 * B by linarith)
    ((div_lt_div_iff_of_pos_right hk').2 hij')
  dsimp [geoSize]
  linarith

private theorem evenSize_mono {B : ℝ} (hB : 0 < B) {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (evenSize B k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  intro i j hij
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  exact (div_lt_div_iff_of_pos_right hk').2 (mul_lt_mul_of_pos_right hij' hB)

theorem indexed_menu {B : ℝ} {k : ℕ} {s : ℕ → ℝ} (hk : 1 ≤ k)
    (hm : StrictMonoOn s (Set.Icc 0 k)) (h0 : s 0 = 0) (hB : s k = B) :
    Menu B ((Finset.Icc 1 k).image s) ∧ ((Finset.Icc 1 k).image s).card = k := by
  classical
  constructor
  · constructor
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, hB⟩
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hi' := Finset.mem_Icc.mp hi
      have hz : 0 ∈ Set.Icc 0 k := ⟨le_rfl, Nat.zero_le _⟩
      have hi'' : i ∈ Set.Icc 0 k := ⟨Nat.zero_le _, hi'.2⟩
      have hk'' : k ∈ Set.Icc 0 k := ⟨Nat.zero_le _, le_rfl⟩
      exact ⟨h0 ▸ hm hz hi'' (by omega), hB ▸ hm.monotoneOn hi'' hk'' hi'.2⟩
  · rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj hij
      exact hm.injOn (show i ∈ Set.Icc 0 k from ⟨Nat.zero_le _, (Finset.mem_Icc.mp hi).2⟩)
        (show j ∈ Set.Icc 0 k from ⟨Nat.zero_le _, (Finset.mem_Icc.mp hj).2⟩) hij

theorem indexed_gaps {k : ℕ} {s : ℕ → ℝ} (hm : StrictMono s) (h0 : s 0 = 0)
    {l u : ℝ} :
    IsGap ((Finset.Icc 1 k).image s) l u ↔ ∃ i < k, l = s i ∧ u = s (i + 1) := by
  classical
  have hfull : insert 0 ((Finset.Icc 1 k).image s) = (Finset.Icc 0 k).image s := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, ⟨le_rfl, Nat.zero_le _⟩, h0⟩
      · exact ⟨i, ⟨Nat.zero_le _, hi.2⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · exact Or.inl h0
      · exact Or.inr ⟨i + 1, ⟨by omega, hi.2⟩, rfl⟩
  unfold IsGap
  rw [hfull]
  constructor
  · rintro ⟨hl, hu, hlu, hg⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hij := hm.lt_iff_lt.mp hlu
    have hjk := (Finset.mem_Icc.mp hj).2
    have hmid : s (i + 1) ∈ (Finset.Icc 0 k).image s :=
      Finset.mem_image.mpr ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have hj' := hm.le_iff_le.mp ((hg _ hmid).resolve_left (not_le_of_gt (hm (by omega))))
    exact ⟨i, by omega, rfl, by congr 1; omega⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    have him (j : ℕ) (hj : j ≤ k) : s j ∈ (Finset.Icc 0 k).image s :=
      Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj⟩, rfl⟩
    refine ⟨him i (by omega), him (i + 1) (by omega), hm (by omega), ?_⟩
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact (show j ≤ i ∨ i + 1 ≤ j by omega).imp (fun h => hm.monotone h) (fun h => hm.monotone h)

private theorem geo_ratio {B : ℝ} (hB : 0 < B) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    √((1 + 2 * geoSize B k i) / (1 + 2 * geoSize B k (i + 1))) =
      (1 + 2 * B) ^ (-(1 / (2 * (k : ℝ)))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hb : 0 < 1 + 2 * B := by positivity
  simp only [geoSize, show ∀ x : ℝ, 1 + 2 * ((x - 1) / 2) = x by intro; ring]
  rw [← Real.rpow_sub hb, Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le]
  congr 1
  push_cast
  field_simp
  ring

private theorem even_first_ratio {B : ℝ} (hB : 0 < B) {k : ℕ} (hk : 1 ≤ k) :
    √(1 / (1 + 2 * evenSize B k 1)) = (1 + 2 * B / k) ^ (-(1 / 2 : ℝ)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h : 0 ≤ 1 + 2 * B / k := by positivity
  rw [Real.sqrt_eq_rpow, Real.rpow_neg h, one_div, ← Real.inv_rpow h]
  simp [evenSize, mul_div_assoc]

/-- Strict Bernoulli inequality via strict convexity of the exponential. -/
private theorem geo_lt_even {B : ℝ} (hB : 0 < B) {k : ℕ} (hk : 2 ≤ k) :
    geoLoss B k < evenFirstLoss B k := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have ht : 0 < (1 : ℝ) / k := by positivity
  have ht' : (1 : ℝ) / k < 1 := (div_lt_one (by linarith)).2 hk'
  let A := 1 + 2 * B
  have hA : 1 < A := by dsimp [A]; linarith
  have hA0 : 0 < A := by linarith
  have hlog := Real.log_pos hA
  have hBern := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (Real.log A)) (ne_of_lt hlog) (show 0 < 1 - 1 / (k : ℝ) by linarith) ht
    (show 1 - 1 / (k : ℝ) + 1 / (k : ℝ) = 1 by ring)
  have hstep : A ^ (1 / (k : ℝ)) < 1 + 2 * B / k := by
    rw [Real.rpow_def_of_pos hA0, mul_comm]
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log hA0] at hBern
    dsimp [A] at hBern
    linarith only [hBern, show (1 / (k : ℝ)) * (1 + 2 * B) = 1 / k + 2 * B / k by ring]
  have hw : 0 < A ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hA0 _
  have hr := Real.rpow_lt_rpow_of_neg hw hstep (show -(1 / 2 : ℝ) < 0 by norm_num)
  rw [← Real.rpow_mul hA0.le] at hr
  rw [show (1 / (k : ℝ)) * -(1 / 2 : ℝ) = -(1 / (2 * (k : ℝ))) by ring] at hr
  have hg : A ^ (-(1 / (2 * (k : ℝ)))) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hA (neg_neg_of_pos (by positivity))
  unfold geoLoss evenFirstLoss
  change (1 / 2 : ℝ) * (1 - A ^ _) ^ 2 < _
  nlinarith [mul_pos (sub_pos.mpr hr)
    (show 0 < (1 - A ^ (-(1 / (2 * (k : ℝ))))) + (1 - (1 + 2 * B / k) ^ (-(1 / 2 : ℝ))) by linarith)]

private theorem inv_nat_tendsto :
    Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝[≠] 0) := by
  rw [nhdsWithin, tendsto_inf]
  exact ⟨tendsto_one_div_atTop_nhds_zero_nat,
    tendsto_principal.mpr (by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      exact (div_pos zero_lt_one hk').ne')⟩

private theorem geo_derivative {B : ℝ} (hB : 0 < B) :
    HasDerivAt (fun t : ℝ => 1 - (1 + 2 * B) ^ (-(t / 2)))
      (Real.log (1 + 2 * B) / 2) 0 := by
  have hA : 0 < 1 + 2 * B := by positivity
  simp_rw [Real.rpow_def_of_pos hA]
  have h0 : HasDerivAt (fun t : ℝ => Real.log (1 + 2 * B) * -(t / 2)) (Real.log (1 + 2 * B) * -(1 / 2)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).div_const 2).neg.const_mul (Real.log (1 + 2 * B)))
  have h := h0.exp.const_sub 1
  convert h using 1
  simp only [zero_div, neg_zero, mul_zero, Real.exp_zero, one_mul]
  ring

set_option maxHeartbeats 1000000 in
private theorem even_derivative (B : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - (1 + 2 * B * t) ^ (-(1 / 2 : ℝ))) B 0 := by
  have h : HasDerivAt (fun t : ℝ => 1 + 2 * B * t) (2 * B) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * B)).const_add 1
  have he := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (x := 1 + 2 * B * 0)
    (Or.inl (by simp))
  have h' := (he.comp 0 h).const_sub 1
  have e : -( -(1 / 2 : ℝ) * (1 + 2 * B * 0) ^ (-(1 / 2 : ℝ) - 1) * (2 * B)) = B := by
    simp
  rw [e] at h'
  exact h'

private theorem geo_slope_limit {B : ℝ} (hB : 0 < B) :
    Tendsto (fun k : ℕ => (1 - (1 + 2 * B) ^ (-(1 / (2 * (k : ℝ))))) / (1 / k))
      atTop (𝓝 (Real.log (1 + 2 * B) / 2)) := by
  apply ((geo_derivative hB).tendsto_slope_zero.comp inv_nat_tendsto).congr'
  filter_upwards with k
  simp [Function.comp_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem even_slope_limit (B : ℝ) :
    Tendsto (fun k : ℕ => (1 - (1 + 2 * B / k) ^ (-(1 / 2 : ℝ))) / (1 / k))
      atTop (𝓝 B) := by
  apply ((even_derivative B).tendsto_slope_zero.comp inv_nat_tendsto).congr'
  filter_upwards with k
  simp only [Function.comp_apply, smul_eq_mul, mul_zero, add_zero, zero_add,
    Real.one_rpow, sub_self, sub_zero, div_eq_inv_mul]
  rw [show 2 * B * ((↑k : ℝ)⁻¹ * 1) = (↑k : ℝ)⁻¹ * (2 * B) by ring]

theorem geo_scaled_limit {B : ℝ} (hB : 0 < B) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * geoLoss B k) atTop
      (𝓝 (Real.log (1 + 2 * B) ^ 2 / 8)) := by
  convert ((geo_slope_limit hB).pow 2).const_mul (1 / 2) using 1
  · ext k
    simp [geoLoss]
    ring
  · ring

private theorem ratio_limit {B : ℝ} (hB : 0 < B) :
    Tendsto (fun k : ℕ => evenFirstLoss B k / geoLoss B k) atTop
      (𝓝 ((2 * B / Real.log (1 + 2 * B)) ^ 2)) := by
  have hlog : 0 < Real.log (1 + 2 * B) := Real.log_pos (by linarith)
  have h := ((even_slope_limit B).div (geo_slope_limit hB) (by positivity)).pow 2
  rw [show B / (Real.log (1 + 2 * B) / 2) = 2 * B / Real.log (1 + 2 * B) by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hg : (1 + 2 * B) ^ (-(1 / (2 * (k : ℝ)))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_neg_of_pos (by positivity))
  dsimp [evenFirstLoss, geoLoss]
  field_simp [hk'.ne', sub_ne_zero.mpr hg.ne']

end TiesProof

open TiesProof in
/-- The geometric menu saturates the first-gap bound and bounds every subsequent gap. -/
theorem geometric_of_ties (hties : Statements.Ties) : Statements.Geometric := by
  intro B hB
  refine ⟨?_, ratio_limit hB⟩
  intro k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hg := geoSize_mono hB hk
  have he := evenSize_mono hB hk
  have hg0 : geoSize B k 0 = 0 := by simp [geoSize]
  have he0 : evenSize B k 0 = 0 := by simp [evenSize]
  have hgk : geoSize B k k = B := by simp [geoSize, hk'.ne']
  have hek : evenSize B k k = B := by simp [evenSize, hk'.ne']
  obtain ⟨hgMenu, hgCard⟩ := indexed_menu hk (hg.strictMonoOn _) hg0 hgk
  obtain ⟨heMenu, heCard⟩ := indexed_menu hk (he.strictMonoOn _) he0 hek
  change Menu B (geoMenu B k) at hgMenu
  change Menu B (evenMenu B k) at heMenu
  have hgapg : IsGap (geoMenu B k) 0 (geoSize B k 1) := by
    apply (indexed_gaps hg hg0).2
    exact ⟨0, by omega, hg0.symm, rfl⟩
  have hgfirst : tiesBound (geoMenu B k) 0 (geoSize B k 1) = geoLoss B k := by
    rw [tiesBound_first hgMenu hgapg, T_eq_ratio le_rfl hgapg.2.2.1 (by norm_num),
      ← hg0, geo_ratio hB hk 0, geoLoss]
  have hge : maxGap (geoMenu B k) (tiesBound (geoMenu B k)) = geoLoss B k := by
    apply le_antisymm _ (hgfirst ▸ le_maxGap _ hgapg)
    apply maxGap_le hgMenu
    intro l u h
    have hl := h.nonneg hgMenu
    have hlu := h.2.2.1
    have hbound := tiesBound_le_T hgMenu h
    have ht : T l u ≤ 1 / 2 * (1 - √((1 + 2 * l) / (1 + 2 * u))) ^ 2 := by
      by_cases hf : l ≤ 1 / 2
      · exact (T_eq_ratio hl hlu hf).le
      · exact (T_lt_ratio hl hlu (lt_of_not_ge hf)).le
    obtain ⟨i, _, rfl, rfl⟩ := (indexed_gaps hg hg0).1 h
    rw [geo_ratio hB hk] at ht
    exact hbound.trans ht
  have hgGreat := (hties B (geoMenu B k) hgMenu).1
  rw [hge] at hgGreat
  have hgape : IsGap (evenMenu B k) 0 (evenSize B k 1) := by
    apply (indexed_gaps he he0).2
    exact ⟨0, by omega, he0.symm, rfl⟩
  have hefirst : tiesBound (evenMenu B k) 0 (evenSize B k 1) = evenFirstLoss B k := by
    rw [tiesBound_first heMenu hgape, T_eq_ratio le_rfl hgape.2.2.1 (by norm_num)]
    simp only [mul_zero, add_zero, even_first_ratio hB hk, evenFirstLoss]
  have hmax := (hties B (evenMenu B k) heMenu).1
  refine ⟨hgMenu, hgCard, hgGreat, heMenu, heCard, ⟨_, hmax.1, ?_⟩, geo_lt_even hB⟩
  change evenFirstLoss B k ≤ _
  exact hefirst ▸ le_maxGap _ hgape

/-- Corollary 6. -/
theorem geometric : Statements.Geometric := geometric_of_ties ties

end
end BetSizing
