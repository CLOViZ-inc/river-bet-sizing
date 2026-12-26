import BetSizing.Statements
import BetSizing.Algebra

open Filter Topology

namespace BetSizing

noncomputable section

private theorem theta_sin' {s : ℝ} (hs : 0 ≤ s) : Real.sin (theta s) = s / (1 + s) := by
  apply Real.sin_arcsin
  · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (div_nonneg hs (by linarith))
  · exact (div_le_one (by linarith)).2 (by linarith)

private theorem theta_cos' {s : ℝ} (hs : 0 ≤ s) :
    Real.cos (theta s) = √(1 + 2 * s) / (1 + s) := by
  have h : 0 < 1 + s := by linarith
  calc
    Real.cos (theta s) = √(1 - (s / (1 + s)) ^ 2) := Real.cos_arcsin _
    _ = √((1 + 2 * s) / (1 + s) ^ 2) := by
      congr 1
      field_simp
      ring
    _ = _ := by rw [Real.sqrt_div (show 0 ≤ 1 + 2 * s by linarith), Real.sqrt_sq h.le]

/-- Trigonometric form of the no-raise interpolation constant. -/
theorem indepBound_eq_radical {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) :
    indepBound l u = (√(1 + 2 * u) - √(1 + 2 * l)) ^ 2 / (4 * (1 + l) * (1 + u)) := by
  have hu : 0 ≤ u := hl.trans hlu.le
  have el := Real.sq_sqrt (show 0 ≤ 1 + 2 * l by linarith)
  have eu := Real.sq_sqrt (show 0 ≤ 1 + 2 * u by linarith)
  have h := Algebra.angle (√(1 + 2 * l)) (√(1 + 2 * u))
  rw [el, eu] at h
  have reform (s : ℝ) (hs : 0 ≤ s) :
      2 * √(1 + 2 * s) / (1 + 2 * s + 1) = Real.cos (theta s) ∧
      (1 + 2 * s - 1) / (1 + 2 * s + 1) = Real.sin (theta s) := by
    rw [theta_cos' hs, theta_sin' hs]
    constructor
    all_goals
      field_simp [show 1 + s ≠ 0 by linarith, show 1 + 2 * s + 1 ≠ 0 by linarith] <;> ring
  rw [(reform l hl).1, (reform u hu).1, (reform l hl).2, (reform u hu).2, ← Real.cos_sub] at h
  have ht := Real.cos_two_mul ((theta u - theta l) / 2)
  rw [show 2 * ((theta u - theta l) / 2) = theta u - theta l by ring] at ht
  have hs := Real.sin_sq_add_cos_sq ((theta u - theta l) / 2)
  unfold indepBound
  rw [show (1 + 2 * l + 1) * (1 + 2 * u + 1) = 4 * (1 + l) * (1 + u) by ring] at h
  rw [← Real.cos_neg (theta l - theta u), neg_sub] at h
  linarith

theorem indep_rho_le {l b u : ℝ} (hl : 0 ≤ l) (hlb : l ≤ b) (hbu : b ≤ u) (hlu : l < u) :
    (b - l) * (u - b) / ((1 + l) * (1 + u) * (1 + 2 * b)) ≤ indepBound l u := by
  have hb := hl.trans hlb
  have hu := hl.trans hlu.le
  rw [indepBound_eq_radical hl hlu]
  have h := Algebra.independent_max l b u _ _
    (Real.sq_sqrt (show 0 ≤ 1 + 2 * l by positivity)) (Real.sq_sqrt (show 0 ≤ 1 + 2 * u by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ (1 + l) * (1 + u) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h hp]

private def sinSqOmega (B s : ℝ) := B * (1 + 2 * s) / ((1 + 2 * B) * (1 + s))

private theorem sinSqOmega_sub {B l u : ℝ} (hB : 0 < B) (hl : 0 ≤ l) (hu : 0 ≤ u) :
    sinSqOmega B u - sinSqOmega B l = B * (u - l) / ((1 + 2 * B) * (1 + l) * (1 + u)) := by
  unfold sinSqOmega
  field_simp (disch := positivity)
  ring

private theorem sinSqOmega_compl {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) :
    1 - sinSqOmega B s = (1 + B + s) / ((1 + 2 * B) * (1 + s)) := by
  unfold sinSqOmega
  field_simp (disch := positivity)
  ring

private theorem sinSqOmega_mem {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) :
    sinSqOmega B s ∈ Set.Ioo 0 1 := by
  refine ⟨by unfold sinSqOmega; positivity, ?_⟩
  have h : 0 < 1 - sinSqOmega B s := by rw [sinSqOmega_compl hB hs]; positivity
  linarith

private theorem sin_omega {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) :
    Real.sin (omega B s) = √(sinSqOmega B s) := by
  change Real.sin (Real.arcsin √(sinSqOmega B s)) = _
  have he := sinSqOmega_mem hB hs
  apply Real.sin_arcsin
  · linarith [Real.sqrt_nonneg (sinSqOmega B s)]
  · simpa using Real.sqrt_le_sqrt he.2.le

private theorem cos_omega {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) :
    Real.cos (omega B s) = √(1 - sinSqOmega B s) := by
  change Real.cos (Real.arcsin √(sinSqOmega B s)) = _
  rw [Real.cos_arcsin, Real.sq_sqrt (sinSqOmega_mem hB hs).1.le]

/-- Exact remainder when bounding the raise interpolation loss by the angular constant. -/
private theorem angular_remainder (a c t : ℝ) (ha : a ∈ Set.Ioo 0 1) (hc : c ∈ Set.Ioo 0 1)
    (ht : t ∈ Set.Ioo 0 1) :
    (t - a) * (c - t) / (t * (1 - t)) =
      (√c * √(1 - a) - √(1 - c) * √a) ^ 2 -
      (t * (√c * √a + √(1 - c) * √(1 - a)) - √c * √a) ^ 2 / (t * (1 - t)) := by
  have hat : 0 ≤ a := ha.1.le
  have hct : 0 ≤ c := hc.1.le
  have ha' : 0 ≤ 1 - a := by linarith [ha.2]
  have hc' : 0 ≤ 1 - c := by linarith [hc.2]
  have ht' : 0 < 1 - t := by linarith [ht.2]
  have htt : t * (1 - t) ≠ 0 := (mul_pos ht.1 ht').ne'
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff htt]
  have H (x y z w : ℝ) (h₁ : x ^ 2 + y ^ 2 = 1) (h₂ : z ^ 2 + w ^ 2 = 1) :
      (t - y ^ 2) * (z ^ 2 - t) + (t * (z * y + w * x) - z * y) ^ 2 =
        (z * x - w * y) ^ 2 * (t * (1 - t)) := by
    linear_combination (t ^ 2 * w ^ 2 + t ^ 2 * z ^ 2 - t * z ^ 2) * h₁ + (t ^ 2 - t * y ^ 2) * h₂
  have e := H √(1 - a) √a √c √(1 - c)
    (by rw [Real.sq_sqrt ha', Real.sq_sqrt hat]; ring)
    (by rw [Real.sq_sqrt hct, Real.sq_sqrt hc']; ring)
  rw [Real.sq_sqrt hat, Real.sq_sqrt hct] at e
  linear_combination e

/-- The raise interpolation error in size coordinates. -/
def raiseRho (B l b u : ℝ) :=
  B / (1 + B + b) * ((b - l) * (u - b) / ((1 + l) * (1 + u) * (1 + 2 * b)))

private theorem raiseRho_eq {B l b u : ℝ} (hB : 0 < B) (hl : 0 ≤ l) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    raiseRho B l b u =
      (sinSqOmega B b - sinSqOmega B l) * (sinSqOmega B u - sinSqOmega B b) /
        (sinSqOmega B b * (1 - sinSqOmega B b)) := by
  rw [sinSqOmega_sub hB hl hb, sinSqOmega_sub hB hb hu, sinSqOmega_compl hB hb]
  unfold raiseRho sinSqOmega
  field_simp (disch := positivity)

private theorem raiseBound_eq_sqrt {B l u : ℝ} (hB : 0 < B) (hl : 0 ≤ l) (hu : 0 ≤ u) :
    raiseBound B l u =
      (√(sinSqOmega B u) * √(1 - sinSqOmega B l) -
        √(1 - sinSqOmega B u) * √(sinSqOmega B l)) ^ 2 := by
  rw [raiseBound, Real.sin_sub, sin_omega hB hl, sin_omega hB hu, cos_omega hB hl, cos_omega hB hu]

theorem raiseRho_le {B l b u : ℝ} (hB : 0 < B) (hl : 0 ≤ l) (hlb : l ≤ b) (hbu : b ≤ u) :
    raiseRho B l b u ≤ raiseBound B l u := by
  have hb := hl.trans hlb
  have hu := hb.trans hbu
  rw [raiseRho_eq hB hl hb hu, angular_remainder _ _ _
    (sinSqOmega_mem hB hl) (sinSqOmega_mem hB hu) (sinSqOmega_mem hB hb), ← raiseBound_eq_sqrt hB hl hu]
  apply sub_le_self
  exact div_nonneg (sq_nonneg _) (mul_nonneg (sinSqOmega_mem hB hb).1.le
    (sub_nonneg.mpr (sinSqOmega_mem hB hb).2.le))

/-- The maximizing size lies strictly inside the gap. -/
theorem exists_raiseRho_eq {B l u : ℝ} (hB : 0 < B) (hl : 0 ≤ l) (hlu : l < u) :
    ∃ b ∈ Set.Ioo l u, raiseRho B l b u = raiseBound B l u := by
  let a := sinSqOmega B l
  let c := sinSqOmega B u
  have hu := hl.trans hlu.le
  have ha := sinSqOmega_mem hB hl
  have hc := sinSqOmega_mem hB hu
  have hac : a < c := by
    have h : 0 < c - a := by
      change 0 < sinSqOmega B u - sinSqOmega B l
      rw [sinSqOmega_sub hB hl hu]
      positivity
    linarith
  let p := √a * √c
  let q := √(1 - a) * √(1 - c)
  have hp : 0 < p := mul_pos (Real.sqrt_pos.2 ha.1) (Real.sqrt_pos.2 hc.1)
  have hq : 0 < q := mul_pos (Real.sqrt_pos.2 (sub_pos.mpr ha.2)) (Real.sqrt_pos.2 (sub_pos.mpr hc.2))
  let t := p / (p + q)
  have hgap : t ∈ Set.Ioo a c := by
    have hkey : a * (1 - c) < c * (1 - a) := by nlinarith
    have hroot := Real.sqrt_lt_sqrt (mul_nonneg ha.1.le (sub_nonneg.mpr hc.2.le)) hkey
    rw [Real.sqrt_mul ha.1.le, Real.sqrt_mul hc.1.le] at hroot
    have haS := Real.sq_sqrt ha.1.le
    have hcS := Real.sq_sqrt hc.1.le
    have haC := Real.sq_sqrt (sub_nonneg.mpr ha.2.le)
    have hcC := Real.sq_sqrt (sub_nonneg.mpr hc.2.le)
    have hA := mul_lt_mul_of_pos_left hroot (mul_pos (Real.sqrt_pos.2 ha.1)
      (Real.sqrt_pos.2 (sub_pos.mpr ha.2)))
    have hC := mul_lt_mul_of_pos_left hroot (mul_pos (Real.sqrt_pos.2 hc.1)
      (Real.sqrt_pos.2 (sub_pos.mpr hc.2)))
    exact ⟨(lt_div_iff₀ (hp.trans_le (le_add_of_nonneg_right hq.le))).mpr (by
      dsimp [p, q]; linear_combination hA + √a * √c * haC - √(1 - a) * √(1 - c) * haS),
      (div_lt_iff₀ (hp.trans_le (le_add_of_nonneg_right hq.le))).mpr (by
        dsimp [p, q]; linear_combination hC + √(1 - a) * √(1 - c) * hcS - √a * √c * hcC)⟩
  have hcont : ContinuousOn (sinSqOmega B) (Set.Icc l u) := by
    have hfun : sinSqOmega B = fun s => B * (1 + 2 * s) / ((1 + 2 * B) * (1 + s)) := rfl
    rw [hfun]
    apply ContinuousOn.div (Continuous.continuousOn (by continuity)) (Continuous.continuousOn (by continuity))
    intro s hs
    have hs0 := hl.trans hs.1
    show (1 + 2 * B) * (1 + s) ≠ 0
    exact (mul_pos (by linarith) (by linarith)).ne'
  obtain ⟨b, hb, hbt⟩ := intermediate_value_Icc hlu.le hcont
    (show t ∈ Set.Icc a c from ⟨hgap.1.le, hgap.2.le⟩)
  have hb' : b ∈ Set.Ioo l u := by
    refine ⟨lt_of_le_of_ne hb.1 ?_, lt_of_le_of_ne hb.2 ?_⟩
    · rintro rfl
      exact hgap.1.ne hbt
    · rintro rfl
      exact hgap.2.ne hbt.symm
  refine ⟨b, hb', ?_⟩
  have hb0 := hl.trans hb.1
  rw [raiseRho_eq hB hl hb0 hu, angular_remainder _ _ _
    ha hc (sinSqOmega_mem hB hb0), raiseBound_eq_sqrt hB hl hu, hbt]
  have he : t * (√(sinSqOmega B u) * √(sinSqOmega B l) +
      √(1 - sinSqOmega B u) * √(1 - sinSqOmega B l)) - √(sinSqOmega B u) * √(sinSqOmega B l) = 0 := by
    have h1 : t * (p + q) = p := div_mul_cancel₀ _ (by positivity)
    dsimp only [p, q, a, c] at h1
    linear_combination h1
  rw [he]
  simp

theorem raiseBound_lt_indepBound {B l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) (huB : u ≤ B) :
    raiseBound B l u < indepBound l u := by
  have hB : 0 < B := (hl.trans_lt hlu).trans_le huB
  obtain ⟨b, hb, he⟩ := exists_raiseRho_eq hB hl hlu
  have hb0 := hl.trans hb.1.le
  have hu := hl.trans hlu.le
  have hden : 0 < 1 + B + b := by positivity
  rw [← he, raiseRho]
  exact (mul_lt_of_lt_one_left (by
    exact div_pos (mul_pos (sub_pos.mpr hb.1) (sub_pos.mpr hb.2)) (by positivity))
    ((div_lt_one hden).mpr (by linarith))).trans_le (indep_rho_le hl hb.1.le hb.2.le hlu)

/-- Theorem 9, the limit: for `B → ∞`, `ω = π/4 + θ/2`, so the bound tends to the bound without raises. -/
theorem raiseBound_tendsto {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) :
    Tendsto (fun B => raiseBound B l u) atTop (𝓝 (indepBound l u)) := by
  have hu := hl.trans hlu.le
  let g : ℝ → ℝ → ℝ := fun a c => (√c * √(1 - a) - √(1 - c) * √a) ^ 2
  have hlim (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun B => sinSqOmega B s) atTop (𝓝 ((1 + 2 * s) / (2 * (1 + s)))) := by
    have h1 : Tendsto (fun B : ℝ => (1 + 2 * s) / ((1 + s) * (2 + B⁻¹))) atTop
        (𝓝 ((1 + 2 * s) / ((1 + s) * (2 + 0)))) := by
      apply Tendsto.div tendsto_const_nhds _ (by positivity)
      exact tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_inv_atTop_zero)
    rw [show (1 + 2 * s) / ((1 + s) * (2 + 0)) = (1 + 2 * s) / (2 * (1 + s)) by ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with B hB
    change _ = B * (1 + 2 * s) / ((1 + 2 * B) * (1 + s))
    field_simp
    ring
  have hcont : Continuous (fun p : ℝ × ℝ => g p.1 p.2) := by
    unfold g
    fun_prop
  have hT := (hcont.tendsto _).comp ((hlim l hl).prodMk_nhds (hlim u hu))
  have hval : g ((1 + 2 * l) / (2 * (1 + l))) ((1 + 2 * u) / (2 * (1 + u))) = indepBound l u := by
    rw [indepBound_eq_radical hl hlu]
    have e1 (s : ℝ) (hs : 0 ≤ s) : 1 - (1 + 2 * s) / (2 * (1 + s)) = 1 / (2 * (1 + s)) := by
      field_simp
      ring
    simp only [g, e1 l hl, e1 u hu]
    rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_one]
    have hP := Real.sq_sqrt (show 0 ≤ 2 * (1 + l) by positivity)
    have hQ := Real.sq_sqrt (show 0 ≤ 2 * (1 + u) by positivity)
    have hP0 : 0 < √(2 * (1 + l)) := Real.sqrt_pos.2 (by positivity)
    have hQ0 : 0 < √(2 * (1 + u)) := Real.sqrt_pos.2 (by positivity)
    have hin : √(1 + 2 * u) / √(2 * (1 + u)) * (1 / √(2 * (1 + l))) -
        1 / √(2 * (1 + u)) * (√(1 + 2 * l) / √(2 * (1 + l))) =
        (√(1 + 2 * u) - √(1 + 2 * l)) / (√(2 * (1 + l)) * √(2 * (1 + u))) := by
      field_simp
    rw [hin, div_pow, mul_pow, hP, hQ]
    ring
  rw [← hval]
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B hB
  simp only [Function.comp, g, raiseBound_eq_sqrt hB hl hu]

/-- Proposition 10, the condition for gaps above `s*`. -/
theorem raiseSharp_condition {B l u : ℝ} (hB : 1 < B) (hl : sStar B ≤ l) (hlu : l < u) :
    (B + (1 + 4 * B) * l) * (1 + B + u) ≤ (1 + 2 * B) ^ 2 * l * (1 + u) := by
  have hB0 : 0 < B := by linarith
  have hs : sStar B * (2 * B) = 1 + B := by unfold sStar; field_simp
  have hs0 : 0 < sStar B := by unfold sStar; positivity
  have hl0 : 0 < l := hs0.trans_le hl
  have h4 : 1 ≤ 4 * B * l := by nlinarith
  have hfl : 0 ≤ 4 * B * l ^ 2 - 2 * l - (1 + B) := by
    have : 4 * B * l ^ 2 - 2 * l - (1 + B) = 2 * (l - sStar B) * (2 * B * l + B) := by
      linear_combination (2 * l + 1) * hs
    rw [this]
    have := sub_nonneg.mpr hl
    positivity
  nlinarith [mul_nonneg (mul_nonneg hB0.le (by linarith : 0 ≤ 4 * B * l - 1)) (sub_nonneg.mpr hlu.le),
    mul_nonneg hB0.le hfl]

end

end BetSizing
