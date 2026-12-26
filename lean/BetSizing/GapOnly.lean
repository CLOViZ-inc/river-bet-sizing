import BetSizing.TiesSharp

namespace BetSizing

noncomputable section

namespace TiesProof

/-- The menu-independent denominator uses the larger of the two mandatory terms. -/
theorem tiesBound_le_T {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {l u : ℝ}
    (hg : IsGap S l u) : tiesBound S l u ≤ T l u := by
  have hl := hg.nonneg hS
  have hu : 0 < u := hl.trans_lt hg.2.2.1
  have h := le_HS_right (l := l) (hg.mem_right hS) hu
  have h' := le_HS_sum S l u
  unfold tiesBound T
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  rcases le_total 1 (2 * l) with hmax | hmax
  · rw [max_eq_right hmax]; linarith
  · rw [max_eq_left hmax]; linarith

theorem tiesBound_first {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {u : ℝ}
    (hg : IsGap S 0 u) : tiesBound S 0 u = T 0 u := by
  have hu := hg.2.2.1
  have he : HS S 0 u = u + 1 / 2 := by
    apply le_antisymm _ (le_HS_right (hg.mem_right hS) hu)
    apply HS_le (by linarith)
    intro s _ hs
    unfold Hs
    rw [div_le_iff₀ (show 0 < 2 * (1 + 2 * s) by linarith)]
    simp only [zero_mul, zero_div, zero_add, sub_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hu.le]
  unfold tiesBound T
  rw [he]
  norm_num
  congr 1
  ring

/-- Rationalizing the difference of square roots yields the quadratic estimate. -/
theorem T_le_quadratic {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) :
    T l u ≤ (u - l) ^ 2 / 2 := by
  have hu : 0 ≤ u := hl.trans hlu.le
  let x := √(1 + 2 * l)
  let y := √(1 + 2 * u)
  have hx : 1 ≤ x := by simpa [x] using Real.sqrt_le_sqrt (show 1 ≤ 1 + 2 * l by linarith)
  have hy : 1 ≤ y := by simpa [y] using Real.sqrt_le_sqrt (show 1 ≤ 1 + 2 * u by linarith)
  have hxy : x ≤ y := by exact Real.sqrt_le_sqrt (by linarith)
  have hx2 : x ^ 2 = 1 + 2 * l := Real.sq_sqrt (by positivity)
  have hy2 : y ^ 2 = 1 + 2 * u := Real.sq_sqrt (by positivity)
  have hd : y - x ≤ u - l := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x + y - 2 by linarith)]
  unfold T
  calc
    (y - x) ^ 2 / (2 * (2 * u + max 1 (2 * l))) ≤ (y - x) ^ 2 / 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
      linarith [le_max_left 1 (2 * l)]
    _ ≤ (u - l) ^ 2 / 2 := by
      gcongr

theorem ratio_form {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) :
    1 / 2 * (1 - √((1 + 2 * l) / (1 + 2 * u))) ^ 2 =
      (√(1 + 2 * u) - √(1 + 2 * l)) ^ 2 / (2 * (1 + 2 * u)) := by
  have hu : 0 < u := hl.trans_lt hlu
  rw [Real.sqrt_div (by positivity)]
  have hy : (0 : ℝ) < √(1 + 2 * u) := by positivity
  have hy2 := Real.sq_sqrt (show 0 ≤ 1 + 2 * u by positivity)
  calc
    _ = (√(1 + 2 * u) - √(1 + 2 * l)) ^ 2 / (2 * √(1 + 2 * u) ^ 2) := by
      field_simp
    _ = _ := by rw [hy2]

theorem T_eq_ratio {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) (h : l ≤ 1 / 2) :
    T l u = 1 / 2 * (1 - √((1 + 2 * l) / (1 + 2 * u))) ^ 2 := by
  rw [ratio_form hl hlu, T, max_eq_left (by linarith)]
  congr 1
  ring

theorem T_lt_ratio {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) (h : 1 / 2 < l) :
    T l u < 1 / 2 * (1 - √((1 + 2 * l) / (1 + 2 * u))) ^ 2 := by
  have hu := hl.trans_lt hlu
  rw [ratio_form hl hlu, T, max_eq_right (by linarith)]
  apply div_lt_div_of_pos_left _ (by positivity) (by linarith)
  have hroot : √(1 + 2 * l) < √(1 + 2 * u) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  positivity

end TiesProof

/-- Theorem 5 implies the bound using only the gap endpoints. -/
theorem gapOnly_of_ties (hties : Statements.Ties) : Statements.GapOnly := by
  constructor
  · intro B S hS
    refine ⟨?_, fun u h => TiesProof.tiesBound_first hS h⟩
    intro r hr
    exact (hties B S hS).1.2 hr |>.trans
      (maxGap_le hS (fun l u hg => (TiesProof.tiesBound_le_T hS hg).trans (le_maxGap T hg)))
  · intro l u hl hlu
    exact ⟨TiesProof.T_le_quadratic hl hlu, TiesProof.T_eq_ratio hl hlu, TiesProof.T_lt_ratio hl hlu⟩

/-- The bound `T` that needs only the gap. -/
theorem gapOnly : Statements.GapOnly := gapOnly_of_ties ties

end
end BetSizing
