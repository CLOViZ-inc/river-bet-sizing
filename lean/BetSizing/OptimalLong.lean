import BetSizing.OptimalShort
import BetSizing.Geometric

/-! # Corollary 7, many sizes

For a gap `(l, u)` and `l ≤ v ≤ u`, `H_S(l,u)` is within `O(u - l)` of `H*(v)` from above for every menu, and from
below when every gap of the menu is short. The square root of the loss of the gap is
`∫_l^u dv / (2 √((1+2v) H_S(l,u)))`, so it is `(1 + O(width)) ∫_l^u cDensity`. Summing over the gaps gives the lower
bound for every menu; the menus that cut `c(B)` into equal parts attain it. -/

namespace BetSizing

open scoped BigOperators
open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace OptimalProof

open TiesProof

/-! ### `H_s` on the diagonal and `H*` -/

theorem Hs_diag_le {s v : ℝ} (hv : 0 ≤ v) (hvs : v ≤ s) : Hs s v v ≤ s + 1 / 2 := by
  rcases eq_or_lt_of_le (hv.trans hvs) with h | h
  · subst h
    have : v = 0 := le_antisymm hvs hv
    subst this
    norm_num [Hs]
  · rw [Hs_sub_form v v h]
    have := tau_denom_pos h
    have : 0 ≤ (s - v) * (s - v) / (s - s / (1 + s) / 2) := div_nonneg (mul_self_nonneg _) this.le
    linarith

theorem Hs_self_diag {v : ℝ} (hv : 0 ≤ v) : Hs v v v = v + 1 / 2 := by
  rcases eq_or_lt_of_le hv with h | h
  · subst h; norm_num [Hs]
  · exact Hs_at_right v h

theorem Hstar_bdd (B : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    BddAbove (insert (2 * v) ((fun s => Hs s v v) '' Icc v B)) := by
  refine ⟨max (2 * v) (B + 1 / 2), ?_⟩
  rintro _ (rfl | ⟨s, hs, rfl⟩)
  · exact le_max_left _ _
  · exact le_trans (by linarith [Hs_diag_le hv hs.1, hs.2]) (le_max_right _ _)

theorem two_le_Hstar (B : ℝ) {v : ℝ} (hv : 0 ≤ v) : 2 * v ≤ Hstar B v :=
  le_csSup (Hstar_bdd B hv) (mem_insert _ _)

theorem Hs_le_Hstar {B v s : ℝ} (hv : 0 ≤ v) (hs : s ∈ Icc v B) : Hs s v v ≤ Hstar B v :=
  le_csSup (Hstar_bdd B hv) (mem_insert_of_mem _ ⟨s, hs, rfl⟩)

theorem half_le_Hstar {B v : ℝ} (hv : 0 ≤ v) (hvB : v ≤ B) : v + 1 / 2 ≤ Hstar B v := by
  rw [← Hs_self_diag hv]
  exact Hs_le_Hstar hv ⟨le_rfl, hvB⟩

theorem Hstar_le {B v : ℝ} (hv : 0 ≤ v) (hvB : v ≤ B) : Hstar B v ≤ 2 * B + 1 / 2 := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨s, hs, rfl⟩)
  · linarith
  · linarith [Hs_diag_le hv hs.1, hs.2]

theorem Hstar_pos {B v : ℝ} (hv : 0 ≤ v) (hvB : v ≤ B) : 0 < Hstar B v := by
  linarith [half_le_Hstar hv hvB]

/-- On the diagonal `H_s(v,v)` increases with `v ≤ s`. -/
theorem Hs_diag_mono {s v v' : ℝ} (hv : 0 ≤ v) (hvv : v ≤ v') (hvs : v' ≤ s) : Hs s v v ≤ Hs s v' v' := by
  rcases eq_or_lt_of_le (hv.trans (hvv.trans hvs)) with h | h
  · have h1 : v' = 0 := by linarith
    have h2 : v = 0 := by linarith
    rw [h1, h2]
  · unfold Hs
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : v' * v' / s ≤ v * v / s + 2 * (v' - v) := by
      rw [div_add' _ _ _ h.ne', div_le_div_iff_of_pos_right h]
      nlinarith
    have h1 : 0 ≤ 1 + s := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this h1]

theorem Hstar_mono {B : ℝ} : MonotoneOn (Hstar B) (Icc 0 B) := by
  intro v hv v' hv' hvv
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨s, hs, rfl⟩)
  · linarith [two_le_Hstar B hv'.1]
  · rcases le_or_gt v' s with h | h
    · exact (Hs_diag_mono hv.1 hvv h).trans (Hs_le_Hstar hv'.1 ⟨h, hs.2⟩)
    · linarith [Hs_diag_le hv.1 hs.1, half_le_Hstar hv'.1 hv'.2]

/-! ### The density -/

theorem cDensity_pos {B v : ℝ} (hv : 0 ≤ v) (hvB : v ≤ B) : 0 < cDensity B v := by
  unfold cDensity
  have := Hstar_pos hv hvB
  positivity

/-- `cDensity ≥ 1 / (2 (1 + 2B))` on `[0, B]`. -/
theorem cDensity_ge {B v : ℝ} (hv : 0 ≤ v) (hvB : v ≤ B) : 1 / (2 * (1 + 2 * B)) ≤ cDensity B v := by
  unfold cDensity
  have h1 := Hstar_le hv hvB
  have h2 := Hstar_pos hv hvB
  have hle : √((1 + 2 * v) * Hstar B v) ≤ 1 + 2 * B := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have : 0 < √((1 + 2 * v) * Hstar B v) := Real.sqrt_pos.2 (by positivity)
  apply one_div_le_one_div_of_le (by linarith)
  linarith

theorem cDensity_anti {B : ℝ} : AntitoneOn (cDensity B) (Icc 0 B) := by
  intro v hv v' hv' hvv
  unfold cDensity
  have h1 := Hstar_mono hv hv' hvv
  have h2 := Hstar_pos hv.1 hv.2
  have h3 : 0 < (1 + 2 * v) * Hstar B v := mul_pos (by linarith [hv.1]) h2
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  · linarith [hv.1]

theorem cDensity_integrable {B a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ B) :
    IntervalIntegrable (cDensity B) volume a b := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact cDensity_anti.mono (Icc_subset_Icc ha hb)

/-! ### `H_s(l,u)` against the diagonal -/

theorem Hs_diff {s l u v : ℝ} (hs : 0 < s) :
    Hs s l u - Hs s v v = 2 * (1 + s) / (1 + 2 * s) * ((l + u - 2 * v) - (l * u - v ^ 2) / s) := by
  unfold Hs
  have : 1 + 2 * s ≠ 0 := by linarith
  field_simp
  ring

theorem Hs_near_diag {s l u v : ℝ} (hl : 0 ≤ l) (hlv : l ≤ v) (hvu : v ≤ u) (hus : u ≤ s) (hs : 0 < s) :
    |Hs s l u - Hs s v v| ≤ 4 * (u - l) := by
  rw [Hs_diff hs, abs_mul]
  have hF : |2 * (1 + s) / (1 + 2 * s)| ≤ 2 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hQ : |(l * u - v ^ 2) / s| ≤ u - l := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
    constructor <;> nlinarith
  have hP : |l + u - 2 * v| ≤ u - l := by rw [abs_le]; constructor <;> linarith
  have hX : |l + u - 2 * v - (l * u - v ^ 2) / s| ≤ 2 * (u - l) := by
    have := abs_sub (l + u - 2 * v) ((l * u - v ^ 2) / s)
    linarith
  calc _ ≤ 2 * (2 * (u - l)) := mul_le_mul hF hX (abs_nonneg _) (by norm_num)
    _ = _ := by ring

theorem Hs_split {s l u : ℝ} (hs : 0 < s) :
    Hs s l u = (1 + 4 * (1 + s) * (l + u)) / (2 * (1 + 2 * s)) - 2 * (1 + s) * (l * u) / (s * (1 + 2 * s)) := by
  unfold Hs
  have : 1 + 2 * s ≠ 0 := by linarith
  field_simp
  ring

/-- `H_s(l,u)` decreases in `s` at rate at most `1 + 2(l+u)`. -/
theorem Hs_lip_size {s s' l u : ℝ} (hs : 0 < s) (hss : s ≤ s') (hl : 0 ≤ l) (hu : 0 ≤ u) :
    Hs s l u ≤ Hs s' l u + (1 + 2 * (l + u)) * (s' - s) := by
  have hs' : 0 < s' := hs.trans_le hss
  rw [Hs_split hs, Hs_split hs']
  have ha : (1 + 4 * (1 + s) * (l + u)) / (2 * (1 + 2 * s)) - (1 + 4 * (1 + s') * (l + u)) / (2 * (1 + 2 * s'))
      = (s' - s) * (4 + 8 * (l + u)) / ((2 + 4 * s) * (2 + 4 * s')) := by
    field_simp
    ring
  have ha' : (s' - s) * (4 + 8 * (l + u)) / ((2 + 4 * s) * (2 + 4 * s')) ≤ (1 + 2 * (l + u)) * (s' - s) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 0 ≤ (s' - s) * (4 + 8 * (l + u)) := mul_nonneg (by linarith) (by positivity)
    nlinarith [mul_nonneg h1 (show 0 ≤ (2 + 4 * s) * (2 + 4 * s') - 4 by nlinarith [mul_pos hs hs'])]
  have hb : 2 * (1 + s') * (l * u) / (s' * (1 + 2 * s')) ≤ 2 * (1 + s) * (l * u) / (s * (1 + 2 * s)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hq : 0 ≤ l * u := mul_nonneg hl hu
    have : (1 + s') * (s * (1 + 2 * s)) ≤ (1 + s) * (s' * (1 + 2 * s')) := by
      have e : (1 + s) * (s' * (1 + 2 * s')) - (1 + s') * (s * (1 + 2 * s))
          = (s' - s) * (1 + 2 * (s + s') + 2 * s * s') := by ring
      have : 0 ≤ (s' - s) * (1 + 2 * (s + s') + 2 * s * s') :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * (l * u) by positivity)]
  linarith

/-! ### `H_S` against `H*` -/

theorem HS_le_Hstar {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {l u v : ℝ} (hg : IsGap S l u)
    (hlv : l ≤ v) (hvu : v ≤ u) : HS S l u ≤ Hstar B v + 4 * (u - l) := by
  have hl := hg.nonneg hS
  apply HS_le
  · linarith [two_le_Hstar B (hl.trans hlv)]
  · intro s hs hus
    have hs0 := hS.2 s hs
    have := Hs_near_diag hl hlv hvu hus hs0.1
    have := Hs_le_Hstar (B := B) (hl.trans hlv) ⟨hvu.trans hus, hs0.2⟩
    rw [abs_le] at *
    linarith

/-- A size in `(0, B]` has a menu size at most `δ` above it when every gap is at most `δ` wide. -/
theorem near_size {B δ : ℝ} {S : Finset ℝ} (hS : Menu B S) (hδ : ∀ l u, IsGap S l u → u - l ≤ δ)
    {s : ℝ} (hs : 0 < s) (hsB : s ≤ B) (hδ0 : 0 ≤ δ) : ∃ s' ∈ S, s ≤ s' ∧ s' ≤ s + δ := by
  by_cases h : s ∈ S
  · exact ⟨s, h, le_rfl, by linarith⟩
  · obtain ⟨l, u, hg, -, hls, hsu, huS, -⟩ := exists_gap hS hs hsB h
    have := hδ l u hg
    exact ⟨u, huS, hsu.le, by linarith⟩

theorem Hstar_le_HS {B δ : ℝ} {S : Finset ℝ} (hS : Menu B S) (hδ : ∀ l u, IsGap S l u → u - l ≤ δ)
    {l u v : ℝ} (hg : IsGap S l u) (hlv : l ≤ v) (hvu : v ≤ u) :
    Hstar B v ≤ HS S l u + (4 * B + 5) * δ := by
  have hl := hg.nonneg hS
  have hu0 : 0 < u := hl.trans_lt hg.2.2.1
  have huS := hg.mem_right hS
  have huB := (hS.2 u huS).2
  have hB : 0 < B := hu0.trans_le huB
  have hw := hδ l u hg
  have hδ0 : 0 ≤ δ := by linarith [hg.2.2.1]
  have hsum := le_HS_sum S l u
  have hright := le_HS_right (l := l) huS hu0
  have hLδ : δ ≤ (4 * B + 5) * δ := by nlinarith
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨s, hs, rfl⟩)
  · linarith
  · rcases le_or_gt s u with h | h
    · linarith [Hs_diag_le (hl.trans hlv) hs.1]
    · have hs0 : 0 < s := hu0.trans h
      obtain ⟨s', hs'S, hss, hs'δ⟩ := near_size hS hδ hs0 hs.2 hδ0
      have h1 := Hs_near_diag hl hlv hvu h.le hs0
      have h2 := Hs_lip_size hs0 hss hl hu0.le
      have h3 := le_HS_size (l := l) hs'S (h.le.trans hss)
      have h4 : (1 + 2 * (l + u)) * (s' - s) ≤ (1 + 4 * B) * δ := by
        have : l + u ≤ 2 * B := by linarith [hg.2.2.1]
        apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      rw [abs_le] at h1
      nlinarith

/-! ### The loss of a gap as an integral -/

/-- The integrand `1 / (2 √(1+2v) √X)` of the square root of a gap loss. -/
def gapDensity (X v : ℝ) : ℝ := 1 / (2 * √(1 + 2 * v) * √X)

theorem gapDensity_cont {X l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hX : 0 < X) :
    ContinuousOn (gapDensity X) (uIcc l u) := by
  unfold gapDensity
  refine continuousOn_const.div (g := fun v => 2 * √(1 + 2 * v) * √X) (by fun_prop) ?_
  intro v hv
  rw [uIcc_of_le hlu] at hv
  have : 0 < √(1 + 2 * v) := Real.sqrt_pos.2 (by linarith [hv.1])
  have : 0 < √X := Real.sqrt_pos.2 hX
  exact (by positivity : (0:ℝ) < 2 * √(1 + 2 * v) * √X).ne'

theorem gapDensity_integral {X l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hX : 0 < X) :
    ∫ v in l..u, gapDensity X v = (√(1 + 2 * u) - √(1 + 2 * l)) / (2 * √X) := by
  have hX' : 0 < √X := Real.sqrt_pos.2 hX
  rw [integral_eq_sub_of_hasDerivAt (f := fun v => √(1 + 2 * v) / (2 * √X))]
  · ring
  · intro v hv
    rw [uIcc_of_le hlu] at hv
    have hv0 : 0 < 1 + 2 * v := by linarith [hv.1]
    have h1 : HasDerivAt (fun v : ℝ => 1 + 2 * v) 2 v := by
      simpa using ((hasDerivAt_id v).const_mul 2).const_add 1
    have h2 := ((Real.hasDerivAt_sqrt hv0.ne').comp v h1).div_const (2 * √X)
    refine h2.congr_deriv ?_
    have : 0 < √(1 + 2 * v) := Real.sqrt_pos.2 hv0
    unfold gapDensity
    field_simp
  · exact (gapDensity_cont hl hlu hX).intervalIntegrable

theorem HS_pos {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {l u : ℝ} (hg : IsGap S l u) : 0 < HS S l u := by
  have hu0 : 0 < u := (hg.nonneg hS).trans_lt hg.2.2.1
  linarith [le_HS_right (l := l) (hg.mem_right hS) hu0]

theorem tb_eq_sq {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {l u : ℝ} (hg : IsGap S l u) :
    tiesBound S l u = (∫ v in l..u, gapDensity (HS S l u) v) ^ 2 := by
  have hX := HS_pos hS hg
  rw [gapDensity_integral (hg.nonneg hS) hg.2.2.1.le hX, tiesBound, div_pow, mul_pow,
    Real.sq_sqrt hX.le]
  ring

theorem pt_lower {w H X η : ℝ} (hw : 0 < w) (hH : 1 / 2 ≤ H) (hX : 0 < X) (hXH : X ≤ H + η) (hη : 0 ≤ η) :
    (1 - 2 * η) * (1 / (2 * √(w * H))) ≤ 1 / (2 * √w * √X) := by
  have hw' : 0 < √w := Real.sqrt_pos.2 hw
  have hX' : 0 < √X := Real.sqrt_pos.2 hX
  have hH' : 0 < √H := Real.sqrt_pos.2 (by linarith)
  rcases le_or_gt (1 - 2 * η) 0 with h | h
  · have : 0 ≤ 1 / (2 * √(w * H)) := by positivity
    have : 0 ≤ 1 / (2 * √w * √X) := by positivity
    nlinarith
  · have key : (1 - 2 * η) * √X ≤ √H := by
      have hsq : ((1 - 2 * η) * √X) ^ 2 ≤ H := by
        rw [mul_pow, Real.sq_sqrt hX.le]
        nlinarith [mul_le_mul_of_nonneg_left hXH (show 0 ≤ (1 - 2 * η) by linarith),
          mul_le_mul_of_nonneg_left (show 1 - 2 * η ≤ 1 by linarith) hX.le]
      calc _ ≤ |(1 - 2 * η) * √X| := le_abs_self _
        _ ≤ √H := Real.abs_le_sqrt hsq
    rw [Real.sqrt_mul hw.le, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left key (show 0 ≤ 2 * √w by positivity)]

theorem pt_upper {w H X η : ℝ} (hw : 0 < w) (hH : 0 < H) (hX : 1 / 2 ≤ X) (hXH : H ≤ X + η) (hη : 0 ≤ η) :
    1 / (2 * √w * √X) ≤ (1 + 2 * η) * (1 / (2 * √(w * H))) := by
  have hw' : 0 < √w := Real.sqrt_pos.2 hw
  have hX' : 0 < √X := Real.sqrt_pos.2 (by linarith)
  have hH' : 0 < √H := Real.sqrt_pos.2 hH
  have key : √H ≤ (1 + 2 * η) * √X := by
    have hsq : H ≤ ((1 + 2 * η) * √X) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [mul_nonneg hη (show 0 ≤ X - 1 / 2 by linarith), sq_nonneg η]
    calc √H ≤ √(((1 + 2 * η) * √X) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = _ := Real.sqrt_sq (by positivity)
  rw [Real.sqrt_mul hw.le, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left key (show 0 ≤ 2 * √w by positivity)]

theorem gap_lower {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {l u : ℝ} (hg : IsGap S l u) :
    (1 - 8 * (u - l)) * ∫ v in l..u, cDensity B v ≤ ∫ v in l..u, gapDensity (HS S l u) v := by
  have hl := hg.nonneg hS
  have hlu := hg.2.2.1
  have huB := (hS.2 u (hg.mem_right hS)).2
  have hX := HS_pos hS hg
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hlu.le
  · exact (cDensity_integrable hl hlu.le huB).const_mul _
  · exact (gapDensity_cont hl hlu.le hX).intervalIntegrable
  · intro v hv
    have hv0 : 0 ≤ v := hl.trans hv.1
    have h := pt_lower (w := 1 + 2 * v) (by linarith) (by linarith [half_le_Hstar (B := B) hv0 (hv.2.trans huB)])
      hX (HS_le_Hstar hS hg hv.1 hv.2) (by linarith)
    unfold cDensity gapDensity
    convert h using 2 <;> ring

theorem gap_upper {B δ : ℝ} {S : Finset ℝ} (hS : Menu B S) (hδ : ∀ l u, IsGap S l u → u - l ≤ δ)
    {l u : ℝ} (hg : IsGap S l u) :
    ∫ v in l..u, gapDensity (HS S l u) v ≤ (1 + 2 * ((4 * B + 5) * δ)) * ∫ v in l..u, cDensity B v := by
  have hl := hg.nonneg hS
  have hlu := hg.2.2.1
  have hu0 : 0 < u := hl.trans_lt hlu
  have huB := (hS.2 u (hg.mem_right hS)).2
  have hB : 0 < B := hu0.trans_le huB
  have hX := HS_pos hS hg
  have hX2 : 1 / 2 ≤ HS S l u := by linarith [le_HS_right (l := l) (hg.mem_right hS) hu0]
  have hδ0 : 0 ≤ δ := by linarith [hδ l u hg]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hlu.le
  · exact (gapDensity_cont hl hlu.le hX).intervalIntegrable
  · exact (cDensity_integrable hl hlu.le huB).const_mul _
  · intro v hv
    have hv0 : 0 ≤ v := hl.trans hv.1
    have h := pt_upper (w := 1 + 2 * v) (by linarith) (Hstar_pos (B := B) hv0 (hv.2.trans huB)) hX2
      (Hstar_le_HS hS hδ hg hv.1 hv.2) (by positivity)
    unfold cDensity gapDensity
    convert h using 2 <;> ring

theorem gap_big {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {l u : ℝ} (hg : IsGap S l u) :
    (u - l) / (2 * (1 + 2 * B)) ≤ ∫ v in l..u, gapDensity (HS S l u) v := by
  have hl := hg.nonneg hS
  have hlu := hg.2.2.1
  have huB := (hS.2 u (hg.mem_right hS)).2
  have hX := HS_pos hS hg
  have hXle : HS S l u ≤ 1 + 2 * B := by linarith [HS_le_sum (S := S) hl hlu]
  have hc : ∫ v in l..u, (1 / (2 * (1 + 2 * B))) = (u - l) / (2 * (1 + 2 * B)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← hc]
  apply intervalIntegral.integral_mono_on hlu.le intervalIntegrable_const
    (gapDensity_cont hl hlu.le hX).intervalIntegrable
  intro v hv
  unfold gapDensity
  have hv0 : 0 ≤ v := hl.trans hv.1
  have h1 : √(1 + 2 * v) ≤ √(1 + 2 * B) := Real.sqrt_le_sqrt (by linarith [hv.2])
  have h2 : √(HS S l u) ≤ √(1 + 2 * B) := Real.sqrt_le_sqrt hXle
  have h3 : √(1 + 2 * B) * √(1 + 2 * B) = 1 + 2 * B := Real.mul_self_sqrt (by linarith)
  have h4 : 0 < √(1 + 2 * v) := Real.sqrt_pos.2 (by linarith)
  have h5 : 0 < √(HS S l u) := Real.sqrt_pos.2 hX
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_le_mul h1 h2 h5.le (Real.sqrt_nonneg _)]

/-! ### Summing over the gaps -/

theorem top_insert {a : ℝ} {s : Finset ℝ} (ha0 : 0 < a) (ha : ∀ x ∈ s, x < a) :
    (insert 0 (insert a s)).max' (Finset.insert_nonempty _ _) = a := by
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [Finset.mem_insert] at hy
    rcases hy with rfl | rfl | hy
    · exact ha0.le
    · exact le_rfl
    · exact (ha y hy).le
  · exact Finset.le_max' _ _ (by simp)

/-- If every gap of `S` carries at most `M`, then `[0, max S]` carries at most `|S| M`. -/
theorem cover {B M : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → b ≤ B → IntervalIntegrable f volume a b) (S : Finset ℝ) :
    (∀ x ∈ S, 0 < x ∧ x ≤ B) → (∀ l u, IsGap S l u → ∫ v in l..u, f v ≤ M) →
      ∫ v in (0 : ℝ)..((insert 0 S).max' (Finset.insert_nonempty _ _)), f v ≤ S.card * M := by
  classical
  induction S using Finset.induction_on_max with
  | empty => intro _ _; simp
  | insert a s ha ih =>
    intro hS hgap
    have ha0 : 0 < a := (hS a (by simp)).1
    have haB : a ≤ B := (hS a (by simp)).2
    rw [top_insert ha0 ha]
    set m := (insert 0 s).max' (Finset.insert_nonempty _ _) with hm
    have hm_mem : m ∈ insert 0 s := Finset.max'_mem _ _
    have hm0 : 0 ≤ m := Finset.le_max' _ _ (by simp)
    have hma : m < a := by
      rcases Finset.mem_insert.1 hm_mem with h | h
      · rw [h]; exact ha0
      · exact ha m h
    have hgap_s : ∀ l u, IsGap s l u → ∫ v in l..u, f v ≤ M := by
      intro l u ⟨hl, hu, hlu, hb⟩
      apply hgap
      refine ⟨?_, ?_, hlu, ?_⟩
      · rcases Finset.mem_insert.1 hl with h | h
        · rw [h]; simp
        · simp [h]
      · rcases Finset.mem_insert.1 hu with h | h
        · rw [h]; simp
        · simp [h]
      · intro t ht
        simp only [Finset.mem_insert] at ht
        rcases ht with rfl | rfl | ht
        · exact hb 0 (by simp)
        · right
          rcases Finset.mem_insert.1 hu with h | h
          · rw [h]; exact ha0.le
          · exact (ha u h).le
        · exact hb t (by simp [ht])
    have hlast : IsGap (insert a s) m a := by
      refine ⟨?_, by simp, hma, ?_⟩
      · rcases Finset.mem_insert.1 hm_mem with h | h
        · rw [h]; simp
        · simp [h]
      · intro t ht
        simp only [Finset.mem_insert] at ht
        rcases ht with rfl | rfl | ht
        · left; exact hm0
        · right; exact le_rfl
        · left; exact Finset.le_max' _ _ (by simp [ht])
    have h1 := ih (fun x hx => hS x (by simp [hx])) hgap_s
    have h2 := hgap m a hlast
    have hnot : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.card_insert_of_notMem hnot, ← integral_add_adjacent_intervals
      (hf 0 m le_rfl hm0 (hma.le.trans haB)) (hf m a hm0 hma.le haB)]
    push_cast
    linarith

theorem menu_top {B : ℝ} {S : Finset ℝ} (hS : Menu B S) (hB : 0 < B) :
    (insert 0 S).max' (Finset.insert_nonempty _ _) = B := by
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]; exact hB.le
    · exact (hS.2 y h).2
  · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem hS.1)

theorem cConst_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ cConst B :=
  intervalIntegral.integral_nonneg hB fun v hv => (cDensity_pos hv.1 hv.2).le

theorem worst_nonneg {B : ℝ} {S : Finset ℝ} (hS : Menu B S) : 0 ≤ worstTies B S := by
  rw [worstTies_eq hS]
  obtain ⟨l, u, hg, he⟩ := exists_maxGap hS (tiesBound S)
  rw [he, tb_eq_sq hS hg]
  positivity

theorem sqrt_tb {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {l u : ℝ} (hg : IsGap S l u) :
    ∫ v in l..u, gapDensity (HS S l u) v ≤ √(worstTies B S) := by
  have hle : tiesBound S l u ≤ worstTies B S := by rw [worstTies_eq hS]; exact le_maxGap _ hg
  rw [tb_eq_sq hS hg] at hle
  calc _ ≤ |∫ v in l..u, gapDensity (HS S l u) v| := le_abs_self _
    _ ≤ _ := Real.abs_le_sqrt hle

/-- The lower bound for every menu. -/
theorem menu_lower {B : ℝ} (hB : 0 < B) {S : Finset ℝ} (hS : Menu B S) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : 8 * δ < 1) :
    min ((1 - 8 * δ) ^ 2 * cConst B ^ 2) ((S.card : ℝ) ^ 2 * (δ / (2 * (1 + 2 * B))) ^ 2) ≤
      (S.card : ℝ) ^ 2 * worstTies B S := by
  have hW := worst_nonneg hS
  by_cases hbig : ∃ l u, IsGap S l u ∧ δ < u - l
  · obtain ⟨l, u, hg, hw⟩ := hbig
    apply min_le_of_right_le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 := gap_big hS hg
    have h2 := sqrt_tb hS hg
    have h3 : δ / (2 * (1 + 2 * B)) ≤ √(worstTies B S) := by
      refine le_trans ?_ (h1.trans h2)
      exact div_le_div_of_nonneg_right hw.le (by positivity)
    calc _ ≤ √(worstTies B S) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = _ := Real.sq_sqrt hW
  · push Not at hbig
    apply min_le_of_left_le
    have hgap : ∀ l u, IsGap S l u → ∫ v in l..u, cDensity B v ≤ √(worstTies B S) / (1 - 8 * δ) := by
      intro l u hg
      have hw := hbig l u hg
      have hl := hg.nonneg hS
      have huB := (hS.2 u (hg.mem_right hS)).2
      have hI : 0 ≤ ∫ v in l..u, cDensity B v :=
        intervalIntegral.integral_nonneg hg.2.2.1.le fun v hv => (cDensity_pos (hl.trans hv.1) (hv.2.trans huB)).le
      have := gap_lower hS hg
      have := sqrt_tb hS hg
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hc := cover (f := cDensity B) (fun a b ha hab hb => cDensity_integrable ha hab hb) S hS.2 hgap
    rw [menu_top hS hB] at hc
    change cConst B ≤ _ at hc
    have hk : (1 - 8 * δ) * cConst B ≤ S.card * √(worstTies B S) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)] at hc
      linarith
    have hc0 := cConst_nonneg hB.le
    calc (1 - 8 * δ) ^ 2 * cConst B ^ 2 = ((1 - 8 * δ) * cConst B) ^ 2 := by ring
      _ ≤ ((S.card : ℝ) * √(worstTies B S)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hc0) hk 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hW]

/-! ### The menus that cut `c(B)` into equal parts -/

/-- The primitive of the density. -/
def cPrim (B t : ℝ) : ℝ := ∫ v in (0 : ℝ)..t, cDensity B v

theorem cPrim_sub {B a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ B) :
    cPrim B b - cPrim B a = ∫ v in a..b, cDensity B v :=
  integral_interval_sub_left (cDensity_integrable le_rfl (ha.trans hab) hb)
    (cDensity_integrable le_rfl ha (hab.trans hb))

theorem cPrim_grow {B a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ B) :
    (b - a) / (2 * (1 + 2 * B)) ≤ cPrim B b - cPrim B a := by
  rw [cPrim_sub ha hab hb]
  have hc : ∫ v in a..b, (1 / (2 * (1 + 2 * B))) = (b - a) / (2 * (1 + 2 * B)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← hc]
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const (cDensity_integrable ha hab hb)
    fun v hv => cDensity_ge (ha.trans hv.1) (hv.2.trans hb)

theorem cPrim_zero (B : ℝ) : cPrim B 0 = 0 := intervalIntegral.integral_same

theorem cPrim_B (B : ℝ) : cPrim B B = cConst B := rfl

theorem cConst_pos {B : ℝ} (hB : 0 < B) : 0 < cConst B := by
  have := cPrim_grow le_rfl hB.le le_rfl
  rw [cPrim_zero, cPrim_B] at this
  have : 0 < (B - 0) / (2 * (1 + 2 * B)) := by apply div_pos <;> linarith
  linarith

theorem cPrim_cont {B : ℝ} (hB : 0 ≤ B) : ContinuousOn (cPrim B) (Icc 0 B) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := B)
    (f := cDensity B) (by rw [uIcc_of_le hB]; exact cDensity_anti.integrableOn_isCompact isCompact_Icc)
  rw [uIcc_of_le hB] at h
  exact h

theorem cPrim_lt {B a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ B) : cPrim B a < cPrim B b := by
  have := cPrim_grow ha hab.le hb
  have : 0 < (b - a) / (2 * (1 + 2 * B)) := by apply div_pos <;> linarith
  linarith

theorem exists_quantiles {B : ℝ} (hB : 0 < B) : ∃ s : ℕ → ℕ → ℝ, ∀ k i, i ≤ k → 1 ≤ k →
    0 ≤ s k i ∧ s k i ≤ B ∧ ∫ v in (0 : ℝ)..s k i, cDensity B v = i * cConst B / k := by
  have h : ∀ k i : ℕ, ∃ t : ℝ, i ≤ k → 1 ≤ k →
      0 ≤ t ∧ t ≤ B ∧ ∫ v in (0 : ℝ)..t, cDensity B v = i * cConst B / k := by
    intro k i
    by_cases hik : i ≤ k ∧ 1 ≤ k
    · have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hi : (i : ℝ) ≤ k := by exact_mod_cast hik.1
      have hc := cConst_pos hB
      have hmem : (i : ℝ) * cConst B / k ∈ Icc (cPrim B 0) (cPrim B B) := by
        rw [cPrim_zero, cPrim_B]
        constructor
        · positivity
        · rw [div_le_iff₀ hk]; nlinarith
      obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hB.le (cPrim_cont hB.le) hmem
      exact ⟨t, fun _ _ => ⟨ht.1, ht.2, hte⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hik⟩
  choose s hs using h
  exact ⟨s, hs⟩

/-- The extension past `k` used to read off the gaps. -/
def extend (B : ℝ) (k : ℕ) (t : ℕ → ℝ) (i : ℕ) : ℝ := if i ≤ k then t i else B + ((i : ℝ) - k)

theorem quantile_props {B : ℝ} (hB : 0 < B) {s : ℕ → ℕ → ℝ}
    (hs : ∀ k i, i ≤ k → 1 ≤ k → 0 ≤ s k i ∧ s k i ≤ B ∧ ∫ v in (0 : ℝ)..s k i, cDensity B v = i * cConst B / k)
    {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (s k) (Icc 0 k) ∧ s k 0 = 0 ∧ s k k = B := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc := cConst_pos hB
  have hF : ∀ i, i ≤ k → cPrim B (s k i) = i * cConst B / k := fun i hi => (hs k i hi hk).2.2
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj hij
    by_contra hle
    push Not at hle
    have h1 := hs k i hi.2 hk
    have h2 := hs k j hj.2 hk
    have hmono : cPrim B (s k j) ≤ cPrim B (s k i) := by
      rcases eq_or_lt_of_le hle with h | h
      · rw [h]
      · exact (cPrim_lt h2.1 h h1.2.1).le
    rw [hF i hi.2, hF j hj.2] at hmono
    have : (i : ℝ) < j := by exact_mod_cast hij
    have : (i : ℝ) * cConst B / k < j * cConst B / k := by
      apply div_lt_div_of_pos_right _ hk'
      nlinarith
    linarith
  · have h0 := hs k 0 (Nat.zero_le _) hk
    by_contra hne
    have hpos : 0 < s k 0 := lt_of_le_of_ne h0.1 (Ne.symm hne)
    have := cPrim_lt le_rfl hpos h0.2.1
    rw [cPrim_zero, hF 0 (Nat.zero_le _)] at this
    simp at this
  · have hkk := hs k k le_rfl hk
    by_contra hne
    have hlt : s k k < B := lt_of_le_of_ne hkk.2.1 hne
    have := cPrim_lt hkk.1 hlt le_rfl
    rw [hF k le_rfl, cPrim_B] at this
    field_simp at this
    linarith

theorem extend_strictMono {B : ℝ} {k : ℕ} {t : ℕ → ℝ} (ht : StrictMonoOn t (Icc 0 k)) (htk : t k = B) :
    StrictMono (extend B k t) := by
  have hle : ∀ i, i ≤ k → t i ≤ B := fun i hi => htk ▸ ht.monotoneOn ⟨Nat.zero_le _, hi⟩ ⟨Nat.zero_le _, le_rfl⟩ hi
  intro i j hij
  unfold extend
  by_cases hj : j ≤ k
  · rw [if_pos (hij.le.trans hj), if_pos hj]
    exact ht ⟨Nat.zero_le _, hij.le.trans hj⟩ ⟨Nat.zero_le _, hj⟩ hij
  · rw [if_neg hj]
    have hj' : (k : ℝ) < j := by exact_mod_cast (lt_of_not_ge hj)
    by_cases hi : i ≤ k
    · rw [if_pos hi]; linarith [hle i hi]
    · rw [if_neg hi]
      have : (i : ℝ) < j := by exact_mod_cast hij
      linarith

/-- The upper bound for the menus that cut `c(B)` into `k` equal parts. -/
theorem quantile_upper {B : ℝ} (hB : 0 < B) {s : ℕ → ℕ → ℝ}
    (hs : ∀ k i, i ≤ k → 1 ≤ k → 0 ≤ s k i ∧ s k i ≤ B ∧ ∫ v in (0 : ℝ)..s k i, cDensity B v = i * cConst B / k)
    {k : ℕ} (hk : 1 ≤ k) :
    Menu B ((Finset.Icc 1 k).image (s k)) ∧ ((Finset.Icc 1 k).image (s k)).card = k ∧
      (k : ℝ) ^ 2 * worstTies B ((Finset.Icc 1 k).image (s k)) ≤
        ((1 + 2 * ((4 * B + 5) * (2 * (1 + 2 * B) * cConst B / k))) * cConst B) ^ 2 := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc := cConst_pos hB
  obtain ⟨hm, h0, hkB⟩ := quantile_props hB hs hk
  obtain ⟨hS, hcard⟩ := indexed_menu hk hm h0 hkB
  refine ⟨hS, hcard, ?_⟩
  set S := (Finset.Icc 1 k).image (s k)
  have hext : S = (Finset.Icc 1 k).image (extend B k (s k)) := by
    apply Finset.image_congr
    intro i hi
    simp only [extend, if_pos (Finset.mem_Icc.1 (Finset.mem_coe.1 hi)).2]
  have hsm := extend_strictMono hm hkB
  have he0 : extend B k (s k) 0 = 0 := by simp [extend, h0]
  -- every gap is `(s k i, s k (i+1))`, carries `c / k` and is at most `δ` wide
  set δ := 2 * (1 + 2 * B) * cConst B / k
  have hgapI : ∀ l u, IsGap S l u → ∫ v in l..u, cDensity B v = cConst B / k ∧ u - l ≤ δ := by
    intro l u hg
    rw [hext] at hg
    obtain ⟨i, hi, rfl, rfl⟩ := (indexed_gaps hsm he0).1 hg
    simp only [extend, if_pos hi.le, if_pos (show i + 1 ≤ k by omega)]
    have h1 := hs k i hi.le hk
    have h2 := hs k (i + 1) (by omega) hk
    have hlt : s k i < s k (i + 1) := hm ⟨Nat.zero_le _, hi.le⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)
    have hI : ∫ v in s k i..s k (i + 1), cDensity B v = cConst B / k := by
      rw [← cPrim_sub h1.1 hlt.le h2.2.1]
      unfold cPrim
      rw [h1.2.2, h2.2.2]
      push_cast
      field_simp
      ring
    refine ⟨hI, ?_⟩
    have := cPrim_grow h1.1 hlt.le h2.2.1
    rw [cPrim_sub h1.1 hlt.le h2.2.1, hI, div_le_div_iff₀ (by positivity) hk'] at this
    show s k (i + 1) - s k i ≤ 2 * (1 + 2 * B) * cConst B / k
    rw [le_div_iff₀ hk']
    linarith
  have hδ : ∀ l u, IsGap S l u → u - l ≤ δ := fun l u hg => (hgapI l u hg).2
  have hW : worstTies B S ≤ ((1 + 2 * ((4 * B + 5) * δ)) * (cConst B / k)) ^ 2 := by
    rw [worstTies_eq hS]
    apply maxGap_le hS
    intro l u hg
    rw [tb_eq_sq hS hg]
    have hup := gap_upper hS hδ hg
    rw [(hgapI l u hg).1] at hup
    have hnn : 0 ≤ ∫ v in l..u, gapDensity (HS S l u) v := by
      have := gap_big hS hg
      have : 0 ≤ (u - l) / (2 * (1 + 2 * B)) := by apply div_nonneg <;> linarith [hg.2.2.1]
      linarith
    exact pow_le_pow_left₀ hnn hup 2
  calc (k : ℝ) ^ 2 * worstTies B S ≤ (k : ℝ) ^ 2 * ((1 + 2 * ((4 * B + 5) * δ)) * (cConst B / k)) ^ 2 :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := by field_simp

/-- Eventually every menu of `k` sizes has `k² W > a`, for each `a < c(B)²`. -/
theorem lower_eventually {B : ℝ} (hB : 0 < B) {a : ℝ} (ha : a < cConst B ^ 2) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ S, Menu B S → S.card = k → a < (k : ℝ) ^ 2 * worstTies B S := by
  by_cases ha0 : a < 0
  · refine ⟨0, fun k _ S hS _ => ?_⟩
    have := worst_nonneg hS
    have : 0 ≤ (k : ℝ) ^ 2 * worstTies B S := by positivity
    linarith
  push Not at ha0
  set c2 := cConst B ^ 2
  have hc2 : 0 < c2 := by linarith
  set δ := min (1 / 16) ((c2 - a) / (32 * c2))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hδ1 : δ ≤ 1 / 16 := min_le_left _ _
  have hδ2 : δ ≤ (c2 - a) / (32 * c2) := min_le_right _ _
  have hmain : a < (1 - 8 * δ) ^ 2 * c2 := by
    have : 16 * δ * c2 ≤ (c2 - a) / 2 := by
      rw [le_div_iff₀ (by positivity) ] at hδ2
      nlinarith
    nlinarith [sq_nonneg (8 * δ)]
  set q := (δ / (2 * (1 + 2 * B))) ^ 2
  have hq : 0 < q := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (a / q)
  refine ⟨K + 1, fun k hk S hS hc => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkK : (K : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have h := menu_lower hB hS hδ0 (by linarith)
  rw [hc] at h
  refine lt_of_lt_of_le (lt_min hmain ?_) h
  have : a < K * q := by rwa [div_lt_iff₀ hq] at hK
  have : (k : ℝ) * q ≤ (k : ℝ) ^ 2 * q :=
    mul_le_mul_of_nonneg_right (by nlinarith) hq.le
  nlinarith [mul_le_mul_of_nonneg_right hkK hq.le]

/-! ### Comparison with geometric growth -/

theorem Hstar_mid {B v : ℝ} (hB : 0 < B) (hv1 : B / 4 ≤ v) (hv2 : v ≤ B / 2) :
    v + 1 / 2 + B / 32 ≤ Hstar B v := by
  have hv0 : 0 ≤ v := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s, s = v + B / 16 := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; positivity
  have h := Hs_le_Hstar (B := B) hv0 (show s ∈ Icc v B from ⟨by linarith, by linarith⟩)
  rw [Hs_sub_form v v hs] at h
  have hτ : s / 2 ≤ s - s / (1 + s) / 2 := by
    have : s / (1 + s) ≤ s := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    linarith
  have hτ0 : B / 8 ≤ s - s / (1 + s) / 2 := by linarith [hsdef]
  have hq : (s - v) * (s - v) / (s - s / (1 + s) / 2) ≤ B / 32 := by
    rw [div_le_iff₀ (by linarith)]
    have : (s - v) * (s - v) = B ^ 2 / 256 := by rw [hsdef]; ring
    rw [this]
    nlinarith
  linarith [hsdef]

/-- `√2 / (2 (1+2v))`, the density for `H = v + 1/2`. -/
def geoDensity (v : ℝ) : ℝ := √2 / (2 * (1 + 2 * v))

theorem cDensity_le_geo {B v : ℝ} (hv : 0 ≤ v) (hvB : v ≤ B) : cDensity B v ≤ geoDensity v := by
  have hH := half_le_Hstar hv hvB
  have hw : 0 < 1 + 2 * v := by linarith
  have hH0 : 0 < Hstar B v := by linarith
  unfold cDensity geoDensity
  have hs : 1 + 2 * v ≤ √2 * √((1 + 2 * v) * Hstar B v) := by
    rw [← Real.sqrt_mul (by norm_num), Real.le_sqrt hw.le (by positivity)]
    nlinarith
  have : 0 < √((1 + 2 * v) * Hstar B v) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The density with `H = v + 1/2 + B/32`. -/
def midDensity (B v : ℝ) : ℝ := 1 / (2 * √((1 + 2 * v) * (v + 1 / 2 + B / 32)))

theorem cDensity_le_mid {B v : ℝ} (hB : 0 < B) (hv1 : B / 4 ≤ v) (hv2 : v ≤ B / 2) :
    cDensity B v ≤ midDensity B v := by
  have h := Hstar_mid hB hv1 hv2
  have hw : 0 < 1 + 2 * v := by linarith
  have : 0 < √((1 + 2 * v) * (v + 1 / 2 + B / 32)) := Real.sqrt_pos.2 (by nlinarith)
  unfold cDensity midDensity
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem mid_lt_geo {B v : ℝ} (hB : 0 < B) (hv : 0 ≤ v) : midDensity B v < geoDensity v := by
  have hw : 0 < 1 + 2 * v := by linarith
  unfold midDensity geoDensity
  have hs : 1 + 2 * v < √2 * √((1 + 2 * v) * (v + 1 / 2 + B / 32)) := by
    rw [← Real.sqrt_mul (by norm_num), Real.lt_sqrt hw.le]
    nlinarith
  have : 0 < √((1 + 2 * v) * (v + 1 / 2 + B / 32)) := Real.sqrt_pos.2 (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem geo_cont {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ContinuousOn geoDensity (Icc a b) := by
  show ContinuousOn (fun v : ℝ => √2 / (2 * (1 + 2 * v))) _
  refine ContinuousOn.div (f := fun _ : ℝ => √2) (g := fun v : ℝ => 2 * (1 + 2 * v)) continuousOn_const
    (by fun_prop) ?_
  intro v hv
  have : 0 < 1 + 2 * v := by linarith [hv.1]
  positivity

theorem mid_cont {B a b : ℝ} (hB : 0 < B) (ha : 0 ≤ a) : ContinuousOn (midDensity B) (Icc a b) := by
  unfold midDensity
  refine continuousOn_const.div (g := fun v => 2 * √((1 + 2 * v) * (v + 1 / 2 + B / 32))) (by fun_prop) ?_
  intro v hv
  have : 0 < 1 + 2 * v := by linarith [hv.1]
  have : 0 < v + 1 / 2 + B / 32 := by linarith [hv.1]
  have : 0 < √((1 + 2 * v) * (v + 1 / 2 + B / 32)) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem geo_integral {B : ℝ} (hB : 0 < B) :
    ∫ v in (0 : ℝ)..B, geoDensity v = √2 / 4 * Real.log (1 + 2 * B) := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun v => √2 / 4 * Real.log (1 + 2 * v))]
  · simp
  · intro v hv
    rw [uIcc_of_le hB.le] at hv
    have hw : 0 < 1 + 2 * v := by linarith [hv.1]
    have h1 : HasDerivAt (fun v : ℝ => 1 + 2 * v) 2 v := by
      simpa using ((hasDerivAt_id v).const_mul 2).const_add 1
    refine ((h1.log hw.ne').const_mul (√2 / 4)).congr_deriv ?_
    unfold geoDensity
    field_simp
    ring
  · exact (geo_cont le_rfl hB.le).intervalIntegrable_of_Icc (μ := volume) hB.le

theorem cConst_lt {B : ℝ} (hB : 0 < B) : cConst B < √2 / 4 * Real.log (1 + 2 * B) := by
  have hq : 0 ≤ B / 4 := by positivity
  have hq1 : B / 4 ≤ B / 2 := by linarith
  have hq2 : B / 2 ≤ B := by linarith
  have iC1 := cDensity_integrable le_rfl hq (hq1.trans hq2)
  have iC2 := cDensity_integrable hq hq1 hq2
  have iC3 := cDensity_integrable (hq.trans hq1) hq2 le_rfl
  have iG1 := (geo_cont le_rfl hq).intervalIntegrable_of_Icc (μ := volume) hq
  have iG2 := (geo_cont hq hq1).intervalIntegrable_of_Icc (μ := volume) hq1
  have iG3 := (geo_cont (hq.trans hq1) hq2).intervalIntegrable_of_Icc (μ := volume) hq2
  have iM2 := (mid_cont (b := B / 2) hB hq).intervalIntegrable_of_Icc (μ := volume) hq1
  have hsplitC : cConst B = (∫ v in (0 : ℝ)..B / 4, cDensity B v) + (∫ v in B / 4..B / 2, cDensity B v) +
      ∫ v in B / 2..B, cDensity B v := by
    rw [integral_add_adjacent_intervals iC1 iC2, integral_add_adjacent_intervals (iC1.trans iC2) iC3]; rfl
  have hsplitG : ∫ v in (0 : ℝ)..B, geoDensity v = (∫ v in (0 : ℝ)..B / 4, geoDensity v) +
      (∫ v in B / 4..B / 2, geoDensity v) + ∫ v in B / 2..B, geoDensity v := by
    rw [integral_add_adjacent_intervals iG1 iG2, integral_add_adjacent_intervals (iG1.trans iG2) iG3]
  have h1 : ∫ v in (0 : ℝ)..B / 4, cDensity B v ≤ ∫ v in (0 : ℝ)..B / 4, geoDensity v :=
    intervalIntegral.integral_mono_on hq iC1 iG1 fun v hv => cDensity_le_geo hv.1 (by linarith [hv.2])
  have h3 : ∫ v in B / 2..B, cDensity B v ≤ ∫ v in B / 2..B, geoDensity v :=
    intervalIntegral.integral_mono_on hq2 iC3 iG3 fun v hv => cDensity_le_geo (by linarith [hv.1]) hv.2
  have h2a : ∫ v in B / 4..B / 2, cDensity B v ≤ ∫ v in B / 4..B / 2, midDensity B v :=
    intervalIntegral.integral_mono_on hq1 iC2 iM2 fun v hv => cDensity_le_mid hB hv.1 hv.2
  have h2b : ∫ v in B / 4..B / 2, midDensity B v < ∫ v in B / 4..B / 2, geoDensity v := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
      (mid_cont hB hq) (geo_cont hq hq1)
    · intro v hv; exact (mid_lt_geo hB (by linarith [hv.1])).le
    · exact ⟨B / 4, ⟨le_rfl, hq1⟩, mid_lt_geo hB hq⟩
  rw [← geo_integral hB, hsplitC, hsplitG]
  linarith

theorem cConst_sq_lt {B : ℝ} (hB : 0 < B) : cConst B ^ 2 < Real.log (1 + 2 * B) ^ 2 / 8 := by
  have h := cConst_lt hB
  have h0 := cConst_nonneg hB.le
  have : (√2 / 4 * Real.log (1 + 2 * B)) ^ 2 = Real.log (1 + 2 * B) ^ 2 / 8 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [← this]
  exact pow_lt_pow_left₀ h h0 (by norm_num)

/-! ### The limits -/

/-- The upper envelope `((1 + C/k) c)²`. -/
theorem upper_tendsto (B : ℝ) :
    Tendsto (fun k : ℕ => ((1 + 2 * ((4 * B + 5) * (2 * (1 + 2 * B) * cConst B / k))) * cConst B) ^ 2)
      atTop (𝓝 (cConst B ^ 2)) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat (2 * (1 + 2 * B) * cConst B)).const_mul
    (4 * B + 5)).const_mul 2
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add h).mul_const (cConst B) |>.pow 2
  simpa using h2

theorem quantile_limit {B : ℝ} (hB : 0 < B) {s : ℕ → ℕ → ℝ}
    (hs : ∀ k i, i ≤ k → 1 ≤ k → 0 ≤ s k i ∧ s k i ≤ B ∧ ∫ v in (0 : ℝ)..s k i, cDensity B v = i * cConst B / k) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * worstTies B ((Finset.Icc 1 k).image (s k))) atTop
      (𝓝 (cConst B ^ 2)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨K, hK⟩ := lower_eventually hB ha
    filter_upwards [eventually_ge_atTop (max K 1)] with k hk
    have hk1 : 1 ≤ k := le_of_max_le_right hk
    obtain ⟨hS, hc, -⟩ := quantile_upper hB hs hk1
    exact hK k (le_of_max_le_left hk) _ hS hc
  · intro a ha
    filter_upwards [eventually_ge_atTop 1, (upper_tendsto B).eventually (gt_mem_nhds ha)] with k hk hu
    exact lt_of_le_of_lt (quantile_upper hB hs hk).2.2 hu

end OptimalProof

open OptimalProof in
theorem optimalLong : Statements.OptimalLong := by
  intro B hB
  obtain ⟨s0, hs0⟩ := exists_quantiles hB
  refine ⟨?_, ⟨s0, hs0⟩, fun s hs => ⟨fun k hk => ⟨(quantile_upper hB hs hk).1, (quantile_upper hB hs hk).2.1⟩,
    quantile_limit hB hs⟩, ?_, cConst_sq_lt hB⟩
  · -- the smallest worst-case loss
    rw [tendsto_order]
    constructor
    · intro a ha
      set a' := (a + cConst B ^ 2) / 2
      have ha' : a' < cConst B ^ 2 := by simp only [a']; linarith
      have haa : a < a' := by simp only [a']; linarith
      obtain ⟨K, hK⟩ := lower_eventually hB ha'
      filter_upwards [eventually_ge_atTop (max K 1)] with k hk
      have hk1 : 1 ≤ k := le_of_max_le_right hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      obtain ⟨hS, hc, -⟩ := quantile_upper hB hs0 hk1
      have hne : (worstTies B '' {S | Menu B S ∧ S.card = k}).Nonempty :=
        ⟨_, _, ⟨hS, hc⟩, rfl⟩
      have hinf : a' / (k : ℝ) ^ 2 ≤ sInf (worstTies B '' {S | Menu B S ∧ S.card = k}) := by
        apply le_csInf hne
        rintro _ ⟨S, ⟨hS', hc'⟩, rfl⟩
        have := hK k (le_of_max_le_left hk) S hS' hc'
        rw [div_le_iff₀ (by positivity)]
        linarith
      have : a' ≤ (k : ℝ) ^ 2 * sInf (worstTies B '' {S | Menu B S ∧ S.card = k}) := by
        rw [div_le_iff₀ (by positivity)] at hinf
        linarith
      linarith
    · intro a ha
      filter_upwards [eventually_ge_atTop 1, (quantile_limit hB hs0).eventually (gt_mem_nhds ha)] with k hk hu
      obtain ⟨hS, hc, -⟩ := quantile_upper hB hs0 hk
      have hle : sInf (worstTies B '' {S | Menu B S ∧ S.card = k}) ≤
          worstTies B ((Finset.Icc 1 k).image (s0 k)) := by
        apply csInf_le
        · refine ⟨0, ?_⟩
          rintro _ ⟨S, ⟨hS', -⟩, rfl⟩
          exact worst_nonneg hS'
        · exact ⟨_, ⟨hS, hc⟩, rfl⟩
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity)) hu
  · -- geometric growth
    apply (TiesProof.geo_scaled_limit hB).congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h := (((geometric B hB).1 k hk).2.2.1).csSup_eq
    show _ = (k : ℝ) ^ 2 * sSup (losses (fun G => G.Indep) B (geoMenu B k))
    rw [h]
    rfl


end

end BetSizing
