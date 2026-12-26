import BetSizing.GapOnly

/-! # Corollary 7, up to three sizes

The losses of the three gaps of a menu `{x, y, B}` are `F1 x`, `F2 x y` and `F3 y`: the first is increasing, the last
decreasing, and the middle one decreasing in `x` and increasing in `y`. Following the curve on which the first and the
last are equal to `e` (with the continuous inverses of `F1` and `F3`), the middle loss minus `e` changes sign once. -/

namespace BetSizing

open scoped BigOperators
open Set

noncomputable section

namespace OptimalProof

open TiesProof

theorem worstTies_eq {B : ℝ} {S : Finset ℝ} (hS : Menu B S) : worstTies B S = maxGap S (tiesBound S) :=
  (ties B S hS).1.csSup_eq

/-! ### The inverse of a continuous strictly monotone function is continuous -/

theorem inverse_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, (∀ e ∈ Icc (f a) (f b), g e ∈ Icc a b ∧ f (g e) = e) ∧
      ContinuousOn g (Icc (f a) (f b)) := by
  have hex : ∀ e ∈ Icc (f a) (f b), ∃ x ∈ Icc a b, f x = e := fun e he =>
    intermediate_value_Icc hab hf he
  choose! g hg hge using hex
  refine ⟨g, fun e he => ⟨hg e he, hge e he⟩, ?_⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  rw [Metric.continuousOn_iff]
  intro e0 he0 ε hε
  set x0 := g e0
  have hx0 := hg e0 he0
  have hfx0 : f x0 = e0 := hge e0 he0
  set xp := min b (x0 + ε / 2)
  set xm := max a (x0 - ε / 2)
  have hxp : xp ∈ Icc a b := ⟨le_min hab (by linarith [hx0.1]), min_le_left _ _⟩
  have hxm : xm ∈ Icc a b := ⟨le_max_left _ _, max_le hab (by linarith [hx0.2])⟩
  have hx0p : x0 ≤ xp := le_min hx0.2 (by linarith)
  have hx0m : xm ≤ x0 := max_le hx0.1 (by linarith)
  let δ1 := if x0 < xp then f xp - e0 else 1
  let δ2 := if xm < x0 then e0 - f xm else 1
  have hδ1 : 0 < δ1 := by
    dsimp only [δ1]; split_ifs with h
    · have := hm hx0 hxp h; linarith
    · norm_num
  have hδ2 : 0 < δ2 := by
    dsimp only [δ2]; split_ifs with h
    · have := hm hxm hx0 h; linarith
    · norm_num
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun e he hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have hd1 := (abs_lt.mp hd).2.trans_le (min_le_left _ _)
  have hd2 := (abs_lt.mp hd).1
  have hd2' : -(min δ1 δ2) ≥ -δ2 := neg_le_neg (min_le_right _ _)
  have hge' := hge e he
  have hgx := hg e he
  rw [abs_lt]
  constructor
  · by_contra hc
    push Not at hc
    -- g e ≤ x0 - ε < xm, so x0 - ε/2 > a is used
    have hxa : a ≤ x0 - ε / 2 := by
      by_contra h; push Not at h; linarith [hgx.1]
    have hxmv : xm = x0 - ε / 2 := max_eq_right hxa
    have hlt : g e < xm := by rw [hxmv]; linarith
    have hxm0 : xm < x0 := by rw [hxmv]; linarith
    have := hm hgx hxm hlt
    have hv : δ2 = e0 - f xm := if_pos hxm0
    have hmin : min δ1 δ2 ≤ δ2 := min_le_right _ _
    linarith
  · by_contra hc
    push Not at hc
    have hlt : xp < g e := by
      have : x0 + ε / 2 < g e := by linarith
      rcases le_total b (x0 + ε / 2) with h | h
      · exfalso; linarith [hgx.2]
      · rw [show xp = x0 + ε / 2 from min_eq_right h]; exact this
    have hxp0 : x0 < xp := by
      rcases le_total b (x0 + ε / 2) with h | h
      · exfalso; linarith [hgx.2]
      · rw [show xp = x0 + ε / 2 from min_eq_right h]; linarith
    have := hm hxp hgx hlt
    have hv : δ1 = f xp - e0 := if_pos hxp0
    linarith

/-! ### The three losses -/

def F1 (x : ℝ) : ℝ := T 0 x

def F3 (B y : ℝ) : ℝ := (√(1 + 2 * B) - √(1 + 2 * y)) ^ 2 / (4 * max (y + B) (B + 1 / 2))

def F2 (B x y : ℝ) : ℝ :=
  (√(1 + 2 * y) - √(1 + 2 * x)) ^ 2 / (4 * max (x + y) (max (y + 1 / 2) (Hs B x y)))

theorem F1_eq (x : ℝ) : F1 x = (√(1 + 2 * x) - 1) ^ 2 / (2 * (2 * x + 1)) := by
  simp only [F1, T, mul_zero, add_zero, Real.sqrt_one]
  rw [max_eq_left zero_le_one]

theorem F1_zero : F1 0 = 0 := by rw [F1_eq]; simp

theorem F1_ratio {t : ℝ} (ht : 0 ≤ t) : F1 t = (1 - 1 / √(1 + 2 * t)) ^ 2 / 2 := by
  have hr : 0 < √(1 + 2 * t) := Real.sqrt_pos.2 (by linarith)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 2 * t by linarith)
  rw [F1_eq, show 2 * t + 1 = √(1 + 2 * t) ^ 2 by rw [h2]; ring]
  field_simp

theorem one_le_sqrt {t : ℝ} (ht : 0 ≤ t) : 1 ≤ √(1 + 2 * t) := by
  have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 2 * t by linarith)
  rwa [Real.sqrt_one] at this

theorem sqrt_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : √(1 + 2 * a) < √(1 + 2 * b) :=
  Real.sqrt_lt_sqrt (by linarith) (by linarith)

theorem F1_strictMonoOn : StrictMonoOn F1 (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  rw [F1_ratio ha, F1_ratio hb]
  have h1 := one_le_sqrt ha
  have h2 := sqrt_lt ha hab
  have h3 : 1 / √(1 + 2 * b) < 1 / √(1 + 2 * a) := one_div_lt_one_div_of_lt (by linarith) h2
  have h4 : 1 / √(1 + 2 * a) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
  have h5 : 0 ≤ 1 - 1 / √(1 + 2 * a) := by linarith
  have : (1 - 1 / √(1 + 2 * a)) ^ 2 < (1 - 1 / √(1 + 2 * b)) ^ 2 := by nlinarith
  linarith

theorem F1_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F1 x := by
  rw [F1_eq]; positivity

theorem F1_continuousOn (B : ℝ) : ContinuousOn F1 (Icc 0 B) := by
  refine ContinuousOn.congr (f := fun x => (√(1 + 2 * x) - 1) ^ 2 / (2 * (2 * x + 1))) ?_
    (fun x _ => F1_eq x)
  apply ContinuousOn.div (f := fun x => (√(1 + 2 * x) - 1) ^ 2) (g := fun x => 2 * (2 * x + 1))
    (by fun_prop) (by fun_prop)
  intro x hx
  have := hx.1
  positivity

theorem F3_den_pos {B : ℝ} (hB : 0 < B) (y : ℝ) : 0 < 4 * max (y + B) (B + 1 / 2) := by
  have := le_max_right (y + B) (B + 1 / 2)
  linarith

theorem F3_continuous {B : ℝ} (hB : 0 < B) : Continuous (F3 B) := by
  show Continuous fun y => (√(1 + 2 * B) - √(1 + 2 * y)) ^ 2 / (4 * max (y + B) (B + 1 / 2))
  exact Continuous.div (f := fun y => (√(1 + 2 * B) - √(1 + 2 * y)) ^ 2)
    (g := fun y => 4 * max (y + B) (B + 1 / 2)) (by fun_prop) (by fun_prop) fun y => (F3_den_pos hB y).ne'

theorem F3_self (B : ℝ) : F3 B B = 0 := by simp [F3]

theorem F3_nonneg {B : ℝ} (hB : 0 < B) (y : ℝ) : 0 ≤ F3 B y :=
  div_nonneg (sq_nonneg _) (F3_den_pos hB y).le

theorem F3_strictAntiOn {B : ℝ} (hB : 0 < B) : StrictAntiOn (F3 B) (Icc 0 B) := by
  intro a ha b hb hab
  have hn : 0 ≤ √(1 + 2 * B) - √(1 + 2 * b) := sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith [hb.2]))
  have hs := sqrt_lt ha.1 hab
  have hlt : (√(1 + 2 * B) - √(1 + 2 * b)) ^ 2 < (√(1 + 2 * B) - √(1 + 2 * a)) ^ 2 := by nlinarith
  have hd : 4 * max (a + B) (B + 1 / 2) ≤ 4 * max (b + B) (B + 1 / 2) := by
    have := max_le_max (show a + B ≤ b + B by linarith) (le_refl (B + 1 / 2))
    linarith
  unfold F3
  calc _ ≤ (√(1 + 2 * B) - √(1 + 2 * b)) ^ 2 / (4 * max (a + B) (B + 1 / 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (F3_den_pos hB a) hd
    _ < _ := (div_lt_div_iff_of_pos_right (F3_den_pos hB a)).2 hlt

theorem F2_den_pos (B x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    0 < 4 * max (x + y) (max (y + 1 / 2) (Hs B x y)) := by
  have := le_max_left (y + 1 / 2) (Hs B x y)
  have := le_max_right (x + y) (max (y + 1 / 2) (Hs B x y))
  linarith

theorem F2_self (B x : ℝ) : F2 B x x = 0 := by simp [F2]

theorem F2_pos (B : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : 0 < F2 B x y := by
  unfold F2
  have := sqrt_lt hx hxy
  apply div_pos (by nlinarith) (F2_den_pos B x (by linarith))

theorem Hs_mono_left {B x x' y : ℝ} (hB : 0 < B) (hxx : x ≤ x') (hy : 0 ≤ y) (hyB : y ≤ B) :
    Hs B x y ≤ Hs B x' y := by
  unfold Hs
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hq : y / B ≤ 1 := (div_le_one hB).2 hyB
  rw [mul_div_assoc, mul_div_assoc]
  nlinarith [mul_nonneg (sub_nonneg.2 hxx) (sub_nonneg.2 hq)]

theorem F2_strictAntiOn {B y : ℝ} (hB : 0 < B) (hy : 0 ≤ y) (hyB : y ≤ B) :
    StrictAntiOn (fun x => F2 B x y) (Icc 0 y) := by
  intro a ha b hb hab
  simp only
  have hn : 0 ≤ √(1 + 2 * y) - √(1 + 2 * b) := sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith [hb.2]))
  have hs := sqrt_lt ha.1 hab
  have hlt : (√(1 + 2 * y) - √(1 + 2 * b)) ^ 2 < (√(1 + 2 * y) - √(1 + 2 * a)) ^ 2 := by nlinarith
  have hd : 4 * max (a + y) (max (y + 1 / 2) (Hs B a y)) ≤ 4 * max (b + y) (max (y + 1 / 2) (Hs B b y)) := by
    have := max_le_max (show a + y ≤ b + y by linarith)
      (max_le_max (le_refl (y + 1 / 2)) (Hs_mono_left hB hab.le hy hyB))
    linarith
  unfold F2
  calc _ ≤ (√(1 + 2 * y) - √(1 + 2 * b)) ^ 2 / (4 * max (a + y) (max (y + 1 / 2) (Hs B a y))) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (F2_den_pos B a hy) hd
    _ < _ := (div_lt_div_iff_of_pos_right (F2_den_pos B a hy)).2 hlt

theorem Hs_affine (B x b y y' : ℝ) (hB : 0 < B) :
    (y' - b) * Hs B x y - (y - b) * Hs B x y' = (y' - y) * Hs B x b := by
  unfold Hs
  field_simp
  ring

theorem Hs_pos {B x b : ℝ} (hB : 0 < B) (hx : 0 ≤ x) (hxB : x ≤ B) (hb : 0 ≤ b) : 0 < Hs B x b := by
  unfold Hs
  have hq : x / B ≤ 1 := (div_le_one hB).2 hxB
  have : x * b / B = x / B * b := by ring
  apply div_pos _ (by positivity)
  rw [this]
  nlinarith [mul_nonneg (sub_nonneg.2 hq) hb, mul_nonneg (show (0:ℝ) ≤ 1 + B by linarith) (show 0 ≤ x + b - x / B * b by nlinarith [mul_nonneg (sub_nonneg.2 hq) hb])]

/-- Increasing in the right end: write the numerator as the best `4 (b-x)(y-b)/(1+2b)`. -/
theorem F2_strictMono_right {B x y y' : ℝ} (hB : 0 < B) (hx : 0 ≤ x) (hxy : x < y) (hyy : y < y')
    (hyB : y' ≤ B) : F2 B x y < F2 B x y' := by
  set A := √(1 + 2 * x)
  set C := √(1 + 2 * y)
  set C' := √(1 + 2 * y')
  have hA2 : A ^ 2 = 1 + 2 * x := Real.sq_sqrt (by linarith)
  have hC2 : C ^ 2 = 1 + 2 * y := Real.sq_sqrt (by linarith)
  have hC'2 : C' ^ 2 = 1 + 2 * y' := Real.sq_sqrt (by linarith)
  have hA1 : 1 ≤ A := one_le_sqrt hx
  have hAC : A < C := sqrt_lt hx hxy
  set b := (A * C - 1) / 2 with hbdef
  have hb1 : 1 + 2 * b = A * C := by rw [hbdef]; ring
  have hbx : x < b := by nlinarith
  have hby : b < y := by nlinarith
  have hb0 : 0 ≤ b := by linarith
  have hnum : (C - A) ^ 2 * (1 + 2 * b) = 4 * ((b - x) * (y - b)) := by
    have : (C - A) ^ 2 * (1 + 2 * b) - 4 * ((b - x) * (y - b)) = (1 + 2 * b - A * C) ^ 2 := by
      have el : x = (A ^ 2 - 1) / 2 := by linarith
      have eu : y = (C ^ 2 - 1) / 2 := by linarith
      rw [el, eu]; ring
    rw [hb1, sub_self] at this
    nlinarith [this]
  have hnum' := Algebra.independent_max x b y' A C' hA2 hC'2
  set D := max (x + y) (max (y + 1 / 2) (Hs B x y))
  set D' := max (x + y') (max (y' + 1 / 2) (Hs B x y'))
  have hD : 0 < D := by have := F2_den_pos B x (y := y) (by linarith); linarith
  have hD' : 0 < D' := by have := F2_den_pos B x (y := y') (by linarith); linarith
  -- the key comparison `(y - b) D' < (y' - b) D`
  have hk : (y - b) * D' < (y' - b) * D := by
    have hyb : 0 < y - b := by linarith
    have hy'b : 0 < y' - b := by linarith
    have e1 : x + y ≤ D := le_max_left _ _
    have e2 : y + 1 / 2 ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
    have e3 : Hs B x y ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
    have hH := Hs_affine B x b y y' hB
    have hHb := Hs_pos hB hx (by linarith) hb0
    rw [mul_max_of_nonneg _ _ hyb.le, mul_max_of_nonneg _ _ hyb.le]
    refine max_lt ?_ (max_lt ?_ ?_)
    · nlinarith [mul_le_mul_of_nonneg_left e1 hy'b.le]
    · nlinarith [mul_le_mul_of_nonneg_left e2 hy'b.le]
    · nlinarith [mul_le_mul_of_nonneg_left e3 hy'b.le, mul_pos (sub_pos.2 hyy) hHb]
  have h1b : 0 < 1 + 2 * b := by linarith
  have hbx' : 0 < b - x := by linarith
  -- F2 B x y = (b-x)(y-b) / ((1+2b) D)
  have hF : F2 B x y = (b - x) * (y - b) / ((1 + 2 * b) * D) := by
    unfold F2
    rw [div_eq_div_iff (by positivity) (by positivity)]
    nlinarith [hnum]
  have hF' : (b - x) * (y' - b) / ((1 + 2 * b) * D') ≤ F2 B x y' := by
    unfold F2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hnum', hD']
  rw [hF]
  refine lt_of_lt_of_le ?_ hF'
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have := mul_lt_mul_of_pos_left hk (mul_pos hbx' h1b)
  nlinarith [this]

/-! ### Gaps of menus with two and three sizes -/

theorem HS_last {B : ℝ} {S : Finset ℝ} (hS : Menu B S) (hB : 0 < B) (y : ℝ) :
    HS S y B = max (y + B) (B + 1 / 2) := by
  apply le_antisymm
  · apply HS_le (le_max_left _ _)
    intro s hs hBs
    have : s = B := le_antisymm (hS.2 s hs).2 hBs
    subst this
    rw [Hs_at_right _ hB]
    exact le_max_right _ _
  · exact max_le (le_HS_sum _ _ _) (le_HS_right hS.1 hB)

theorem tb_last {B : ℝ} {S : Finset ℝ} (hS : Menu B S) (hB : 0 < B) (y : ℝ) :
    tiesBound S y B = F3 B y := by
  rw [tiesBound, HS_last hS hB, F3]

theorem tb_first {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {x : ℝ} (hg : IsGap S 0 x) :
    tiesBound S 0 x = F1 x := tiesBound_first hS hg

theorem menu3 {B x y : ℝ} (hx : 0 < x) (hxy : x < y) (hyB : y < B) : Menu B {x, y, B} := by
  refine ⟨by simp, ?_⟩
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> constructor <;> linarith

theorem card3 {B x y : ℝ} (hxy : x < y) (hyB : y < B) : ({x, y, B} : Finset ℝ).card = 3 := by
  rw [Finset.card_eq_three]
  exact ⟨x, y, B, hxy.ne, (hxy.trans hyB).ne, hyB.ne, rfl⟩

theorem menu2 {B x : ℝ} (hx : 0 < x) (hxB : x < B) : Menu B {x, B} := by
  refine ⟨by simp, ?_⟩
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> constructor <;> linarith

theorem card2 {B x : ℝ} (hxB : x < B) : ({x, B} : Finset ℝ).card = 2 := by
  rw [Finset.card_eq_two]
  exact ⟨x, B, hxB.ne, rfl⟩

theorem gaps3 {B x y : ℝ} (hx : 0 < x) (hxy : x < y) (hyB : y < B) :
    IsGap {x, y, B} 0 x ∧ IsGap {x, y, B} x y ∧ IsGap {x, y, B} y B := by
  refine ⟨⟨by simp, by simp, hx, ?_⟩, ⟨by simp, by simp, hxy, ?_⟩, ⟨by simp, by simp, hyB, ?_⟩⟩ <;>
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> first | (left; linarith) | (right; linarith)

theorem gaps3_cases {B x y l u : ℝ} (hx : 0 < x) (hxy : x < y) (hyB : y < B)
    (h : IsGap {x, y, B} l u) : (l = 0 ∧ u = x) ∨ (l = x ∧ u = y) ∨ (l = y ∧ u = B) := by
  obtain ⟨hl, hu, hlu, hb⟩ := h
  have h1 := hb x (by simp)
  have h2 := hb y (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl hu
  rcases hl with rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl <;>
    first
    | (left; exact ⟨rfl, rfl⟩)
    | (right; left; exact ⟨rfl, rfl⟩)
    | (right; right; exact ⟨rfl, rfl⟩)
    | (exfalso; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith)

theorem gaps2 {B x : ℝ} (hx : 0 < x) (hxB : x < B) :
    IsGap {x, B} 0 x ∧ IsGap {x, B} x B := by
  refine ⟨⟨by simp, by simp, hx, ?_⟩, ⟨by simp, by simp, hxB, ?_⟩⟩ <;>
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> first | (left; linarith) | (right; linarith)

theorem gaps2_cases {B x l u : ℝ} (hx : 0 < x) (hxB : x < B)
    (h : IsGap {x, B} l u) : (l = 0 ∧ u = x) ∨ (l = x ∧ u = B) := by
  obtain ⟨hl, hu, hlu, hb⟩ := h
  have h1 := hb x (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl hu
  rcases hl with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
    first
    | (left; exact ⟨rfl, rfl⟩)
    | (right; exact ⟨rfl, rfl⟩)
    | (exfalso; rcases h1 with h1 | h1 <;> linarith)

theorem HS_mid {B x y : ℝ} (hx : 0 < x) (hxy : x < y) (hyB : y < B) :
    HS {x, y, B} x y = max (x + y) (max (y + 1 / 2) (Hs B x y)) := by
  apply le_antisymm
  · apply HS_le (le_max_left _ _)
    intro s hs hys
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · linarith
    · rw [Hs_at_right _ (by linarith)]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (le_HS_sum _ _ _) (max_le (le_HS_right (by simp) (by linarith))
      (le_HS_size (by simp) hyB.le))

theorem tb3 {B x y : ℝ} (hx : 0 < x) (hxy : x < y) (hyB : y < B) :
    tiesBound {x, y, B} 0 x = F1 x ∧ tiesBound {x, y, B} x y = F2 B x y ∧
      tiesBound {x, y, B} y B = F3 B y := by
  have hS := menu3 hx hxy hyB
  have hg := gaps3 hx hxy hyB
  refine ⟨tb_first hS hg.1, ?_, tb_last hS (by linarith) y⟩
  rw [tiesBound, HS_mid hx hxy hyB, F2]

theorem worst3 {B x y : ℝ} (hx : 0 < x) (hxy : x < y) (hyB : y < B) :
    worstTies B {x, y, B} = max (F1 x) (max (F2 B x y) (F3 B y)) := by
  have hS := menu3 hx hxy hyB
  have hg := gaps3 hx hxy hyB
  have ht := tb3 hx hxy hyB
  rw [worstTies_eq hS]
  apply le_antisymm
  · apply maxGap_le hS
    intro l u h
    rcases gaps3_cases hx hxy hyB h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ht.1]; exact le_max_left _ _
    · rw [ht.2.1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · rw [ht.2.2]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  · refine max_le ?_ (max_le ?_ ?_)
    · rw [← ht.1]; exact le_maxGap _ hg.1
    · rw [← ht.2.1]; exact le_maxGap _ hg.2.1
    · rw [← ht.2.2]; exact le_maxGap _ hg.2.2

theorem worst2 {B x : ℝ} (hx : 0 < x) (hxB : x < B) :
    worstTies B {x, B} = max (F1 x) (F3 B x) := by
  have hS := menu2 hx hxB
  have hg := gaps2 hx hxB
  have h1 := tb_first hS hg.1
  have h3 := tb_last hS (by linarith) x
  rw [worstTies_eq hS]
  apply le_antisymm
  · apply maxGap_le hS
    intro l u h
    rcases gaps2_cases hx hxB h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h1]; exact le_max_left _ _
    · rw [h3]; exact le_max_right _ _
  · refine max_le ?_ ?_
    · rw [← h1]; exact le_maxGap _ hg.1
    · rw [← h3]; exact le_maxGap _ hg.2

/-- Every menu of three sizes is `{x, y, B}` with `0 < x < y < B`. -/
theorem menu3_cases {B : ℝ} {S : Finset ℝ} (hS : Menu B S) (hc : S.card = 3) :
    ∃ x y, 0 < x ∧ x < y ∧ y < B ∧ S = {x, y, B} := by
  classical
  have hc' : (S.erase B).card = 2 := by rw [Finset.card_erase_of_mem hS.1, hc]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hc'
  have ha : a ∈ S.erase B := by rw [he]; simp
  have hb : b ∈ S.erase B := by rw [he]; simp
  rw [Finset.mem_erase] at ha hb
  have hSe : S = insert B (S.erase B) := (Finset.insert_erase hS.1).symm
  have haB : a < B := lt_of_le_of_ne (hS.2 a ha.2).2 ha.1
  have hbB : b < B := lt_of_le_of_ne (hS.2 b hb.2).2 hb.1
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨a, b, (hS.2 a ha.2).1, h, hbB, ?_⟩
    rw [hSe, he]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨b, a, (hS.2 b hb.2).1, h, haB, ?_⟩
    rw [hSe, he]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem menu2_cases {B : ℝ} {S : Finset ℝ} (hS : Menu B S) (hc : S.card = 2) :
    ∃ x, 0 < x ∧ x < B ∧ S = {x, B} := by
  classical
  have hc' : (S.erase B).card = 1 := by rw [Finset.card_erase_of_mem hS.1, hc]
  obtain ⟨a, he⟩ := Finset.card_eq_one.1 hc'
  have ha : a ∈ S.erase B := by rw [he]; simp
  rw [Finset.mem_erase] at ha
  have hSe : S = insert B (S.erase B) := (Finset.insert_erase hS.1).symm
  refine ⟨a, (hS.2 a ha.2).1, lt_of_le_of_ne (hS.2 a ha.2).2 ha.1, ?_⟩
  rw [hSe, he]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem menu1_cases {B : ℝ} {S : Finset ℝ} (hS : Menu B S) (hc : S.card = 1) : S = {B} := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
  rw [Finset.mem_singleton.1 hS.1]

/-! ### The equal-loss menus -/

theorem F3_pos {B y : ℝ} (hB : 0 < B) (hy : 0 ≤ y) (hyB : y < B) : 0 < F3 B y := by
  unfold F3
  have := sqrt_lt hy hyB
  exact div_pos (by nlinarith) (F3_den_pos hB y)

theorem F1_pos {x : ℝ} (hx : 0 < x) : 0 < F1 x := by
  have := F1_strictMonoOn (a := 0) (b := x) (by simp) (by simp [hx.le]) hx
  rwa [F1_zero] at this

theorem F1_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : F1 a < F1 b :=
  F1_strictMonoOn (by simp [ha]) (by simp [ha.trans hab.le]) hab

theorem F3_lt {B a b : ℝ} (hB : 0 < B) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ B) : F3 B b < F3 B a :=
  F3_strictAntiOn hB ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab

theorem crossing {B : ℝ} (hB : 0 < B) :
    ∃ z, 0 < z ∧ z < B ∧ F1 z = F3 B z ∧ ∀ t, 0 < t → t < B → F1 t = F3 B t → t = z := by
  let ψ := fun t => F1 t - F3 B t
  have hc : ContinuousOn ψ (Icc 0 B) := (F1_continuousOn B).sub (F3_continuous hB).continuousOn
  have h0 : ψ 0 < 0 := by
    have := F3_pos hB le_rfl hB
    simp only [ψ, F1_zero]; linarith
  have h1 : 0 < ψ B := by
    have := F1_pos hB
    simp only [ψ, F3_self]; linarith
  obtain ⟨z, hz, hψ⟩ := intermediate_value_Icc hB.le hc ⟨h0.le, h1.le⟩
  have hz0 : z ≠ 0 := by rintro rfl; linarith
  have hzB : z ≠ B := by rintro rfl; linarith
  have hz0' : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
  have hzB' : z < B := lt_of_le_of_ne hz.2 hzB
  refine ⟨z, hz0', hzB', by simp only [ψ] at hψ; linarith, ?_⟩
  intro t ht htB he
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := F1_lt ht.le h
    have := F3_lt hB ht.le h hzB'.le
    simp only [ψ] at hψ; linarith
  · have := F1_lt hz0'.le h
    have := F3_lt hB hz0'.le h htB.le
    simp only [ψ] at hψ; linarith

theorem F2_comp_continuousOn {B : ℝ} (hB : 0 < B) {s : Set ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (hg0 : ∀ e ∈ s, 0 ≤ g e) : ContinuousOn (fun e => F2 B (f e) (g e)) s := by
  unfold F2 Hs
  apply ContinuousOn.div (f := fun e => (√(1 + 2 * g e) - √(1 + 2 * f e)) ^ 2)
    (g := fun e => 4 * max (f e + g e) (max (g e + 1 / 2)
      ((1 + 4 * (1 + B) * (f e + g e - f e * g e / B)) / (2 * (1 + 2 * B))))) (by fun_prop) (by fun_prop)
  intro e he
  exact (F2_den_pos B (f e) (hg0 e he)).ne'

theorem exists3 {B : ℝ} (hB : 0 < B) :
    ∃ x y, 0 < x ∧ x < y ∧ y < B ∧ F2 B x y = F1 x ∧ F3 B y = F1 x := by
  obtain ⟨z, hz0, hzB, hz, -⟩ := crossing hB
  set em := F1 z with hem
  have hem0 : 0 < em := F1_pos hz0
  obtain ⟨g1, hg1, hg1c⟩ := inverse_continuousOn hB.le (F1_continuousOn B)
    (F1_strictMonoOn.mono Icc_subset_Ici_self)
  obtain ⟨g3, hg3, hg3c⟩ := inverse_continuousOn (f := fun t => -F3 B t) hB.le
    (F3_continuous hB).continuousOn.neg (fun a ha b hb h => neg_lt_neg (F3_strictAntiOn hB ha hb h))
  simp only [F1_zero, F3_self, neg_zero] at hg1 hg1c hg3 hg3c
  have hemB : em ≤ F1 B := (F1_lt hz0.le hzB).le
  have hem3 : em ≤ F3 B 0 := by rw [hz]; exact (F3_lt hB le_rfl hz0 hzB.le).le
  have hI1 : ∀ e ∈ Icc 0 em, e ∈ Icc 0 (F1 B) := fun e he => ⟨he.1, he.2.trans hemB⟩
  have hI3 : ∀ e ∈ Icc 0 em, -e ∈ Icc (-F3 B 0) 0 := fun e he => ⟨by linarith [he.2], by linarith [he.1]⟩
  -- the inverse functions at the ends
  have inj1 : ∀ a ∈ Icc 0 B, ∀ b ∈ Icc 0 B, F1 a = F1 b → a = b := fun a ha b hb h =>
    (F1_strictMonoOn.mono Icc_subset_Ici_self).injOn ha hb h
  have inj3 : ∀ a ∈ Icc 0 B, ∀ b ∈ Icc 0 B, F3 B a = F3 B b → a = b := fun a ha b hb h =>
    (F3_strictAntiOn hB).injOn ha hb h
  have hBI : B ∈ Icc 0 B := ⟨hB.le, le_rfl⟩
  have h0I : (0 : ℝ) ∈ Icc 0 B := ⟨le_rfl, hB.le⟩
  have hzI : z ∈ Icc 0 B := ⟨hz0.le, hzB.le⟩
  have hx0 : g1 0 = 0 := by
    have := hg1 0 ⟨le_rfl, (F1_nonneg B hB.le)⟩
    exact inj1 _ this.1 _ h0I (by rw [this.2, F1_zero])
  have hy0 : g3 (-0) = B := by
    have := hg3 (-0) ⟨by linarith [F3_nonneg hB 0], by simp⟩
    exact inj3 _ this.1 _ hBI (by rw [F3_self]; linarith [this.2])
  have hxm : g1 em = z := by
    have := hg1 em (hI1 em ⟨hem0.le, le_rfl⟩)
    exact inj1 _ this.1 _ hzI this.2
  have hym : g3 (-em) = z := by
    have := hg3 (-em) (hI3 em ⟨hem0.le, le_rfl⟩)
    exact inj3 _ this.1 _ hzI (by rw [← hz]; linarith [this.2])
  -- the middle loss minus `e` along the curve
  let φ := fun e => F2 B (g1 e) (g3 (-e)) - e
  have hφc : ContinuousOn φ (Icc 0 em) := by
    have hc1 : ContinuousOn g1 (Icc 0 em) := hg1c.mono fun e he => hI1 e he
    have hc3 : ContinuousOn (fun e => g3 (-e)) (Icc 0 em) :=
      hg3c.comp continuousOn_neg fun e he => hI3 e he
    exact (F2_comp_continuousOn hB hc1 hc3 fun e he => (hg3 _ (hI3 e he)).1.1).sub continuousOn_id
  have hφ0 : 0 < φ 0 := by
    simp only [φ, hx0]
    rw [hy0]
    have := F2_pos B (le_refl (0 : ℝ)) hB
    linarith
  have hφm : φ em < 0 := by
    simp only [φ, hxm, hym, F2_self]
    linarith
  obtain ⟨e, he, hφe⟩ := intermediate_value_Icc' hem0.le hφc ⟨hφm.le, hφ0.le⟩
  have hx := hg1 e (hI1 e he)
  have hy := hg3 (-e) (hI3 e he)
  simp only [φ] at hφe
  set x := g1 e
  set y := g3 (-e)
  have hF1 : F1 x = e := hx.2
  have hF3 : F3 B y = e := by linarith [hy.2]
  have hF2 : F2 B x y = e := by linarith
  have he0 : 0 < e := by
    rcases eq_or_lt_of_le he.1 with h | h
    · subst h
      simp only [φ] at hφ0
      linarith
    · exact h
  have hx0' : 0 < x := by
    rcases eq_or_lt_of_le hx.1.1 with h | h
    · rw [← h, F1_zero] at hF1; linarith
    · exact h
  have hyB : y < B := by
    rcases eq_or_lt_of_le hy.1.2 with h | h
    · rw [h, F3_self] at hF3; linarith
    · exact h
  have hxz : x ≤ z := by
    by_contra h; push Not at h
    have := F1_lt hz0.le h
    linarith [he.2]
  have hzy : z ≤ y := by
    by_contra h; push Not at h
    have := F3_lt hB hy.1.1 h hzB.le
    linarith [he.2]
  have hxy : x < y := by
    rcases eq_or_lt_of_le (hxz.trans hzy) with h | h
    · rw [h, F2_self] at hF2; linarith
    · exact h
  exact ⟨x, y, hx0', hxy, hyB, by rw [hF2, hF1], by rw [hF3, hF1]⟩

theorem gap1_cases {B l u : ℝ} (hB : 0 < B) (h : IsGap {B} l u) : l = 0 ∧ u = B := by
  obtain ⟨hl, hu, hlu, -⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl hu
  rcases hl with rfl | rfl <;> rcases hu with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | (exfalso; linarith)

end OptimalProof

open OptimalProof in
theorem optimalShort : Statements.OptimalShort := by
  intro B k hB hk1 hk3
  interval_cases k
  · -- one size
    have hS : Menu B {B} := ⟨by simp, fun s hs => by
      rw [Finset.mem_singleton.1 hs]; exact ⟨hB, le_rfl⟩⟩
    refine ⟨{B}, ⟨hS, Finset.card_singleton B⟩, ?_, ?_⟩
    · intro S' hS' hc hne
      exact absurd (menu1_cases hS' hc) hne
    · intro S' hS' hc
      have := menu1_cases hS' hc
      subst this
      refine ⟨fun _ => rfl, fun _ l u l' u' h h' => ?_⟩
      obtain ⟨rfl, rfl⟩ := gap1_cases hB h
      obtain ⟨rfl, rfl⟩ := gap1_cases hB h'
      rfl
  · -- two sizes
    obtain ⟨z, hz0, hzB, hz, huniq⟩ := crossing hB
    refine ⟨{z, B}, ⟨menu2 hz0 hzB, card2 hzB⟩, ?_, ?_⟩
    · intro S' hS' hc hne
      obtain ⟨x, hx0, hxB, rfl⟩ := menu2_cases hS' hc
      rw [worst2 hz0 hzB, worst2 hx0 hxB, ← hz, max_self]
      have hxz : x ≠ z := by rintro rfl; exact hne rfl
      rcases lt_or_gt_of_ne hxz with h | h
      · have := F3_lt hB hx0.le h hzB.le
        rw [← hz] at this
        exact lt_of_lt_of_le this (le_max_right _ _)
      · exact lt_of_lt_of_le (F1_lt hz0.le h) (le_max_left _ _)
    · intro S' hS' hc
      obtain ⟨x, hx0, hxB, rfl⟩ := menu2_cases hS' hc
      constructor
      · intro hall
        have hg := gaps2 hx0 hxB
        have := hall 0 x x B hg.1 hg.2
        rw [tb_first (menu2 hx0 hxB) hg.1, tb_last (menu2 hx0 hxB) hB] at this
        rw [huniq x hx0 hxB this]
      · intro he
        rw [he]
        have hS := menu2 hz0 hzB
        have hg := gaps2 hz0 hzB
        have hval : ∀ l u, IsGap {z, B} l u → tiesBound {z, B} l u = F1 z := by
          intro l u h
          rcases gaps2_cases hz0 hzB h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact tb_first hS hg.1
          · rw [tb_last hS hB, hz]
        intro l u l' u' h h'
        rw [hval l u h, hval l' u' h']
  · -- three sizes
    obtain ⟨x, y, hx0, hxy, hyB, h2, h3⟩ := exists3 hB
    have hS := menu3 hx0 hxy hyB
    refine ⟨{x, y, B}, ⟨hS, card3 hxy hyB⟩, ?_, ?_⟩
    · intro S' hS' hc hne
      obtain ⟨x', y', hx0', hxy', hyB', rfl⟩ := menu3_cases hS' hc
      rw [worst3 hx0 hxy hyB, worst3 hx0' hxy' hyB', h2, h3, max_self, max_self]
      by_contra hle
      push Not at hle
      have e1 : F1 x' ≤ F1 x := le_trans (le_max_left _ _) hle
      have e2 : F2 B x' y' ≤ F1 x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
      have e3 : F3 B y' ≤ F1 x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
      have hxx : x' ≤ x := by
        by_contra h; push Not at h; linarith [F1_lt hx0.le h]
      have hyy : y ≤ y' := by
        by_contra h; push Not at h; linarith [F3_lt hB (hx0'.le.trans hxy'.le) h hyB.le, hx0'.le.trans hxy'.le]
      have hmono : F2 B x y ≤ F2 B x y' := by
        rcases eq_or_lt_of_le hyy with h | h
        · rw [h]
        · exact (F2_strictMono_right hB hx0.le hxy h hyB'.le).le
      rcases eq_or_lt_of_le hxx with h | h
      · subst h
        have hy : y ≠ y' := by rintro rfl; exact hne rfl
        have := F2_strictMono_right hB hx0.le hxy (lt_of_le_of_ne hyy hy) hyB'.le
        linarith
      · have := F2_strictAntiOn hB (hx0'.le.trans hxy'.le) hyB'.le ⟨hx0'.le, hxy'.le⟩
          ⟨hx0.le, hxy.le.trans hyy⟩ h
        simp only at this
        linarith
    · intro S' hS' hc
      obtain ⟨x', y', hx0', hxy', hyB', rfl⟩ := menu3_cases hS' hc
      constructor
      · intro hall
        have hg := gaps3 hx0' hxy' hyB'
        have ht := tb3 hx0' hxy' hyB'
        have q2 := hall _ _ _ _ hg.2.1 hg.1
        have q3 := hall _ _ _ _ hg.2.2 hg.1
        rw [ht.1, ht.2.1] at q2
        rw [ht.1, ht.2.2] at q3
        have hy0 : 0 ≤ y' := hx0'.le.trans hxy'.le
        rcases lt_trichotomy x' x with h | h | h
        · exfalso
          have a1 := F1_lt hx0'.le h
          have hyy : y < y' := by
            by_contra hh; push Not at hh
            rcases eq_or_lt_of_le hh with hh | hh
            · rw [hh] at q3; linarith
            · linarith [F3_lt hB hy0 hh hyB.le]
          have a2 := F2_strictAntiOn hB hy0 hyB'.le ⟨hx0'.le, hxy'.le⟩ ⟨hx0.le, hxy.trans hyy |>.le⟩ h
          have a3 := F2_strictMono_right hB hx0.le hxy hyy hyB'.le
          simp only at a2
          linarith
        · subst h
          have : y' = y := (F3_strictAntiOn hB).injOn ⟨hy0, hyB'.le⟩
            ⟨hx0'.le.trans hxy.le, hyB.le⟩ (by linarith)
          rw [this]
        · exfalso
          have a1 := F1_lt hx0.le h
          have hyy : y' < y := by
            by_contra hh; push Not at hh
            rcases eq_or_lt_of_le hh with hh | hh
            · rw [← hh] at q3; linarith
            · linarith [F3_lt hB (hx0.le.trans hxy.le) hh hyB'.le]
          have a2 := F2_strictAntiOn hB hy0 hyB'.le ⟨hx0.le, (h.trans hxy').le⟩ ⟨hx0'.le, hxy'.le⟩ h
          have a3 := F2_strictMono_right hB hx0.le (h.trans hxy') hyy hyB.le
          simp only at a2
          linarith
      · intro he
        rw [he]
        have hg := gaps3 hx0 hxy hyB
        have ht := tb3 hx0 hxy hyB
        have hval : ∀ l u, IsGap {x, y, B} l u → tiesBound {x, y, B} l u = F1 x := by
          intro l u h
          rcases gaps3_cases hx0 hxy hyB h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ht.1
          · rw [ht.2.1, h2]
          · rw [ht.2.2, h3]
        intro l u l' u' h h'
        rw [hval l u h, hval l' u' h']

end

end BetSizing
