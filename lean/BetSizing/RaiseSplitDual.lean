import BetSizing.RaisePlan

/-!
# Splitting between two convex functions

The abstract half of `RaiseSplit`. `El` and `Eu` are suprema of lines with slopes in `[-C,0]`, and `Eb` is any function.
If the dual functions of `El` and `Eu` satisfy one inequality for every slope, then for every `y` some split of `y` between
the two costs at most `Eb y` (Sion's theorem), and the least best split is monotone in `y`.
-/

namespace BetSizing.Split

noncomputable section

/-- `E` has at every point a supporting line with slope in `[-C,0]`. -/
def Supported (C : ℝ) (E : ℝ → ℝ) : Prop := ∀ v, ∃ c ∈ Set.Icc 0 C, ∀ w, E v + c * v ≤ E w + c * w

/-- The dual function: the largest intercept at `0` of a line of slope `-a` below `E` on `[0,1]`. -/
def dual (E : ℝ → ℝ) (a : ℝ) : ℝ := sInf ((fun v => E v + a * v) '' Set.Icc 0 1)

theorem Supported.continuous {C : ℝ} {E : ℝ → ℝ} (h : Supported C E) : Continuous E := by
  apply (LipschitzWith.of_le_add_mul' C ?_).continuous
  intro x y
  obtain ⟨c, hc, hx⟩ := h x
  have h1 : c * (y - x) ≤ C * dist x y := by
    rw [dist_comm, Real.dist_eq]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hc.1).trans (mul_le_mul_of_nonneg_right hc.2 (abs_nonneg _))
  linarith [hx y]

theorem Supported.chord_le {C : ℝ} {E : ℝ → ℝ} (h : Supported C E) {p q r : ℝ} (hpq : p ≤ q) (hqr : q ≤ r) :
    (r - p) * E q ≤ (r - q) * E p + (q - p) * E r := by
  obtain ⟨c, -, hc⟩ := h q
  have h1 := mul_le_mul_of_nonneg_left (hc p) (sub_nonneg.2 hqr)
  have h2 := mul_le_mul_of_nonneg_left (hc r) (sub_nonneg.2 hpq)
  nlinarith

/-- Convexity in the form used for exchanges: spreading two points with the same sum costs. -/
theorem Supported.exchange {C : ℝ} {E : ℝ → ℝ} (h : Supported C E) {p q r s : ℝ} (hpq : p ≤ q) (hpr : p ≤ r)
    (hs : q + r = p + s) : E q + E r ≤ E p + E s := by
  rcases hpq.eq_or_lt with rfl | hpq'
  · rw [show r = s by linarith]
  · have h1 := h.chord_le hpq (show q ≤ s by linarith)
    have h2 := h.chord_le hpr (show r ≤ s by linarith)
    have hps : 0 < s - p := by linarith
    refine le_of_mul_le_mul_left ?_ hps
    have e : s - q + (s - r) = s - p := by linarith
    have e' : q - p + (r - p) = s - p := by linarith
    calc (s - p) * (E q + E r) = (s - p) * E q + (s - p) * E r := by ring
      _ ≤ _ := add_le_add h1 h2
      _ = (s - q + (s - r)) * E p + (q - p + (r - p)) * E s := by ring
      _ = _ := by rw [e, e']; ring

theorem exists_dual {E : ℝ → ℝ} (hE : Continuous E) (a : ℝ) :
    ∃ v ∈ Set.Icc (0 : ℝ) 1, dual E a = E v + a * v ∧ ∀ w ∈ Set.Icc (0 : ℝ) 1, E v + a * v ≤ E w + a * w :=
  isCompact_Icc.exists_sInf_image_eq_and_le (Set.nonempty_Icc.2 zero_le_one)
    (show Continuous fun v => E v + a * v by fun_prop).continuousOn

theorem dual_le {E : ℝ → ℝ} (hE : Continuous E) (a : ℝ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    dual E a ≤ E w + a * w := by
  obtain ⟨v, -, h, h'⟩ := exists_dual hE a
  exact h.trans_le (h' w hw)

theorem le_dual {E : ℝ → ℝ} (hE : Continuous E) {a q : ℝ} (h : ∀ w ∈ Set.Icc (0 : ℝ) 1, q ≤ E w + a * w) :
    q ≤ dual E a := by
  obtain ⟨v, hv, h', -⟩ := exists_dual hE a
  exact (h v hv).trans_eq h'.symm

theorem dual_mono {E : ℝ → ℝ} (hE : Continuous E) {a a' : ℝ} (h : a ≤ a') : dual E a ≤ dual E a' :=
  le_dual hE fun _ hw => (dual_le hE a hw).trans (by linarith [mul_le_mul_of_nonneg_right h hw.1])

theorem dual_sub_le {E : ℝ → ℝ} (hE : Continuous E) {a a' : ℝ} (h : a ≤ a') : dual E a' - a' ≤ dual E a - a := by
  have : dual E a' - a' + a ≤ dual E a := le_dual hE fun w hw => by
    have := dual_le hE a' hw
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hw.2)]
  linarith

theorem dual_continuous {E : ℝ → ℝ} (hE : Continuous E) : Continuous (dual E) := by
  apply (LipschitzWith.of_le_add_mul' 1 ?_).continuous
  intro x y
  rw [one_mul, Real.dist_eq]
  rcases le_total x y with h | h
  · linarith [dual_mono hE h, abs_nonneg (x - y)]
  · linarith [dual_sub_le hE h, le_abs_self (x - y)]

theorem dual_concave {E : ℝ → ℝ} (hE : Continuous E) {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    p * dual E x + q * dual E y ≤ dual E (p * x + q * y) :=
  le_dual hE fun w hw => by
    have h1 := mul_le_mul_of_nonneg_left (dual_le hE x hw) hp
    have h2 := mul_le_mul_of_nonneg_left (dual_le hE y hw) hq
    calc _ ≤ p * (E w + x * w) + q * (E w + y * w) := add_le_add h1 h2
      _ = (p + q) * E w + (p * x + q * y) * w := by ring
      _ = _ := by rw [hpq, one_mul]

/-- The amounts `t ≤ Wl` that leave `y - t ≤ Wu` for the other side. -/
def feasible (Wl Wu y : ℝ) : Set ℝ := Set.Icc (max 0 (y - Wu)) (min Wl y)

theorem mem_feasible {Wl Wu y t : ℝ} : t ∈ feasible Wl Wu y ↔ (0 ≤ t ∧ t ≤ Wl) ∧ 0 ≤ y - t ∧ y - t ≤ Wu := by
  unfold feasible
  rw [Set.mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩

section Split

variable {C Wl Wu : ℝ} {El Eu Eb : ℝ → ℝ}

/-- For equal slopes the dual inequality is the assumption; for unequal ones an end of the interval of splits does it. -/
theorem exists_low (hWl : 0 < Wl) (hWu : 0 < Wu) (hW : Wl + Wu = 1) (cl : Continuous El) (cu : Continuous Eu) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (h : ∀ a ∈ Set.Icc 0 C, Wl * dual El a + Wu * dual Eu a - a * y ≤ Eb y) {a a' : ℝ}
    (ha : a ∈ Set.Icc 0 C) (ha' : a' ∈ Set.Icc 0 C) :
    ∃ t ∈ feasible Wl Wu y, Wl * dual El a + Wu * dual Eu a' - a * t - a' * (y - t) ≤ Eb y := by
  rcases le_total a a' with haa | haa
  · rcases le_total y Wu with hyW | hyW
    · refine ⟨0, mem_feasible.2 ⟨⟨le_rfl, hWl.le⟩, by linarith [hy.1], by linarith⟩, ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (dual_mono cl haa) hWl.le
      linarith [h a' ha']
    · refine ⟨y - Wu, mem_feasible.2 ⟨⟨by linarith, by linarith [hy.2]⟩, by linarith, by linarith⟩, ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (dual_sub_le cu haa) hWu.le
      nlinarith [h a ha]
  · rcases le_total y Wl with hyW | hyW
    · refine ⟨y, mem_feasible.2 ⟨⟨hy.1, hyW⟩, by linarith, by linarith⟩, ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (dual_mono cu haa) hWu.le
      linarith [h a ha]
    · refine ⟨Wl, mem_feasible.2 ⟨⟨hWl.le, le_rfl⟩, by linarith, by linarith [hy.2]⟩, ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (dual_sub_le cl haa) hWl.le
      nlinarith [h a' ha']

/-- Step 4: for every `y` some split costs at most `Eb y`. -/
theorem exists_point (hC : 0 ≤ C) (hWl : 0 < Wl) (hWu : 0 < Wu) (hW : Wl + Wu = 1) (hl : Supported C El)
    (hu : Supported C Eu) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ a ∈ Set.Icc 0 C, Wl * dual El a + Wu * dual Eu a - a * y ≤ Eb y) :
    ∃ t ∈ feasible Wl Wu y, Wl * El (t / Wl) + Wu * Eu ((y - t) / Wu) ≤ Eb y := by
  have cl := hl.continuous
  have cu := hu.continuous
  have dl := dual_continuous cl
  have du := dual_continuous cu
  let f (t : ℝ) (a : ℝ × ℝ) : ℝ := Wl * dual El a.1 + Wu * dual Eu a.2 - a.1 * t - a.2 * (y - t)
  let Y : Set (ℝ × ℝ) := Set.Icc 0 C ×ˢ Set.Icc 0 C
  have ft (a : ℝ × ℝ) : Continuous (fun t => f t a) := by unfold f; fun_prop
  have fa (t : ℝ) : Continuous (f t) := by unfold f; fun_prop
  have cY : Convex ℝ Y := (convex_Icc _ _).prod (convex_Icc _ _)
  have qt (a : ℝ × ℝ) : QuasiconvexOn ℝ (feasible Wl Wu y) (fun t => f t a) :=
    (show ConvexOn ℝ (feasible Wl Wu y) (fun t => f t a) from ⟨convex_Icc _ _, fun s _ t _ p q _ _ hpq => by
      apply le_of_eq
      simp only [f, smul_eq_mul]
      linear_combination -(Wl * dual El a.1 + Wu * dual Eu a.2 - a.2 * y) * hpq⟩).quasiconvexOn
  have qa (t : ℝ) : QuasiconcaveOn ℝ Y (f t) :=
    (show ConcaveOn ℝ Y (f t) from ⟨cY, fun a _ a' _ p q hp hq hpq => by
      have h1 := mul_le_mul_of_nonneg_left (dual_concave cl (x := a.1) (y := a'.1) hp hq hpq) hWl.le
      have h2 := mul_le_mul_of_nonneg_left (dual_concave cu (x := a.2) (y := a'.2) hp hq hpq) hWu.le
      simp only [f, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      linarith⟩).quasiconcaveOn
  have hne : (feasible Wl Wu y).Nonempty := by
    obtain ⟨t, ht, -⟩ := exists_low hWl hWu hW cl cu hy h (Set.left_mem_Icc.2 hC) (Set.left_mem_Icc.2 hC)
    exact ⟨t, ht⟩
  obtain ⟨t, ht, a, ha, hs⟩ := Sion.exists_isSaddlePointOn hne (convex_Icc _ _) isCompact_Icc
    (fun a _ => (ft a).lowerSemicontinuous.lowerSemicontinuousOn _) (fun a _ => qt a)
    cY ⟨(0, 0), Set.left_mem_Icc.2 hC, Set.left_mem_Icc.2 hC⟩ (isCompact_Icc.prod isCompact_Icc)
    (fun t _ => (fa t).upperSemicontinuous.upperSemicontinuousOn _) (fun t _ => qa t)
  obtain ⟨t', ht', hle⟩ := exists_low hWl hWu hW cl cu hy h ha.1 ha.2
  refine ⟨t, ht, ?_⟩
  obtain ⟨c, hc, h1⟩ := hl (t / Wl)
  obtain ⟨d, hd, h2⟩ := hu ((y - t) / Wu)
  have h1' := mul_le_mul_of_nonneg_left (le_dual cl fun w _ => h1 w) hWl.le
  have h2' := mul_le_mul_of_nonneg_left (le_dual cu fun w _ => h2 w) hWu.le
  have h3 : f t (c, d) ≤ Eb y := (hs t' ht' (c, d) ⟨hc, hd⟩).trans hle
  have e1 : Wl * (El (t / Wl) + c * (t / Wl)) = Wl * El (t / Wl) + c * t := by field_simp
  have e2 : Wu * (Eu ((y - t) / Wu) + d * ((y - t) / Wu)) = Wu * Eu ((y - t) / Wu) + d * (y - t) := by field_simp
  rw [e1] at h1'
  rw [e2] at h2'
  simp only [f] at h3
  linarith

/-- Step 5: the least best split is monotone on both sides. -/
theorem exists_split (hC : 0 ≤ C) (hWl : 0 < Wl) (hWu : 0 < Wu) (hW : Wl + Wu = 1) (hl : Supported C El)
    (hu : Supported C Eu)
    (h : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ Set.Icc 0 C, Wl * dual El a + Wu * dual Eu a - a * y ≤ Eb y) :
    ∃ Z : ℝ → ℝ, Z 0 = 0 ∧ MonotoneOn Z (Set.Icc 0 1) ∧ MonotoneOn (fun y => y - Z y) (Set.Icc 0 1) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, Z y ≤ Wl ∧ y - Z y ≤ Wu ∧
        Wl * El (Z y / Wl) + Wu * Eu ((y - Z y) / Wu) ≤ Eb y := by
  have cl := hl.continuous
  have cu := hu.continuous
  let φ (y t : ℝ) : ℝ := Wl * El (t / Wl) + Wu * Eu ((y - t) / Wu)
  have cφ (y : ℝ) : Continuous (φ y) := by unfold φ; fun_prop
  have hex : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ feasible Wl Wu y, (∀ s ∈ feasible Wl Wu y, φ y t ≤ φ y s) ∧
      ∀ s ∈ feasible Wl Wu y, φ y s ≤ φ y t → t ≤ s := by
    intro y hy
    obtain ⟨t₀, ht₀, -⟩ := exists_point hC hWl hWu hW hl hu hy (h y hy)
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t₀, ht₀⟩ (cφ y).continuousOn
    have hcomp : IsCompact (feasible Wl Wu y ∩ {t | φ y t ≤ φ y m}) :=
      isCompact_Icc.inter_right (isClosed_le (cφ y) continuous_const)
    obtain ⟨t, ⟨ht, htm⟩, hleast⟩ := hcomp.exists_isLeast ⟨m, hm, le_refl (φ y m)⟩
    exact ⟨t, ht, fun s hs => le_trans htm (hmin hs), fun s hs hst => hleast ⟨hs, le_trans hst htm⟩⟩
  choose! Z hZ hmin hleast using hex
  have exl {p q r s : ℝ} (hpq : p ≤ q) (hpr : p ≤ r) (hs : q + r = p + s) :
      Wl * El (q / Wl) + Wl * El (r / Wl) ≤ Wl * El (p / Wl) + Wl * El (s / Wl) := by
    have := mul_le_mul_of_nonneg_left (hl.exchange (div_le_div_of_nonneg_right hpq hWl.le)
      (div_le_div_of_nonneg_right hpr hWl.le) (by rw [← add_div, hs, add_div])) hWl.le
    linarith
  have exu {p q r s : ℝ} (hpq : p ≤ q) (hpr : p ≤ r) (hs : q + r = p + s) :
      Wu * Eu (q / Wu) + Wu * Eu (r / Wu) ≤ Wu * Eu (p / Wu) + Wu * Eu (s / Wu) := by
    have := mul_le_mul_of_nonneg_left (hu.exchange (div_le_div_of_nonneg_right hpq hWu.le)
      (div_le_div_of_nonneg_right hpr hWu.le) (by rw [← add_div, hs, add_div])) hWu.le
    linarith
  refine ⟨Z, ?_, ?_, ?_, fun y hy => ?_⟩
  · have := mem_feasible.1 (hZ 0 (by norm_num))
    linarith [this.1.1, this.2.1]
  · intro Y hY Y' hY' hYY
    by_contra! hlt
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_feasible.1 (hZ Y hY)
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := mem_feasible.1 (hZ Y' hY')
    have f1 : Z Y' ∈ feasible Wl Wu Y := mem_feasible.2 ⟨⟨b1, b2⟩, by linarith, by linarith⟩
    have f2 : Z Y ∈ feasible Wl Wu Y' := mem_feasible.2 ⟨⟨a1, a2⟩, by linarith, by linarith⟩
    have h1 : φ Y (Z Y) < φ Y (Z Y') := by
      by_contra! hle
      exact absurd (hleast Y hY _ f1 hle) (not_le.2 hlt)
    have h2 := hmin Y' hY' _ f2
    have h3 := exu (p := Y - Z Y) (q := Y - Z Y') (r := Y' - Z Y) (s := Y' - Z Y') (by linarith) (by linarith)
      (by ring)
    simp only [φ] at h1 h2
    linarith
  · intro Y hY Y' hY' hYY
    by_contra! hlt
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_feasible.1 (hZ Y hY)
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := mem_feasible.1 (hZ Y' hY')
    -- the pairs `(T+d, Y'-z)` at `Y` and `(z-d, Y-T)` at `Y'`
    have e1 : Y - (Y - (Y' - Z Y')) = Y' - Z Y' := by ring
    have e2 : Y' - (Y' - (Y - Z Y)) = Y - Z Y := by ring
    have f1 : Y - (Y' - Z Y') ∈ feasible Wl Wu Y :=
      mem_feasible.2 ⟨⟨by linarith, by linarith⟩, by rw [e1]; exact b3, by rw [e1]; exact b4⟩
    have f2 : Y' - (Y - Z Y) ∈ feasible Wl Wu Y' :=
      mem_feasible.2 ⟨⟨by linarith, by linarith⟩, by rw [e2]; exact a3, by rw [e2]; exact a4⟩
    have h1 := hmin Y hY _ f1
    have h3 := exl (p := Z Y) (q := Y - (Y' - Z Y')) (r := Y' - (Y - Z Y)) (s := Z Y') (by linarith) (by linarith)
      (by ring)
    have h2 := hleast Y' hY' _ f2 (by
      simp only [φ, e1, e2] at h1 ⊢
      linarith)
    linarith
  · obtain ⟨⟨-, a2⟩, -, a4⟩ := mem_feasible.1 (hZ y hy)
    obtain ⟨t, ht, hle⟩ := exists_point hC hWl hWu hW hl hu hy (h y hy)
    exact ⟨a2, a4, (hmin y hy t ht).trans hle⟩

end Split

end

end BetSizing.Split
