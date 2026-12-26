import BetSizing.RaiseSplitDual

/-!
# The value hands of a bet can be split between the ends of its gap

`raiseSplit : RaiseSplit`, the analytic half of Theorem 9. `chord r s - (1+2r) y` is the line of the raise `r` in `take R s y`.
The dual function of `take R s` is bounded at every slope by the chord through two neighbouring raises (`dual_kink`), the
chords at the two ends of a gap average to at most the chord at `b` (`chord_jensen`), and `exists_split` does the rest.
-/

namespace BetSizing.Split

noncomputable section

/-- The intercept at `y = 0` of the line of the raise `r` after the bet `s`. -/
def chord (r s : ℝ) : ℝ := (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r))

theorem chord_self {s : ℝ} (hs : 0 ≤ s) : chord s s = 1 + 2 * s := by
  unfold chord
  field_simp
  ring

/-- Two chords cross at the point used in `dual_kink`. -/
theorem chord_diff {r r₁ r₂ s : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) :
    chord r₁ s - (1 + 2 * r₁) * ((1 + 2 * s) ^ 2 / (2 * (1 + r₁ + s) * (1 + r₂ + s))) -
      (chord r s - (1 + 2 * r) * ((1 + 2 * s) ^ 2 / (2 * (1 + r₁ + s) * (1 + r₂ + s)))) =
      (1 + 2 * s) ^ 2 * ((r₁ - r) * (r₂ - r)) / ((1 + s + r) * (1 + r₁ + s) * (1 + r₂ + s)) := by
  unfold chord
  have h1 : 1 + s + r₁ ≠ 0 := by positivity
  have h2 : 1 + r₁ + s ≠ 0 := by positivity
  have h3 : 1 + r₂ + s ≠ 0 := by positivity
  have h4 : 1 + s + r ≠ 0 := by positivity
  field_simp
  ring

/-- Step 2: the chords at the ends of the gap average to at most the chord at `b`. -/
theorem chord_jensen {B l b u r : ℝ} (hl : 0 ≤ l) (hlb : l < b) (hbu : b < u) (hr : 0 ≤ r) (hrB : r ≤ B) :
    lowWeight B l b u * chord r l + highWeight B l b u * chord r u ≤ chord r b := by
  have hb : 0 < b := hl.trans_lt hlb
  have hu : 0 < u := hb.trans hbu
  have hB : 0 ≤ B := hr.trans hrB
  have h1 : 0 < u - l := by linarith
  have key : chord r b - (lowWeight B l b u * chord r l + highWeight B l b u * chord r u) =
      (1 + 2 * r) ^ 2 * ((b - l) * (u - b) * (B - r)) /
        ((1 + B + b) * (1 + l + r) * (1 + u + r) * (1 + b + r)) := by
    unfold chord lowWeight highWeight
    have h1' := h1.ne'
    have h2 : 1 + B + b ≠ 0 := by positivity
    have h3 : 1 + l + r ≠ 0 := by positivity
    have h4 : 1 + u + r ≠ 0 := by positivity
    have h5 : 1 + b + r ≠ 0 := by positivity
    field_simp
    ring
  have h2 : 0 ≤ (1 + 2 * r) ^ 2 * ((b - l) * (u - b) * (B - r)) /
        ((1 + B + b) * (1 + l + r) * (1 + u + r) * (1 + b + r)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sub_nonneg.2 hlb.le) (sub_nonneg.2 hbu.le))
      (sub_nonneg.2 hrB))) (by positivity)
  linarith

theorem weights_sum {B l b u : ℝ} (hB : 0 ≤ B) (hb : 0 ≤ b) (hlu : l < u) :
    lowWeight B l b u + highWeight B l b u = 1 := by
  unfold lowWeight highWeight
  have h1 : u - l ≠ 0 := (sub_pos.2 hlu).ne'
  have h2 : 1 + B + b ≠ 0 := by positivity
  field_simp
  ring

/-- A point of an interval as a mixture of its ends. -/
theorem exists_mix {p q r : ℝ} (hp : p ≤ r) (hq : r ≤ q) :
    ∃ θ θ' : ℝ, 0 ≤ θ ∧ 0 ≤ θ' ∧ θ + θ' = 1 ∧ r = θ * p + θ' * q := by
  rcases (hp.trans hq).eq_or_lt with rfl | h
  · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by linarith⟩
  · have h' : 0 < q - p := sub_pos.2 h
    refine ⟨(q - r) / (q - p), (r - p) / (q - p), div_nonneg (by linarith) h'.le, div_nonneg (by linarith) h'.le,
      ?_, ?_⟩ <;> field_simp <;> ring

section Take

variable {R : Set ℝ} {s : ℝ}

theorem line_continuousOn (hs : 0 ≤ s) (hR : ∀ r ∈ insert s R, s ≤ r) (v : ℝ) :
    ContinuousOn (fun r => (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - v)) (insert s R) := by
  have h1 : Continuous fun r : ℝ => 1 + 2 * r := by fun_prop
  have h2 : Continuous fun r : ℝ => 1 + s + r := by fun_prop
  refine h1.continuousOn.mul ((continuousOn_const.div h2.continuousOn fun r hr => ?_).sub continuousOn_const)
  have := hs.trans (hR r hr)
  positivity

theorem exists_take (hs : 0 ≤ s) (hR : ∀ r ∈ insert s R, s ≤ r) (hc : IsCompact (insert s R)) (v : ℝ) :
    ∃ r ∈ insert s R, take R s v = chord r s - (1 + 2 * r) * v ∧
      ∀ t ∈ insert s R, chord t s - (1 + 2 * t) * v ≤ chord r s - (1 + 2 * r) * v := by
  obtain ⟨r, hr, h1, h2⟩ := hc.exists_sSup_image_eq_and_ge ⟨s, Set.mem_insert _ _⟩ (line_continuousOn hs hR v)
  have e (t : ℝ) : chord t s - (1 + 2 * t) * v = (1 + 2 * t) * ((1 + 2 * s) / (1 + s + t) - v) := by
    unfold chord; ring
  exact ⟨r, hr, by rw [e]; exact h1, fun t ht => by rw [e, e]; exact h2 t ht⟩

theorem line_le_take (hs : 0 ≤ s) (hR : ∀ r ∈ insert s R, s ≤ r) (hc : IsCompact (insert s R)) (v : ℝ) {t : ℝ}
    (ht : t ∈ insert s R) : chord t s - (1 + 2 * t) * v ≤ take R s v := by
  obtain ⟨r, -, h1, h2⟩ := exists_take hs hR hc v
  exact (h2 t ht).trans_eq h1.symm

theorem supported_take {B : ℝ} (hs : 0 ≤ s) (hR : ∀ r ∈ insert s R, s ≤ r) (hc : IsCompact (insert s R))
    (hB : ∀ r ∈ insert s R, r ≤ B) : Supported (1 + 2 * B) (take R s) := by
  intro v
  obtain ⟨r, hr, h1, -⟩ := exists_take hs hR hc v
  have h0 := hs.trans (hR r hr)
  refine ⟨1 + 2 * r, ⟨by linarith, by linarith [hB r hr]⟩, fun w => ?_⟩
  linarith [line_le_take hs hR hc w hr]

variable (hs : 0 ≤ s) (hR : ∀ r ∈ insert s R, s ≤ r) (hc : IsCompact (insert s R)) (hE : Continuous (take R s))

include hs hR hc hE

/-- Step 1: between two neighbouring raises the dual function is below the chord. -/
theorem dual_kink {r₁ r₂ θ θ' : ℝ} (h1 : s ≤ r₁) (h12 : r₁ ≤ r₂) (hno : ∀ r ∈ insert s R, r ≤ r₁ ∨ r₂ ≤ r)
    (hθ : θ + θ' = 1) :
    dual (take R s) (θ * (1 + 2 * r₁) + θ' * (1 + 2 * r₂)) ≤ θ * chord r₁ s + θ' * chord r₂ s := by
  have p1 := hs.trans h1
  have p2 := p1.trans h12
  set v := (1 + 2 * s) ^ 2 / (2 * (1 + r₁ + s) * (1 + r₂ + s)) with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 := by
    rw [hv, div_le_one (by positivity)]
    nlinarith [mul_nonneg p1 p2]
  obtain ⟨r, hr, he, -⟩ := exists_take hs hR hc v
  have pr := hs.trans (hR r hr)
  have d1 := chord_diff hs pr p1 p2
  have d2 := chord_diff hs p2 p1 p2
  rw [← hv] at d1 d2
  have d1' : 0 ≤ (1 + 2 * s) ^ 2 * ((r₁ - r) * (r₂ - r)) / ((1 + s + r) * (1 + r₁ + s) * (1 + r₂ + s)) := by
    apply div_nonneg (mul_nonneg (sq_nonneg _) _) (by positivity)
    rcases hno r hr with h | h
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  rw [sub_self, mul_zero, mul_zero, zero_div] at d2
  have h := dual_le hE (θ * (1 + 2 * r₁) + θ' * (1 + 2 * r₂)) ⟨hv0, hv1⟩
  have e2 : chord r₂ s = chord r₁ s - (1 + 2 * r₁) * v + (1 + 2 * r₂) * v := by linarith
  have hm : take R s v ≤ chord r₁ s - (1 + 2 * r₁) * v := by linarith
  calc _ ≤ (chord r₁ s - (1 + 2 * r₁) * v) + (θ * (1 + 2 * r₁) + θ' * (1 + 2 * r₂)) * v := by linarith
    _ = (θ + θ') * (chord r₁ s - (1 + 2 * r₁) * v) + (θ * (1 + 2 * r₁) + θ' * (1 + 2 * r₂)) * v := by
      rw [hθ, one_mul]
    _ = _ := by rw [e2]; ring

/-- The dual function at `a` is at most `a`. -/
theorem dual_le_self (a : ℝ) : dual (take R s) a ≤ a := by
  have h := dual_le hE a (Set.right_mem_Icc.2 zero_le_one)
  obtain ⟨r, hr, he, -⟩ := exists_take hs hR hc 1
  have hsr := hR r hr
  have h0 : 0 < 1 + s + r := by linarith
  have h1 : (1 + 2 * s) / (1 + s + r) ≤ 1 := (div_le_one h0).2 (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 2 * r by linarith)
  unfold chord at he
  linarith

end Take

/-- The chord from `(1+2s, 1+2s)` to the raise `r₁` has the slope of a ray through `-(1+2r₁)`. -/
theorem half_chord {r₁ s θ θ' : ℝ} (hs : 0 ≤ s) (h1 : 0 ≤ r₁) (hθ : θ + θ' = 1) :
    θ * chord s s + θ' * chord r₁ s =
      (1 + 2 * r₁ + (θ * (1 + 2 * s) + θ' * (1 + 2 * r₁))) / (2 * (1 + 2 * r₁)) * chord r₁ s := by
  obtain rfl : θ' = 1 - θ := by linarith
  rw [chord_self hs]
  unfold chord
  have h2 : 1 + s + r₁ ≠ 0 := by positivity
  field_simp
  ring

/-- Step 3(d): in an empty gap, below the next raise `r₁`. -/
theorem dual_half {R : Set ℝ} {s r₁ a : ℝ} (hs : 0 ≤ s) (hR : ∀ r ∈ insert s R, s ≤ r)
    (hc : IsCompact (insert s R)) (hE : Continuous (take R s)) (h1 : s ≤ r₁)
    (hno : ∀ r ∈ insert s R, r ≤ s ∨ r₁ ≤ r) (ha : a ≤ 1 + 2 * r₁) :
    dual (take R s) a ≤ (1 + 2 * r₁ + a) / (2 * (1 + 2 * r₁)) * chord r₁ s := by
  have p1 := hs.trans h1
  rcases le_total (1 + 2 * s) a with h | h
  · obtain ⟨θ, θ', -, -, hθ, rfl⟩ := exists_mix h ha
    rw [← half_chord hs p1 hθ]
    exact dual_kink hs hR hc hE le_rfl h1 hno hθ
  · refine (dual_le_self hs hR hc hE a).trans ?_
    have e : (1 + 2 * r₁ + a) / (2 * (1 + 2 * r₁)) * chord r₁ s =
        (1 + 2 * r₁ + a) * (1 + 2 * s) / (2 * (1 + s + r₁)) := by
      unfold chord
      have h2 : 1 + s + r₁ ≠ 0 := by positivity
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith

/-- Step 3: the dual inequality. -/
theorem dual_ineq {B l b u : ℝ} {A : Set ℝ} (hl : 0 ≤ l) (hlb : l < b) (hbu : b < u) (huB : u ≤ B)
    (hA : A ⊆ Set.Ioc 0 B) (hBA : B ∈ A) (hK : ∃ K, IsClosed K ∧ A = K ∩ Set.Ioc 0 B)
    (hgap : Set.Ioo l u ⊆ A ∨ Set.Ioo l u ∩ A = ∅)
    (hc : ∀ s, 0 ≤ s → s ≤ B → IsCompact (insert s (common A s)))
    (hE : ∀ s, 0 ≤ s → s ≤ B → Continuous (take (common A s) s)) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) {a : ℝ}
    (ha : a ∈ Set.Icc 0 (1 + 2 * B)) :
    lowWeight B l b u * dual (take (common A l) l) a + highWeight B l b u * dual (take (common A u) u) a - a * y ≤
      take (common A b) b y := by
  have hb : 0 < b := hl.trans_lt hlb
  have hu : 0 < u := hb.trans hbu
  have hB : 0 < B := hu.trans_le huB
  have hlB : l ≤ B := by linarith
  have hbB : b ≤ B := by linarith
  have hWl : 0 < lowWeight B l b u := by
    have := sub_pos.2 hbu
    have := sub_pos.2 (hlb.trans hbu)
    unfold lowWeight; positivity
  have hWu : 0 < highWeight B l b u := by
    have := sub_pos.2 hlb
    have := sub_pos.2 (hlb.trans hbu)
    unfold highWeight; positivity
  have hW := weights_sum hB.le hb.le (hlb.trans hbu)
  have hR (s : ℝ) : ∀ r ∈ insert s (common A s), s ≤ r := by
    rintro r (rfl | hr)
    · exact le_rfl
    · exact hr.2.le
  -- the raises between two amounts form a compact set
  have hcomp {p q : ℝ} (hp : 0 < p) (hq : q ≤ B) : IsCompact (A ∩ Set.Icc p q) := by
    obtain ⟨K, hK, rfl⟩ := hK
    have : K ∩ Set.Ioc 0 B ∩ Set.Icc p q = K ∩ Set.Icc p q := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, hp.trans_le h2, h3.trans hq⟩, h2, h3⟩
    rw [this]
    exact isCompact_Icc.inter_left hK
  have lineb {r : ℝ} (hr : r ∈ insert b (common A b)) : chord r b - (1 + 2 * r) * y ≤ take (common A b) b y :=
    line_le_take hb.le (hR b) (hc b hb.le hbB) y hr
  obtain ⟨r₁, ⟨hr₁A, hur₁, hr₁B⟩, hleast⟩ := (hcomp hu le_rfl).exists_isLeast ⟨B, hBA, huB, le_rfl⟩
  have hr₁0 : 0 ≤ r₁ := hu.le.trans hur₁
  -- mixing the kink bounds at two neighbours of `A`
  have finish {p q θ θ' : ℝ} (hp0 : 0 ≤ p) (hpB : p ≤ B) (hq0 : 0 ≤ q) (hqB : q ≤ B) (h1 : 0 ≤ θ) (h2 : 0 ≤ θ')
      (hpb : p ∈ insert b (common A b)) (hqb : q ∈ insert b (common A b)) (hθ : θ + θ' = 1)
      (hdl : dual (take (common A l) l) (θ * (1 + 2 * p) + θ' * (1 + 2 * q)) ≤ θ * chord p l + θ' * chord q l)
      (hdu : dual (take (common A u) u) (θ * (1 + 2 * p) + θ' * (1 + 2 * q)) ≤ θ * chord p u + θ' * chord q u) :
      lowWeight B l b u * dual (take (common A l) l) (θ * (1 + 2 * p) + θ' * (1 + 2 * q)) +
        highWeight B l b u * dual (take (common A u) u) (θ * (1 + 2 * p) + θ' * (1 + 2 * q)) -
        (θ * (1 + 2 * p) + θ' * (1 + 2 * q)) * y ≤ take (common A b) b y := by
    have k1 := mul_le_mul_of_nonneg_left hdl hWl.le
    have k2 := mul_le_mul_of_nonneg_left hdu hWu.le
    have k3 := mul_le_mul_of_nonneg_left (chord_jensen (B := B) hl hlb hbu hp0 hpB) h1
    have k4 := mul_le_mul_of_nonneg_left (chord_jensen (B := B) hl hlb hbu hq0 hqB) h2
    have k5 := mul_le_mul_of_nonneg_left (lineb hpb) h1
    have k6 := mul_le_mul_of_nonneg_left (lineb hqb) h2
    have k7 : θ * take (common A b) b y + θ' * take (common A b) b y = take (common A b) b y := by
      rw [← add_mul, hθ, one_mul]
    linarith
  rcases le_total a (1 + 2 * b) with hab | hab
  · -- (c) below the call
    have k1 := mul_le_mul_of_nonneg_left (dual_le_self hl (hR l) (hc l hl hlB) (hE l hl hlB) a) hWl.le
    have k2 := mul_le_mul_of_nonneg_left (dual_le_self hu.le (hR u) (hc u hu.le huB) (hE u hu.le huB) a) hWu.le
    have k3 := lineb (Set.mem_insert b _)
    rw [chord_self hb.le] at k3
    have k4 := mul_le_mul_of_nonneg_right hab (sub_nonneg.2 hy.2)
    have k5 : lowWeight B l b u * a + highWeight B l b u * a = a := by rw [← add_mul, hW, one_mul]
    linarith
  rcases le_total (1 + 2 * r₁) a with har | har
  · -- (a) between two neighbours of `A` above the gap
    obtain ⟨r, rfl⟩ : ∃ r, a = 1 + 2 * r := ⟨(a - 1) / 2, by ring⟩
    have h1r : r₁ ≤ r := by linarith
    have hrB : r ≤ B := by linarith [ha.2]
    obtain ⟨p, ⟨hpA, hp1, hp2⟩, hpg⟩ := (hcomp (hu.trans_le hur₁) hrB).exists_isGreatest ⟨r₁, hr₁A, le_rfl, h1r⟩
    obtain ⟨q, ⟨hqA, hq1, hq2⟩, hql⟩ :=
      (hcomp ((hu.trans_le hur₁).trans_le h1r) le_rfl).exists_isLeast ⟨B, hBA, hrB, le_rfl⟩
    have hup : u ≤ p := hur₁.trans hp1
    have hno (s : ℝ) (hsu : s ≤ u) : ∀ t ∈ insert s (common A s), t ≤ p ∨ q ≤ t := by
      rintro t (rfl | ht)
      · exact Or.inl (hsu.trans hup)
      · rcases le_total t r with h | h
        · left
          rcases le_total r₁ t with h' | h'
          · exact hpg ⟨ht.1, h', h⟩
          · exact h'.trans hp1
        · exact Or.inr (hql ⟨ht.1, h, (hA ht.1).2⟩)
    obtain ⟨θ, θ', h1, h2, hθ, he⟩ := exists_mix hp2 hq1
    have he' : 1 + 2 * r = θ * (1 + 2 * p) + θ' * (1 + 2 * q) := by rw [he]; linear_combination -hθ
    rw [he']
    have hp0 : 0 ≤ p := hu.le.trans hup
    have hpq : p ≤ q := hp2.trans hq1
    exact finish hp0 (hp2.trans hrB) (hp0.trans hpq) hq2 h1 h2
      (Set.mem_insert_of_mem _ ⟨hpA, hbu.trans_le hup⟩)
      (Set.mem_insert_of_mem _ ⟨hqA, hbu.trans_le (hup.trans hpq)⟩) hθ
      (dual_kink hl (hR l) (hc l hl hlB) (hE l hl hlB) (by linarith) hpq (hno l (by linarith)) hθ)
      (dual_kink hu.le (hR u) (hc u hu.le huB) (hE u hu.le huB) hup hpq (hno u le_rfl) hθ)
  rcases hgap with hfill | hempty
  · -- (b) inside a filled gap
    have huA : u ∈ A := by
      obtain ⟨K, hK, rfl⟩ := hK
      refine ⟨?_, hu, huB⟩
      have h1 : closure (Set.Ioo l u) ⊆ K := closure_minimal (fun r hr => (hfill hr).1) hK
      rw [closure_Ioo (hlb.trans hbu).ne] at h1
      exact h1 ⟨(hlb.trans hbu).le, le_rfl⟩
    have hr₁u : r₁ ≤ u := hleast ⟨huA, le_rfl, huB⟩
    obtain ⟨r, rfl⟩ : ∃ r, a = 1 + 2 * r := ⟨(a - 1) / 2, by ring⟩
    have hbr : b ≤ r := by linarith
    have hru : r ≤ u := by linarith
    have hr0 : 0 ≤ r := hb.le.trans hbr
    have hrb : r ∈ insert b (common A b) := by
      rcases hbr.eq_or_lt with h | h
      · exact h ▸ Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ ⟨?_, h⟩
        rcases hru.eq_or_lt with h' | h'
        · exact h' ▸ huA
        · exact hfill ⟨hlb.trans h, h'⟩
    have k1 := dual_kink hl (hR l) (hc l hl hlB) (hE l hl hlB) (r₁ := r) (r₂ := r) (θ := 1) (θ' := 0) (by linarith)
      le_rfl (fun t _ => le_total t r) (by norm_num)
    have k2 : dual (take (common A u) u) (1 + 2 * r) ≤ chord r u := by
      refine (dual_le_self hu.le (hR u) (hc u hu.le huB) (hE u hu.le huB) _).trans ?_
      unfold chord
      refine le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).2 (by linarith))
    have := finish hr0 (hru.trans huB) hr0 (hru.trans huB) zero_le_one le_rfl hrb hrb (by norm_num) k1
      (by simpa using k2)
    simpa using this
  · -- (d) an empty gap, below the next raise
    have hno (s : ℝ) (hs : s = l ∨ s = u) : ∀ t ∈ insert s (common A s), t ≤ s ∨ r₁ ≤ t := by
      rintro t (rfl | ht)
      · exact Or.inl le_rfl
      · right
        have hut : u ≤ t := by
          rcases hs with rfl | rfl
          · by_contra! h
            exact (Set.eq_empty_iff_forall_notMem.1 hempty t) ⟨⟨ht.2, h⟩, ht.1⟩
          · exact ht.2.le
        exact hleast ⟨ht.1, hut, (hA ht.1).2⟩
    have hbr₁ : b < r₁ := hbu.trans_le hur₁
    have k1 := dual_half hl (hR l) (hc l hl hlB) (hE l hl hlB) (by linarith) (hno l (Or.inl rfl)) har
    have k2 := dual_half hu.le (hR u) (hc u hu.le huB) (hE u hu.le huB) hur₁ (hno u (Or.inr rfl)) har
    have hm : 0 ≤ (1 + 2 * r₁ + a) / (2 * (1 + 2 * r₁)) := div_nonneg (by linarith [ha.1]) (by linarith)
    have k3 := mul_le_mul_of_nonneg_left (chord_jensen (B := B) hl hlb hbu hr₁0 hr₁B) hm
    have k1' := mul_le_mul_of_nonneg_left k1 hWl.le
    have k2' := mul_le_mul_of_nonneg_left k2 hWu.le
    obtain ⟨θ, θ', h1, h2, hθ, he⟩ := exists_mix hab har
    have k4 := half_chord hb.le hr₁0 hθ
    rw [← he] at k4
    have k5 := mul_le_mul_of_nonneg_left (lineb (Set.mem_insert b _)) h1
    have k6 := mul_le_mul_of_nonneg_left (lineb (Set.mem_insert_of_mem _ ⟨hr₁A, hbr₁⟩)) h2
    have k7 : θ * take (common A b) b y + θ' * take (common A b) b y = take (common A b) b y := by
      rw [← add_mul, hθ, one_mul]
    have k8 : a * y = θ * ((1 + 2 * b) * y) + θ' * ((1 + 2 * r₁) * y) := by rw [he]; ring
    linarith

/-- The analytic half of Theorem 9. -/
theorem raiseSplit : RaiseSplit := by
  intro B l b u A hl hlb hbu huB hA hBA hK hgap
  have hb : 0 < b := hl.trans_lt hlb
  have hu : 0 < u := hb.trans hbu
  have hB : 0 < B := hu.trans_le huB
  have hWl : 0 < lowWeight B l b u := by
    have := sub_pos.2 hbu
    have := sub_pos.2 (hlb.trans hbu)
    unfold lowWeight; positivity
  have hWu : 0 < highWeight B l b u := by
    have := sub_pos.2 hlb
    have := sub_pos.2 (hlb.trans hbu)
    unfold highWeight; positivity
  have hc (s : ℝ) (hs : 0 ≤ s) (hsB : s ≤ B) : IsCompact (insert s (common A s)) := by
    obtain ⟨K, hK, rfl⟩ := hK
    have : insert s (common (K ∩ Set.Ioc 0 B) s) = insert s (K ∩ Set.Icc s B) := by
      ext r
      simp only [common, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro (h | ⟨⟨h1, -, h2⟩, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, h3.le, h2⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · rcases h2.eq_or_lt with h | h
          · exact Or.inl h.symm
          · exact Or.inr ⟨⟨h1, hs.trans_lt h, h3⟩, h⟩
    rw [this]
    exact (isCompact_Icc.inter_left hK).insert s
  have hsup (s : ℝ) (hs : 0 ≤ s) (hsB : s ≤ B) : Supported (1 + 2 * B) (take (common A s) s) := by
    apply supported_take hs _ (hc s hs hsB)
    · rintro r (rfl | hr)
      · exact hsB
      · exact (hA hr.1).2
    · rintro r (rfl | hr)
      · exact le_rfl
      · exact hr.2.le
  exact exists_split (by positivity) hWl hWu (weights_sum hB.le hb.le (hlb.trans hbu)) (hsup l hl (by linarith))
    (hsup u hu.le huB) fun y hy a ha =>
      dual_ineq hl hlb hbu huB hA hBA hK hgap hc (fun s hs hsB => (hsup s hs hsB).continuous) hy ha

end

end BetSizing.Split
