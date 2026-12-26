import BetSizing.Basic
import BetSizing.Algebra
import BetSizing.Statements

namespace BetSizing

noncomputable section

namespace TiesProof

private theorem finite_HS (S : Finset ℝ) (l u : ℝ) :
    (insert (l + u) ((fun s => Hs s l u) '' {s | s ∈ S ∧ u ≤ s})).Finite := by
  have h : {s : ℝ | s ∈ S ∧ u ≤ s}.Finite := S.finite_toSet.subset (fun _ hs => hs.1)
  exact (h.image _).insert _

theorem le_HS_sum (S : Finset ℝ) (l u : ℝ) : l + u ≤ HS S l u :=
  le_csSup (finite_HS S l u).bddAbove (Set.mem_insert _ _)

theorem le_HS_size {S : Finset ℝ} {s l u : ℝ} (hs : s ∈ S) (hu : u ≤ s) :
    Hs s l u ≤ HS S l u :=
  le_csSup (finite_HS S l u).bddAbove (Set.mem_insert_of_mem _ ⟨s, ⟨hs, hu⟩, rfl⟩)

theorem HS_le {S : Finset ℝ} {l u w : ℝ} (h : l + u ≤ w)
    (hs : ∀ s ∈ S, u ≤ s → Hs s l u ≤ w) : HS S l u ≤ w := by
  apply csSup_le ⟨l + u, Set.mem_insert _ _⟩
  rintro _ (rfl | ⟨s, ⟨hm, hu⟩, rfl⟩)
  · exact h
  · exact hs s hm hu

theorem Hs_at_right (l : ℝ) {u : ℝ} (hu : 0 < u) : Hs u l u = u + 1 / 2 := by
  unfold Hs
  have h : 2 * (1 + 2 * u) ≠ 0 := by positivity
  rw [show l * u / u = l by rw [mul_div_cancel_right₀ _ hu.ne']]
  apply (div_eq_iff h).2
  ring

theorem le_HS_right {S : Finset ℝ} {l u : ℝ} (hu : u ∈ S) (hu0 : 0 < u) :
    u + 1 / 2 ≤ HS S l u := Hs_at_right l hu0 ▸ le_HS_size (l := l) hu le_rfl

theorem Hs_sub_form {s : ℝ} (l u : ℝ) (hs : 0 < s) :
    Hs s l u = s + 1 / 2 - (s - l) * (s - u) / (s - s / (1 + s) / 2) := by
  rw [Hs, ← Algebra.ties_closed_form l u s hs]
  have h₁ : 1 + s ≠ 0 := by positivity
  have h₂ : s - s / (1 + s) / 2 = s * (1 + 2 * s) / (2 * (1 + s)) := by
    field_simp
    ring
  rw [h₂]
  have h₃ : 1 + 2 * s ≠ 0 := by positivity
  field_simp [hs.ne']
  ring

theorem tau_denom_pos {s : ℝ} (hs : 0 < s) : 0 < s - s / (1 + s) / 2 := by
  have h : s / (1 + s) ≤ s := (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg s])
  linarith

theorem HS_le_sum {S : Finset ℝ} {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) :
    HS S l u ≤ 1 + l + u := by
  apply HS_le (by linarith)
  intro s _ hus
  have hs : 0 < s := by linarith
  rw [Hs, ← Algebra.ties_closed_form l u s hs, div_le_iff₀ (tau_denom_pos hs)]
  exact Algebra.ties_other_ray l u s hl hlu.le hus

/-- The dual quadratic can only be positive inside a missing gap. -/
theorem dual_gap {S : Finset ℝ} {l b u a d price : ℝ}
    (gap : IsGap S l u) (hl : 0 ≤ l) (hlb : l < b) (hbu : b < u)
    (hd : 0 ≤ d) (ha : a ≤ 1) (hp : 0 ≤ price)
    (hq : ∀ s ∈ S, a * s - d * s ^ 2 ≤ price)
    (ht : ∀ s ∈ S, (a - 1) * s + (1 / 2 + d / 4) * (s / (1 + s)) ≤ price)
    (hu : u ∈ S) :
    a * b - d * b ^ 2 - price ≤ (b - l) * (u - b) / HS S l u := by
  have hu0 : 0 < u := by linarith
  have hH : 0 < HS S l u := lt_of_lt_of_le (by linarith) (le_HS_right (l := l) hu hu0)
  by_cases hb : a * b - d * b ^ 2 - price ≤ 0
  · exact hb.trans (by positivity)
  let f (s : ℝ) := a * s - d * s ^ 2 - price
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hfl : f l ≤ 0 := by
    rcases Finset.mem_insert.mp gap.1 with rfl | hm
    · simpa [f] using hp
    · dsimp [f]; linarith [hq l hm]
  have hfu : f u ≤ 0 := by dsimp [f]; linarith [hq u hu]
  have hfb : 0 < f b := lt_of_not_ge hb
  obtain ⟨x, ⟨hlx, hxb⟩, hx⟩ := intermediate_value_Icc hlb.le hc.continuousOn
    (show 0 ∈ Set.Icc (f l) (f b) from ⟨hfl, hfb.le⟩)
  obtain ⟨y, ⟨hby, hyu⟩, hy⟩ := intermediate_value_Icc' hbu.le hc.continuousOn
    (show 0 ∈ Set.Icc (f u) (f b) from ⟨hfu, hfb.le⟩)
  change f x = 0 at hx
  change f y = 0 at hy
  have hxy : x < y := by
    rcases hxb.eq_or_lt with rfl | hxb
    · linarith
    · exact hxb.trans_le hby
  have ha' : a = d * (x + y) := by
    have hfactor : (y - x) * (a - d * (x + y)) = 0 := by dsimp [f] at hx hy; nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hxy.ne'))
  have hp' : price = d * (x * y) := by dsimp [f] at hx; rw [ha'] at hx; nlinarith
  have he : f b = d * ((b - x) * (y - b)) := by dsimp [f]; rw [ha', hp']; ring
  change f b ≤ _
  rw [le_div_iff₀ hH]
  have hfnon := hfb.le
  have hg : 0 ≤ (b - l) * (u - b) := by positivity
  have hw := Algebra.ties_widen l x b y u u 0 hl hlx hxb hby hyu le_rfl le_rfl
  by_contra! hbad
  have hH' := HS_le (S := S) (l := l) (u := u) (w := (b - l) * (u - b) / f b)
  have hsumb : l + u ≤ (b - l) * (u - b) / f b := by
    rw [le_div_iff₀ hfb, he]
    calc
      (l + u) * (d * ((b - x) * (y - b))) ≤ (b - l) * (u - b) * (d * (x + y)) := by
        nlinarith only [mul_le_mul_of_nonneg_left hw.1 hd]
      _ ≤ (b - l) * (u - b) := by simpa [← ha'] using mul_le_mul_of_nonneg_left ha hg
  have hbounds : ∀ s ∈ S, u ≤ s → Hs s l u ≤ (b - l) * (u - b) / f b := by
    intro s hm hus
    have hs : 0 < s := hu0.trans_le hus
    let t := s / (1 + s)
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have hden : 0 < s - t / 2 := tau_denom_pos hs
    have hw := (Algebra.ties_widen l x b y u s t hl hlx hxb hby hyu hus ht0).2
    have hd' : d * (s * (x + y) - x * y + t / 4) ≤ s - t / 2 := by
      apply Algebra.ties_dual
      simpa only [← ha', ← hp', t] using ht s hm
    rw [le_div_iff₀ hfb, Hs, ← Algebra.ties_closed_form l u s hs, div_mul_eq_mul_div,
      div_le_iff₀ hden, he]
    change (s * (l + u) - l * u + t / 4) * (d * ((b - x) * (y - b))) ≤ _
    calc
      _ ≤ (b - l) * (u - b) * (d * (s * (x + y) - x * y + t / 4)) := by
        nlinarith only [mul_le_mul_of_nonneg_left hw hd]
      _ ≤ _ := mul_le_mul_of_nonneg_left hd' hg
  exact (not_le_of_gt hbad) (by
    simpa [mul_comm] using (le_div_iff₀ hfb).1 (hH' hsumb hbounds))

/-- Gain over checking for one strong unit and `r` weak units. OOP hands
that lose to both contribute zero. -/
def pairGain (q₁ q₂ q₃ q₄ s r : ℝ) : ℝ :=
  q₁ * min (r / 2) s + q₂ * min r (s * (1 - r)) - q₃ * (s * r) - q₄ * (s * (1 + r))

theorem pair_at_kinks {q₁ q₂ q₃ q₄ : ℝ} (hq : q₁ + q₂ + q₃ + q₄ = 1)
    {s : ℝ} (hs : 0 ≤ s) :
    pairGain q₁ q₂ q₃ q₄ s (2 * s) =
        (q₁ + q₂ - q₄) * s - 2 * (1 - q₁) * s ^ 2 ∧
    pairGain q₁ q₂ q₃ q₄ s (s / (1 + s)) =
        (q₁ + q₂ - q₄ - 1) * s + (1 / 2 + 2 * (1 - q₁) / 4) * (s / (1 + s)) := by
  have he : s * (1 - s / (1 + s)) = s / (1 + s) := by field_simp; ring
  have ht : s / (1 + s) ≤ s := (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg s])
  have h₂ : s * (1 - 2 * s) ≤ 2 * s := by nlinarith [sq_nonneg s]
  simp only [pairGain, he, min_self, min_eq_left (show s / (1 + s) / 2 ≤ s by linarith),
    min_eq_right (show (2 * s) / 2 ≥ s by linarith), min_eq_right h₂]
  obtain ⟨hbig, hsmall⟩ := Algebra.ties_gains s q₁ q₂ q₃ q₄ hs hq
  constructor
  · linarith only [hbig]
  · rw [← hsmall]
    nlinarith only [mul_nonneg (sq_nonneg q₃) (sq_nonneg s), he,
      show q₃ * (s / (1 + s) - s) = -(q₃ * (s * (s / (1 + s)))) by linear_combination -q₃ * he]

private theorem affine_bound {r x y m c : ℝ} (hx : x ≤ r) (hy : r ≤ y)
    (h₁ : m * x + c ≤ 0) (h₂ : m * y + c ≤ 0) : m * r + c ≤ 0 := by
  by_cases hm : 0 ≤ m
  · linarith only [mul_le_mul_of_nonneg_left hy hm, h₂]
  · linarith only [mul_le_mul_of_nonpos_left hx (le_of_not_ge hm), h₁]

/-- A price that covers both kink bets and checking covers the whole pair. -/
theorem pair_le_price {q₁ q₂ q₃ q₄ s r price μ : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hq₂ : 0 ≤ q₂) (hq₃ : 0 ≤ q₃) (hq₄ : 0 ≤ q₄)
    (hp : 0 ≤ price) (hμ : 0 ≤ μ)
    (ht : pairGain q₁ q₂ q₃ q₄ s (s / (1 + s)) ≤ price + μ * (s / (1 + s)))
    (h2 : pairGain q₁ q₂ q₃ q₄ s (2 * s) ≤ price + μ * (2 * s)) :
    pairGain q₁ q₂ q₃ q₄ s r ≤ price + μ * r := by
  let t := s / (1 + s)
  have he : s * (1 - t) = t := by dsimp [t]; field_simp; ring
  have ht2 : t ≤ 2 * s := by
    dsimp [t]
    have := (div_le_iff₀ (show 0 < 1 + s by positivity)).2 (show s ≤ s * (1 + s) by nlinarith)
    linarith
  have hsmall : ∀ z ≤ t, pairGain q₁ q₂ q₃ q₄ s z =
      q₁ * (z / 2) + q₂ * z - q₃ * (s * z) - q₄ * (s * (1 + z)) := by
    intro z hz
    unfold pairGain
    rw [min_eq_left (show z / 2 ≤ s by linarith), min_eq_left]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hz)]
  have hmid : ∀ z, t ≤ z → z ≤ 2 * s → pairGain q₁ q₂ q₃ q₄ s z =
      q₁ * (z / 2) + q₂ * (s * (1 - z)) - q₃ * (s * z) - q₄ * (s * (1 + z)) := by
    intro z htz hz
    unfold pairGain
    rw [min_eq_left (show z / 2 ≤ s by linarith), min_eq_right]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr htz)]
  have hlarge : ∀ z, 2 * s ≤ z → pairGain q₁ q₂ q₃ q₄ s z =
      q₁ * s + q₂ * (s * (1 - z)) - q₃ * (s * z) - q₄ * (s * (1 + z)) := by
    intro z hz
    unfold pairGain
    rw [min_eq_right (show s ≤ z / 2 by linarith), min_eq_right]
    nlinarith [mul_nonneg hs (show 0 ≤ z - t by linarith)]
  change pairGain q₁ q₂ q₃ q₄ s t ≤ price + μ * t at ht
  by_cases hrt : r ≤ t
  · rw [hsmall _ hrt]
    rw [hsmall _ le_rfl] at ht
    have h := affine_bound hr hrt (m := q₁ / 2 + q₂ - q₃ * s - q₄ * s - μ)
      (c := -q₄ * s - price) (by nlinarith [mul_nonneg hq₄ hs]) (by nlinarith only [ht])
    nlinarith only [h]
  by_cases hr2 : r ≤ 2 * s
  · rw [hmid _ (le_of_not_ge hrt) hr2]
    rw [hmid _ le_rfl ht2] at ht
    rw [hmid _ ht2 le_rfl] at h2
    have h := affine_bound (le_of_not_ge hrt) hr2
      (m := q₁ / 2 - q₂ * s - q₃ * s - q₄ * s - μ) (c := q₂ * s - q₄ * s - price)
      (by nlinarith only [ht]) (by nlinarith only [h2])
    nlinarith only [h]
  · rw [hlarge _ (le_of_not_ge hr2)]
    rw [hlarge _ le_rfl] at h2
    have hm : q₂ * (s * (1 - r)) - q₃ * (s * r) - q₄ * (s * (1 + r)) ≤
        q₂ * (s * (1 - 2 * s)) - q₃ * (s * (2 * s)) - q₄ * (s * (1 + 2 * s)) := by
      have h : 0 ≤ s * (r - 2 * s) := mul_nonneg hs (by linarith [lt_of_not_ge hr2])
      nlinarith only [mul_nonneg hq₂ h, mul_nonneg hq₃ h, mul_nonneg hq₄ h]
    have hμ' := mul_le_mul_of_nonneg_left (le_of_not_ge hr2) hμ
    linarith

/-- Each normalized pair satisfies the gap bound if its menu bets are covered
by nonnegative prices. -/
theorem pair_gap {S : Finset ℝ} {l b u q₁ q₂ q₃ q₄ price μ : ℝ}
    (gap : IsGap S l u) (hl : 0 ≤ l) (hlb : l < b) (hbu : b < u) (hu : u ∈ S)
    (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (h₃ : 0 ≤ q₃) (h₄ : 0 ≤ q₄)
    (hq : q₁ + q₂ + q₃ + q₄ = 1) (hp : 0 ≤ price) (hμ : 0 ≤ μ)
    (hmenu : ∀ s ∈ S, ∀ r, 0 ≤ r → pairGain q₁ q₂ q₃ q₄ s r ≤ price + μ * r)
    (hbmenu : ∀ s ∈ S, 0 < s) {r : ℝ} (hr : 0 ≤ r) :
    pairGain q₁ q₂ q₃ q₄ b r ≤ price + (μ + tiesBound S l u) * r + tiesBound S l u := by
  let τ (s : ℝ) := s / (1 + s)
  let a := q₁ + q₂ - q₄
  let d := 2 * (1 - q₁)
  let D := tiesBound S l u
  have ha : a ≤ 1 := by dsimp [a]; linarith
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hd' : d ≤ 2 := by dsimp [d]; linarith
  have hb : 0 < b := hl.trans_lt hlb
  have hu0 : 0 < u := hb.trans hbu
  have hH : 0 < HS S l u := lt_of_lt_of_le (by linarith) (le_HS_right (l := l) hu hu0)
  have hD : 0 ≤ D := by unfold D tiesBound; positivity
  have hτ (s : ℝ) (hs : 0 ≤ s) : 0 ≤ τ s := by dsimp [τ]; positivity
  have hkink s (hs : 0 ≤ s) := pair_at_kinks hq hs
  have hA (s : ℝ) (hs : s ∈ S) : (a - 2 * μ) * s - d * s ^ 2 ≤ price := by
    have h := hmenu s hs (2 * s) (by linarith [hbmenu s hs])
    rw [(hkink s (hbmenu s hs).le).1] at h
    dsimp [a, d]
    linarith only [h]
  have hB (s : ℝ) (hs : s ∈ insert 0 S) :
      (a - 1) * s + (1 / 2 + d / 4 - μ) * τ s ≤ price := by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · simpa [τ] using hp
    · have h := hmenu s hs (τ s) (hτ s (hbmenu s hs).le)
      rw [(hkink s (hbmenu s hs).le).2] at h
      change (a - 1) * s + (1 / 2 + d / 4) * τ s ≤ price + μ * τ s at h
      linarith only [h]
  have hB' (s : ℝ) (hs : s ∈ S) :
      (a - 2 * μ - 1) * s + (1 / 2 + d / 4) * τ s ≤ price := by
    have hs0 := hbmenu s hs
    have ht : τ s ≤ s := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    linarith only [hB s (Finset.mem_insert_of_mem hs), mul_nonneg hμ (show 0 ≤ 2 * s - τ s by linarith)]
  have hmax := Algebra.independent_max l b u (√(1 + 2 * l)) (√(1 + 2 * u))
    (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by positivity))
  have hscale : (b - l) * (u - b) / HS S l u ≤ D * (1 + 2 * b) := by
    unfold D tiesBound
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hH (show 0 < 4 * HS S l u by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_right hmax hH.le]
  rw [show price + (μ + D) * r + D = price + D + (μ + D) * r by ring]
  apply pair_le_price hb.le hr h₂ h₃ h₄ (add_nonneg hp hD) (add_nonneg hμ hD)
  · rw [(hkink b hb.le).2]
    change (a - 1) * b + (1 / 2 + d / 4) * τ b ≤ _
    let x := (u - b) / (u - l)
    let y := (b - l) / (u - l)
    have hul : 0 < u - l := sub_pos.mpr (hlb.trans hbu)
    have hub : 0 < u - b := sub_pos.mpr hbu
    have hbl' : 0 < b - l := sub_pos.mpr hlb
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hxy : x + y = 1 := by dsimp [x, y]; field_simp [hul.ne']; ring
    have hbl : x * l + y * u = b := by dsimp [x, y]; field_simp [hul.ne']; ring
    have e := Algebra.independent_per_hand l b u 0 hl (hlb.trans hbu) hb.le
    simp only [mul_zero, sub_zero] at e
    change τ b - x * τ l - y * τ u = _ at e
    let R := (b - l) * (u - b) / ((1 + l) * (1 + b) * (1 + u))
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hinterp : (a - 1) * b + (1 / 2 + d / 4 - μ) * τ b ≤ price + R := by
      have hleft := mul_le_mul_of_nonneg_left (hB l gap.1) hx
      have hright := mul_le_mul_of_nonneg_left (hB u gap.2.1) hy
      have hcoef : 1 / 2 + d / 4 - μ ≤ 1 := by linarith
      change _ = R at e
      nlinarith only [hleft, hright, congrArg (fun v : ℝ => price * v) hxy,
        congrArg (fun v : ℝ => (a - 1) * v) hbl,
        congrArg (fun v : ℝ => (1 / 2 + d / 4 - μ) * v) e,
        mul_le_mul_of_nonneg_right hcoef hR]
    have hcomp : R ≤ (b - l) * (u - b) / HS S l u / (1 + b) := by
      dsimp [R]
      rw [div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have hh : HS S l u ≤ (1 + l) * (1 + u) := by
        nlinarith only [HS_le_sum (S := S) hl (hlb.trans hbu), mul_nonneg hl hu0.le]
      nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1 + b by positivity)]
    have hR' : R ≤ D * (1 + τ b) := by
      apply hcomp.trans
      rw [div_le_iff₀ (show 0 < 1 + b by positivity)]
      have hiden : (1 + τ b) * (1 + b) = 1 + 2 * b := by dsimp [τ]; field_simp; ring
      rwa [mul_assoc, hiden]
    change _ ≤ price + D + (μ + D) * τ b
    nlinarith only [hinterp, hR']
  · rw [(hkink b hb.le).1]
    change a * b - d * b ^ 2 ≤ _
    have hgap := dual_gap gap hl hlb hbu hd (show a - 2 * μ ≤ 1 by linarith)
      hp hA hB' hu
    change (a - 2 * μ) * b - d * b ^ 2 - price ≤ _ at hgap
    nlinarith only [hgap.trans hscale]

end TiesProof
end
end BetSizing
