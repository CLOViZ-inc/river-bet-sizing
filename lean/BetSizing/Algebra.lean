import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Per-hand inequalities behind the bounds. A bet `s` against one OOP hand with equity `e` (mass 1) is worth
`h s e = min 1 (1 + s - (1+2s) e)`: fold or call, whichever is smaller. -/
namespace BetSizing.Algebra
noncomputable section
def h (s e : ℝ) : ℝ := min 1 (1 + s - (1 + 2 * s) * e)

/-- Theorem 2 (any blockers, any ties), per hand, denominators cleared. -/
theorem general_per_hand (l b u e : ℝ) (hl : 0 ≤ l) (hlb : l ≤ b) (hbu : b ≤ u) (he : e ≤ 1) :
    ((u - l) * (1 + 2 * b) + (b - l)) * h b e
      - (u - b) * (1 + 2 * b) * h l e - 2 * (b - l) * (1 + b) * h u e ≤ (b - l) * (u - b) := by
  have p : 0 ≤ b - l := by linarith
  have q : 0 ≤ u - b := by linarith
  have hb : 0 ≤ b := by linarith
  have D : 0 ≤ (u - l) * (1 + 2 * b) + (b - l) := by nlinarith [mul_nonneg (by linarith : 0 ≤ u - l) hb]
  have wl : 0 ≤ (u - b) * (1 + 2 * b) := by positivity
  have b1 : h b e ≤ 1 := min_le_left _ _
  have b2 : h b e ≤ 1 + b - (1 + 2 * b) * e := min_le_right _ _
  have B1 := mul_le_mul_of_nonneg_left b1 D
  have B2 := mul_le_mul_of_nonneg_left b2 D
  have pq := mul_nonneg p q
  rcases min_choice 1 (1 + l - (1 + 2 * l) * e) with L | L <;>
  rcases min_choice 1 (1 + u - (1 + 2 * u) * e) with U | U <;>
  (have L' : h l e = _ := L; have U' : h u e = _ := U; rw [L', U'])
  · nlinarith
  · -- fold at l, call at u: impossible unless degenerate
    have a1 : (1 + 2 * l) * e ≤ l := by have := min_eq_left_iff.mp L; linarith
    have a2 : u ≤ (1 + 2 * u) * e := by have := min_eq_right_iff.mp U; linarith
    have key : u - l ≤ 0 := by nlinarith
    have : u = l := by linarith
    have : b = l := by linarith
    subst_vars; nlinarith
  · -- call at l, fold at u: split on the decision at b
    by_cases c : (1 + 2 * b) * e ≤ b
    · nlinarith [mul_nonneg q (by linarith : 0 ≤ b - (1 + 2 * b) * e), mul_nonneg hl q]
    · nlinarith [mul_nonneg q (by linarith : 0 ≤ (1 + 2 * b) * e - b), mul_nonneg p (by linarith : 0 ≤ (1 + 2 * b) * e - b),
        mul_nonneg (mul_nonneg q hb) (by linarith : 0 ≤ (1 + 2 * b) * e - b), mul_nonneg (mul_nonneg p hb) (by linarith : 0 ≤ (1 + 2 * b) * e - b)]
  · nlinarith [mul_nonneg pq (by linarith : 0 ≤ 1 - e), mul_nonneg (mul_nonneg pq hb) (by linarith : 0 ≤ 1 - e)]

/-- the maximum of `rho` over the gap, with `A = √(1+2l)`, `C = √(2+2u)`, `d = u-l`. -/
theorem rho_max (l b u A C : ℝ) (hA : 0 < A) (hC : 0 < C) (eA : A ^ 2 = 1 + 2 * l) (eC : C ^ 2 = 2 + 2 * u)
    (hlb : l ≤ b) (hbu : b ≤ u) :
    (b - l) * (u - b) * (C + A) ^ 2 ≤ (u - l) * ((u - l) * (1 + 2 * b) + (b - l)) := by
  have el : l = (A ^ 2 - 1) / 2 := by linarith
  have eu : u = (C ^ 2 - 2) / 2 := by linarith
  have : (u - l) * ((u - l) * (1 + 2 * b) + (b - l)) - (b - l) * (u - b) * (C + A) ^ 2
      = ((-A ^ 2 * C - A * C ^ 2 + 2 * A * b + 2 * A + 2 * C * b + C) / 2) ^ 2 := by rw [el, eu]; ring
  nlinarith [sq_nonneg ((-A ^ 2 * C - A * C ^ 2 + 2 * A * b + 2 * A + 2 * C * b + C) / 2)]

/-- Theorem 3 (independent deals): value hands are interpolated linearly in the size, bluffs keep the ratio s/(1+s).
The gain over checking against a hand with equity `z` on the value part is `s/(1+s) - 2 s z`; the loss is free of `z`. -/
theorem independent_per_hand (l b u z : ℝ) (hl : 0 ≤ l) (hlu : l < u) (hb : 0 ≤ b) :
    (b / (1 + b) - 2 * b * z) - (u - b) / (u - l) * (l / (1 + l) - 2 * l * z) - (b - l) / (u - l) * (u / (1 + u) - 2 * u * z)
      = (b - l) * (u - b) / ((1 + l) * (1 + b) * (1 + u)) := by
  have h1 : (1 + l) ≠ 0 := by linarith
  have h2 : (1 + b) ≠ 0 := by linarith
  have h3 : (1 + u) ≠ 0 := by linarith
  have h4 : (u - l) ≠ 0 := by linarith
  field_simp
  ring

/-- the worst size inside the gap, `s₁ = √(1+2l)`, `s₂ = √(1+2u)`. -/
theorem independent_max (l b u s₁ s₂ : ℝ) (e₁ : s₁ ^ 2 = 1 + 2 * l) (e₂ : s₂ ^ 2 = 1 + 2 * u) :
    4 * ((b - l) * (u - b)) ≤ (s₂ - s₁) ^ 2 * (1 + 2 * b) := by
  have el : l = (s₁ ^ 2 - 1) / 2 := by linarith
  have eu : u = (s₂ ^ 2 - 1) / 2 := by linarith
  have : (s₂ - s₁) ^ 2 * (1 + 2 * b) - 4 * ((b - l) * (u - b)) = (1 + 2 * b - s₁ * s₂) ^ 2 := by rw [el, eu]; ring
  nlinarith [sq_nonneg (1 + 2 * b - s₁ * s₂)]

/-- the bound is `sin²` of half an angle difference: `1 - 2R = cos(θ_u - θ_l)` with `sin θ = b/(1+b)`, `cos θ = 2s/(s²+1)`. -/
theorem angle (s₁ s₂ : ℝ) :
    1 - 2 * ((s₂ - s₁) ^ 2 / ((s₁ ^ 2 + 1) * (s₂ ^ 2 + 1)))
      = (2 * s₁ / (s₁ ^ 2 + 1)) * (2 * s₂ / (s₂ ^ 2 + 1)) + ((s₁ ^ 2 - 1) / (s₁ ^ 2 + 1)) * ((s₂ ^ 2 - 1) / (s₂ ^ 2 + 1)) := by
  have h1 : s₁ ^ 2 + 1 ≠ 0 := by positivity
  have h2 : s₂ ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-! Theorem 5 (independent deals with ties). A strong hand of mass 1 and a weak one of mass `r` bet `s`; `t = s/(1+s)`.
`q₁ … q₄`: OOP ties the weak hand, lies between, ties the strong hand, beats both. `a = q₁+q₂-q₄`, `d = 2(1-q₁)`. -/

/-- expected gain over checking at the ratios `r = 2s` and `r = t`. -/
theorem ties_gains (s q₁ q₂ q₃ q₄ : ℝ) (hs : 0 ≤ s) (hq : q₁ + q₂ + q₃ + q₄ = 1) :
    q₁ * s + q₂ * (s - 2 * s ^ 2) + q₃ * (-(2 * s ^ 2)) + q₄ * (-s - 2 * s ^ 2)
      = (q₁ + q₂ - q₄) * s - 2 * (1 - q₁) * s ^ 2 ∧
    q₁ * (s / (1 + s) / 2) + q₂ * (s / (1 + s)) + q₃ * (s / (1 + s) - s) + q₄ * (-(s * (1 + s / (1 + s))))
      = (q₁ + q₂ - q₄ - 1) * s + (1 / 2 + 2 * (1 - q₁) / 4) * (s / (1 + s)) := by
  have h1 : (1 + s) ≠ 0 := by linarith
  have e : q₄ = 1 - q₁ - q₂ - q₃ := by linarith
  subst e
  constructor
  · ring
  · field_simp; ring

/-- the closed form of `H_s(l,u)`; at `s = u` it is `u + 1/2`. -/
theorem ties_closed_form (l u s : ℝ) (hs : 0 < s) :
    (s * (l + u) - l * u + s / (1 + s) / 4) / (s - s / (1 + s) / 2)
      = (1 + 4 * (1 + s) * (l + u - l * u / s)) / (2 * (1 + 2 * s)) := by
  have h0 : s ≠ 0 := hs.ne'
  have h1 : (1 + s) ≠ 0 := by linarith
  have h2 : (1 + 2 * s) ≠ 0 := by linarith
  have e : s - s / (1 + s) / 2 = s * (1 + 2 * s) / (2 * (1 + s)) := by field_simp; ring
  rw [e]; field_simp; ring

/-- with `λ = d x y` and `a' = d (x+y)` the dual constraint at ratio `t` says `d H_s(x,y) ≤ 1`. -/
theorem ties_dual (d x y s t : ℝ) (h : (d * (x + y) - 1) * s + (1 / 2 + d / 4) * t ≤ d * (x * y)) :
    d * (s * (x + y) - x * y + t / 4) ≤ s - t / 2 := by nlinarith

/-- widening `(x,y)` to the gap `(l,u)` only increases `(b-x)(y-b)/(x+y)` and `(b-x)(y-b)/H_s(x,y)`. -/
theorem ties_widen (l x b y u s t : ℝ) (hl : 0 ≤ l) (hlx : l ≤ x) (hxb : x ≤ b) (hby : b ≤ y) (hyu : y ≤ u)
    (hus : u ≤ s) (ht : 0 ≤ t) :
    (b - x) * (y - b) * (l + u) ≤ (b - l) * (u - b) * (x + y) ∧
    (b - x) * (y - b) * (s * (l + u) - l * u + t / 4) ≤ (b - l) * (u - b) * (s * (x + y) - x * y + t / 4) := by
  have p : 0 ≤ b - x := by linarith
  have q : 0 ≤ y - b := by linarith
  have q' : 0 ≤ u - b := by linarith
  have b0 : 0 ≤ b := by linarith
  have xl : 0 ≤ x - l := by linarith
  have uy : 0 ≤ u - y := by linarith
  have sl : 0 ≤ s - l := by linarith
  have sy : 0 ≤ s - y := by linarith
  constructor
  · have s1 : (y - b) * (l + u) ≤ (u - b) * (l + y) := by nlinarith [mul_nonneg uy (by linarith : 0 ≤ l + b)]
    have s2 : (b - x) * (l + y) ≤ (b - l) * (x + y) := by nlinarith [mul_nonneg xl (by linarith : 0 ≤ b + y)]
    calc (b - x) * (y - b) * (l + u) = (b - x) * ((y - b) * (l + u)) := by ring
      _ ≤ (b - x) * ((u - b) * (l + y)) := mul_le_mul_of_nonneg_left s1 p
      _ = (u - b) * ((b - x) * (l + y)) := by ring
      _ ≤ (u - b) * ((b - l) * (x + y)) := mul_le_mul_of_nonneg_left s2 q'
      _ = _ := by ring
  · have s1 : (y - b) * (s * (l + u) - l * u + t / 4) ≤ (u - b) * (s * (l + y) - l * y + t / 4) := by
      have : (u - b) * (s * (l + y) - l * y + t / 4) - (y - b) * (s * (l + u) - l * u + t / 4)
          = (u - y) * (s * l + b * (s - l) + t / 4) := by ring
      have : 0 ≤ (u - y) * (s * l + b * (s - l) + t / 4) :=
        mul_nonneg uy (by have := mul_nonneg b0 sl; have := mul_nonneg (by linarith : 0 ≤ s) hl; linarith)
      linarith
    have s2 : (b - x) * (s * (l + y) - l * y + t / 4) ≤ (b - l) * (s * (x + y) - x * y + t / 4) := by
      have e : (b - l) * (s * (x + y) - x * y + t / 4) - (b - x) * (s * (l + y) - l * y + t / 4)
          = (x - l) * (s * y + b * (s - y) + t / 4) := by ring
      have : 0 ≤ (x - l) * (s * y + b * (s - y) + t / 4) :=
        mul_nonneg xl (by have := mul_nonneg b0 sy; have := mul_nonneg (by linarith : 0 ≤ s) (by linarith : 0 ≤ y); linarith)
      linarith
    calc (b - x) * (y - b) * (s * (l + u) - l * u + t / 4) = (b - x) * ((y - b) * (s * (l + u) - l * u + t / 4)) := by ring
      _ ≤ (b - x) * ((u - b) * (s * (l + y) - l * y + t / 4)) := mul_le_mul_of_nonneg_left s1 p
      _ = (u - b) * ((b - x) * (s * (l + y) - l * y + t / 4)) := by ring
      _ ≤ (u - b) * ((b - l) * (s * (x + y) - x * y + t / 4)) := mul_le_mul_of_nonneg_left s2 q'
      _ = _ := by ring

/-- pairs of ratio `b/(1+b)` lose less, because `H_s(l,u) ≤ 1+l+u` for `s ≥ u`. -/
theorem ties_other_ray (l u s : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (hus : u ≤ s) :
    s * (l + u) - l * u + s / (1 + s) / 4 ≤ (1 + l + u) * (s - s / (1 + s) / 2) := by
  have s0 : 0 ≤ s := by linarith
  have h1 : (1 + s) ≠ 0 := by linarith
  have e : (1 + l + u) * (s - s / (1 + s) / 2) - (s * (l + u) - l * u + s / (1 + s) / 4)
      = s / (1 + s) * (1 / 4 + s - (l + u) / 2) + l * u := by field_simp; ring
  have : 0 ≤ s / (1 + s) * (1 / 4 + s - (l + u) / 2) :=
    mul_nonneg (div_nonneg s0 (by linarith)) (by linarith)
  have : 0 ≤ l * u := mul_nonneg hl (by linarith)
  linarith

/-- the extremal game: sizes `s ≤ l` at ratio `t` gain at most `λ = d l u` as soon as `d (u + 1/2) ≤ 1`. -/
theorem ties_extremal_low (l u s d : ℝ) (hs : 0 < s) (hsl : s ≤ l) (hlu : l ≤ u) (hd : 0 ≤ d) (h : d * (u + 1 / 2) ≤ 1) :
    (d * (l + u) - 1) * s + (1 / 2 + d / 4) * (s / (1 + s)) ≤ d * (l * u) := by
  have h1 : (1 + s) ≠ 0 := by linarith
  have e : d * (l * u) - ((d * (l + u) - 1) * s + (1 / 2 + d / 4) * (s / (1 + s)))
      = s * (1 + 2 * s) / (2 * (1 + s)) * (1 - d * (s + 1 / 2)) + d * ((l - s) * (u - s)) := by field_simp; ring
  have p1 : 0 ≤ s * (1 + 2 * s) / (2 * (1 + s)) := by positivity
  have p2 : 0 ≤ 1 - d * (s + 1 / 2) := by nlinarith
  have p3 : 0 ≤ d * ((l - s) * (u - s)) := mul_nonneg hd (mul_nonneg (by linarith) (by linarith))
  have := mul_nonneg p1 p2
  linarith

/-- pseudo-harmonic interpolation: the loser's term is affine in the size, the winner's exceeds the chord by a multiple of `cl - cu`. -/
theorem pseudo_harmonic (l b u cl cu : ℝ) (hb : 0 ≤ b) (hlu : l < u) :
    let f := (u - b) * (1 + l) / ((u - l) * (1 + b))
    let c := f * cl + (1 - f) * cu
    (1 + b) * c = ((u - b) * ((1 + l) * cl) + (b - l) * ((1 + u) * cu)) / (u - l) ∧
    b * c = ((u - b) * (l * cl) + (b - l) * (u * cu)) / (u - l) + (b - l) * (u - b) / ((u - l) * (1 + b)) * (cl - cu) := by
  have h1 : (1 + b) ≠ 0 := by linarith
  have h2 : (u - l) ≠ 0 := by linarith
  constructor <;> field_simp <;> ring
#print axioms general_per_hand
#print axioms rho_max
#print axioms independent_per_hand
#print axioms independent_max
#print axioms angle
#print axioms pseudo_harmonic
#print axioms ties_gains
#print axioms ties_closed_form
#print axioms ties_dual
#print axioms ties_widen
#print axioms ties_other_ray
#print axioms ties_extremal_low
end
end BetSizing.Algebra
