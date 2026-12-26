import BetSizing.Statements

/-!
# The two halves of the proof of Theorem 9

`take R s y` is `E_s(y)` of the paper. `RaiseSplit` is the part about real functions: the value hands of a bet `b` can be
split between the two ends of its gap. `Bridge` is the part about the game: a split of the value hands gives a replacement
of the bet in the river. Theorem 11 uses `Bridge` as well.
-/

namespace BetSizing.Split

open scoped BigOperators

noncomputable section

/-- `E_s(y)`: what an OOP hand that beats all bluffs and all but the share `y` of the value hands takes from balanced play
at `s`, per unit of value hands. The call is the element `s` of `insert s R`. -/
def take (R : Set ℝ) (s y : ℝ) : ℝ :=
  sSup ((fun r => (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - y)) '' insert s R)

/-- Of the strongest value hands of mass `y`, the mass `Y s y` goes to the size `s`, for every `y` at once. Size `0` is
checking. -/
structure IsSplit (T : Finset ℝ) (W : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) : Prop where
  mono : ∀ s ∈ T, MonotoneOn (Y s) (Set.Icc 0 1)
  zero : ∀ s ∈ T, Y s 0 = 0
  le : ∀ s ∈ T, ∀ y ∈ Set.Icc (0 : ℝ) 1, Y s y ≤ W s
  sum : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∑ s ∈ T, Y s y = y

/-- The weight of the lower end `l` of the gap `(l,u)` for the bet `b`. -/
def lowWeight (B l b u : ℝ) : ℝ := (u - b) * (1 + B + l) / ((u - l) * (1 + B + b))

/-- The weight of the upper end. -/
def highWeight (B l b u : ℝ) : ℝ := (b - l) * (1 + B + u) / ((u - l) * (1 + B + b))

/-- The value hands of a bet `b` in the gap `(l,u)` can be split between `l` and `u` so that no OOP hand takes more. -/
def RaiseSplit : Prop :=
  ∀ (B l b u : ℝ) (A : Set ℝ), 0 ≤ l → l < b → b < u → u ≤ B → A ⊆ Set.Ioc 0 B → B ∈ A →
    (∃ K, IsClosed K ∧ A = K ∩ Set.Ioc 0 B) → (Set.Ioo l u ⊆ A ∨ Set.Ioo l u ∩ A = ∅) →
    ∃ Z : ℝ → ℝ, Z 0 = 0 ∧ MonotoneOn Z (Set.Icc 0 1) ∧ MonotoneOn (fun y => y - Z y) (Set.Icc 0 1) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, Z y ≤ lowWeight B l b u ∧ y - Z y ≤ highWeight B l b u ∧
        lowWeight B l b u * take (common A l) l (Z y / lowWeight B l b u) +
          highWeight B l b u * take (common A u) u ((y - Z y) / highWeight B l b u) ≤ take (common A b) b y

/-- A split of the value hands of a bet `b` between checking and the sizes in `T`, with bluffs in the ratio `s/(1+s)` at
every size `s` and bluffs of mass `β` left over, replaces the bet at the cost `β` per unit of value hands. -/
def Bridge : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ), G.IndepNoTies →
    ∀ (R : ℝ → Set ℝ) (b β : ℝ) (T : Finset ℝ) (W : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
      0 < b → (∀ r ∈ R b, b < r) → IsCompact (insert b (R b)) →
      (∀ s ∈ T, 0 < s ∧ (∀ r ∈ R s, s < r) ∧ IsCompact (insert s (R s))) →
      0 ≤ β → 0 ≤ W 0 → (∀ s ∈ T, 0 < W s) → ∑ s ∈ insert 0 T, W s = 1 →
      ∑ s ∈ T, W s * (s / (1 + s)) + β = b / (1 + b) →
      IsSplit (insert 0 T) W Y →
      (∀ y ∈ Set.Icc (0 : ℝ) 1,
        W 0 - Y 0 y + ∑ s ∈ T, W s * take (R s) s (Y s y / W s) ≤ take (R b) b y) →
      ∀ (x : ι → ℝ) (c : ℝ → ι → ℝ), (∀ i, 0 ≤ x i) → c ∈ callers x →
        ∃ (x' : ℝ → ι → ℝ) (c' : ℝ → ℝ → ι → ℝ), (∀ s i, 0 ≤ x' s i) ∧
          (∀ i, ∑ s ∈ insert 0 T, x' s i = x i) ∧ (∀ s ∈ T, c' s ∈ callers (x' s)) ∧
          ∀ j, G.raisePay (R b) b x c j ≤ (G.n (x' 0) j - G.e (x' 0) j) +
            ∑ s ∈ T, G.raisePay (R s) s (x' s) (c' s) j + (1 + b) / (1 + 2 * b) * β * ∑ i, x i

end

end BetSizing.Split
