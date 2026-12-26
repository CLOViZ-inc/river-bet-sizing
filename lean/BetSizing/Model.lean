import Mathlib

/-!
# The game

Definitions only. This file and `Statements.lean` are what a reader has to trust; every theorem of the paper is
stated in terms of them. Money is measured in pots, a bet `s` is `s` pots, and checking is the bet of size zero.
-/

namespace BetSizing

open scoped BigOperators

noncomputable section

/-- A one-bet river. IP holds hand `i` with weight `p i`, OOP holds `j` with weight `q j`, the pair is dealt with
probability proportional to `p i * q j * N i j`, and `E i j` is OOP's share of the pot at showdown times `N i j`. -/
structure River (ι κ : Type*) [Fintype ι] [Fintype κ] where
  p : ι → ℝ
  q : κ → ℝ
  N : ι → κ → ℝ
  E : ι → κ → ℝ
  p_pos : ∀ i, 0 < p i
  q_pos : ∀ j, 0 < q j
  E_nonneg : ∀ i j, 0 ≤ E i j
  E_le : ∀ i j, E i j ≤ N i j
  mass_pos : 0 < ∑ i, ∑ j, p i * q j * N i j

/-- The ways to call raises when `x` has been bet: for each raise `r` a part `c r` of `x`. -/
def callers {ι : Type*} (x : ι → ℝ) : Set (ℝ → ι → ℝ) := {c | ∀ r i, 0 ≤ c r i ∧ c r i ≤ x i}

namespace River

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (G : River ι κ)

/-- `M`, the total weight of all deals. -/
def mass : ℝ := ∑ i, ∑ j, G.p i * G.q j * G.N i j

/-- `P`. -/
def P : ℝ := ∑ i, G.p i

/-- `Q`. -/
def Q : ℝ := ∑ j, G.q j

/-- `n_j(x)`: the weight OOP hand `j` faces when IP bets with hand weights `x`. -/
def n (x : ι → ℝ) (j : κ) : ℝ := ∑ i, G.N i j * x i

/-- `e_j(x)`: the equity OOP hand `j` holds against `x`. -/
def e (x : ι → ℝ) (j : κ) : ℝ := ∑ i, G.E i j * x i

/-- `G(s,x)`: worth of betting `s` with weights `x` when every OOP hand folds or calls, whichever is better for OOP. -/
def bet (s : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ j, G.q j * min (G.n x j) ((1 + s) * G.n x j - (1 + 2 * s) * G.e x j)

/-- IP's strategies for the menu `S`: `x s i` is the weight of hand `i` that bets `s`; `x 0 i` is what checks. -/
def plans (S : Finset ℝ) : Set (ℝ → ι → ℝ) :=
  {x | (∀ s i, 0 ≤ x s i) ∧ ∀ i, ∑ s ∈ insert 0 S, x s i = G.p i}

/-- `V(S)`. `Statements.Value` says that this is the value of the zero-sum game played with the menu `S`. -/
def value (S : Finset ℝ) : ℝ :=
  sSup ((fun x : ℝ → ι → ℝ => ∑ s ∈ insert 0 S, G.bet s (x s)) '' G.plans S) / G.mass

/-- `V([0,B])`: the supremum of `V(F)` over finite `F ⊆ (0,B]`. -/
def valueAll (B : ℝ) : ℝ :=
  sSup {v | ∃ F : Finset ℝ, (∀ s ∈ F, 0 < s ∧ s ≤ B) ∧ v = G.value F}

/-- The loss of the menu `S` against all sizes up to `B`. -/
def loss (B : ℝ) (S : Finset ℝ) : ℝ := G.valueAll B - G.value S

/-! ### The game behind `value` -/

/-- Payoff of IP hand `i` that bets `s` when OOP hand `j` calls with probability `c j`: IP gets the pot after a fold,
and after a call wins `1 + s` or loses `s`. -/
def handPay (i : ι) (s : ℝ) (c : κ → ℝ) : ℝ :=
  ∑ j, G.q j * ((1 - c j) * G.N i j + c j * ((1 + s) * (G.N i j - G.E i j) - s * G.E i j))

/-- Payoff of IP hand `i` for checking: its share of the pot at showdown. -/
def checkPay (i : ι) : ℝ := ∑ j, G.q j * (G.N i j - G.E i j)

/-- Expected payoff of the strategy pair `(x, c)`, where `c s j` is the probability that `j` calls the bet `s`. -/
def payoff (S : Finset ℝ) (x : ℝ → ι → ℝ) (c : ℝ → κ → ℝ) : ℝ :=
  (∑ i, x 0 i * G.checkPay i + ∑ s ∈ S, ∑ i, x s i * G.handPay i s (c s)) / G.mass

/-! ### Classes of games -/

/-- Independent deals: `N ≡ 1`, and hands have strengths `a i`, `b j`; the stronger hand wins, equal strengths tie. -/
def Indep : Prop :=
  ∃ (a : ι → ℝ) (b : κ → ℝ), ∀ i j,
    G.N i j = 1 ∧ G.E i j = if a i < b j then 1 else if a i = b j then 1 / 2 else 0

/-- Independent deals in which no IP hand is as strong as an OOP hand. -/
def IndepNoTies : Prop :=
  ∃ (a : ι → ℝ) (b : κ → ℝ), ∀ i j, a i ≠ b j ∧ G.N i j = 1 ∧ G.E i j = if a i < b j then 1 else 0

/-- Card removal with a common ranking and no ties: a pair of hands either excludes each other or is won by the stronger
hand, and no IP hand is as strong as an OOP hand. -/
def Ranked : Prop :=
  ∃ (a : ι → ℝ) (b : κ → ℝ), ∀ i j,
    a i ≠ b j ∧ (G.N i j = 0 ∨ G.N i j = 1) ∧ G.E i j = if a i < b j then G.N i j else 0

/-! ### One raise -/

/-- What IP gets from the bet `s` with weights `x` against OOP hand `j`, if IP calls a raise to `r` with the part
`c r` of `x` and OOP may fold, call, or raise to a total of `r ∈ R`. After a raise the part `x - c r` folds and loses `s`,
the part `c r` wins `1 + r` or loses `r`. -/
def raisePay (R : Set ℝ) (s : ℝ) (x : ι → ℝ) (c : ℝ → ι → ℝ) (j : κ) : ℝ :=
  sInf ({G.n x j, (1 + s) * G.n x j - (1 + 2 * s) * G.e x j} ∪
    (fun r => -s * G.n x j + (1 + s + r) * G.n (c r) j - (1 + 2 * r) * G.e (c r) j) '' R)

/-- `G(s,x)` when OOP may raise to every `r ∈ R`. -/
def betR (R : Set ℝ) (s : ℝ) (x : ι → ℝ) : ℝ :=
  sSup ((fun c => ∑ j, G.q j * G.raisePay R s x c j) '' callers x)

/-- What IP can guarantee with the menu `S` if OOP may raise the bet `s` to every `r ∈ R s`. Checking ends the game. -/
def valueR (R : ℝ → Set ℝ) (S : Finset ℝ) : ℝ :=
  sSup ((fun x : ℝ → ι → ℝ => G.bet 0 (x 0) + ∑ s ∈ S, G.betR (R s) s (x s)) '' G.plans S) / G.mass

/-- OOP's mixed replies when the bet `s` can be raised to the finitely many amounts `A s`: hand `j` folds with
probability `f s j`, calls with `k s j` and raises to `r` with `ρ s r j`. -/
def _root_.BetSizing.IsReply {κ : Type*} (A : ℝ → Finset ℝ) (f k : ℝ → κ → ℝ) (ρ : ℝ → ℝ → κ → ℝ) : Prop :=
  ∀ s j, 0 ≤ f s j ∧ 0 ≤ k s j ∧ (∀ r, 0 ≤ ρ s r j) ∧ f s j + k s j + ∑ r ∈ A s, ρ s r j = 1

/-- Expected payoff with raises: IP bets by `x` and calls a raise of the bet `s` to `r` with the part `c s r` of `x s`;
OOP replies by `(f, k, ρ)`. After a raise the part `x s - c s r` folds and loses `s`, the part `c s r` wins `1 + r` or
loses `r`. -/
def payoffR (A : ℝ → Finset ℝ) (S : Finset ℝ)
    (x : ℝ → ι → ℝ) (c : ℝ → ℝ → ι → ℝ) (f k : ℝ → κ → ℝ) (ρ : ℝ → ℝ → κ → ℝ) : ℝ :=
  (∑ i, x 0 i * G.checkPay i + ∑ s ∈ S, ∑ j, G.q j *
    (f s j * G.n (x s) j + k s j * ((1 + s) * G.n (x s) j - (1 + 2 * s) * G.e (x s) j) +
      ∑ r ∈ A s, ρ s r j * (-s * G.n (x s) j + (1 + s + r) * G.n (c s r) j - (1 + 2 * r) * G.e (c s r) j))) / G.mass

/-- `V([0,B])` with raises. -/
def valueAllR (R : ℝ → Set ℝ) (B : ℝ) : ℝ :=
  sSup {v | ∃ F : Finset ℝ, (∀ s ∈ F, 0 < s ∧ s ≤ B) ∧ v = G.valueR R F}

/-- The loss of the menu `S` with raises. -/
def lossR (R : ℝ → Set ℝ) (B : ℝ) (S : Finset ℝ) : ℝ := G.valueAllR R B - G.valueR R S

end River

/-! ## Menus and gaps -/

/-- A menu: finitely many sizes in `(0,B]`, among them `B`. -/
def Menu (B : ℝ) (S : Finset ℝ) : Prop := B ∈ S ∧ ∀ s ∈ S, 0 < s ∧ s ≤ B

/-- `(l,u)` are neighbouring elements of `S ∪ {0}`. -/
def IsGap (S : Finset ℝ) (l u : ℝ) : Prop :=
  l ∈ insert 0 S ∧ u ∈ insert 0 S ∧ l < u ∧ ∀ s ∈ insert 0 S, s ≤ l ∨ u ≤ s

/-- The maximum of `f l u` over the gaps `(l,u)` of `S`. -/
def maxGap (S : Finset ℝ) (f : ℝ → ℝ → ℝ) : ℝ := sSup {r | ∃ l u, IsGap S l u ∧ r = f l u}

/-- The losses of the menu `S` in all games of a class. -/
def losses (C : ∀ {m n : ℕ}, River (Fin m) (Fin n) → Prop) (B : ℝ) (S : Finset ℝ) : Set ℝ :=
  {r | ∃ (m n : ℕ) (G : River (Fin m) (Fin n)), C G ∧ r = G.loss B S}

/-- The losses with raises, over all independent deals without ties. -/
def lossesR (R : ℝ → Set ℝ) (B : ℝ) (S : Finset ℝ) : Set ℝ :=
  {r | ∃ (m n : ℕ) (G : River (Fin m) (Fin n)), G.IndepNoTies ∧ r = G.lossR R B S}

/-! ## The functions in the bounds -/

/-- `R(l,u)` of the theorem on arbitrary compatibility. -/
def genBound (l u : ℝ) : ℝ := (u - l) / (√(2 + 2 * u) + √(1 + 2 * l)) ^ 2

/-- `θ(s) = arcsin (s/(1+s))`. -/
def theta (s : ℝ) : ℝ := Real.arcsin (s / (1 + s))

/-- The bound for independent deals without ties. -/
def indepBound (l u : ℝ) : ℝ := Real.sin ((theta u - theta l) / 2) ^ 2

/-- `H_s(l,u)`. At `s = 0` Lean's `x / 0 = 0` agrees with the convention of the paper. -/
def Hs (s l u : ℝ) : ℝ := (1 + 4 * (1 + s) * (l + u - l * u / s)) / (2 * (1 + 2 * s))

/-- `H_S(l,u)`. -/
def HS (S : Finset ℝ) (l u : ℝ) : ℝ := sSup (insert (l + u) ((fun s => Hs s l u) '' {s | s ∈ S ∧ u ≤ s}))

/-- The bound for independent deals with ties. -/
def tiesBound (S : Finset ℝ) (l u : ℝ) : ℝ := (√(1 + 2 * u) - √(1 + 2 * l)) ^ 2 / (4 * HS S l u)

/-- `T(l,u)`. -/
def T (l u : ℝ) : ℝ := (√(1 + 2 * u) - √(1 + 2 * l)) ^ 2 / (2 * (2 * u + max 1 (2 * l)))

/-- The equal-angle menu. -/
def angleMenu (B : ℝ) (k : ℕ) : Finset ℝ :=
  (Finset.Icc 1 k).image fun i : ℕ => Real.sin (i * theta B / k) / (1 - Real.sin (i * theta B / k))

/-- Geometric pot growth, `1 + 2 s_i = (1+2B)^(i/k)`. -/
def geoMenu (B : ℝ) (k : ℕ) : Finset ℝ :=
  (Finset.Icc 1 k).image fun i : ℕ => ((1 + 2 * B) ^ ((i : ℝ) / k) - 1) / 2

/-- Equal spacing. -/
def evenMenu (B : ℝ) (k : ℕ) : Finset ℝ := (Finset.Icc 1 k).image fun i : ℕ => i * B / k

/-- The worst-case loss over independent deals, ties allowed. -/
def worstTies (B : ℝ) (S : Finset ℝ) : ℝ := sSup (losses (fun G => G.Indep) B S)

/-- `H*(v) = max {2v, max_{v ≤ s ≤ B} H_s(v,v)}`. -/
def Hstar (B v : ℝ) : ℝ := sSup (insert (2 * v) ((fun s => Hs s v v) '' Set.Icc v B))

/-- The integrand of `c(B)`. -/
def cDensity (B v : ℝ) : ℝ := 1 / (2 * √((1 + 2 * v) * Hstar B v))

/-- `c(B)`. -/
def cConst (B : ℝ) : ℝ := ∫ v in (0 : ℝ)..B, cDensity B v

/-! ### Raises -/

/-- `ω(s)`, with `sin² ω(s) = B(1+2s) / ((1+2B)(1+s))`. -/
def omega (B s : ℝ) : ℝ := Real.arcsin √(B * (1 + 2 * s) / ((1 + 2 * B) * (1 + s)))

/-- The bound with a raise. -/
def raiseBound (B l u : ℝ) : ℝ := Real.sin (omega B u - omega B l) ^ 2

/-- `s* = (1+B)/(2B)`. -/
def sStar (B : ℝ) : ℝ := (1 + B) / (2 * B)

/-- The same raise amounts for every bet: a bet `s` can be raised to every `r ∈ A` with `r > s`. -/
def common (A : Set ℝ) (s : ℝ) : Set ℝ := {r | r ∈ A ∧ s < r}

/-- Raises by fractions `x ∈ X` of the pot after the call. -/
def fractions (X : Set ℝ) (s : ℝ) : Set ℝ := (fun x => s + x * (1 + 2 * s)) '' X

/-- The standing assumption on raises: only amounts above the bet, and `R s ∪ {s}` is compact. -/
def RaiseRule (R : ℝ → Set ℝ) : Prop := ∀ s, 0 < s → (∀ r ∈ R s, s < r) ∧ IsCompact (insert s (R s))

/-! ### Critical sizes -/

/-- `D(b) = (1+2b) Eᵀ - b Nᵀ` as a matrix of polynomials in `b`. -/
def pencil {ι κ : Type*} (N E : ι → κ → ℝ) : Matrix κ ι (Polynomial ℝ) := fun j i =>
  (1 + 2 * Polynomial.X) * Polynomial.C (E i j) - Polynomial.X * Polynomial.C (N i j)

/-- The critical sizes: some square submatrix of `D`, regular as a matrix of polynomials, is singular at `b`. -/
def critical {ι κ : Type*} (N E : ι → κ → ℝ) (B : ℝ) : Set ℝ :=
  {b | 0 < b ∧ b < B ∧ ∃ (k : ℕ) (r : Fin k → κ) (c : Fin k → ι),
    ((pencil N E).submatrix r c).det ≠ 0 ∧ ((pencil N E).submatrix r c).det.eval b = 0}

/-! ### The certificate -/

/-- The share `f` of the pseudo-harmonic rule at `b` in the gap `(l,u)`. -/
def phShare (l u b : ℝ) : ℝ := (u - b) * (1 + l) / ((u - l) * (1 + b))

/-- Pseudo-harmonic interpolation of the call probabilities `cl` at `l` and `cu` at `u`. -/
def phCall {κ : Type*} (l u : ℝ) (cl cu : κ → ℝ) (b : ℝ) (j : κ) : ℝ :=
  phShare l u b * cl j + (1 - phShare l u b) * cu j

/-- Chord plus correction: the payoff of a bet `b ∈ [l,u]` against `phCall`. -/
def chordPlus (l u gl gu w b : ℝ) : ℝ :=
  ((u - b) * gl + (b - l) * gu) / (u - l) + (b - l) * (u - b) / ((u - l) * (1 + b)) * w

/-- The size in `[l,u]` that maximises `chordPlus`. -/
def bestSize (l u gl gu w : ℝ) : ℝ :=
  if w ≤ 0 then (if gl ≤ gu then u else l)
  else if w ≤ gu - gl then u
  else max l (min u (√(w * (1 + l) * (1 + u) / (w - (gu - gl))) - 1))

end

end BetSizing
