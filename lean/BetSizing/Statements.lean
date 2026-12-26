import BetSizing.Model

/-!
# The theorems of the paper

Each result of `paper.pdf` as a proposition about the definitions in `Model.lean`. Nothing is proved here. The proofs
are `theorem name : Statements.Name` in the other files, and `Main.lean` lists them together with their axioms.
The numbers in the comments are those of the paper.
-/

namespace BetSizing.Statements

open scoped BigOperators
open MeasureTheory Filter Topology

noncomputable section

/-! ## The model (section 2) -/

/-- `value S` is the value of the zero-sum game with the menu `S`: there are strategies `x` for IP and `c` for OOP such
that `x` guarantees `V(S)` against every strategy of OOP and `c` holds IP to `V(S)` against every strategy of IP. -/
def Value : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ) (S : Finset ℝ), (∀ s ∈ S, 0 < s) →
    ∃ x ∈ G.plans S, ∃ c : ℝ → κ → ℝ, (∀ s j, 0 ≤ c s j ∧ c s j ≤ 1) ∧
      G.payoff S x c = G.value S ∧
      (∀ c' : ℝ → κ → ℝ, (∀ s j, 0 ≤ c' s j ∧ c' s j ≤ 1) → G.value S ≤ G.payoff S x c') ∧
      ∀ x' ∈ G.plans S, G.payoff S x' c ≤ G.value S

/-- With finitely many raise amounts, `valueR` is the value of the zero-sum game with raises: IP has a strategy that
guarantees it, and OOP has one that holds IP to it. -/
def ValueR : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ) (A : ℝ → Finset ℝ) (S : Finset ℝ),
    (∀ s ∈ S, 0 < s ∧ ∀ r ∈ A s, s < r) →
    ∃ x ∈ G.plans S, ∃ c : ℝ → ℝ → ι → ℝ, (∀ s ∈ S, c s ∈ callers (x s)) ∧
    ∃ (f k : ℝ → κ → ℝ) (ρ : ℝ → ℝ → κ → ℝ), IsReply A f k ρ ∧
      G.payoffR A S x c f k ρ = G.valueR (fun s => A s) S ∧
      (∀ f' k' ρ', IsReply A f' k' ρ' → G.valueR (fun s => A s) S ≤ G.payoffR A S x c f' k' ρ') ∧
      ∀ x' ∈ G.plans S, ∀ c' : ℝ → ℝ → ι → ℝ, (∀ s ∈ S, c' s ∈ callers (x' s)) →
        G.payoffR A S x' c' f k ρ ≤ G.valueR (fun s => A s) S

/-- Lemma 1. `V([0,B])` is a genuine supremum, and OOP has a Borel strategy that holds IP to it against every mixture
over `[0,B]`: hand `i` bets according to a measure `μ i` of total mass `p i`; the mass at `0` checks. -/
def BorelStrategy : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ) (B : ℝ), 0 < B →
    IsLUB {v | ∃ F : Finset ℝ, (∀ s ∈ F, 0 < s ∧ s ≤ B) ∧ v = G.value F} (G.valueAll B) ∧
    ∃ c : ℝ → κ → ℝ, (∀ j, Measurable fun s => c s j) ∧ (∀ s j, 0 ≤ c s j ∧ c s j ≤ 1) ∧
      ∀ μ : ι → Measure ℝ, (∀ i, μ i (Set.Icc 0 B)ᶜ = 0) → (∀ i, μ i Set.univ = ENNReal.ofReal (G.p i)) →
        (∑ i, ((μ i {0}).toReal * G.checkPay i + ∫ s in Set.Ioc 0 B, G.handPay i s (c s) ∂μ i)) / G.mass
          ≤ G.valueAll B

/-! ## Sharp worst-case bounds (section 3) -/

/-- Theorem 2. Any card removal, any ties. The bound is the supremum of the losses, already without ties and either with
`N ∈ {0,1}` and a common ranking, or with `N ≡ 1` and no common ranking. -/
def General : Prop :=
  ∀ (B : ℝ) (S : Finset ℝ), Menu B S →
    IsLUB (losses (fun _ => True) B S) (maxGap S genBound) ∧
    IsLUB (losses (fun G => G.Ranked) B S) (maxGap S genBound) ∧
    IsLUB (losses (fun G => ∀ i j, G.N i j = 1 ∧ (G.E i j = 0 ∨ G.E i j = 1)) B S) (maxGap S genBound) ∧
    ∀ l u, 0 ≤ l → l < u → genBound l u ≤ (3 - 2 * √2) * (u - l)

/-- Theorem 3. Independent deals without ties. The bound is attained by a game with two hands on each side. -/
def Independent : Prop :=
  ∀ (B : ℝ) (S : Finset ℝ), Menu B S →
    IsGreatest (losses (fun G => G.IndepNoTies) B S) (maxGap S indepBound) ∧
    (∃ G : River (Fin 2) (Fin 2), G.IndepNoTies ∧ G.loss B S = maxGap S indepBound) ∧
    ∀ l u, 0 ≤ l → l < u →
      indepBound l u = (√(1 + 2 * u) - √(1 + 2 * l)) ^ 2 / (4 * (1 + l) * (1 + u))

/-- Corollary 4. The equal-angle menu has the smallest worst-case loss among menus of `k` sizes that contain `B`. -/
def EqualAngle : Prop :=
  ∀ (B : ℝ) (k : ℕ), 0 < B → 1 ≤ k →
    Menu B (angleMenu B k) ∧ (angleMenu B k).card = k ∧
    IsGreatest (losses (fun G => G.IndepNoTies) B (angleMenu B k)) (Real.sin (theta B / (2 * k)) ^ 2) ∧
    (∀ (S : Finset ℝ) (w : ℝ), Menu B S → S.card = k → IsLUB (losses (fun G => G.IndepNoTies) B S) w →
      Real.sin (theta B / (2 * k)) ^ 2 ≤ w) ∧
    Real.sin (theta B / (2 * k)) ^ 2 < Real.sin (Real.pi / 4 / k) ^ 2 ∧
    Real.sin (Real.pi / 4 / k) ^ 2 ≤ (Real.pi / (4 * k)) ^ 2

/-- Corollary 4, uniqueness. The equal-angle menu is the only menu of `k` sizes with the smallest worst-case loss. -/
def EqualAngleUnique : Prop :=
  ∀ (B : ℝ) (k : ℕ) (S : Finset ℝ), 0 < B → 1 ≤ k → Menu B S → S.card = k →
    IsLUB (losses (fun G => G.IndepNoTies) B S) (Real.sin (theta B / (2 * k)) ^ 2) → S = angleMenu B k

/-- Theorem 5. Independent deals with ties. The bound is attained with two IP hands and at most three OOP hands. -/
def Ties : Prop :=
  ∀ (B : ℝ) (S : Finset ℝ), Menu B S →
    IsGreatest (losses (fun G => G.Indep) B S) (maxGap S (tiesBound S)) ∧
    ∃ n ≤ 3, ∃ G : River (Fin 2) (Fin n), G.Indep ∧ G.loss B S = maxGap S (tiesBound S)

/-- The bound `T` that needs only the gap: it holds for every menu, is at most `(u-l)²/2`, is exact for the first gap,
and for `l ≤ 1/2` depends only on `(1+2l)/(1+2u)`. -/
def GapOnly : Prop :=
  (∀ (B : ℝ) (S : Finset ℝ), Menu B S →
    (∀ r ∈ losses (fun G => G.Indep) B S, r ≤ maxGap S T) ∧ ∀ u, IsGap S 0 u → tiesBound S 0 u = T 0 u) ∧
  ∀ l u, 0 ≤ l → l < u →
    T l u ≤ (u - l) ^ 2 / 2 ∧
    (l ≤ 1 / 2 → T l u = 1 / 2 * (1 - √((1 + 2 * l) / (1 + 2 * u))) ^ 2) ∧
    (1 / 2 < l → T l u < 1 / 2 * (1 - √((1 + 2 * l) / (1 + 2 * u))) ^ 2)

/-- Corollary 6. Geometric against equal spacing, ties allowed. -/
def Geometric : Prop :=
  ∀ B : ℝ, 0 < B →
    (∀ k : ℕ, 1 ≤ k →
      Menu B (geoMenu B k) ∧ (geoMenu B k).card = k ∧
      IsGreatest (losses (fun G => G.Indep) B (geoMenu B k))
        (1 / 2 * (1 - (1 + 2 * B) ^ (-(1 / (2 * (k : ℝ))))) ^ 2) ∧
      Menu B (evenMenu B k) ∧ (evenMenu B k).card = k ∧
      (∃ r ∈ losses (fun G => G.Indep) B (evenMenu B k), 1 / 2 * (1 - (1 + 2 * B / k) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ r) ∧
      (2 ≤ k → 1 / 2 * (1 - (1 + 2 * B) ^ (-(1 / (2 * (k : ℝ))))) ^ 2 <
        1 / 2 * (1 - (1 + 2 * B / k) ^ (-(1 / 2 : ℝ))) ^ 2)) ∧
    Tendsto (fun k : ℕ => (1 / 2 * (1 - (1 + 2 * B / k) ^ (-(1 / 2 : ℝ))) ^ 2) /
        (1 / 2 * (1 - (1 + 2 * B) ^ (-(1 / (2 * (k : ℝ))))) ^ 2))
      atTop (𝓝 ((2 * B / Real.log (1 + 2 * B)) ^ 2))

/-- Corollary 7, up to three sizes: exactly one menu is best, and it is the one whose gaps have equal loss. -/
def OptimalShort : Prop :=
  ∀ (B : ℝ) (k : ℕ), 0 < B → 1 ≤ k → k ≤ 3 →
    ∃ S : Finset ℝ, (Menu B S ∧ S.card = k) ∧
      (∀ S', Menu B S' → S'.card = k → S' ≠ S → worstTies B S < worstTies B S') ∧
      ∀ S', Menu B S' → S'.card = k →
        ((∀ l u l' u', IsGap S' l u → IsGap S' l' u' → tiesBound S' l u = tiesBound S' l' u') ↔ S' = S)

/-- Corollary 7, many sizes. The smallest worst-case loss is `(c(B)² + o(1)) / k²`, the menus given by the integral
attain it, and geometric pot growth has the larger constant `ln²(1+2B)/8`. -/
def OptimalLong : Prop :=
  ∀ B : ℝ, 0 < B →
    Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * sInf (worstTies B '' {S | Menu B S ∧ S.card = k})) atTop (𝓝 (cConst B ^ 2)) ∧
    (∃ s : ℕ → ℕ → ℝ, ∀ k i, i ≤ k → 1 ≤ k →
      0 ≤ s k i ∧ s k i ≤ B ∧ ∫ v in (0 : ℝ)..s k i, cDensity B v = i * cConst B / k) ∧
    (∀ s : ℕ → ℕ → ℝ, (∀ k i, i ≤ k → 1 ≤ k →
        0 ≤ s k i ∧ s k i ≤ B ∧ ∫ v in (0 : ℝ)..s k i, cDensity B v = i * cConst B / k) →
      (∀ k, 1 ≤ k → Menu B ((Finset.Icc 1 k).image (s k)) ∧ ((Finset.Icc 1 k).image (s k)).card = k) ∧
      Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * worstTies B ((Finset.Icc 1 k).image (s k))) atTop (𝓝 (cConst B ^ 2))) ∧
    Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * worstTies B (geoMenu B k)) atTop (𝓝 (Real.log (1 + 2 * B) ^ 2 / 8)) ∧
    cConst B ^ 2 < Real.log (1 + 2 * B) ^ 2 / 8

/-! ## Allowing a raise (section 4) -/

/-- Lemma 8. Whatever IP bets at `b` and however it calls raises, checking the weakest part `f` and betting the rest with
balanced play is at least as good against every OOP hand. In balanced play the callers of a raise to `r` are the
strongest hands and make up the share `(1+b)/(1+b+r)` of the bet. -/
def Balanced : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ) (a : ι → ℝ) (d : κ → ℝ),
    (∀ i j, a i ≠ d j ∧ G.N i j = 1 ∧ G.E i j = if a i < d j then 1 else 0) →
    ∀ (b : ℝ) (R : Set ℝ), 0 < b → (∀ r ∈ R, b < r) → IsCompact (insert b R) →
    ∀ (x : ι → ℝ) (c : ℝ → ι → ℝ), (∀ i, 0 ≤ x i) → c ∈ callers x →
      ∃ (f : ι → ℝ) (c' : ℝ → ι → ℝ),
        (∀ i, 0 ≤ f i ∧ f i ≤ x i) ∧ (∀ i i', a i < a i' → 0 < f i' → f i = x i) ∧
        c' ∈ callers (x - f) ∧
        (∀ r ∈ R, ∑ i, c' r i = (1 + b) / (1 + b + r) * ∑ i, (x - f) i) ∧
        (∀ r ∈ R, ∀ i i', a i < a i' → 0 < c' r i → c' r i' = (x - f) i') ∧
        ∀ j, G.raisePay R b x c j ≤ (G.n f j - G.e f j) + G.raisePay R b (x - f) c' j

/-- Theorem 9. The bound with a raise. `A` is the set of raise amounts, closed in `(0,B]`; it contains `B`, and for each
gap of the menu all amounts strictly inside or none. -/
def Raise : Prop :=
  (∀ (B : ℝ) (S : Finset ℝ) (A : Set ℝ), Menu B S → A ⊆ Set.Ioc 0 B → B ∈ A →
    (∃ K, IsClosed K ∧ A = K ∩ Set.Ioc 0 B) →
    (∀ l u, IsGap S l u → Set.Ioo l u ⊆ A ∨ Set.Ioo l u ∩ A = ∅) →
    ∀ r ∈ lossesR (common A) B S, r ≤ maxGap S (raiseBound B)) ∧
  (∀ B l u, 0 ≤ l → l < u → u ≤ B → raiseBound B l u < indepBound l u) ∧
  ∀ l u, 0 ≤ l → l < u → Tendsto (fun B => raiseBound B l u) atTop (𝓝 (indepBound l u))

/-- Proposition 10. Under an explicit condition on a gap a game with two hands on each side loses at least the bound of
this gap; the condition holds for all gaps above `s*`. -/
def RaiseSharp : Prop :=
  (∀ (B : ℝ) (S : Finset ℝ) (A : Set ℝ), Menu B S → A ⊆ Set.Ioc 0 B → B ∈ A →
    (∃ K, IsClosed K ∧ A = K ∩ Set.Ioc 0 B) →
    ∀ l u, IsGap S l u → (B + (1 + 4 * B) * l) * (1 + B + u) ≤ (1 + 2 * B) ^ 2 * l * (1 + u) →
      ∃ G : River (Fin 2) (Fin 2), G.IndepNoTies ∧ raiseBound B l u ≤ G.lossR (common A) B S) ∧
  ∀ B l u, 1 < B → sStar B ≤ l → l < u → u ≤ B →
    (B + (1 + 4 * B) * l) * (1 + B + u) ≤ (1 + 2 * B) ^ 2 * l * (1 + u)

/-- Theorem 11. Small bets. `B` is the stack: every bet below it can be raised to `B`, and no raise exceeds `B`. -/
def SmallBets : Prop :=
  ∀ (B : ℝ) (R : ℝ → Set ℝ), 0 < B → RaiseRule R →
    (∀ s, 0 < s → s < B → B ∈ R s) → (∀ s, 0 < s → ∀ r ∈ R s, r ≤ B) →
    (∀ b, 0 < b → b < B → B ≤ 1 / 2 ∨ b ≤ 1 / (2 * B - 1) →
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ), G.IndepNoTies →
        ∀ S, Menu B S → G.valueR R (insert b S) = G.valueR R S) ∧
    (B ≤ 1 → ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ), G.IndepNoTies →
      G.valueAllR R B = G.valueR R {B}) ∧
    (∀ b, 0 < b → 1 < B → b < sStar B → sStar B ∈ R b → R (sStar B) ⊆ R b →
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ), G.IndepNoTies →
        ∀ S, Menu B S → sStar B ∈ S → G.valueR R (insert b S) = G.valueR R S) ∧
    ∀ b, 1 / 2 < B → 1 / (2 * B - 1) < b → b < B →
      ∃ G : River (Fin 2) (Fin 2), G.IndepNoTies ∧ G.valueR R {B} = G.valueR R ∅ ∧ G.valueR R ∅ < G.valueR R {b}

/-- Corollary 12. If every raise up to the stack is allowed, the worst case of a menu that contains `s*` is known exactly,
and equal steps in `ω` from `s*` to `B` are best. -/
def RaiseMenus : Prop :=
  ∀ B : ℝ, 1 < B →
    (∀ S, Menu B S → sStar B ∈ S →
      IsGreatest (lossesR (common (Set.Ioc 0 B)) B S)
        (sSup {r | ∃ l u, IsGap S l u ∧ sStar B ≤ l ∧ r = raiseBound B l u})) ∧
    ∀ k : ℕ, 2 ≤ k →
      let best := Real.sin ((Real.arctan √B - Real.arctan √(2 * B / (1 + B))) / (k - 1 : ℝ)) ^ 2
      (∀ S w, Menu B S → sStar B ∈ S → S.card = k → IsLUB (lossesR (common (Set.Ioc 0 B)) B S) w → best ≤ w) ∧
      ∃ S, Menu B S ∧ sStar B ∈ S ∧ S.card = k ∧ (∀ s ∈ S, sStar B ≤ s) ∧
        (∀ l u, IsGap S l u → sStar B ≤ l → omega B u - omega B l = (omega B B - omega B (sStar B)) / (k - 1 : ℝ)) ∧
        IsGreatest (lossesR (common (Set.Ioc 0 B)) B S) best

/-- Proposition 13. Raises as fixed fractions of the pot, the stack playing no role: the bound without raises holds. -/
def Fractions : Prop :=
  ∀ (B : ℝ) (S : Finset ℝ) (X : Set ℝ), Menu B S → X.Finite → (∀ x ∈ X, 0 < x) →
    ∀ r ∈ lossesR (fractions X) B S, r ≤ maxGap S indepBound

/-- Corollary 14. The raiser's menu. IP's menu `S` is fixed; after the bet `s` OOP may raise by the fractions in the finite
set `X s`, whose largest element is `top s`, instead of by every fraction up to `top s`. -/
def RaiserMenu : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ), G.IndepNoTies →
    ∀ (S : Finset ℝ), S.Nonempty → (∀ s ∈ S, 0 < s) →
    ∀ (X : ℝ → Finset ℝ) (top : ℝ → ℝ), (∀ s ∈ S, Menu (top s) (X s)) →
      G.valueR (fun s => fractions (X s) s) S - G.valueR (fun s => fractions (Set.Ioc 0 (top s)) s) S
        ≤ sSup ((fun s => (1 + s) * maxGap (X s) indepBound) '' (S : Set ℝ))

/-! ## Which sizes must stay (section 5) -/

/-- Theorem 16. If the menu contains the finitely many critical sizes, the loss is quadratic in the largest gap, with a
constant that does not depend on the range weights. -/
def Restore : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (N E : ι → κ → ℝ) (B : ℝ), 0 < B →
    (critical N E B).Finite ∧
    ∃ C : ℝ, ∀ G : River ι κ, G.N = N → G.E = E → ∀ S : Finset ℝ, Menu B S → critical N E B ⊆ S →
      G.loss B S ≤ C * (G.P * G.Q / G.mass) * maxGap S (fun l u => u - l) ^ 2

/-- Proposition 17. Independent deals, with or without ties, have no critical sizes. -/
def NoCritical : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ) (B : ℝ), G.Indep → critical G.N G.E B = ∅

/-! ## The certificate (section 6) -/

/-- Theorem 18. Sizes `0 = s 0 < … < s r = B` with call probabilities `c k`, extended by the pseudo-harmonic rule. In each
gap the payoff of hand `i` is chord plus correction, its maximum is at `bestSize`, and weak duality bounds `V([0,B])`.
`U i` is any number that no payoff of hand `i` exceeds, checking and the maxima inside the gaps included. -/
def Certificate : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ) (r : ℕ) (s : ℕ → ℝ) (c : ℕ → κ → ℝ),
    1 ≤ r → s 0 = 0 → (∀ k < r, s k < s (k + 1)) → (∀ k j, 0 ≤ c k j ∧ c k j ≤ 1) →
    let w : ℕ → ι → ℝ := fun k i => ∑ j, G.q j * (G.N i j - G.E i j) * (c k j - c (k + 1) j)
    let g : ℕ → ι → ℝ := fun k i => G.handPay i (s k) (c k)
    let peak : ℕ → ι → ℝ := fun k i => chordPlus (s k) (s (k + 1)) (g k i) (g (k + 1) i) (w k i)
      (bestSize (s k) (s (k + 1)) (g k i) (g (k + 1) i) (w k i))
    (∀ k < r, ∀ i, ∀ b ∈ Set.Icc (s k) (s (k + 1)),
      G.handPay i b (phCall (s k) (s (k + 1)) (c k) (c (k + 1)) b)
        = chordPlus (s k) (s (k + 1)) (g k i) (g (k + 1) i) (w k i) b ∧
      chordPlus (s k) (s (k + 1)) (g k i) (g (k + 1) i) (w k i) b ≤ peak k i) ∧
    (∀ k < r, ∀ i, bestSize (s k) (s (k + 1)) (g k i) (g (k + 1) i) (w k i) ∈ Set.Icc (s k) (s (k + 1))) ∧
    ∀ U : ι → ℝ, (∀ i, G.checkPay i ≤ U i) → (∀ k < r, ∀ i, peak k i ≤ U i) →
      G.mass * G.valueAll (s r) ≤ ∑ i, G.p i * U i

/-! ## Examples -/

/-- The river of the next statement: five IP hands, six OOP hands, equal weights, `N ≡ 1`; OOP hand `j < 5` beats just IP
hand `j`, the sixth beats every hand. -/
def IsUnranked (G : River (Fin 5) (Fin 6)) : Prop :=
  (∀ i, G.p i = 1) ∧ (∀ j, G.q j = 1) ∧ (∀ i j, G.N i j = 1) ∧
    ∀ i j, G.E i j = if j.val = i.val ∨ j.val = 5 then 1 else 0

/-- Section 2: `N ≡ 1` without a common ranking is not enough. For `B = 1` the size `1/3` adds `1/9` to the menu `{1}`,
which therefore loses at least `1/9`, more than the bounds `0.067` and `0.089` for independent deals. -/
def RankingNeeded : Prop :=
  (∃ G, IsUnranked G) ∧ (∀ G, IsUnranked G → G.value {1 / 3, 1} - G.value {1} = 1 / 9 ∧ 1 / 9 ≤ G.loss 1 {1}) ∧
    |indepBound 0 1 - 0.067| < 0.0005 ∧ |tiesBound {1} 0 1 - 0.089| < 0.0005

/-- The weights and tables of the 13-deal river of the experiments. -/
def IsThirteen (G : River (Fin 4) (Fin 5)) : Prop :=
  G.p = ![1, 1 / 2, 1 / 2, 1 / 2] ∧ G.q = ![1, 1, 1, 1, 1 / 5] ∧
  G.N = ![![1, 1, 0, 1, 1], ![1, 0, 1, 0, 1], ![0, 1, 1, 0, 1], ![0, 0, 1, 1, 1]] ∧
  G.E = ![![0, 0, 0, 0, 1], ![1, 0, 0, 0, 1], ![0, 1, 0, 0, 1], ![0, 0, 1, 1, 1]]

/-- The 13-deal river, `B = 2`: its only critical size is the pot; the value `11/13` of all sizes is attained by `{1}`; the
menu 25%, 50%, 200% has the value `313/390` and loses `17/390`. -/
def Thirteen : Prop :=
  (∃ G, IsThirteen G) ∧ ∀ G, IsThirteen G →
    critical G.N G.E 2 = {1} ∧ G.valueAll 2 = 11 / 13 ∧ G.value {1} = 11 / 13 ∧
    G.value {1 / 4, 1 / 2, 2} = 313 / 390 ∧ G.loss 2 {1 / 4, 1 / 2, 2} = 17 / 390

end

end BetSizing.Statements
