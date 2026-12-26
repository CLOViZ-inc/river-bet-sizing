import BetSizing.Basic
import BetSizing.Statements
import BetSizing.Algebra

namespace BetSizing

open scoped BigOperators
noncomputable section

def genDen (l u b : ℝ) := (u - l) * (1 + 2 * b) + (b - l)
def genError (l u b : ℝ) := (b - l) * (u - b) / genDen l u b

theorem genDen_pos {l u b : ℝ} (hl : 0 ≤ l) (hlb : l < b) (hbu : b < u) :
    0 < genDen l u b := by
  unfold genDen
  positivity [show 0 < u - l by linarith, show 0 ≤ b by linarith,
    show 0 < b - l by linarith]

private theorem genError_le {l u b : ℝ} (hl : 0 ≤ l) (hlb : l < b) (hbu : b < u) :
    genError l u b ≤ genBound l u := by
  have hA : 0 < √(1 + 2 * l) := Real.sqrt_pos.2 (by linarith)
  have hC : 0 < √(2 + 2 * u) := Real.sqrt_pos.2 (by linarith)
  unfold genError genBound
  apply (div_le_div_iff₀ (genDen_pos hl hlb hbu) (by positivity)).2
  exact Algebra.rho_max l b u _ _ hA hC (Real.sq_sqrt (by linarith))
    (Real.sq_sqrt (by linarith)) hlb.le hbu.le

private theorem gen_replace {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ)
    {l u b : ℝ} (hl : 0 ≤ l) (hlb : l < b) (hbu : b < u)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    G.bet b x ≤ max (G.bet l x) (G.bet u x) +
      genError l u b * ∑ j, G.q j * G.n x j := by
  let D := genDen l u b
  let L := (u - b) * (1 + 2 * b)
  let U := 2 * (b - l) * (1 + b)
  have hD : 0 < D := genDen_pos hl hlb hbu
  have hL : 0 ≤ L := by dsimp [L]; positivity [show 0 ≤ u - b by linarith, show 0 ≤ b by linarith]
  have hU : 0 ≤ U := by dsimp [U]; positivity [show 0 ≤ b - l by linarith, show 0 ≤ b by linarith]
  have hsum : L + U = D := by dsimp [L, U, D, genDen]; ring
  let f (s : ℝ) (j : κ) := min (G.n x j) ((1+s)*G.n x j - (1+2*s)*G.e x j)
  have hj (j : κ) : D * f b j ≤ L * f l j + U * f u j + (b-l)*(u-b)*G.n x j := by
    have he0 : 0 ≤ G.e x j := Finset.sum_nonneg fun i _ => mul_nonneg (G.E_nonneg i j) (hx i)
    have hen : G.e x j ≤ G.n x j := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (G.E_le i j) (hx i)
    rcases eq_or_lt_of_le (he0.trans hen) with hn | hn
    · have he : G.e x j = 0 := le_antisymm (hen.trans hn.ge) he0
      simp [f, ← hn, he]
    · have eq (s : ℝ) : f s j = G.n x j * Algebra.h s (G.e x j / G.n x j) := by
        have cancel : G.n x j * (G.e x j / G.n x j) = G.e x j := by
          field_simp
        unfold f Algebra.h
        rw [mul_min_of_nonneg _ _ hn.le]
        rw [mul_one]
        congr 1
        symm
        calc
          _ = (1 + s) * G.n x j - (1 + 2 * s) * (G.n x j * (G.e x j / G.n x j)) := by ring
          _ = _ := by rw [cancel]
      rw [eq b, eq l, eq u]
      have h := Algebra.general_per_hand l b u (G.e x j / G.n x j) hl hlb.le hbu.le
        ((div_le_one hn).2 hen)
      have h' := mul_le_mul_of_nonneg_right h hn.le
      dsimp [D, genDen, L, U]
      nlinarith only [h']
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset κ))
    (fun j _ => mul_le_mul_of_nonneg_left (hj j) (G.q_pos j).le)
  have hh : D * G.bet b x ≤ L * G.bet l x + U * G.bet u x +
      ((b-l)*(u-b)) * ∑ j, G.q j * G.n x j := by
    change D * (∑ j, G.q j * f b j) ≤ L * (∑ j, G.q j * f l j) +
      U * (∑ j, G.q j * f u j) + _
    simpa only [mul_add,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, mul_comm D (G.q _),
      mul_comm L (G.q _), mul_comm U (G.q _), mul_comm ((b-l)*(u-b)) (G.q _)] using hs
  have hmax := add_le_add (mul_le_mul_of_nonneg_left (le_max_left (G.bet l x) (G.bet u x)) hL)
    (mul_le_mul_of_nonneg_left (le_max_right (G.bet l x) (G.bet u x)) hU)
  rw [← add_mul, hsum] at hmax
  apply le_of_mul_le_mul_left _ hD
  have hcancel : D * genError l u b = (b-l)*(u-b) := by
    unfold genError
    change D * ((b-l)*(u-b)/D) = _
    field_simp
  rw [mul_add, ← mul_assoc, hcancel]
  linarith

theorem general_upper {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ)
    {B : ℝ} {S : Finset ℝ} (hS : Menu B S) : G.loss B S ≤ maxGap S genBound := by
  obtain ⟨l,u,hg,he⟩ := exists_maxGap hS genBound
  apply G.loss_le_of_replace hS (by rw [he]; unfold genBound; positivity [sub_pos.2 hg.2.2.1])
  intro b hb hbB hbS x hx
  obtain ⟨l,u,hg,hl,hlb,hbu,_,_⟩ := exists_gap hS hb hbB hbS
  have h := gen_replace G hl hlb hbu x hx
  have hn : 0 ≤ ∑ j, G.q j * G.n x j := Finset.sum_nonneg fun j _ =>
    mul_nonneg (G.q_pos j).le (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((G.E_nonneg i j).trans (G.E_le i j)) (hx i))
  have herr := mul_le_mul_of_nonneg_right
    ((genError_le hl hlb hbu).trans (le_maxGap genBound hg)) hn
  obtain ⟨s,hs,hm⟩ : ∃ s ∈ insert 0 S, max (G.bet l x) (G.bet u x) = G.bet s x := by
    rcases max_choice (G.bet l x) (G.bet u x) with h' | h'
    · exact ⟨l,hg.1,h'⟩
    · exact ⟨u,hg.2.1,h'⟩
  have hz (t : ℝ) : G.bet t (fun _ => 0) = 0 := by simp [River.bet, River.n, River.e]
  refine ⟨fun t i => if t = s then x i else 0, fun t i => by by_cases ht : t = s <;> simp [ht, hx], ?_, ?_⟩
  · intro i
    simp only [Finset.sum_ite_eq', if_pos hs]
  · have hsingle : ∑ t ∈ insert 0 S, G.bet t (fun i => if t = s then x i else 0) =
        G.bet s x := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ ht
        simp [ht, hz]
      · exact fun h' => (h' hs).elim
    rw [hsingle]
    linarith

theorem gen_constant {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) :
    genBound l u ≤ (3 - 2 * √2) * (u - l) := by
  have ha : 1 ≤ √(1 + 2 * l) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1+2*l by linarith)
  have hc : √2 ≤ √(2 + 2 * u) := Real.sqrt_le_sqrt (by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  have hd : 0 < (√(2+2*u) + √(1+2*l))^2 := by positivity [Real.sqrt_pos.2 (show 0 < 2+2*u by linarith)]
  have hsq : (√2 + 1)^2 ≤ (√(2+2*u) + √(1+2*l))^2 := by
    gcongr
  have he : 1 / (√2 + 1)^2 = 3 - 2 * √2 := by
    apply (div_eq_iff (by positivity)).2
    nlinarith only [h2, congrArg (fun x : ℝ => x * √2) h2]
  unfold genBound
  rw [← he, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (sub_nonneg.2 hlu.le) (by positivity) hsq

end
end BetSizing
