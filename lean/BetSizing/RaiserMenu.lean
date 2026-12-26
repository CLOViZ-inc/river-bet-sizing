import BetSizing.Independent
import BetSizing.RaiseBasic

/-!
# Corollary 14: the raiser's menu

IP's range `x` for the bet `s` stays fixed. A raise by the fraction `y` of the pot after the call is a bet of OOP in that
pot, and calling is the raise `y = 0`. A strategy of OOP is a family of hand weights, one for each raise and one for
folding. `move_one` moves the raises to the menu as in Theorem 3 and folds the superfluous bluffs. The passage from IP's
guarantee to a strategy of OOP is Sion's theorem for finitely many pure strategies plus compactness of IP's calls.
-/

namespace BetSizing

open scoped BigOperators
noncomputable section

namespace RaiserMenuProof

set_option maxHeartbeats 1000000

variable {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ)

/-- Total weight of OOP's hands `z`. -/
def tot (z : κ → ℝ) : ℝ := ∑ j, z j

/-- The weight in `z` that beats IP hand `i`. -/
def beats (z : κ → ℝ) (i : ι) : ℝ := ∑ j, G.E i j * z j

/-- What IP hand `i` gets, per unit, against the raise by the fraction `y` with weights `z`, if it folds or calls. -/
def face (s y : ℝ) (z : κ → ℝ) (i : ι) : ℝ :=
  -s * tot z + (1 + 2 * s) * max 0 ((1 + y) * tot z - (1 + 2 * y) * beats G z i)

theorem tot_add (z z' : κ → ℝ) : tot (z + z') = tot z + tot z' := by
  simp [tot, Finset.sum_add_distrib]

theorem tot_smul (t : ℝ) (z : κ → ℝ) : tot (t • z) = t * tot z := by
  simp [tot, Finset.mul_sum]

omit [Fintype ι] in
theorem tot_nonneg {z : κ → ℝ} (hz : ∀ j, 0 ≤ z j) : 0 ≤ tot z := Finset.sum_nonneg fun j _ => hz j

theorem beats_add (z z' : κ → ℝ) (i : ι) : beats G (z + z') i = beats G z i + beats G z' i := by
  simp [beats, mul_add, Finset.sum_add_distrib]

theorem beats_smul (t : ℝ) (z : κ → ℝ) (i : ι) : beats G (t • z) i = t * beats G z i := by
  simp [beats, Finset.mul_sum, mul_left_comm]

theorem face_zero (s y : ℝ) (i : ι) : face G s y 0 i = 0 := by simp [face, tot, beats]

theorem face_add {s : ℝ} (hs : 0 ≤ s) (y : ℝ) (z z' : κ → ℝ) (i : ι) :
    face G s y (z + z') i ≤ face G s y z i + face G s y z' i := by
  unfold face
  rw [tot_add, beats_add]
  have h : max 0 ((1 + y) * (tot z + tot z') - (1 + 2 * y) * (beats G z i + beats G z' i)) ≤
      max 0 ((1 + y) * tot z - (1 + 2 * y) * beats G z i) +
      max 0 ((1 + y) * tot z' - (1 + 2 * y) * beats G z' i) := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    · have h1 := le_max_right 0 ((1 + y) * tot z - (1 + 2 * y) * beats G z i)
      have h2 := le_max_right 0 ((1 + y) * tot z' - (1 + 2 * y) * beats G z' i)
      linarith
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + 2 * s by linarith)
  linarith

theorem face_smul (s y : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : κ → ℝ) (i : ι) :
    face G s y (t • z) i = t * face G s y z i := by
  unfold face
  rw [tot_smul, beats_smul, show (1 + y) * (t * tot z) - (1 + 2 * y) * (t * beats G z i) =
    t * ((1 + y) * tot z - (1 + 2 * y) * beats G z i) by ring, ← mul_zero t, ← mul_max_of_nonneg _ _ ht, mul_zero]
  ring

/-- The superfluous bluffs per unit of value, against the bound of the gap. -/
theorem waste {l b u : ℝ} (hl : 0 ≤ l) (hlb : l < b) (hbu : b < u) :
    let β := bluffRatio b - (u - b) / (u - l) * bluffRatio l - (b - l) / (u - l) * bluffRatio u
    0 ≤ β ∧ β ≤ indepBound l u * (1 + bluffRatio b) := by
  intro β
  have hb : 0 < b := by linarith
  have hu : 0 < u := by linarith
  have hβ : β = (b - l) * (u - b) / ((1 + l) * (1 + b) * (1 + u)) := by
    have h := Algebra.independent_per_hand l b u 0 hl (by linarith) hb.le
    simpa [bluffRatio, β] using h
  have h1 : 0 < b - l := by linarith
  have h2 : 0 < u - b := by linarith
  refine ⟨by rw [hβ]; positivity, ?_⟩
  have h := Algebra.independent_max l b u (√(1 + 2 * l)) (√(1 + 2 * u))
    (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith))
  have hw : 1 + bluffRatio b = (1 + 2 * b) / (1 + b) := by
    unfold bluffRatio
    field_simp
    ring
  rw [hβ, hw, indepBound_eq hl (by linarith), div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right h (show 0 ≤ (1 + l) * (1 + b) * (1 + u) by positivity)
  linarith

/-- Balanced raises: with bluffs in ratio `τ(t)` every IP hand gets a payoff that is linear in `t` up to `τ(t)`. -/
theorem face_balanced (s : ℝ) {t ρ : ℝ} (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (v w : κ → ℝ) (i : ι)
    (hbal : ρ * tot w = bluffRatio t * tot v)
    (hv : beats G v i ≤ tot v) (hw : 0 ≤ beats G w i)
    (hc : beats G v i = tot v ∨ beats G w i = 0) :
    face G s t (v + ρ • w) i =
      -s * ((1 + bluffRatio t) * tot v) + (1 + 2 * s) * ((1 + 2 * t) * (tot v - beats G v i)) := by
  unfold face
  rw [tot_add, tot_smul, beats_add, beats_smul, hbal]
  have h1 : (1 + t) * (tot v + bluffRatio t * tot v) = (1 + 2 * t) * tot v := by
    unfold bluffRatio
    field_simp
    ring
  rw [h1]
  have h2 : max 0 ((1 + 2 * t) * tot v - (1 + 2 * t) * (beats G v i + ρ * beats G w i)) =
      (1 + 2 * t) * (tot v - beats G v i) := by
    have ht' : 0 ≤ 1 + 2 * t := by linarith
    rcases hc with h | h
    · rw [h, max_eq_left]
      · ring
      · have := mul_nonneg ht' (mul_nonneg hρ hw)
        linarith
    · rw [h, max_eq_right]
      · ring
      · have := mul_nonneg ht' (sub_nonneg.2 hv)
        linarith
  rw [h2]
  ring

/-- Move one raise to the neighbours of a gap and fold the superfluous bluffs. -/
theorem move_gap {a : ι → ℝ} {d : κ → ℝ}
    (hG : ∀ i j, a i ≠ d j ∧ G.N i j = 1 ∧ G.E i j = if a i < d j then 1 else 0)
    {s l y u : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hly : l < y) (hyu : y < u)
    (z : κ → ℝ) (hz : ∀ j, 0 ≤ z j) :
    ∃ f zl zu : κ → ℝ, (∀ j, 0 ≤ f j ∧ 0 ≤ zl j ∧ 0 ≤ zu j ∧ f j + zl j + zu j = z j) ∧
      ∀ i, tot f + face G s l zl i + face G s u zu i ≤
        face G s y z i + (1 + s) * indepBound l u * tot z := by
  classical
  have hy : 0 < y := by linarith
  have hu : 0 < u := by linarith
  have hZ := tot_nonneg hz
  obtain ⟨w, hw, hsw, hord⟩ := exists_weak_part d z hz
    (show 0 ≤ y / (1 + 2 * y) * tot z by positivity)
    (mul_le_of_le_one_left hZ ((div_le_one (by linarith)).2 (by linarith)))
  let v : κ → ℝ := z - w
  have hv : ∀ j, 0 ≤ v j := fun j => sub_nonneg.2 (hw j).2
  have hvw : v + w = z := sub_add_cancel z w
  have hτ := bluffRatio_pos hy
  have hbal : tot w = bluffRatio y * tot v := by
    have h1 : tot z = tot v + tot w := by rw [← tot_add, hvw]
    have h2 : tot w = y / (1 + 2 * y) * tot z := hsw
    have h3 : tot v = (1 + y) / (1 + 2 * y) * tot z := by
      have : (1 + y) / (1 + 2 * y) = 1 - y / (1 + 2 * y) := by field_simp; ring
      rw [this]
      linarith
    rw [h2, h3]
    unfold bluffRatio
    field_simp
  have hbeats (x : κ → ℝ) (hx : ∀ j, 0 ≤ x j) (i : ι) : 0 ≤ beats G x i ∧ beats G x i ≤ tot x := by
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (G.E_nonneg i j) (hx j),
      Finset.sum_le_sum fun j _ => ?_⟩
    have := mul_le_mul_of_nonneg_right (G.E_le i j) (hx j)
    rwa [(hG i j).2.1, one_mul] at this
  -- a hand that beats some value hand beats all bluffs
  have hc (i : ι) : beats G v i = tot v ∨ beats G w i = 0 := by
    by_cases h : ∃ j, d j < a i ∧ 0 < v j
    · right
      obtain ⟨j, hj, hvj⟩ := h
      apply Finset.sum_eq_zero
      intro k _
      rw [(hG i k).2.2]
      by_cases hk : a i < d k
      · have hwk : w k = 0 := by
          by_contra hn
          have := hord j k (hj.trans hk) (lt_of_le_of_ne (hw k).1 (Ne.symm hn))
          have hvj' : 0 < z j - w j := hvj
          linarith
        rw [hwk, mul_zero]
      · rw [ite_eq_right hk, zero_mul]
    · left
      apply Finset.sum_congr rfl
      intro j _
      rw [(hG i j).2.2]
      by_cases hj : a i < d j
      · rw [ite_eq_left hj, one_mul]
      · have hlt : d j < a i := lt_of_le_of_ne (not_lt.1 hj) (Ne.symm (hG i j).1)
        have hvj : v j = 0 := le_antisymm (not_lt.1 fun h' => h ⟨j, hlt, h'⟩) (hv j)
        rw [hvj, mul_zero]
  let L := (u - y) / (u - l)
  let U := (y - l) / (u - l)
  have hd : 0 < u - l := by linarith
  have hL : 0 ≤ L := div_nonneg (by linarith) hd.le
  have hU : 0 ≤ U := div_nonneg (by linarith) hd.le
  have hLU : L + U = 1 := by dsimp only [L, U]; field_simp; ring
  have hsize : L * l + U * u = y := by dsimp only [L, U]; field_simp; ring
  let ρ (t : ℝ) := bluffRatio t / bluffRatio y
  have hρ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ ρ t := div_nonneg (bluffRatio_nonneg ht) hτ.le
  have hρτ (t : ℝ) : ρ t * bluffRatio y = bluffRatio t := div_mul_cancel₀ _ hτ.ne'
  have hρw (t : ℝ) : ρ t * tot w = bluffRatio t * tot v := by rw [hbal, ← mul_assoc, hρτ]
  obtain ⟨hβ0, hβ⟩ := waste hl hly hyu
  set β := bluffRatio y - (u - y) / (u - l) * bluffRatio l - (y - l) / (u - l) * bluffRatio u with hβdef
  let γ := 1 - L * ρ l - U * ρ u
  have hγ : γ * bluffRatio y = β := by
    have h1 := hρτ l
    have h2 := hρτ u
    change (1 - L * ρ l - U * ρ u) * bluffRatio y = bluffRatio y - L * bluffRatio l - U * bluffRatio u
    linear_combination (-L) * h1 - U * h2
  have hγ0 : 0 ≤ γ := nonneg_of_mul_nonneg_left (hγ ▸ hβ0) hτ
  refine ⟨γ • w, L • (v + ρ l • w), U • (v + ρ u • w), fun j => ⟨mul_nonneg hγ0 (hw j).1,
    mul_nonneg hL (add_nonneg (hv j) (mul_nonneg (hρ l hl) (hw j).1)),
    mul_nonneg hU (add_nonneg (hv j) (mul_nonneg (hρ u hu.le) (hw j).1)), ?_⟩, fun i => ?_⟩
  · change γ * w j + L * (v j + ρ l * w j) + U * (v j + ρ u * w j) = z j
    have h1 : v j + w j = z j := congrFun hvw j
    change (1 - L * ρ l - U * ρ u) * w j + L * (v j + ρ l * w j) + U * (v j + ρ u * w j) = z j
    linear_combination v j * hLU + h1
  · have hρy : ρ y = 1 := div_self hτ.ne'
    have hzy : z = v + ρ y • w := by rw [hρy, one_smul, hvw]
    have hF (t : ℝ) (ht : 0 ≤ t) := face_balanced G s ht (hρ t ht) v w i (hρw t)
      (hbeats v hv i).2 (hbeats w (fun j => (hw j).1) i).1 (hc i)
    have hfz : face G s y z i = face G s y (v + ρ y • w) i := by rw [← hzy]
    have htz : tot z = (1 + bluffRatio y) * tot v := by rw [← hvw, tot_add, hbal]; ring
    rw [face_smul G s l hL, face_smul G s u hU, hF l hl, hF u hu.le, hfz, hF y hy.le, tot_smul, hbal, htz]
    have hmain := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβ (tot_nonneg hv))
      (show 0 ≤ 1 + s by linarith)
    have hβ' : β = bluffRatio y - L * bluffRatio l - U * bluffRatio u := rfl
    have hγV : γ * (bluffRatio y * tot v) = β * tot v := by rw [← mul_assoc, hγ]
    rw [hγV]
    have hid : β * tot v +
        L * (-s * ((1 + bluffRatio l) * tot v) + (1 + 2 * s) * ((1 + 2 * l) * (tot v - beats G v i))) +
        U * (-s * ((1 + bluffRatio u) * tot v) + (1 + 2 * s) * ((1 + 2 * u) * (tot v - beats G v i))) =
        -s * ((1 + bluffRatio y) * tot v) + (1 + 2 * s) * ((1 + 2 * y) * (tot v - beats G v i)) +
        (1 + s) * (β * tot v) := by
      rw [hβ']
      linear_combination (-s * tot v + (1 + 2 * s) * (tot v - beats G v i)) * hLU +
        (2 * (1 + 2 * s) * (tot v - beats G v i)) * hsize
    linarith

/-- Weights `z` placed at the size `y` only. -/
def single (y : ℝ) (z : κ → ℝ) (t : ℝ) : κ → ℝ := if t = y then z else 0

omit [Fintype κ] in
theorem single_nonneg (y : ℝ) {z : κ → ℝ} (hz : ∀ j, 0 ≤ z j) (t : ℝ) (j : κ) : 0 ≤ single y z t j := by
  unfold single
  split
  · exact hz j
  · exact le_rfl

omit [Fintype κ] in
theorem sum_single {T : Finset ℝ} {y : ℝ} (hy : y ∈ T) (z : κ → ℝ) (j : κ) :
    ∑ t ∈ T, single y z t j = z j := by
  rw [Finset.sum_eq_single y]
  · simp [single]
  · intro t _ ht
    simp [single, ht]
  · exact fun h => (h hy).elim

theorem sum_face_single {T : Finset ℝ} (s : ℝ) {y : ℝ} (hy : y ∈ T) (z : κ → ℝ) (i : ι) :
    ∑ t ∈ T, face G s t (single y z t) i = face G s y z i := by
  rw [Finset.sum_eq_single y]
  · simp [single]
  · intro t _ ht
    rw [show single y z t = 0 by simp [single, ht], face_zero]
  · exact fun h => (h hy).elim

/-- Move one raise to the menu `X`. -/
theorem move_one {a : ι → ℝ} {d : κ → ℝ}
    (hG : ∀ i j, a i ≠ d j ∧ G.N i j = 1 ∧ G.E i j = if a i < d j then 1 else 0)
    {s top y : ℝ} {X : Finset ℝ} (hs : 0 ≤ s) (hX : Menu top X) (hδ : 0 ≤ maxGap X indepBound)
    (hy0 : 0 ≤ y) (hy : y ≤ top) (z : κ → ℝ) (hz : ∀ j, 0 ≤ z j) :
    ∃ (f : κ → ℝ) (z' : ℝ → κ → ℝ), (∀ j, 0 ≤ f j) ∧ (∀ t j, 0 ≤ z' t j) ∧
      (∀ j, f j + ∑ t ∈ insert 0 X, z' t j = z j) ∧
      ∀ i, tot f + ∑ t ∈ insert 0 X, face G s t (z' t) i ≤
        face G s y z i + (1 + s) * maxGap X indepBound * tot z := by
  classical
  have hZ := tot_nonneg hz
  by_cases hyX : y ∈ insert 0 X
  · refine ⟨0, single y z, fun _ => le_rfl, single_nonneg y hz, fun j => ?_, fun i => ?_⟩
    · rw [sum_single hyX, Pi.zero_apply, zero_add]
    · rw [sum_face_single G s hyX, show tot (0 : κ → ℝ) = 0 by simp [tot], zero_add]
      exact le_add_of_nonneg_right (by positivity)
  · have hy1 : 0 < y := lt_of_le_of_ne hy0 fun h => hyX (by simp [← h])
    obtain ⟨l, u, hg, hl, hly, hyu, -, -⟩ := exists_gap hX hy1 hy
      (fun h => hyX (Finset.mem_insert_of_mem h))
    obtain ⟨f, zl, zu, h, hle⟩ := move_gap G hG hs hl hly hyu z hz
    refine ⟨f, fun t => single l zl t + single u zu t, fun j => (h j).1, fun t j =>
      add_nonneg (single_nonneg l (fun j => (h j).2.1) t j) (single_nonneg u (fun j => (h j).2.2.1) t j),
      fun j => ?_, fun i => ?_⟩
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, sum_single hg.1, sum_single hg.2.1, ← add_assoc]
      exact (h j).2.2.2
    · have h1 : ∑ t ∈ insert 0 X, face G s t (single l zl t + single u zu t) i ≤
          face G s l zl i + face G s u zu i := by
        refine (Finset.sum_le_sum fun t _ => face_add G hs t _ _ i).trans ?_
        rw [Finset.sum_add_distrib, sum_face_single G s hg.1, sum_face_single G s hg.2.1]
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_maxGap indepBound hg) (show 0 ≤ 1 + s by linarith)) hZ
      linarith [hle i]

/-- Move finitely many raises to the menu `X` at the same time. -/
theorem move_all {a : ι → ℝ} {d : κ → ℝ}
    (hG : ∀ i j, a i ≠ d j ∧ G.N i j = 1 ∧ G.E i j = if a i < d j then 1 else 0)
    {s top : ℝ} {X : Finset ℝ} (hs : 0 ≤ s) (hX : Menu top X) (hδ : 0 ≤ maxGap X indepBound)
    (F : Finset ℝ) (hF : ∀ y ∈ F, 0 ≤ y ∧ y ≤ top) (z : ℝ → κ → ℝ) (hz : ∀ y j, 0 ≤ z y j) :
    ∃ (f : κ → ℝ) (z' : ℝ → κ → ℝ), (∀ j, 0 ≤ f j) ∧ (∀ t j, 0 ≤ z' t j) ∧
      (∀ j, f j + ∑ t ∈ insert 0 X, z' t j = ∑ y ∈ F, z y j) ∧
      ∀ i, tot f + ∑ t ∈ insert 0 X, face G s t (z' t) i ≤
        ∑ y ∈ F, face G s y (z y) i + (1 + s) * maxGap X indepBound * ∑ y ∈ F, tot (z y) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, fun _ => le_rfl, fun _ _ => le_rfl, fun j => by simp, fun i => ?_⟩
    simp only [Pi.zero_apply, face_zero]
    simp [tot]
  | insert y F hyF ih =>
    obtain ⟨f, z', hf, hz', hsum, hle⟩ := ih fun y hy => hF y (Finset.mem_insert_of_mem hy)
    have hy := hF y (Finset.mem_insert_self _ _)
    obtain ⟨g, w, hg, hw, hsum', hle'⟩ := move_one G hG hs hX hδ hy.1 hy.2 (z y) (hz y)
    refine ⟨g + f, fun t => w t + z' t, fun j => add_nonneg (hg j) (hf j),
      fun t j => add_nonneg (hw t j) (hz' t j), fun j => ?_, fun i => ?_⟩
    · rw [Finset.sum_insert hyF, ← hsum j, ← hsum' j]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      ring
    · rw [Finset.sum_insert hyF, Finset.sum_insert hyF, tot_add]
      have h1 : ∑ t ∈ insert 0 X, face G s t (w t + z' t) i ≤
          ∑ t ∈ insert 0 X, face G s t (w t) i + ∑ t ∈ insert 0 X, face G s t (z' t) i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun t _ => face_add G hs t _ _ i
      have := hle i
      have := hle' i
      linarith

/-! ### The game after the bet `s` with weights `x` -/

/-- IP's payoff against OOP hand `j` that folds (`none`) or raises by the fraction `y` (`some y`, a call if `y = 0`). -/
def act (s : ℝ) (x : ι → ℝ) (c : ℝ → ι → ℝ) (o : Option ℝ) (j : κ) : ℝ :=
  match o with
  | none => G.n x j
  | some y => if y = 0 then (1 + s) * G.n x j - (1 + 2 * s) * G.e x j
      else -s * G.n x j + (1 + s + (s + y * (1 + 2 * s))) * G.n (c (s + y * (1 + 2 * s))) j -
        (1 + 2 * (s + y * (1 + 2 * s))) * G.e (c (s + y * (1 + 2 * s))) j

theorem sum_n (hN : ∀ i j, G.N i j = 1) (z : κ → ℝ) (x : ι → ℝ) :
    ∑ j, z j * G.n x j = ∑ i, x i * tot z := by
  simp only [River.n, hN, one_mul, tot]
  rw [← Finset.sum_mul, ← Finset.sum_mul, mul_comm]

theorem sum_e (z : κ → ℝ) (x : ι → ℝ) : ∑ j, z j * G.e x j = ∑ i, x i * beats G z i := by
  simp only [River.e, beats, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sum_call (hN : ∀ i j, G.N i j = 1) (s : ℝ) (z : κ → ℝ) (hz : ∀ j, 0 ≤ z j)
    (x : ι → ℝ) (c : ℝ → ι → ℝ) :
    ∑ j, z j * act G s x c (some 0) j = ∑ i, x i * face G s 0 z i := by
  have hb (i : ι) : beats G z i ≤ tot z := Finset.sum_le_sum fun j _ => by
    have := mul_le_mul_of_nonneg_right (G.E_le i j) (hz j)
    rwa [hN, one_mul] at this
  have hf (i : ι) : face G s 0 z i = (1 + s) * tot z - (1 + 2 * s) * beats G z i := by
    unfold face
    rw [max_eq_right (by linarith [hb i])]
    ring
  simp only [act, ite_true, hf, mul_sub, Finset.sum_sub_distrib]
  rw [show ∑ j, z j * ((1 + s) * G.n x j) = (1 + s) * ∑ j, z j * G.n x j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
    show ∑ j, z j * ((1 + 2 * s) * G.e x j) = (1 + 2 * s) * ∑ j, z j * G.e x j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
    sum_n G hN, sum_e, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_raise (hN : ∀ i j, G.N i j = 1) (s : ℝ) {y : ℝ} (hy : y ≠ 0) (z : κ → ℝ)
    (x : ι → ℝ) (c : ℝ → ι → ℝ) :
    ∑ j, z j * act G s x c (some y) j = ∑ i, (x i * (-s * tot z) + c (s + y * (1 + 2 * s)) i *
      ((1 + 2 * s) * ((1 + y) * tot z - (1 + 2 * y) * beats G z i))) := by
  set r := s + y * (1 + 2 * s) with hr
  have h1 : ∑ j, z j * act G s x c (some y) j =
      -s * ∑ j, z j * G.n x j + (1 + s + r) * ∑ j, z j * G.n (c r) j -
        (1 + 2 * r) * ∑ j, z j * G.e (c r) j := by
    simp only [act, ite_eq_right hy, ← hr, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, sum_n G hN, sum_n G hN, sum_e, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr]
  ring

/-- No way of calling gets more than `face`. -/
theorem sum_act_le (hN : ∀ i j, G.N i j = 1) {s : ℝ} (hs : 0 ≤ s) (y : ℝ) (z : κ → ℝ) (hz : ∀ j, 0 ≤ z j)
    {x : ι → ℝ} {c : ℝ → ι → ℝ} (hc : c ∈ callers x) :
    ∑ j, z j * act G s x c (some y) j ≤ ∑ i, x i * face G s y z i := by
  by_cases hy : y = 0
  · subst hy
    exact (sum_call G hN s z hz x c).le
  · rw [sum_raise G hN s hy]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨h0, h1⟩ := hc (s + y * (1 + 2 * s)) i
    have h2 : c (s + y * (1 + 2 * s)) i * ((1 + 2 * s) * ((1 + y) * tot z - (1 + 2 * y) * beats G z i)) ≤
        x i * ((1 + 2 * s) * max 0 ((1 + y) * tot z - (1 + 2 * y) * beats G z i)) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by linarith)) h0).trans
        (mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (le_max_left _ _)))
    unfold face
    linarith

open Classical in
/-- IP's best calls against the raises `z`. -/
def bestCallers (s : ℝ) (x : ι → ℝ) (z : ℝ → κ → ℝ) (r : ℝ) (i : ι) : ℝ :=
  let y := (r - s) / (1 + 2 * s)
  if 0 ≤ (1 + y) * tot (z y) - (1 + 2 * y) * beats G (z y) i then x i else 0

theorem bestCallers_mem (s : ℝ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (z : ℝ → κ → ℝ) :
    bestCallers G s x z ∈ callers x := by
  intro r i
  unfold bestCallers
  dsimp only
  split
  · exact ⟨hx i, le_rfl⟩
  · exact ⟨le_rfl, hx i⟩

theorem sum_act_best (hN : ∀ i j, G.N i j = 1) {s : ℝ} (hs : 0 ≤ s) (y : ℝ) (z : ℝ → κ → ℝ)
    (hz : ∀ y j, 0 ≤ z y j) (x : ι → ℝ) :
    ∑ j, z y j * act G s x (bestCallers G s x z) (some y) j = ∑ i, x i * face G s y (z y) i := by
  by_cases hy : y = 0
  · subst hy
    exact sum_call G hN s (z 0) (hz 0) x _
  · rw [sum_raise G hN s hy]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (s + y * (1 + 2 * s) - s) / (1 + 2 * s) = y := by
      have : 1 + 2 * s ≠ 0 := by linarith
      field_simp
      ring
    unfold bestCallers face
    dsimp only
    rw [h1]
    split_ifs with h
    · rw [max_eq_right h]
      ring
    · rw [max_eq_left (not_le.1 h).le]
      ring

/-! ### Minimax -/

omit [Fintype ι] in
theorem callers_eq (x : ι → ℝ) :
    callers x = Set.pi Set.univ fun _ : ℝ => Set.pi Set.univ fun i => Set.Icc 0 (x i) := by
  ext c
  simp only [callers, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]

omit [Fintype ι] in
theorem callers_compact (x : ι → ℝ) : IsCompact (callers x) := by
  rw [callers_eq]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

omit [Fintype ι] in
theorem callers_convex (x : ι → ℝ) : Convex ℝ (callers x) := by
  rw [callers_eq]
  exact convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _

theorem act_continuous (s : ℝ) (x : ι → ℝ) (o : Option ℝ) (j : κ) :
    Continuous fun c : ℝ → ι → ℝ => act G s x c o j := by
  rcases o with _ | y
  · exact continuous_const
  · unfold act River.n River.e
    dsimp only
    split
    · exact continuous_const
    · fun_prop

theorem act_affine (s : ℝ) (x : ι → ℝ) (o : Option ℝ) (j : κ) (c c' : ℝ → ι → ℝ) {p q : ℝ}
    (hpq : p + q = 1) :
    act G s x (p • c + q • c') o j = p * act G s x c o j + q * act G s x c' o j := by
  rcases o with _ | y
  · simp only [act]
    rw [← add_mul, hpq, one_mul]
  · simp only [act]
    split
    · rw [← add_mul, hpq, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply]
      rw [G.n_plus, G.e_plus, G.n_scale, G.n_scale, G.e_scale, G.e_scale]
      linear_combination (s * G.n x j) * hpq

/-- If IP cannot guarantee `w` against all raises up to `top`, then OOP has a mixture of finitely many raises, folding and
calling that holds IP below `w`. -/
theorem exists_mixture {s top w : ℝ} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : ¬ ∃ c ∈ callers x, ∀ σ : κ → Option ℝ, (∀ j, ∀ y ∈ σ j, 0 ≤ y ∧ y ≤ top) →
      w ≤ ∑ j, G.q j * act G s x c (σ j) j) :
    ∃ (F : Finset ℝ) (m : κ → Option ℝ → ℝ), (∀ y ∈ F, 0 ≤ y ∧ y ≤ top) ∧ (∀ j o, 0 ≤ m j o) ∧
      (∀ j, ∑ o ∈ Finset.insertNone F, m j o = 1) ∧
      ∀ c ∈ callers x, ∑ j, G.q j * ∑ o ∈ Finset.insertNone F, m j o * act G s x c o j < w := by
  classical
  let Pure := {σ : κ → Option ℝ // ∀ j, ∀ y ∈ σ j, 0 ≤ y ∧ y ≤ top}
  let K (σ : Pure) : Set (ℝ → ι → ℝ) := {c | w ≤ ∑ j, G.q j * act G s x c (σ.1 j) j}
  have hK (σ : Pure) : IsClosed (K σ) :=
    isClosed_le continuous_const (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (act_continuous G s x (σ.1 j) j))
  -- finitely many pure strategies are enough
  obtain ⟨t, ht⟩ : ∃ t : Finset Pure, ¬ (callers x ∩ ⋂ σ ∈ t, K σ).Nonempty := by
    by_contra! hcon
    obtain ⟨c, hc, hcK⟩ := (callers_compact x).inter_iInter_nonempty K hK hcon
    exact h ⟨c, hc, fun σ hσ => Set.mem_iInter.1 hcK ⟨σ, hσ⟩⟩
  have hlt (c : ℝ → ι → ℝ) (hc : c ∈ callers x) :
      ∃ σ ∈ t, ∑ j, G.q j * act G s x c (σ.1 j) j < w := by
    by_contra! hcon
    exact ht ⟨c, hc, Set.mem_iInter₂.2 hcon⟩
  let F : Finset ℝ := t.biUnion fun σ => Finset.univ.biUnion fun j => (σ.1 j).toFinset
  have hF : ∀ y ∈ F, 0 ≤ y ∧ y ≤ top := by
    intro y hy
    obtain ⟨σ, -, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨j, -, hy⟩ := Finset.mem_biUnion.1 hy
    exact σ.2 j y (Option.mem_toFinset.1 hy)
  have hmem (σ : Pure) (hσ : σ ∈ t) (j : κ) : σ.1 j ∈ Finset.insertNone F := by
    rw [Finset.mem_insertNone]
    intro y hy
    exact Finset.mem_biUnion.2 ⟨σ, hσ, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Option.mem_toFinset.2 hy⟩⟩
  let Y : Set (κ → Option ℝ → ℝ) := {m | (∀ j o, 0 ≤ m j o) ∧ ∀ j, ∑ o ∈ Finset.insertNone F, m j o = 1}
  let pure (σ : Pure) : κ → Option ℝ → ℝ := fun j o => if o = σ.1 j then 1 else 0
  let φ (c : ℝ → ι → ℝ) (m : κ → Option ℝ → ℝ) : ℝ :=
    -∑ j, G.q j * ∑ o ∈ Finset.insertNone F, m j o * act G s x c o j
  have cY : Convex ℝ Y := by
    intro m hm m' hm' p q hp hq hpq
    refine ⟨fun j o => add_nonneg (mul_nonneg hp (hm.1 j o)) (mul_nonneg hq (hm'.1 j o)), fun j => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hm.2, hm'.2, mul_one, hpq]
  have hpure (σ : Pure) (hσ : σ ∈ t) : pure σ ∈ Y := by
    refine ⟨fun j o => ?_, fun j => ?_⟩
    · dsimp only [pure]
      split <;> norm_num
    · simp only [pure, Finset.sum_ite_eq', ite_eq_left (hmem σ hσ j)]
  have hφpure (σ : Pure) (hσ : σ ∈ t) (c : ℝ → ι → ℝ) :
      φ c (pure σ) = -∑ j, G.q j * act G s x c (σ.1 j) j := by
    simp only [φ, pure, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [ite_eq_left (hmem σ hσ j)]
  have hφc (m : κ → Option ℝ → ℝ) : Continuous fun c => φ c m :=
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_finsetSum _ fun o _ =>
      continuous_const.mul (act_continuous G s x o j))).neg
  have hφm (c : ℝ → ι → ℝ) : Continuous fun m => φ c m := by
    unfold φ
    fun_prop
  have lin1 (m : κ → Option ℝ → ℝ) (c c' : ℝ → ι → ℝ) (p q : ℝ) (hpq : p + q = 1) :
      φ (p • c + q • c') m = p * φ c m + q * φ c' m := by
    simp only [φ, act_affine G s x _ _ c c' hpq, Finset.mul_sum, mul_neg, ← neg_add,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun o _ => by ring
  have lin2 (c : ℝ → ι → ℝ) (m m' : κ → Option ℝ → ℝ) (p q : ℝ) :
      φ c (p • m + q • m') = p * φ c m + q * φ c m' := by
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_neg, ← neg_add,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun o _ => by ring
  obtain ⟨m, hm, hmlt⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite (X := callers x) (Y := Y) (f := φ)
    ⟨0, River.callers_zero_mem hx⟩ (callers_compact x)
    (fun m _ => (hφc m).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun m _ => (show ConvexOn ℝ (callers x) (fun c => φ c m) from
      ⟨callers_convex x, fun c _ c' _ p q _ _ hpq => (lin1 m c c' p q hpq).le⟩).quasiconvexOn)
    cY
    (fun c _ => (hφm c).upperSemicontinuous.upperSemicontinuousOn _)
    (fun c _ => (show ConcaveOn ℝ Y (fun m => φ c m) from
      ⟨cY, fun m _ m' _ p q _ _ _ => (lin2 c m m' p q).ge⟩).quasiconcaveOn)
    (callers_convex x)
    (s := (fun σ => pure σ) '' (t : Set Pure)) (t.finite_toSet.image _)
    (by rintro _ ⟨σ, hσ, rfl⟩; exact hpure σ hσ) (t := -w)
    (by
      intro c hc
      obtain ⟨σ, hσ, hl⟩ := hlt c hc
      exact ⟨_, ⟨σ, hσ, rfl⟩, by rw [hφpure σ hσ]; linarith⟩)
  exact ⟨F, m, hF, hm.1, hm.2, fun c hc => by have := hmlt c hc; dsimp only [φ] at this; linarith⟩

/-! ### The corollary -/

theorem fractions_bounded {s top : ℝ} (hs : 0 ≤ s) {A : Set ℝ} (hA : A ⊆ Set.Ioc 0 top) :
    River.BoundedRaises (fractions A s) s := by
  refine ⟨hs, ?_, s + top * (1 + 2 * s), ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have := mul_nonneg (hA hy).1.le (show 0 ≤ 1 + 2 * s by linarith)
    dsimp only
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    have := mul_le_mul_of_nonneg_right (hA hy).2 (show 0 ≤ 1 + 2 * s by linarith)
    dsimp only
    linarith

/-- One bet: the raise menu costs OOP at most `(1+s)` times the bound of Theorem 3 per unit of mass. -/
theorem betR_menu {a : ι → ℝ} {d : κ → ℝ}
    (hG : ∀ i j, a i ≠ d j ∧ G.N i j = 1 ∧ G.E i j = if a i < d j then 1 else 0)
    {s top : ℝ} {X : Finset ℝ} (hs : 0 ≤ s) (hX : Menu top X) (hδ : 0 ≤ maxGap X indepBound)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    G.betR (fractions X s) s x ≤ G.betR (fractions (Set.Ioc 0 top) s) s x +
      (1 + s) * maxGap X indepBound * (tot G.q * ∑ i, x i) := by
  classical
  have hN i j := (hG i j).2.1
  have hXsub : (X : Set ℝ) ⊆ Set.Ioc 0 top := fun y hy => hX.2 y hy
  have hbX : River.BoundedRaises (fractions X s) s := fractions_bounded hs hXsub
  have hbA : River.BoundedRaises (fractions (Set.Ioc 0 top) s) s := fractions_bounded hs subset_rfl
  have hQ : 0 ≤ tot G.q := tot_nonneg fun j => (G.q_pos j).le
  set δ := (1 + s) * maxGap X indepBound with hδdef
  have hδ' : 0 ≤ δ := mul_nonneg (by linarith) hδ
  rw [← sub_le_iff_le_add]
  by_cases h : ∃ c ∈ callers x, ∀ σ : κ → Option ℝ, (∀ j, ∀ y ∈ σ j, 0 ≤ y ∧ y ≤ top) →
      G.betR (fractions X s) s x - δ * (tot G.q * ∑ i, x i) ≤ ∑ j, G.q j * act G s x c (σ j) j
  · -- IP's calls that are good against every pure strategy of OOP
    obtain ⟨c, hc, hall⟩ := h
    refine le_trans ?_ (G.le_betR hbA hx hc)
    apply le_of_forall_pos_le_add
    intro ε hε
    have hε' : 0 < ε / (tot G.q + 1) := by positivity
    have hresp (j : κ) : ∃ o : Option ℝ, (∀ y ∈ o, 0 ≤ y ∧ y ≤ top) ∧
        act G s x c o j < G.raisePay (fractions (Set.Ioc 0 top) s) s x c j + ε / (tot G.q + 1) := by
      obtain ⟨v, hv, hlt⟩ := exists_lt_of_csInf_lt
        (G.responses_nonempty (fractions (Set.Ioc 0 top) s) s x c j)
        (lt_add_of_pos_right (G.raisePay (fractions (Set.Ioc 0 top) s) s x c j) hε')
      rcases hv with hv | ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      · rcases hv with rfl | hv
        · exact ⟨none, by simp, hlt⟩
        · rw [Set.mem_singleton_iff] at hv
          subst hv
          refine ⟨some 0, ?_, by simpa [act] using hlt⟩
          intro y hy
          obtain rfl : 0 = y := by simpa using hy
          exact ⟨le_rfl, (hX.2 top hX.1).1.le⟩
      · refine ⟨some y, ?_, ?_⟩
        · intro y' hy'
          obtain rfl : y = y' := by simpa using hy'
          exact ⟨hy.1.le, hy.2⟩
        · simp only [act, ite_eq_right hy.1.ne']
          exact hlt
    choose σ hσ hσlt using hresp
    refine (hall σ hσ).trans ?_
    calc _ ≤ ∑ j, G.q j * (G.raisePay (fractions (Set.Ioc 0 top) s) s x c j + ε / (tot G.q + 1)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hσlt j).le (G.q_pos j).le
      _ = ∑ j, G.q j * G.raisePay (fractions (Set.Ioc 0 top) s) s x c j +
          tot G.q * (ε / (tot G.q + 1)) := by
        simp only [mul_add, Finset.sum_add_distrib, tot, Finset.sum_mul]
      _ ≤ _ := by
        have : tot G.q * (ε / (tot G.q + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          linarith
        linarith
  · -- otherwise OOP has a mixture, which is moved to the menu
    exfalso
    obtain ⟨F, m, hF, hm, hm1, hlt⟩ := exists_mixture G hx h
    let z (y : ℝ) (j : κ) : ℝ := G.q j * m j (some y)
    let g (j : κ) : ℝ := G.q j * m j none
    have hz (y : ℝ) (j : κ) : 0 ≤ z y j := mul_nonneg (G.q_pos j).le (hm j _)
    have hg (j : κ) : 0 ≤ g j := mul_nonneg (G.q_pos j).le (hm j _)
    have hsplit (j : κ) : g j + ∑ y ∈ F, z y j = G.q j := by
      have := hm1 j
      rw [Finset.sum_insertNone] at this
      simp only [g, z, ← Finset.mul_sum, ← mul_add, this, mul_one]
    obtain ⟨f, z', hf, hz', hsum, hle⟩ := move_all G hG hs hX hδ F hF z hz
    -- IP's best calls against the mixture
    have hold := hlt _ (bestCallers_mem G s hx z)
    have hold' : ∑ j, G.q j * ∑ o ∈ Finset.insertNone F,
        m j o * act G s x (bestCallers G s x z) o j =
        ∑ i, x i * (tot g + ∑ y ∈ F, face G s y (z y) i) := by
      have h1 : ∑ j, G.q j * ∑ o ∈ Finset.insertNone F, m j o * act G s x (bestCallers G s x z) o j =
          ∑ j, g j * G.n x j + ∑ y ∈ F, ∑ j, z y j * act G s x (bestCallers G s x z) (some y) j := by
        rw [Finset.sum_comm (s := F), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_insertNone, mul_add, Finset.mul_sum]
        simp only [g, z, act]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, sum_n G hN]
      simp only [sum_act_best G hN hs _ z hz x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := F)]
    rw [hold'] at hold
    -- the moved mixture holds IP on the raise menu
    have hnew : G.betR (fractions X s) s x ≤
        ∑ i, x i * (tot g + (tot f + ∑ t ∈ insert 0 X, face G s t (z' t) i)) := by
      apply G.betR_le_of_forall hx
      intro c hc
      have hbd (j : κ) := G.responses_bdd hbX hx hc j
      have hpay (t : ℝ) (ht : t ∈ insert 0 X) (j : κ) :
          G.raisePay (fractions X s) s x c j ≤ act G s x c (some t) j := by
        by_cases h0 : t = 0
        · simp only [act, ite_eq_left h0]
          exact G.raisePay_le_call (hbd j)
        · simp only [act, ite_eq_right h0]
          exact G.raisePay_le_raise (hbd j) ⟨t, (Finset.mem_insert.1 ht).resolve_left h0, rfl⟩
      calc ∑ j, G.q j * G.raisePay (fractions X s) s x c j
          ≤ ∑ j, (g j * G.n x j + (f j * G.n x j + ∑ t ∈ insert 0 X, z' t j * act G s x c (some t) j)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← hsplit j, ← hsum j, add_mul, add_mul, Finset.sum_mul]
            have hfold := G.raisePay_le_fold (hbd j)
            exact add_le_add (mul_le_mul_of_nonneg_left hfold (hg j))
              (add_le_add (mul_le_mul_of_nonneg_left hfold (hf j))
                (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hpay t ht j) (hz' t j)))
        _ = ∑ i, x i * tot g + (∑ i, x i * tot f +
              ∑ t ∈ insert 0 X, ∑ j, z' t j * act G s x c (some t) j) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_n G hN, sum_n G hN, Finset.sum_comm (s := insert 0 X)]
        _ ≤ ∑ i, x i * tot g + (∑ i, x i * tot f + ∑ t ∈ insert 0 X, ∑ i, x i * face G s t (z' t) i) := by
            gcongr with t ht
            exact sum_act_le G hN hs t (z' t) (hz' t) hc
        _ = _ := by
            rw [Finset.sum_comm (s := insert 0 X)]
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hmass : ∑ y ∈ F, tot (z y) ≤ tot G.q := by
      unfold tot
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => by linarith [hsplit j, hg j]
    have hbound : ∑ i, x i * (tot g + (tot f + ∑ t ∈ insert 0 X, face G s t (z' t) i)) ≤
        ∑ i, (x i * (tot g + ∑ y ∈ F, face G s y (z y) i) + δ * tot G.q * x i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := mul_le_mul_of_nonneg_left hmass hδ'
      have h2 := hle i
      have h3 := mul_le_mul_of_nonneg_left
        (show tot g + (tot f + ∑ t ∈ insert 0 X, face G s t (z' t) i) ≤
          tot g + ∑ y ∈ F, face G s y (z y) i + δ * tot G.q by linarith) (hx i)
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hbound
    linarith

end RaiserMenuProof

open RaiserMenuProof in
/-- Corollary 14 of the paper. -/
theorem raiserMenu : Statements.RaiserMenu := by
  classical
  intro ι κ _ _ G hG S hSne hS X top hX
  obtain ⟨a, d, hG⟩ := hG
  have hS0 : (0 : ℝ) ∉ S := fun h => lt_irrefl _ (hS 0 h)
  have hδ (s : ℝ) (hs : s ∈ S) : 0 ≤ maxGap (X s) indepBound := by
    obtain ⟨l, u, -, he⟩ := exists_maxGap (hX s hs) indepBound
    rw [he]
    exact sq_nonneg _
  set D := sSup ((fun s => (1 + s) * maxGap (X s) indepBound) '' (S : Set ℝ)) with hD
  have hle (s : ℝ) (hs : s ∈ S) : (1 + s) * maxGap (X s) indepBound ≤ D :=
    le_csSup (S.finite_toSet.image _).bddAbove ⟨s, hs, rfl⟩
  have hD0 : 0 ≤ D := by
    obtain ⟨s, hs⟩ := hSne
    exact (mul_nonneg (by linarith [hS s hs]) (hδ s hs)).trans (hle s hs)
  have hQ : 0 ≤ tot G.q := tot_nonneg fun j => (G.q_pos j).le
  have hmass : G.mass = tot G.q * ∑ i, G.p i := by
    simp only [River.mass, (hG _ _).2.1, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_comm _ _
  rw [sub_le_iff_le_add']
  apply G.valueR_le_of_forall
  intro x hx
  have hv : G.bet 0 (x 0) + ∑ s ∈ S, G.betR (fractions (Set.Ioc 0 (top s)) s) s (x s) ≤
      G.valueR (fun s => fractions (Set.Ioc 0 (top s)) s) S * G.mass :=
    (div_le_iff₀ G.mass_pos).1 (G.le_valueR (R := fun s => fractions (Set.Ioc 0 (top s)) s) hS0
      (fun s hs => fractions_bounded (hS s hs).le subset_rfl) hx)
  have hbets : ∑ s ∈ S, G.betR (fractions (X s) s) s (x s) ≤
      ∑ s ∈ S, (G.betR (fractions (Set.Ioc 0 (top s)) s) s (x s) + D * (tot G.q * ∑ i, x s i)) := by
    refine Finset.sum_le_sum fun s hs => (betR_menu G hG (hS s hs).le (hX s hs) (hδ s hs) (hx.1 s)).trans ?_
    have := mul_le_mul_of_nonneg_right (hle s hs)
      (mul_nonneg hQ (Finset.sum_nonneg (s := Finset.univ) fun i _ => hx.1 s i))
    linarith
  have hused : ∑ s ∈ S, ∑ i, x s i ≤ ∑ i, G.p i := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hx.2 i
    rw [Finset.sum_insert hS0] at this
    linarith [hx.1 0 i]
  have hcost : ∑ s ∈ S, D * (tot G.q * ∑ i, x s i) ≤ D * G.mass := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hmass]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hused hQ) hD0
  rw [Finset.sum_add_distrib] at hbets
  linarith

end
end BetSizing
