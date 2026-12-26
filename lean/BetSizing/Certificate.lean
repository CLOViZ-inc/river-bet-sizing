import BetSizing.Value
import BetSizing.Algebra

namespace BetSizing
open scoped BigOperators
open Set
noncomputable section

set_option maxHeartbeats 1500000

theorem phCall_bounds {κ : Type*} {l u b : ℝ} {cl cu : κ → ℝ}
    (hl : 0 ≤ l) (hlu : l < u) (hb : b ∈ Icc l u)
    (hcl : ∀ j, 0 ≤ cl j ∧ cl j ≤ 1) (hcu : ∀ j, 0 ≤ cu j ∧ cu j ≤ 1) :
    ∀ j, 0 ≤ phCall l u cl cu b j ∧ phCall l u cl cu b j ≤ 1 := by
  have h₁ : 0 ≤ phShare l u b := by
    unfold phShare
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hb.2) (by linarith))
      (mul_nonneg (sub_nonneg.mpr hlu.le) (by linarith [hb.1]))
  have h₂ : phShare l u b ≤ 1 := by
    unfold phShare
    apply (div_le_iff₀ (mul_pos (sub_pos.mpr hlu) (by linarith [hb.1] : 0 < 1+b))).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (show 0 ≤ 1+u by linarith)]
  intro j
  unfold phCall
  constructor
  · exact add_nonneg (mul_nonneg h₁ (hcl j).1) (mul_nonneg (sub_nonneg.mpr h₂) (hcu j).1)
  · linarith [mul_le_mul_of_nonneg_left (hcl j).2 h₁,
      mul_le_mul_of_nonneg_left (hcu j).2 (sub_nonneg.mpr h₂)]

/-- The winning term gets the correction; the losing term follows the chord. -/
theorem handPay_phCall {ι κ : Type*} [Fintype ι] [Fintype κ] (G : River ι κ)
    (i : ι) {l b u : ℝ} (cl cu : κ → ℝ) (hb : 0 ≤ b) (hlu : l < u) :
    G.handPay i b (phCall l u cl cu b) =
      chordPlus l u (G.handPay i l cl) (G.handPay i u cu)
        (∑ j, G.q j * (G.N i j - G.E i j) * (cl j - cu j)) b := by
  have h₁ : 1+b ≠ 0 := by linarith
  have h₂ : u-l ≠ 0 := by linarith
  unfold River.handPay chordPlus
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold phCall phShare
  field_simp
  ring

theorem bestSize_mem {l u gl gu w : ℝ} (hlu : l < u) :
    bestSize l u gl gu w ∈ Icc l u := by
  unfold bestSize
  split_ifs <;> simp [hlu.le]

/-- Compare two points after clearing the positive denominators. -/
private theorem chord_diff (l u gl gu w b v : ℝ) (hb : 0 ≤ b) (hv : 0 ≤ v) (hlu : l < u) :
    (chordPlus l u gl gu w v - chordPlus l u gl gu w b) * ((u-l)*(1+b)*(1+v)) =
      (v-b) * (w*(1+l)*(1+u) - (w-(gu-gl))*(1+b)*(1+v)) := by
  have hd : u-l ≠ 0 := sub_ne_zero.mpr hlu.ne'
  have hb' : 1+b ≠ 0 := by linarith
  have hv' : 1+v ≠ 0 := by linarith
  unfold chordPlus
  field_simp
  ring

theorem chordPlus_le_bestSize {l u gl gu w b : ℝ} (hl : 0 ≤ l) (hlu : l < u)
    (hb : b ∈ Icc l u) :
    chordPlus l u gl gu w b ≤ chordPlus l u gl gu w (bestSize l u gl gu w) := by
  have hb₀ : 0 ≤ b := hl.trans hb.1
  have hd : 0 < u-l := sub_pos.mpr hlu
  have hu₀ : 0 ≤ u := hl.trans hlu.le
  have hleft : chordPlus l u gl gu w l = gl := by
    unfold chordPlus
    field_simp
    ring
  have hright : chordPlus l u gl gu w u = gu := by
    unfold chordPlus
    field_simp
    ring
  unfold bestSize
  split_ifs with hw hgu hderiv
  · rw [hright]
    have hc : (b-l)*(u-b)/((u-l)*(1+b)) * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hb.2))
        (mul_pos hd (by linarith)).le) hw
    have hch : ((u-b)*gl+(b-l)*gu)/(u-l) ≤ gu := by
      apply (div_le_iff₀ hd).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hgu)]
    unfold chordPlus
    linarith
  · rw [hleft]
    have hc : (b-l)*(u-b)/((u-l)*(1+b)) * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hb.2))
        (mul_pos hd (by linarith)).le) hw
    have hch : ((u-b)*gl+(b-l)*gu)/(u-l) ≤ gl := by
      apply (div_le_iff₀ hd).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (show 0 ≤ gl-gu by linarith)]
    unfold chordPlus
    linarith
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (u-l)*(1+b)*(1+u))
    rw [chord_diff _ _ _ _ _ _ _ hb₀ hu₀ hlu]
    have hw' : 0 < w := lt_of_not_ge hw
    have h1 : 0 ≤ w*(1+l)*(1+u) := mul_nonneg (mul_nonneg hw'.le (by linarith)) (by linarith)
    have h2 : (w-(gu-gl))*(1+b)*(1+u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hderiv) (by linarith)) (by linarith)
    exact mul_nonneg (sub_nonneg.mpr hb.2) (by linarith)
  · let D := w-(gu-gl)
    have hD : 0 < D := sub_pos.mpr (lt_of_not_ge hderiv)
    have hw' : 0 < w := lt_of_not_ge hw
    let t := √(w*(1+l)*(1+u)/D)
    let v := max l (min u (t-1))
    change chordPlus l u gl gu w b ≤ chordPlus l u gl gu w v
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have ht₂ : t^2 = w*(1+l)*(1+u)/D := Real.sq_sqrt (by positivity)
    have he : w*(1+l)*(1+u) = D*t^2 := by
      rw [ht₂]
      field_simp
    have hv : 0 ≤ v := hl.trans (le_max_left _ _)
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (u-l)*(1+b)*(1+v))
    rw [chord_diff _ _ _ _ _ _ _ hb₀ hv hlu, he]
    have diffSign : 0 ≤ (v-b)*(t^2-(1+b)*(1+v)) := by
      by_cases hl' : t-1 ≤ l
      · have ev : v = l := max_eq_left ((min_le_right _ _).trans hl')
        rw [ev]
        apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb.1)
        apply sub_nonpos.mpr
        calc
          _ ≤ (1+l)*(1+l) := by nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hb.1]) (by positivity)
      · by_cases hu' : u ≤ t-1
        · have ev : v = u := by unfold v; rw [min_eq_left hu', max_eq_right hlu.le]
          rw [ev]
          apply mul_nonneg (sub_nonneg.mpr hb.2)
          apply sub_nonneg.mpr
          nlinarith [hb.2]
        · have ev : v = t-1 := by unfold v; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          have e : (v-b)*(t^2-(1+b)*(1+v)) = (v-b)^2*t := by rw [ev]; ring
          rw [e]
          positivity
    calc
      0 ≤ D * ((v-b)*(t^2-(1+b)*(1+v))) := mul_nonneg hD.le diffSign
      _ = _ := by dsimp [D]; ring

theorem certificate : Statements.Certificate := by
  classical
  intro ι κ _ _ G r s c hr h₀ hs hc
  dsimp only
  have hmono : ∀ a b, a ≤ b → b ≤ r → s a ≤ s b := by
    intro a b hab hbr
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact (ih (by omega)).trans (hs b (by omega)).le
  have hnonneg (k : ℕ) (hk : k ≤ r) : 0 ≤ s k := by
    rw [← h₀]
    exact hmono 0 k (Nat.zero_le k) hk
  refine ⟨?_, fun k hk i => bestSize_mem (hs k hk), ?_⟩
  · intro k hk i b hb
    have hl := hnonneg k hk.le
    exact ⟨handPay_phCall G i _ _ (hl.trans hb.1) (hs k hk),
      chordPlus_le_bestSize hl (hs k hk) hb⟩
  · intro U hU hpeak
    suffices hh : G.valueAll (s r) ≤ (∑ i, G.p i * U i) / G.mass by
      have := (le_div_iff₀ (show 0 < G.mass from G.mass_pos)).mp hh
      simpa only [mul_comm] using this
    apply G.valueAll_le
    intro F hF
    apply G.value_le_prices hU
    intro b hb
    have hb₀ := (hF b hb).1
    have hbR := (hF b hb).2
    have hex : ∃ n, b ≤ s n := ⟨r, hbR⟩
    have hn : b ≤ s (Nat.find hex) := Nat.find_spec hex
    have hnR : Nat.find hex ≤ r := Nat.find_min' hex hbR
    set n := Nat.find hex with hn_def
    have hnpos : n ≠ 0 := by intro he; rw [he, h₀] at hn; linarith
    let k := n-1
    have he : k+1 = n := by omega
    have hk : k < r := by omega
    have hbK : b ∈ Icc (s k) (s (k+1)) := by
      refine ⟨le_of_lt (lt_of_not_ge (Nat.find_min hex (by omega : k < n))), ?_⟩
      simpa only [he] using hn
    refine ⟨phCall (s k) (s (k+1)) (c k) (c (k+1)) b,
      phCall_bounds (hnonneg k hk.le) (hs k hk) hbK (hc k) (hc (k+1)), fun i => ?_⟩
    rw [handPay_phCall G i _ _ hb₀.le (hs k hk)]
    exact (chordPlus_le_bestSize (hnonneg k hk.le) (hs k hk) hbK).trans (hpeak k hk i)

end
end BetSizing
