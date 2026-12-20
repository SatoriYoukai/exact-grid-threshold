import Mathlib

/-! Extraction of a logarithmic lower bound with constants uniform in the real exponent. -/

namespace GridJump

private lemma power_gap {D p : ℝ} (hD : 1 ≤ D) (hp : 1 ≤ p) :
    (D - 1 / 2) ^ p + 2 * (1 / 8 : ℝ) ^ p + (1 / 4 : ℝ) ^ p ≤ D ^ p := by
  have h₁ := Real.add_rpow_le_rpow_add (show 0 ≤ (1 / 8 : ℝ) by norm_num)
    (show 0 ≤ (1 / 8 : ℝ) by norm_num) hp
  have h₂ := Real.add_rpow_le_rpow_add (show 0 ≤ (1 / 4 : ℝ) by norm_num)
    (show 0 ≤ (1 / 4 : ℝ) by norm_num) hp
  have h₃ := Real.add_rpow_le_rpow_add (show 0 ≤ D - 1 / 2 by linarith)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) hp
  rw [show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] at h₁
  rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] at h₂
  rw [sub_add_cancel] at h₃
  linarith only [h₁, h₂, h₃]

/-- Fix the two approximation parameters before the error constant is given. -/
theorem log_bound {α D : ℝ} (ha : 2 ≤ α) (hD : D = α + 1) :
    ∃ L ε : ℝ, 1 < L ∧ 0 < ε ∧ ∀ C : ℝ, 1 ≤ C → ∃ b : ℝ, 0 < b ∧
      ∀ (n : ℕ) (p s : ℝ), 0 < n → 2 ≤ p → 0 < s →
        s * D ^ p ≤ L ^ p * (s * α ^ p) + ε ^ p * (2 * (s * (α * D) ^ p)) +
          C ^ p * (D ^ 2 / n) * (s * (α * D) ^ p) → b * Real.log n ≤ p := by
  have ha₀ : 0 < α := by linarith
  have hD₁ : 1 ≤ D := by linarith
  have hD₀ : 0 < D := by linarith
  have had : 0 < α * D := mul_pos ha₀ hD₀
  let L := (D - 1 / 2) / α
  let ε := (1 / 8) / (α * D)
  have hL : 1 < L := (one_lt_div ha₀).2 (by linarith)
  have he : 0 < ε := div_pos (by norm_num) had
  have hLa : L * α = D - 1 / 2 := div_mul_cancel₀ _ ha₀.ne'
  have hea : ε * (α * D) = 1 / 8 := div_mul_cancel₀ _ had.ne'
  refine ⟨L, ε, hL, he, ?_⟩
  intro C hC
  have hC₀ : 0 < C := by linarith
  let K := 4 * (C * D * (α * D))
  have hK : 1 < K := by
    have hprod := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC hD₁)
      (one_le_mul_of_one_le_of_one_le (show 1 ≤ α by linarith) hD₁)
    dsimp [K]
    linarith only [hprod]
  have hlog := Real.log_pos hK
  refine ⟨(Real.log K)⁻¹, inv_pos.mpr hlog, ?_⟩
  intro n p s hn hp hs h
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL₀ : 0 ≤ L := by linarith
  have hnorm : D ^ p ≤ (D - 1 / 2) ^ p + 2 * (1 / 8 : ℝ) ^ p +
      C ^ p * D ^ 2 * (α * D) ^ p / n := by
    refine le_of_mul_le_mul_left (h.trans_eq ?_) hs
    rw [← hLa, ← hea, Real.mul_rpow hL₀ ha₀.le, Real.mul_rpow he.le had.le]
    ring
  have herr : (1 / 4 : ℝ) ^ p * n ≤ C ^ p * D ^ 2 * (α * D) ^ p := by
    apply (le_div_iff₀ hn₀).mp
    exact le_of_add_le_add_left ((power_gap hD₁ (by linarith : 1 ≤ p)).trans hnorm)
  have hDp : D ^ 2 ≤ D ^ p := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hD₁ hp
  have hnK : (n : ℝ) ≤ K ^ p := by
    calc
      (n : ℝ) = (4 : ℝ) ^ p * ((1 / 4 : ℝ) ^ p * n) := by
        rw [← mul_assoc, ← Real.mul_rpow (show (0 : ℝ) ≤ 4 by norm_num)
          (show 0 ≤ (1 / 4 : ℝ) by norm_num), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
          Real.one_rpow, one_mul]
      _ ≤ (4 : ℝ) ^ p * (C ^ p * D ^ 2 * (α * D) ^ p) :=
        mul_le_mul_of_nonneg_left herr (by positivity)
      _ ≤ (4 : ℝ) ^ p * (C ^ p * D ^ p * (α * D) ^ p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hDp (by positivity)) (by positivity)) (by positivity)
      _ = K ^ p := by
        dsimp [K]
        rw [Real.mul_rpow (show (0 : ℝ) ≤ 4 by norm_num) (mul_pos (mul_pos hC₀ hD₀) had).le,
          Real.mul_rpow (mul_pos hC₀ hD₀).le had.le, Real.mul_rpow hC₀.le hD₀.le]
  have hfinal := Real.log_le_log hn₀ hnK
  rw [Real.log_rpow (lt_trans zero_lt_one hK) p] at hfinal
  rw [inv_mul_eq_div, div_le_iff₀ hlog]
  exact hfinal

end GridJump
