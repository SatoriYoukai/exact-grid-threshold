import GridJump.Bins

/-! A bound on the price correction in a pair of nearby bins. -/

noncomputable section

namespace GridJump

theorem price_bound {δ : ℝ} (b : Bins δ) (p : ℝ) (hp : 2 ≤ p)
    (i j : b.I) (h : j ∈ b.near i) :
    |price b p i j - (|b.rep i| ^ p + |b.rep j| ^ p)| ≤
        (4 * b.K) ^ p * |b.rep i| ^ p ∧
    |price b p i j - (|b.rep i| ^ p + |b.rep j| ^ p)| ≤
        (4 * b.K) ^ p * |b.rep j| ^ p := by
  classical
  rw [price, if_pos h]
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hp₁ : 1 ≤ p := by linarith only [hp]
  have hK : 0 ≤ b.K := le_trans zero_le_one b.K_ge
  have hdiff : |b.rep i - b.rep j| ^ p ≤ (|b.rep i| + |b.rep j|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hp₀
  have hsum : |b.rep i| ^ p + |b.rep j| ^ p ≤ (|b.rep i| + |b.rep j|) ^ p :=
    Real.add_rpow_le_rpow_add (abs_nonneg _) (abs_nonneg _) hp₁
  have hdiff₀ : 0 ≤ |b.rep i - b.rep j| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  have hsum₀ : 0 ≤ |b.rep i| ^ p + |b.rep j| ^ p :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hcorr : abs (|b.rep i - b.rep j| ^ p - (|b.rep i| ^ p + |b.rep j| ^ p)) ≤
      (|b.rep i| + |b.rep j|) ^ p := by
    exact abs_le.mpr ⟨by linarith only [hdiff₀, hsum], by linarith only [hsum₀, hdiff]⟩
  have hscale (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ b.K * x) :
      (x + y) ^ p ≤ (4 * b.K) ^ p * x ^ p := by
    have hxK : x ≤ b.K * x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right b.K_ge hx
    have hxK₀ : 0 ≤ b.K * x := mul_nonneg hK hx
    have hfourK : 0 ≤ 4 * b.K := mul_nonneg (by norm_num) hK
    rw [← Real.mul_rpow hfourK hx]
    refine Real.rpow_le_rpow (add_nonneg hx hy) ?_ hp₀
    linarith only [hxK, hxK₀, hxy]
  constructor
  · exact hcorr.trans
      (hscale _ _ (abs_nonneg _) (abs_nonneg _) (b.close j i ((b.symm i j).mp h)))
  · apply hcorr.trans
    rw [add_comm]
    exact hscale _ _ (abs_nonneg _) (abs_nonneg _) (b.close i j h)

end GridJump
