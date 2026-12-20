import GridJump.Experiment

/-! Matching marginals and a bilinear comparison for the two grid experiments. -/
noncomputable section
open scoped BigOperators
namespace GridJump

variable {D n : ℕ}

private lemma mix_expect_pair {A B : Type} [Fintype A] [Fintype B] (h : A × B → ℝ) :
    (𝔼 w, h w) = 𝔼 a, 𝔼 b, h (a,b) :=
  Finset.expect_product Finset.univ Finset.univ h

private lemma mix_expect_two (h : Fin 2 → ℝ) :
    (𝔼 a, h a) = (h 0 + h 1) / 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, Fintype.card_fin]
  norm_num

private lemma trial_average (h : Trial D n → ℝ) :
    (𝔼 w, h w) = 𝔼 i, 𝔼 e, 𝔼 b, 𝔼 c,
      (h (i,e,b,c,0) + h (i,e,b,c,1)) / 2 := by
  simp only [Trial, mix_expect_pair, mix_expect_two]

theorem trial_marg (D n : ℕ) [NeZero D] [NeZero n] :
    marg (long D n) (short D n) := by
  intro f
  unfold avg
  rw [trial_average, trial_average]
  apply Finset.expect_congr rfl
  intro i _
  apply Finset.expect_congr rfl
  intro e _
  apply Finset.expect_congr rfl
  intro b _
  apply Finset.expect_congr rfl
  intro c _
  simp only [long, short, show (1 : Fin 2) - 0 = 1 by decide,
    show (1 : Fin 2) - 1 = 0 by decide]
  ring

/-- Averaging over the common endpoint bit produces a product of differences.
The two remaining bit strings are independent. -/
theorem trial_corr (f g : Grid (D+1) n → ℝ) :
    2 * (avg (short D n) (fun x y => f x * g y) -
         avg (long D n) (fun x y => f x * g y)) =
      𝔼 i : Fin n, 𝔼 e : Grid D n, delta f i e * delta g i e := by
  unfold avg
  rw [trial_average, trial_average]
  simp only [← Finset.expect_sub_distrib, Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro i _
  apply Finset.expect_congr rfl
  intro e _
  unfold delta
  rw [Fintype.expect_mul_expect]
  apply Finset.expect_congr rfl
  intro b _
  apply Finset.expect_congr rfl
  intro c _
  simp only [long, short, show (1 : Fin 2) - 0 = 1 by decide,
    show (1 : Fin 2) - 1 = 0 by decide]
  ring

private lemma mix_abs_expect {A : Type} [Fintype A] {h u v : A → ℝ}
    (hle : ∀ a, 2 * |h a| ≤ u a + v a) :
    2 * |𝔼 a, h a| ≤ (𝔼 a, u a) + (𝔼 a, v a) := by
  refine (mul_le_mul_of_nonneg_left (Finset.abs_expect_le Finset.univ h)
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_expect, ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun a _ => hle a

private lemma mix_scalar (x y : ℝ) : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
  rw [abs_mul]
  linarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

theorem trial_mixing_of_bound (D n : ℕ) [NeZero D] [NeZero n]
    (bound : ∀ f : Grid (D+1) n → ℝ,
      (∑ i : Fin n, 𝔼 e : Grid D n, delta f i e ^ 2) ≤
        4 * (D : ℝ) ^ 2 * (𝔼 t : Center D n, f (center t) ^ 2)) :
    mixing (long D n) (short D n) center ((D : ℝ)^2 / n) := by
  intro f g
  have scaled (u : Grid (D+1) n → ℝ) :
      (𝔼 i : Fin n, 𝔼 e : Grid D n, delta u i e ^ 2) ≤
        4 * ((D : ℝ)^2 / n) * (𝔼 t : Center D n, u (center t) ^ 2) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    refine (div_le_div_of_nonneg_right (bound u) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)).trans ?_
    exact le_of_eq (by ring)
  have h : 2 * |𝔼 i : Fin n, 𝔼 e : Grid D n, delta f i e * delta g i e| ≤
      (𝔼 i : Fin n, 𝔼 e : Grid D n, delta f i e ^ 2) +
      (𝔼 i : Fin n, 𝔼 e : Grid D n, delta g i e ^ 2) := by
    apply mix_abs_expect
    intro i
    apply mix_abs_expect
    intro e
    exact mix_scalar _ _
  rw [← trial_corr f g, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  rw [abs_sub_comm]
  linarith only [h, scaled f, scaled g]

end GridJump
