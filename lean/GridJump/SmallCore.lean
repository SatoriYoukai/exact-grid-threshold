import GridJump.Basic

/-!
A two-distance realization of a finite graph by signed incidence coordinates.
Both orientations of every pair occur, and the diagonal has positive sign.
-/
noncomputable section

namespace GridJump.Small

variable {X : Type} [Fintype X] [DecidableEq X]

def delta (x i : X) : ℝ := if i = x then 1 else 0

def vertex (t : X → X → ℝ) (x : X) (e : X × X) : ℝ :=
  delta x e.1 + t e.1 e.2 * delta x e.2

private def diff (x y i : X) : ℝ := delta x i - delta y i

private theorem test_diff (x y : X) (v : X → ℝ) :
    ∑ i, diff x y i * v i = v x - v y := by
  simp [diff, delta, sub_mul, ite_mul, Finset.sum_sub_distrib]

private theorem norm_diff {x y : X} (hne : x ≠ y) :
    ∑ i, diff x y i ^ 2 = 2 := by
  simp only [sq]
  rw [test_diff x y (diff x y)]
  norm_num [diff, delta, hne, Ne.symm hne]

private theorem signed_product (x y : X) (t : X → X → ℝ) :
    ∑ i, ∑ j, diff x y i * (diff x y j * t i j) =
    t x x - t x y - (t y x - t y y) := by
  have row (i : X) : ∑ j, diff x y i * (diff x y j * t i j) =
      diff x y i * (t i x - t i y) := by
    rw [← Finset.mul_sum, test_diff x y (t i)]
  simp_rw [row]
  exact test_diff x y (fun i => t i x - t i y)

private theorem expand (a b r : ℝ) (hr : r ^ 2 = 1) :
    (a + r * b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * (b * r)) := by
  rw [add_sq, mul_pow, hr]
  ring

theorem distance_sq (t : X → X → ℝ) (ht : ∀ i j, t i j ^ 2 = 1)
    (hd : ∀ i, t i i = 1) (hs : ∀ i j, t i j = t j i)
    {x y : X} (hne : x ≠ y) :
    ∑ e, |vertex t x e - vertex t y e| ^ (2 : ℝ) =
      4 * (Fintype.card X : ℝ) + 4 - 4 * t x y := by
  have pair (i j : X) :
      |vertex t x (i,j) - vertex t y (i,j)| ^ (2 : ℝ) =
        diff x y i ^ 2 + diff x y j ^ 2 + 2 * (diff x y i * (diff x y j * t i j)) := by
    rw [Real.rpow_two, sq_abs, ← expand _ _ _ (ht i j)]
    simp only [vertex, diff]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [pair, Finset.sum_add_distrib]
  have hrow : ∑ i : X, ∑ _j : X, diff x y i ^ 2 = (Fintype.card X : ℝ) * 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, norm_diff hne]
  have hcol : ∑ _i : X, ∑ j : X, diff x y j ^ 2 = (Fintype.card X : ℝ) * 2 := by
    simp only [norm_diff hne, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hrow, hcol]
  have hcross : (∑ i : X, ∑ j : X, 2 * (diff x y i * (diff x y j * t i j))) =
      2 * (t x x - t x y - (t y x - t y y)) := by
    rw [← signed_product x y t]
    simp only [Finset.mul_sum]
  rw [hcross, hd x, hd y, hs y x]
  ring

end GridJump.Small
