import GridJump.Finite
import GridJump.Geometry

/-! The coordinate embedding supplies witnesses for both infima. -/
noncomputable section
open scoped BigOperators
namespace GridJump

private def coords {m n : ℕ} (x : Grid m n) (i : Fin n) : ℝ := (x i).val

private theorem coords_injective {m n : ℕ} :
    Function.Injective (coords (m := m) (n := n)) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi : ((x i).val : ℝ) = ((y i).val : ℝ) := congrFun h i
  exact_mod_cast hi

/-- Each coordinate is dominated by the maximum and one coordinate attains it. -/
theorem canonical_mem {m n : ℕ} (_hm : 0 < m) (hn : 0 < n)
    {p c : ℝ} (hp : 2 ≤ p) (hc : 1 ≤ c) (hnc : (n : ℝ) ≤ c ^ p) :
    c ∈ distortions m n p := by
  refine ⟨hc, fun x => finite_coord hp (coords x), 1, ?_, zero_lt_one, ?_⟩
  · exact (finite_coord_injective hp).comp coords_injective
  intro x y
  rw [cost_finite_coord, one_mul, one_mul]
  constructor
  · obtain ⟨i, hi⟩ := exists_abs_coord_eq_gd hn x y
    rw [← hi]
    exact Finset.single_le_sum
      (f := fun j => |coords x j - coords y j| ^ p)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)
  · rw [Real.mul_rpow (by linarith : 0 ≤ c) (gd_nonneg x y)]
    calc
      _ ≤ ∑ _i : Fin n, gd x y ^ p :=
        Finset.sum_le_sum fun i _ =>
          Real.rpow_le_rpow (abs_nonneg _) (abs_coord_le_gd x y i) (by linarith)
      _ = (n : ℝ) * gd x y ^ p := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hnc (Real.rpow_nonneg (gd_nonneg x y) p)

theorem distortions_nonempty {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {p : ℝ} (hp : 2 ≤ p) : (distortions m n p).Nonempty := by
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨n, canonical_mem hm hn hp h1 ?_⟩
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith : (1 : ℝ) ≤ p)

theorem feasible_nonempty {α m n : ℕ} (ha : 2 ≤ α) (hm : 0 < m) (hn : 0 < n) :
    (feasible α m n).Nonempty := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (n : ℝ) (show (1 : ℝ) < 3 / 2 by norm_num)
  let p : ℝ := max 2 (k : ℝ)
  have hp : 2 ≤ p := le_max_left _ _
  have hn' : (n : ℝ) ≤ (3 / 2 : ℝ) ^ p := by
    refine hk.le.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)
  have hbd : BddBelow (distortions m n p) := ⟨1, fun _ h => h.1⟩
  have hcp : cp m n p ≤ 3 / 2 := csInf_le hbd (canonical_mem hm hn hp (by norm_num) hn')
  have ha' : (2 : ℝ) ≤ α := by exact_mod_cast ha
  exact ⟨p, hp, hcp.trans_lt (by linarith)⟩

end GridJump
