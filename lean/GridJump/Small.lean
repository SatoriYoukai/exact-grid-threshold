import GridJump.SmallCore
import GridJump.Finite
import GridJump.Geometry

/-!
Small grids, including the boundary case of diameter exactly α.
For D = 4 times the number of vertices, the two squared distances are D and D+8.
-/
noncomputable section
namespace GridJump

private theorem small_parameters (A D : ℝ) (ha : 2 ≤ A) (hd : 4 ≤ D) :
    ∃ c s : ℝ, 1 ≤ c ∧ c < A ∧ 0 < s ∧ s ≤ D ∧ s * A ^ 2 = D + 8 ∧ s * c ^ 2 = D := by
  have ha0 : 0 < A := by linarith
  have hd0 : 0 < D := by linarith
  let s := (D + 8) / A ^ 2
  have hs : 0 < s := by unfold s; positivity
  have hsA : s * A ^ 2 = D + 8 := div_mul_cancel₀ _ (by positivity)
  have hsD : s ≤ D := by
    have h : 4 ≤ A ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h hs.le]
  refine ⟨Real.sqrt (D / s), s, ?_, ?_, hs, hsD, hsA, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [one_pow, le_div_iff₀ hs, one_mul]
    exact hsD
  · rw [Real.sqrt_lt' ha0, div_lt_iff₀ hs, mul_comm _ s, hsA]
    linarith
  · rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hs.ne']

private theorem small_pair {A D c s d : ℝ} (hd : 4 ≤ D) (hs : 0 < s)
    (hsD : s ≤ D) (hsA : s * A ^ 2 = D + 8) (hsc : s * c ^ 2 = D)
    (hdis : d = 1 ∨ 2 ≤ d) (hmax : d ≤ A) :
    s * d ^ 2 ≤ D + 4 - 4 * (if d ≤ 1 then 1 else -1) ∧
    D + 4 - 4 * (if d ≤ 1 then 1 else -1) ≤ s * (c * d) ^ 2 := by
  rw [mul_pow, ← mul_assoc s, hsc]
  rcases hdis with rfl | h
  · norm_num
    linarith
  · rw [if_neg (by linarith : ¬ d ≤ 1)]
    constructor
    · have hsq : d ^ 2 ≤ A ^ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hsq hs.le]
    · have hsq : 4 ≤ d ^ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ D)]

/-- A strict Hilbert-space witness for every grid of diameter at most α. -/
theorem small_witness {α m n : ℕ} (ha : 2 ≤ α) (hm : 0 < m) (_hn : 0 < n)
    (h : m ≤ α + 1) : ∃ c ∈ distortions m n 2, c < (α : ℝ) := by
  let t : Grid m n → Grid m n → ℝ := fun i j => if gd i j ≤ 1 then 1 else -1
  have ht (i j : Grid m n) : t i j ^ 2 = 1 := by
    unfold t
    split <;> norm_num
  have hdiag (i : Grid m n) : t i i = 1 := by simp [t]
  have hsym (i j : Grid m n) : t i j = t j i := by
    unfold t
    rw [gd_comm i j]
  let f : Grid m n → SeqLp 2 := fun x => finite_coord le_rfl (Small.vertex t x)
  let D := 4 * (Fintype.card (Grid m n) : ℝ)
  have hD : 4 ≤ D := by
    have hc : 1 ≤ Fintype.card (Grid m n) :=
      Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
    have hc' : (1 : ℝ) ≤ Fintype.card (Grid m n) := by exact_mod_cast hc
    unfold D
    linarith
  obtain ⟨c, s, hc, hca, hs, hsD, hsA, hsc⟩ :=
    small_parameters α D (by exact_mod_cast ha) hD
  refine ⟨c, ⟨hc, f, s, ?_, hs, ?_⟩, hca⟩
  · intro x y hf
    by_contra hne
    have he : Small.vertex t x = Small.vertex t y :=
      finite_coord_injective (p := 2) le_rfl hf
    have he' := congrFun he (x,x)
    norm_num [Small.vertex, Small.delta, hdiag, hne] at he'
  · intro x y
    rw [Real.rpow_two, Real.rpow_two]
    by_cases hxy : x = y
    · subst y
      simp [cost]
    · have hdis : gd x y = 1 ∨ 2 ≤ gd x y := by
        by_cases hu : gd x y = 1
        · exact Or.inl hu
        · exact Or.inr (two_le_gd hxy hu)
      have hmax : gd x y ≤ (α : ℝ) := by
        apply (gd_le x y).trans
        exact_mod_cast (show m - 1 ≤ α by omega)
      unfold f
      rw [cost_finite_coord, Small.distance_sq t ht hdiag hsym hxy]
      exact small_pair hD hs hsD hsA hsc hdis hmax

end GridJump
