import GridJump.Basic

/-! The coordinate description of the grid distance and its behavior under inclusion. -/

namespace GridJump

variable {m n : ℕ}

theorem gd_nonneg (x y : Grid m n) : 0 ≤ gd x y := by
  unfold gd
  exact Nat.cast_nonneg _

@[simp] theorem gd_self (x : Grid m n) : gd x x = 0 := by
  have h : Finset.univ.sup (fun i : Fin n => Nat.dist (x i).val (x i).val) = 0 :=
    le_antisymm (Finset.sup_le (fun i _ => by simp)) (Nat.zero_le _)
  rw [gd, h, Nat.cast_zero]

theorem coord_le_gd (x y : Grid m n) (i : Fin n) :
    (Nat.dist (x i).val (y i).val : ℝ) ≤ gd x y := by
  have h : Nat.dist (x i).val (y i).val ≤
      Finset.univ.sup (fun j : Fin n => Nat.dist (x j).val (y j).val) :=
    Finset.le_sup (f := fun j : Fin n => Nat.dist (x j).val (y j).val) (Finset.mem_univ i)
  unfold gd
  exact_mod_cast h

theorem gd_eq_zero_iff {x y : Grid m n} : gd x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    apply Fin.ext
    apply Nat.eq_of_dist_eq_zero
    have hi := coord_le_gd x y i
    rw [h] at hi
    have hz : (Nat.dist (x i).val (y i).val : ℝ) = 0 :=
      le_antisymm hi (Nat.cast_nonneg _)
    exact_mod_cast hz
  · rintro rfl
    exact gd_self x

theorem gd_comm (x y : Grid m n) : gd x y = gd y x := by
  have h : Finset.univ.sup (fun i : Fin n => Nat.dist (x i).val (y i).val) =
      Finset.univ.sup (fun i : Fin n => Nat.dist (y i).val (x i).val) :=
    Finset.sup_congr rfl (fun i _ => Nat.dist_comm _ _)
  simp only [gd, h]

theorem one_le_gd {x y : Grid m n} (h : x ≠ y) : 1 ≤ gd x y := by
  let d := Finset.univ.sup (fun i : Fin n => Nat.dist (x i).val (y i).val)
  have hd : d ≠ 0 := by
    intro hz
    apply h
    apply gd_eq_zero_iff.mp
    change (d : ℝ) = 0
    simp [hz]
  have hl : 1 ≤ d := by omega
  change 1 ≤ (d : ℝ)
  exact_mod_cast hl

theorem two_le_gd {x y : Grid m n} (h : x ≠ y) (h' : gd x y ≠ 1) :
    2 ≤ gd x y := by
  let d := Finset.univ.sup (fun i : Fin n => Nat.dist (x i).val (y i).val)
  have h₁ : 1 ≤ d := by
    have hl := one_le_gd h
    change 1 ≤ (d : ℝ) at hl
    exact_mod_cast hl
  have hd : d ≠ 1 := by
    intro he
    apply h'
    change (d : ℝ) = 1
    simp [he]
  have hl : 2 ≤ d := by omega
  change 2 ≤ (d : ℝ)
  exact_mod_cast hl

theorem gd_le (x y : Grid m n) : gd x y ≤ ((m - 1 : ℕ) : ℝ) := by
  have h : Finset.univ.sup (fun i : Fin n => Nat.dist (x i).val (y i).val) ≤ m - 1 := by
    apply Finset.sup_le
    intro i _
    have hx := (x i).isLt
    have hy := (y i).isLt
    unfold Nat.dist
    omega
  unfold gd
  exact_mod_cast h

theorem gd_le_of_coord_le {x y : Grid m n} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i : Fin n, (Nat.dist (x i).val (y i).val : ℝ) ≤ r) : gd x y ≤ r := by
  by_cases hs : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ hs
      (fun j : Fin n => Nat.dist (x j).val (y j).val)
    simpa only [gd, hi] using h i
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    simpa [gd, he] using hr

theorem exists_coord_eq_gd (hn : 0 < n) (x y : Grid m n) :
    ∃ i : Fin n, (Nat.dist (x i).val (y i).val : ℝ) = gd x y := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ hs
    (fun j : Fin n => Nat.dist (x j).val (y j).val)
  exact ⟨i, by simp only [gd, hi]⟩

private theorem cast_dist_eq_abs (a b : ℕ) :
    (Nat.dist a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  rcases le_total a b with hab | hba
  · have h : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    rw [Nat.dist_eq_sub_of_le hab, Nat.cast_sub hab, abs_sub_comm]
    exact (abs_of_nonneg (sub_nonneg.mpr h)).symm
  · have h : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    rw [Nat.dist_eq_sub_of_le_right hba, Nat.cast_sub hba]
    exact (abs_of_nonneg (sub_nonneg.mpr h)).symm

theorem abs_coord_le_gd (x y : Grid m n) (i : Fin n) :
    |((x i).val : ℝ) - ((y i).val : ℝ)| ≤ gd x y := by
  simpa only [cast_dist_eq_abs] using coord_le_gd x y i

theorem exists_abs_coord_eq_gd (hn : 0 < n) (x y : Grid m n) :
    ∃ i : Fin n, |((x i).val : ℝ) - ((y i).val : ℝ)| = gd x y := by
  simpa only [cast_dist_eq_abs] using exists_coord_eq_gd hn x y

/-- The initial segment in every coordinate preserves the grid distance. -/
theorem subgrid {D m n : ℕ} (h : D < m) :
    ∃ e : Grid (D + 1) n → Grid m n, ∀ x y, gd (e x) (e y) = gd x y := by
  refine ⟨fun x i => ⟨(x i).val, lt_of_lt_of_le (x i).isLt (Nat.succ_le_of_lt h)⟩, ?_⟩
  intro x y
  rfl

end GridJump
