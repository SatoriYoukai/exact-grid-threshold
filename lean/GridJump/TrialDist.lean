import GridJump.Geometry
import GridJump.Experiment

/-! Grid distances for the short and long sampled pairs. -/

namespace GridJump

theorem trial_short {D n : ℕ} (w : Trial D n) :
    gd ((short D n).x w) ((short D n).y w) ≤ 1 := by
  rcases w with ⟨i, e, b, c, a⟩
  change gd (side i e b a) (side i e c a) ≤ 1
  apply gd_le_of_coord_le (by norm_num)
  intro j
  by_cases hj : j = i
  · subst j
    simp [side]
  · have h : Nat.dist (side i e b a j).val (side i e c a j).val ≤ 1 := by
      simp only [side, Function.update_of_ne hj]
      change Nat.dist ((e j).val + (b j).val) ((e j).val + (c j).val) ≤ 1
      rw [Nat.dist_add_add_left]
      have hb := (b j).isLt
      have hc := (c j).isLt
      unfold Nat.dist
      omega
    exact_mod_cast h

theorem trial_long {D n : ℕ} (w : Trial D n) :
    gd ((long D n).x w) ((long D n).y w) = (D : ℝ) := by
  rcases w with ⟨i, e, b, c, a⟩
  change gd (side i e b a) (side i e c (1 - a)) = (D : ℝ)
  apply le_antisymm
  · simpa using gd_le (side i e b a) (side i e c (1 - a))
  · have ha : a.val = 0 ∨ a.val = 1 := by
      have h := a.isLt
      omega
    have hone : (1 : Fin 2) ≠ 0 := by decide
    have hi : Nat.dist (side i e b a i).val (side i e c (1 - a) i).val = D := by
      rcases ha with h0 | h1
      · have h : a = 0 := Fin.ext h0
        simp [side, h, hone, Nat.dist_zero_left]
      · have h : a = 1 := Fin.ext h1
        simp [side, h, hone, Nat.dist_zero_right]
    simpa only [hi] using coord_le_gd (side i e b a) (side i e c (1 - a)) i

end GridJump
