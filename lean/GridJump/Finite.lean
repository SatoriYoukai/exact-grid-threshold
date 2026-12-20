import GridJump.Basic

/-! Zero extension of arbitrary finite coordinate families to the sequence space. -/
noncomputable section
open scoped BigOperators
namespace GridJump

private def slot (X : Type) [Fintype X] (i : X) : ℕ := (Fintype.equivFin X i).val

variable {X : Type} [Fintype X] {p : ℝ}

private theorem slot_inj : Function.Injective (slot X) :=
  fun _ _ h => (Fintype.equivFin X).injective (Fin.ext h)

private theorem off_slots (f : X → ℝ) (j : ℕ) (hj : j ∉ Finset.univ.image (slot X)) :
    Function.extend (slot X) f (fun _ => 0) j = 0 := by
  apply Function.extend_apply'
  rintro ⟨i, rfl⟩
  exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- Enumerate the coordinates and pad with zeros. -/
def finite_coord (hp : 2 ≤ p) (f : X → ℝ) : SeqLp p :=
  ⟨Function.extend (slot X) f (fun _ => 0), by
    refine summable_of_ne_finset_zero (s := Finset.univ.image (slot X)) ?_
    intro j hj
    rw [off_slots f j hj, abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]⟩

private theorem at_slot (hp : 2 ≤ p) (f : X → ℝ) (i : X) :
    (finite_coord hp f).val (slot X i) = f i :=
  slot_inj.extend_apply f (fun _ => 0) i

theorem finite_coord_injective (hp : 2 ≤ p) :
    Function.Injective (finite_coord (X := X) hp) := by
  intro f g h
  funext i
  rw [← at_slot hp f i, ← at_slot hp g i, h]

theorem cost_finite_coord (hp : 2 ≤ p) (f g : X → ℝ) :
    cost (finite_coord hp f) (finite_coord hp g) = ∑ i, |f i - g i| ^ p := by
  unfold cost
  refine (tsum_eq_sum (s := Finset.univ.image (slot X)) ?_).trans ?_
  · intro j hj
    simp only [finite_coord, off_slots f j hj, off_slots g j hj, sub_self, abs_zero,
      Real.zero_rpow (by linarith : p ≠ 0)]
  · rw [Finset.sum_image (slot_inj (X := X)).injOn]
    simp only [at_slot]

end GridJump
