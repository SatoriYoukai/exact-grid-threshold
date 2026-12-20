import GridJump.Large
import GridJump.Small
import GridJump.Upper
import GridJump.Distortion

/-! The unique threshold, in point-count and diameter conventions. -/
noncomputable section
namespace GridJump

variable {α m n : ℕ}

theorem small_exponent (ha : 2 ≤ α) (hm : 0 < m) (hn : 0 < n) (h : m ≤ α + 1) :
    pAlpha α m n = 2 := by
  obtain ⟨c, hc, hca⟩ := small_witness ha hm hn h
  have hd : BddBelow (distortions m n 2) := ⟨1, fun _ h => h.1⟩
  have hf : (2 : ℝ) ∈ feasible α m n :=
    ⟨le_rfl, (csInf_le hd hc).trans_lt hca⟩
  exact le_antisymm (csInf_le ⟨2, fun _ h => h.1⟩ hf)
    (le_csInf ⟨2, hf⟩ (fun _ h => h.1))

/-- The phase transition holds for all positive dimensions. -/
theorem grid_jump (ha : 2 ≤ α) :
    ∃ b : ℝ, 0 < b ∧ ∀ m n : ℕ, 0 < m → 0 < n →
      (m ≤ α + 1 → pAlpha α m n = 2) ∧
      (α + 2 ≤ m → max 2 (b * Real.log n) ≤ pAlpha α m n ∧
        pAlpha α m n ≤ max 2 (Real.log n / Real.log α)) := by
  obtain ⟨b, hb, h⟩ := lower_bound ha
  refine ⟨b, hb, ?_⟩
  intro m n hm hn
  exact ⟨small_exponent ha hm hn, fun hlarge =>
    ⟨max_le (le_csInf (feasible_nonempty ha hm hn) (fun _ hp => hp.1))
      (h m n hlarge hn), upper_bound ha hm hn⟩⟩

/-- The original question, allowing an arbitrary starting dimension. -/
def IsThreshold (α t : ℕ) : Prop :=
  0 < t ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ b : ℝ, 0 < b ∧
    ∀ m n : ℕ, 0 < m → n₀ ≤ n →
      (m < t → pAlpha α m n = 2) ∧ (t ≤ m → b * Real.log n ≤ pAlpha α m n)

private lemma large_log (n₀ : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ n : ℕ, n₀ ≤ n ∧ 0 < n ∧ 2 < b * Real.log n := by
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (2 / b))
  have h : Real.exp (2 / b) < ((n₀ + k : ℕ) : ℝ) :=
    hk.trans_le (by exact_mod_cast Nat.le_add_left k n₀)
  have hn := (Real.exp_pos _).trans h
  exact ⟨n₀ + k, Nat.le_add_right _ _, by exact_mod_cast hn,
    (div_lt_iff₀' hb).mp ((Real.lt_log_iff_exp_lt hn).mpr h)⟩

/-- Equality here rules out every other proposed integer threshold. -/
theorem threshold_iff (ha : 2 ≤ α) (t : ℕ) : IsThreshold α t ↔ t = α + 2 := by
  obtain ⟨b, hb, h⟩ := lower_bound ha
  constructor
  · rintro ⟨_, n₀, _, c, hc, h'⟩
    apply le_antisymm
    · by_contra! ht
      obtain ⟨n, hn, hn', hlarge⟩ := large_log n₀ hb
      have hsmall := (h' (α + 2) n (by omega) hn).1 ht
      exact hlarge.not_ge ((h _ n le_rfl hn').trans_eq hsmall)
    · by_contra! ht
      obtain ⟨n, hn, hn', hlarge⟩ := large_log n₀ hc
      have hlow := (h' (α + 1) n (by omega) hn).2 (by omega)
      exact hlarge.not_ge (hlow.trans_eq (small_exponent ha (by omega) hn' le_rfl))
  · rintro rfl
    exact ⟨by omega, 1, zero_lt_one, b, hb, fun m n hm hn =>
      ⟨fun ht => small_exponent ha hm hn (by omega), fun ht => h m n ht hn⟩⟩

/-- Counting diameter instead of points per axis subtracts exactly one. -/
theorem diameter_threshold_iff (ha : 2 ≤ α) (d : ℕ) :
    IsThreshold α (d + 1) ↔ d = α + 1 := by
  rw [threshold_iff ha]
  omega

theorem suggested_threshold_fails (ha : 2 ≤ α) :
    ¬IsThreshold α α ∧ ¬IsThreshold α (α + 1) := by
  rw [threshold_iff ha, diameter_threshold_iff ha]
  omega

end GridJump
