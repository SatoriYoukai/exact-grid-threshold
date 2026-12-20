import GridJump.Bins

/-! Uniform two-sided comparison of the scalar cost with its discretization. -/
noncomputable section
namespace GridJump

private lemma max_pow_le_pair (u v p : ℝ) :
    (max |u| |v|) ^ p ≤ |u| ^ p + |v| ^ p := by
  rcases le_total |u| |v| with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)

private lemma far_pair_bounds {u v t : ℝ} (h : min |u| |v| ≤ t) :
    |u - v| ≤ max |u| |v| + t ∧ |u| + |v| ≤ |u - v| + 2 * t := by
  have hsum : |u - v| ≤ |u| + |v| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le u 0 v
  rcases le_total |u| |v| with huv | hvu
  · rw [min_eq_left huv] at h
    rw [max_eq_right huv]
    have hv : |v| ≤ |u - v| + |u| := by
      simpa only [sub_zero, abs_sub_comm v u] using abs_sub_le v u 0
    constructor <;> linarith only [hsum, hv, h]
  · rw [min_eq_right hvu] at h
    rw [max_eq_left hvu]
    have hu : |u| ≤ |u - v| + |v| := by
      simpa only [sub_zero] using abs_sub_le u v 0
    constructor <;> linarith only [hsum, hu, h]

private lemma round_pair_bounds {x y u v t : ℝ}
    (hx : |x - u| ≤ t) (hy : |y - v| ≤ t) :
    |x - y| ≤ |u - v| + 2 * t ∧ |u - v| ≤ |x - y| + 2 * t := by
  have hu : |u - x| ≤ t := by rwa [abs_sub_comm]
  have hv : |v - y| ≤ t := by rwa [abs_sub_comm]
  constructor
  · linarith only [hx, hv, abs_sub_le x u y, abs_sub_le u v y]
  · linarith only [hu, hy, abs_sub_le u x v, abs_sub_le x y v]

/- The bounding values r and s coincide on nearby bins. On distant bins the smaller
   representative is negligible, so the max and sum are both adequate. -/
private lemma bill_bounds {δ : ℝ} (hd : 0 < δ) (b : Bins δ) {p : ℝ}
    (hp : 1 ≤ p) (x y : ℝ) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r ^ p ≤ bill b p x y ∧ bill b p x y ≤ s ^ p ∧
      |x - y| ≤ r + 4 * δ * max |x| |y| ∧ s ≤ |x - y| + 4 * δ * max |x| |y| := by
  classical
  let u := b.rep (b.key x)
  let v := b.rep (b.key y)
  let M := max |x| |y|
  have hM : 0 ≤ M := (abs_nonneg x).trans (le_max_left _ _)
  have ht := mul_nonneg hd.le hM
  have hx : |x - u| ≤ δ * M :=
    (b.err x).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le)
  have hy : |y - v| ≤ δ * M :=
    (b.err y).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le)
  obtain ⟨h₁, h₂⟩ := round_pair_bounds hx hy
  by_cases h : b.key y ∈ b.near (b.key x)
  · simp only [bill, price, if_pos h]
    refine ⟨|u - v|, |u - v|, abs_nonneg _, abs_nonneg _, le_rfl, le_rfl, ?_, ?_⟩
    · change |x - y| ≤ |u - v| + 4 * δ * M
      linarith only [h₁, ht]
    · change |u - v| ≤ |x - y| + 4 * δ * M
      linarith only [h₂, ht]
  · simp only [bill, price, if_neg h]
    have hmax : max |u| |v| ≤ M := max_le_max (b.below x) (b.below y)
    have hsmall : min |u| |v| ≤ δ * M :=
      (b.far _ _ h).trans (mul_le_mul_of_nonneg_left hmax hd.le)
    obtain ⟨h₃, h₄⟩ := far_pair_bounds hsmall
    refine ⟨max |u| |v|, |u| + |v|, (abs_nonneg u).trans (le_max_left _ _),
      add_nonneg (abs_nonneg _) (abs_nonneg _), max_pow_le_pair u v p,
      Real.add_rpow_le_rpow_add (abs_nonneg u) (abs_nonneg v) hp, ?_, ?_⟩
    · change |x - y| ≤ max |u| |v| + 4 * δ * M
      linarith only [h₁, h₃, ht]
    · change |u| + |v| ≤ |x - y| + 4 * δ * M
      linarith only [h₂, h₄]

private lemma absorb_rounding {L ε δ p a b : ℝ}
    (hL : 1 < L) (he : 0 < ε) (hp : 0 ≤ p)
    (hd : 4 * L * δ ≤ (L - 1) * ε) (x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b + 4 * δ * max |x| |y|) :
    a ^ p ≤ L ^ p * b ^ p + ε ^ p * (|x| ^ p + |y| ^ p) := by
  have hL₀ : 0 ≤ L := by linarith only [hL]
  have hM : 0 ≤ max |x| |y| := (abs_nonneg x).trans (le_max_left _ _)
  by_cases h : a ≤ L * b
  · have hpow := Real.rpow_le_rpow ha h hp
    rw [Real.mul_rpow hL₀ hb] at hpow
    exact hpow.trans (le_add_of_nonneg_right (by positivity))
  · have hsmall : a ≤ ε * max |x| |y| := by
      refine le_of_mul_le_mul_left ?_ (sub_pos.mpr hL)
      linarith only [mul_le_mul_of_nonneg_left hab hL₀,
        mul_le_mul_of_nonneg_right hd hM, lt_of_not_ge h]
    have hpow := Real.rpow_le_rpow ha hsmall hp
    rw [Real.mul_rpow he.le hM] at hpow
    exact hpow.trans ((mul_le_mul_of_nonneg_left (max_pow_le_pair x y p)
      (Real.rpow_nonneg he.le p)).trans (le_add_of_nonneg_left (by positivity)))

/-- The mesh is chosen once for all real exponents and all admissible bins. -/
theorem bill_approx {L ε : ℝ} (hL : 1 < L) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (b : Bins δ) (p : ℝ), 2 ≤ p → ∀ x y : ℝ,
      (|x - y| ^ p ≤ L ^ p * bill b p x y + ε ^ p * (|x| ^ p + |y| ^ p)) ∧
      (bill b p x y ≤ L ^ p * |x - y| ^ p + ε ^ p * (|x| ^ p + |y| ^ p)) := by
  have hL₀ : 0 < L := by linarith only [hL]
  have hden : 0 < 4 * L := by positivity
  let δ := min 1 ((L - 1) * ε / (4 * L))
  have hd : 0 < δ := lt_min zero_lt_one (div_pos (mul_pos (sub_pos.mpr hL) he) hden)
  have hmesh : 4 * L * δ ≤ (L - 1) * ε := by
    rw [mul_comm (4 * L)]
    exact (le_div_iff₀ hden).mp (min_le_right _ _)
  refine ⟨δ, hd, min_le_left _ _, ?_⟩
  intro b p hp x y
  obtain ⟨r, s, hr, hs, hrp, hsp, h₁, h₂⟩ :=
    bill_bounds hd b (p := p) (by linarith only [hp]) x y
  have hp₀ : 0 ≤ p := by linarith only [hp]
  constructor
  · exact (absorb_rounding hL he hp₀ hmesh x y (abs_nonneg _) hr h₁).trans
      (add_le_add (mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg hL₀.le p)) le_rfl)
  · exact hsp.trans (absorb_rounding hL he hp₀ hmesh x y hs (abs_nonneg _) h₂)

end GridJump
