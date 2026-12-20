import GridJump.Scalar
import GridJump.MixEnd
import GridJump.TrialDist
import GridJump.Lift
import GridJump.LogBound
import GridJump.Canonical

/-! Lower bound on every feasible exponent and passage to the infimum. -/
noncomputable section
namespace GridJump

variable {α m n : ℕ}

/-- Strict inequality for the infimum yields an actual map with strictly
smaller distortion. The infimum itself need not be realized. -/
private lemma witness_of_feasible (hm : 0 < m) (hn : 0 < n) {p : ℝ}
    (hp : p ∈ feasible α m n) :
    ∃ c ∈ distortions m n p, c < (α : ℝ) := by
  by_contra! h
  exact hp.2.not_ge (le_csInf (distortions_nonempty hm hn hp.1) h)

/-- Apply the scalar comparison on a subgrid of diameter D. -/
private lemma grid_estimate {D : ℕ} [NeZero D] [NeZero n] (hD : D < m)
    {p c s L ε C : ℝ} (hp : 2 ≤ p) (hc : 1 ≤ c) (hca : c < (α : ℝ))
    (hL : 1 < L) (he : 0 < ε) (hC : 1 ≤ C)
    (h : ∀ f : Grid (D+1) n → ℝ,
      eng (long D n) p f ≤ L ^ p * eng (short D n) p f + ε ^ p * ends (long D n) p f +
        C ^ p * ((D : ℝ) ^ 2 / n) * mass center p f)
    (F : Grid m n → SeqLp p) (hr : Realizes p c F s) :
    s * (D : ℝ) ^ p ≤ L ^ p * (s * (α : ℝ) ^ p) +
      ε ^ p * (2 * (s * ((α : ℝ) * D) ^ p)) +
      C ^ p * ((D : ℝ) ^ 2 / n) * (s * ((α : ℝ) * D) ^ p) := by
  obtain ⟨e, hd⟩ := subgrid (n := n) hD
  have hc₀ := zero_le_one.trans hc
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hs := hr.2.1.le
  have upper (x y : Grid (D+1) n) {r : ℝ} (hxy : c * gd x y ≤ r) :
      cost (F (e x)) (F (e y)) ≤ s * r ^ p := by
    refine (hr.2.2 (e x) (e y)).2.trans ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hc₀ (gd_nonneg x y)) hxy hp₀) hs
  have hL₀ := zero_lt_one.trans hL
  have hC₀ := zero_lt_one.trans_le hC
  refine lift_bound (long D n) (short D n) center hp
    (Real.rpow_nonneg hL₀.le p) (Real.rpow_nonneg he.le p)
    (show 0 ≤ C ^ p * ((D : ℝ)^2 / n) by positivity) h (fun x => F (e x)) (fun _ => 0)
    ?_ ?_ ?_
  · intro w
    have hlow := (hr.2.2 (e ((long D n).x w)) (e ((long D n).y w))).1
    rwa [hd, trial_long] at hlow
  · intro w
    exact upper _ _ ((mul_le_of_le_one_right hc₀ (trial_short w)).trans hca.le)
  · intro x
    apply upper
    refine mul_le_mul hca.le ?_ (gd_nonneg _ _) (Nat.cast_nonneg _)
    simpa using gd_le x (fun _ => 0)

/-- The constant depends only on α, even when p varies with the dimension. -/
theorem lower_bound (ha : 2 ≤ α) :
    ∃ b : ℝ, 0 < b ∧ ∀ m n : ℕ, α + 2 ≤ m → 0 < n →
      b * Real.log n ≤ pAlpha α m n := by
  let D := α + 1
  have hD : (D : ℝ) = α + (1 : ℝ) := by simp [D]
  have ha' : (2 : ℝ) ≤ α := by exact_mod_cast ha
  obtain ⟨L, ε, hL, he, hnum⟩ := log_bound ha' hD
  obtain ⟨C, hC, hscalar⟩ := scalar_bound hL he
  obtain ⟨b, hb, hlog⟩ := hnum C hC
  refine ⟨b, hb, ?_⟩
  intro m n hm hn
  have hm₀ : 0 < m := by omega
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero D := ⟨by unfold D; omega⟩
  apply le_csInf (feasible_nonempty ha hm₀ hn)
  intro p hp
  obtain ⟨c, ⟨hc, F, s, hr⟩, hca⟩ := witness_of_feasible hm₀ hn hp
  have h := hscalar (long D n) (short D n) center ((D : ℝ)^2 / n)
    (by positivity) (trial_marg D n) (trial_mixing D n) p hp.1
  exact hlog n p s hn hp.1 hr.2.1
    (grid_estimate (D := D) hm hp.1 hc hca hL he hC h F hr)

end GridJump
