import GridJump.Canonical

/-! An upper bound from the coordinate inclusion, with strict distortion. -/
namespace GridJump

/-- Every exponent strictly above the right hand side works. Taking the infimum
does not require strict distortion to be realized at the endpoint. -/
theorem upper_bound {α m n : ℕ} (ha : 2 ≤ α) (hm : 0 < m) (hn : 0 < n) :
    pAlpha α m n ≤ max 2 (Real.log n / Real.log α) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro p hp
  obtain ⟨hp2, hlog⟩ := max_lt_iff.mp hp
  have hp0 : 0 < p := by linarith
  have ha2 : (2 : ℝ) ≤ α := by exact_mod_cast ha
  have ha1 : (1 : ℝ) < α := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let c := Real.exp (Real.log n / p)
  have hc : 1 ≤ c :=
    Real.one_le_exp_iff.mpr (div_nonneg (Real.log_nonneg hn1) hp0.le)
  have hca : c < α := by
    apply (Real.lt_log_iff_exp_lt (zero_lt_one.trans ha1)).mp
    rw [div_lt_iff₀ hp0, mul_comm]
    exact (div_lt_iff₀ (Real.log_pos ha1)).mp hlog
  have hpow : c ^ p = n := by
    unfold c
    rw [← Real.exp_mul, div_mul_cancel₀ _ hp0.ne', Real.exp_log (zero_lt_one.trans_le hn1)]
  have hd : BddBelow (distortions m n p) := ⟨1, fun _ h => h.1⟩
  have hcp : cp m n p ≤ c := csInf_le hd (canonical_mem hm hn hp2.le hc hpow.ge)
  have hf : BddBelow (feasible α m n) := ⟨2, fun _ h => h.1⟩
  exact csInf_le hf ⟨hp2.le, hcp.trans_lt hca⟩

end GridJump
