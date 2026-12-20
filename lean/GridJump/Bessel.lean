import GridJump.Experiment

/-! The first level of the binary cube controls the averaged endpoint differences. -/
noncomputable section
open scoped BigOperators
namespace GridJump

variable {D n : ℕ}

/-- Refreshing one coordinate preserves the uniform law. -/
private lemma refresh [NeZero D] (i : Fin n) (g : Grid D n → ℝ) :
    (𝔼 e, g e) = 𝔼 e : Grid D n, 𝔼 s : Fin D, g (Function.update e i s) := by
  let sw : Grid D n × Fin D → Grid D n × Fin D :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have hs : Function.Involutive sw := by
    rintro ⟨e, s⟩
    simp [sw]
  have h := Fintype.expect_bijective sw hs.bijective
    (fun p => g (Function.update p.1 i p.2)) (fun p => g p.1) (fun _ => rfl)
  simp only [← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_const] at h
  exact h.symm

private def bitSign (i : Fin n) (b : Bits n) : ℝ := if b i = 0 then -1 else 1

private lemma binary_diff (i : Fin n) (g : Bits n → ℝ) :
    2 * (𝔼 b, bitSign i b * g b) =
      𝔼 b : Bits n, (g (Function.update b i 1) - g (Function.update b i 0)) := by
  rw [refresh (D := 2) i (fun b => bitSign i b * g b), Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro b _
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, Fintype.card_fin]
  norm_num [bitSign]
  ring

private lemma sign_cov (i j : Fin n) :
    (𝔼 b, bitSign i b * bitSign j b) = if i = j then (1 : ℝ) else 0 := by
  have he := binary_diff i (bitSign j)
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    have hz : (𝔼 b : Bits n, (bitSign i (Function.update b i 1) -
        bitSign i (Function.update b i 0))) = 2 := by
      norm_num [bitSign, Fintype.expect_const]
    rw [hz] at he
    linarith only [he]
  · rw [if_neg h]
    have hz : (𝔼 b : Bits n, (bitSign j (Function.update b i 1) -
        bitSign j (Function.update b i 0))) = 0 := by
      apply Finset.expect_eq_zero
      intro b _
      simp [bitSign, Function.update_of_ne (Ne.symm h)]
    rw [hz] at he
    linarith only [he]

private lemma binary_bessel (g : Bits n → ℝ) :
    (∑ i : Fin n, (𝔼 b, bitSign i b * g b) ^ 2) ≤ 𝔼 b, g b ^ 2 := by
  let v : Fin n → ℝ := fun i => 𝔼 b, bitSign i b * g b
  let a : Bits n → ℝ := fun b => ∑ i, v i * bitSign i b
  have hp (h : Bits n → ℝ) :
      (𝔼 b, a b * h b) = ∑ i, v i * (𝔼 b, bitSign i b * h b) := by
    simp only [a, Finset.sum_mul, mul_assoc, Finset.expect_sum_comm, Finset.mul_expect]
  have hv (i : Fin n) : (𝔼 b, bitSign i b * a b) = v i := by
    calc
      _ = ∑ j, v j * (𝔼 b, bitSign i b * bitSign j b) := by
        simp only [a, Finset.mul_sum, Finset.expect_sum_comm, Finset.mul_expect]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.expect_congr rfl
        intro b _
        ring
      _ = v i := by simp [sign_cov, mul_ite]
  have haa : (𝔼 b, a b ^ 2) = ∑ i, v i ^ 2 := by
    simp only [pow_two, hp, hv]
  have hag : (𝔼 b, a b * g b) = ∑ i, v i ^ 2 := by
    simp only [pow_two]
    exact hp g
  have hn : 0 ≤ 𝔼 b, (a b - g b) ^ 2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, mul_assoc, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, haa, hag] at hn
  change (∑ i, v i ^ 2) ≤ 𝔼 b, g b ^ 2
  linarith only [hn]

private def edgeCoeff (f : Grid (D+1) n → ℝ) (i : Fin n) (e : Grid D n) : ℝ :=
  2 * (𝔼 b, bitSign i b * f (base e b))

private lemma edge_energy (f : Grid (D+1) n → ℝ) (e : Grid D n) :
    (∑ i : Fin n, edgeCoeff f i e ^ 2) ≤ 4 * (𝔼 b, f (base e b) ^ 2) := by
  simp only [edgeCoeff, mul_pow, ← Finset.mul_sum, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (binary_bessel (fun b => f (base e b))) (by norm_num)

private lemma base_update (i : Fin n) (e : Grid D n) (b : Bits n) (s : Fin D) (a : Fin 2) :
    base (Function.update e i s) (Function.update b i a) =
      Function.update (base e b) i (if a = 0 then s.castSucc else s.succ) := by
  funext j
  obtain rfl | h := eq_or_ne j i
  · apply Fin.ext
    fin_cases a <;> simp [base]
  · simp [base, Function.update_of_ne h]

private lemma edge_step (f : Grid (D+1) n → ℝ) (i : Fin n) (e : Grid D n) (s : Fin D) :
    edgeCoeff f i (Function.update e i s) =
      𝔼 b : Bits n, (f (Function.update (base e b) i s.succ) -
        f (Function.update (base e b) i s.castSucc)) := by
  unfold edgeCoeff
  rw [binary_diff i (fun b => f (base (Function.update e i s) b))]
  simp [base_update]

private lemma telescope (g : Fin (D+1) → ℝ) :
    (∑ s : Fin D, (g s.succ - g s.castSucc)) = g (Fin.last D) - g 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]

private lemma delta_sum (f : Grid (D+1) n → ℝ) (i : Fin n) (e : Grid D n) :
    delta f i e = ∑ s : Fin D, edgeCoeff f i (Function.update e i s) := by
  simp_rw [delta, edge_step, ← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro b _
  simpa [side] using (telescope (D := D) (fun a => f (Function.update (base e b) i a))).symm

private lemma sum_bound [NeZero D] (g : Fin D → ℝ) :
    (∑ s, g s) ^ 2 ≤ (D : ℝ) ^ 2 * (𝔼 s, g s ^ 2) := by
  rw [← Fintype.card_mul_expect, Fintype.card_fin, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa [Fintype.expect_const] using
    Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin D => (1 : ℝ)) g

private lemma delta_energy [NeZero D] (f : Grid (D+1) n → ℝ) (i : Fin n) :
    (𝔼 e : Grid D n, delta f i e ^ 2) ≤ (D : ℝ) ^ 2 * (𝔼 e, edgeCoeff f i e ^ 2) := by
  rw [refresh i (fun e => edgeCoeff f i e ^ 2), Finset.mul_expect]
  apply Finset.expect_le_expect
  intro e _
  rw [delta_sum]
  exact sum_bound (fun s => edgeCoeff f i (Function.update e i s))

/-- Sum the squared endpoint differences after averaging over the other bits. -/
theorem delta_bound [NeZero D] [NeZero n] (f : Grid (D+1) n → ℝ) :
    (∑ i : Fin n, 𝔼 e : Grid D n, delta f i e ^ 2) ≤
      4 * (D : ℝ) ^ 2 * (𝔼 t : Center D n, f (center t) ^ 2) := by
  calc
    _ ≤ ∑ i : Fin n, (D : ℝ) ^ 2 * (𝔼 e, edgeCoeff f i e ^ 2) := by
      exact Finset.sum_le_sum fun i _ => delta_energy f i
    _ = (D : ℝ) ^ 2 * (𝔼 e, ∑ i, edgeCoeff f i e ^ 2) := by
      rw [← Finset.mul_sum, Finset.expect_sum_comm]
    _ ≤ (D : ℝ) ^ 2 * (𝔼 e, 4 * (𝔼 b, f (base e b) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun e _ => edge_energy f e)
        (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_expect, ← Finset.univ_product_univ, Finset.expect_product]
      unfold center
      ring

end GridJump
