import GridJump.Bins
import GridJump.Coeff

/-! Comparison of the discretized costs. Only pairs of nearby bins contribute
after the term determined by the common marginals has been removed. -/
noncomputable section
open scoped BigOperators
open Classical

namespace GridJump

variable {δ : ℝ} {Ω X Λ : Type} [Fintype Ω] [Fintype Λ]

namespace BinSum

variable (b : Bins δ) (p : ℝ) (f : X → ℝ)

private def hit (i : b.I) (x : X) : ℝ := if i = b.key (f x) then 1 else 0

private def diff (i j : b.I) : ℝ :=
  price b p i j - (|b.rep i| ^ p + |b.rep j| ^ p)

private def base (x : X) : ℝ := |b.rep (b.key (f x))| ^ p

private def cell (P : PairSample Ω X) (i j : b.I) : ℝ :=
  avg P (fun x y => hit b f i x * hit b f j y)

private lemma expand (P : PairSample Ω X) (s : Finset b.I)
    (hs : ∀ x, b.key (f x) ∈ s) :
    charge P b p f = avg P (fun x y => base b p f x + base b p f y) +
      ∑ i ∈ s, ∑ j ∈ s, diff b p i j * cell b f P i j := by
  unfold charge cell avg
  simp only [Finset.mul_expect, ← Finset.expect_sum_comm, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro w _
  rw [Finset.sum_eq_single_of_mem _ (hs (P.x w))]
  · rw [Finset.sum_eq_single_of_mem _ (hs (P.y w))]
    · simp only [bill, base, diff, hit, if_true, mul_one]
      ring
    · intro j _ hj
      simp [hit, hj]
  · intro i _ hi
    simp [hit, hi]

private def freq (z : Λ → X) (i : b.I) : ℝ :=
  𝔼 t, hit b f i (z t) ^ 2

private lemma freq_nonneg (z : Λ → X) (i : b.I) : 0 ≤ freq b f z i :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

private def weight (z : Λ → X) (i : b.I) : ℝ :=
  |b.rep i| ^ p * freq b f z i

private lemma weight_sum (hp : 2 ≤ p) (z : Λ → X) (s : Finset b.I)
    (hs : ∀ x, b.key (f x) ∈ s) :
    (∑ i ∈ s, weight b p f z i) ≤ mass z p f := by
  unfold weight freq mass
  simp only [Finset.mul_expect, ← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro t _
  rw [Finset.sum_eq_single_of_mem _ (hs (z t))]
  · simp only [hit, if_true, one_pow, mul_one]
    exact Real.rpow_le_rpow (abs_nonneg _) (b.below _) (by linarith)
  · intro i _ hi
    simp [hit, hi]

private def row (w : b.I → ℝ) (i j : b.I) : ℝ :=
  if j ∈ b.near i then w i else 0

private lemma rows (w : b.I → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset b.I) :
    (∑ i ∈ s, ∑ j ∈ s, row b w i j) ≤ (b.N : ℝ) * ∑ i ∈ s, w i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold row
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hw i)
  apply Nat.cast_le.mpr
  exact (Finset.card_le_card (show s.filter (fun j => j ∈ b.near i) ⊆ b.near i from
    fun _ hj => (Finset.mem_filter.mp hj).2)).trans (b.degree i)

private lemma two_rows (w : b.I → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset b.I) :
    (∑ i ∈ s, ∑ j ∈ s, (row b w i j + row b w j i)) ≤
      2 * (b.N : ℝ) * ∑ i ∈ s, w i := by
  have hswap : (∑ i ∈ s, ∑ j ∈ s, row b w j i) =
      ∑ j ∈ s, ∑ i ∈ s, row b w j i := Finset.sum_comm
  simp only [Finset.sum_add_distrib]
  rw [hswap]
  linarith only [rows b w hw s]

private lemma compare_cell (hp : 2 ≤ p) (P Q : PairSample Ω X) (z : Λ → X)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hmix : mixing P Q z ρ) (i j : b.I) :
    diff b p i j * (cell b f P i j - cell b f Q i j) ≤
      ρ * (4 * b.K) ^ p *
        (row b (weight b p f z) i j + row b (weight b p f z) j i) := by
  by_cases h : j ∈ b.near i
  · have h' := (b.symm i j).mp h
    simp only [row, if_pos h, if_pos h']
    have hm : |cell b f P i j - cell b f Q i j| ≤
        ρ * (freq b f z i + freq b f z j) :=
      hmix (hit b f i) (hit b f j)
    obtain ⟨hi,hj⟩ := price_bound b p hp i j h
    calc
      _ ≤ |diff b p i j| * |cell b f P i j - cell b f Q i j| := by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ |diff b p i j| * (ρ * (freq b f z i + freq b f z j)) :=
        mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = ρ * (|diff b p i j| * freq b f z i + |diff b p i j| * freq b f z j) := by ring
      _ ≤ ρ * ((4 * b.K) ^ p * |b.rep i| ^ p * freq b f z i +
          (4 * b.K) ^ p * |b.rep j| ^ p * freq b f z j) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right hi (freq_nonneg b f z i))
          (mul_le_mul_of_nonneg_right hj (freq_nonneg b f z j))) hρ
      _ = _ := by unfold weight; ring
  · have h' := mt (b.symm i j).mpr h
    simp [row, diff, price, h, h']

private lemma total_error (hp : 2 ≤ p) (P Q : PairSample Ω X) (z : Λ → X)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hmix : mixing P Q z ρ) (s : Finset b.I)
    (hs : ∀ x, b.key (f x) ∈ s) :
    (∑ i ∈ s, ∑ j ∈ s, diff b p i j * (cell b f P i j - cell b f Q i j)) ≤
      ((2 * (b.N : ℝ) + 1) * (4 * b.K)) ^ p * ρ * mass z p f := by
  let w := weight b p f z
  have hw (i : b.I) : 0 ≤ w i :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (freq_nonneg b f z i)
  have hN : 1 ≤ 2 * (b.N : ℝ) + 1 := by
    linarith only [(Nat.cast_nonneg b.N : (0 : ℝ) ≤ ↑b.N)]
  have hK : 0 ≤ 4 * b.K := by linarith only [b.K_ge]
  have hKp : 0 ≤ (4 * b.K) ^ p := Real.rpow_nonneg hK _
  have hfactor : 2 * (b.N : ℝ) ≤ (2 * (b.N : ℝ) + 1) ^ p :=
    le_trans (show 2 * (b.N : ℝ) ≤ 2 * (b.N : ℝ) + 1 by linarith only)
      (Real.self_le_rpow_of_one_le hN (by linarith only [hp]))
  calc
    _ ≤ ρ * (4 * b.K) ^ p *
        (∑ i ∈ s, ∑ j ∈ s, (row b w i j + row b w j i)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        compare_cell b p f hp P Q z ρ hρ hmix i j
    _ ≤ ρ * (4 * b.K) ^ p * (2 * (b.N : ℝ) * ∑ i ∈ s, w i) :=
      mul_le_mul_of_nonneg_left (two_rows b w hw s) (mul_nonneg hρ hKp)
    _ ≤ ρ * (4 * b.K) ^ p * ((2 * (b.N : ℝ) + 1) ^ p * mass z p f) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hρ hKp)
      exact mul_le_mul hfactor (weight_sum b p f hp z s hs)
        (Finset.sum_nonneg fun i _ => hw i) (Real.rpow_nonneg (zero_le_one.trans hN) _)
    _ = _ := by rw [Real.mul_rpow (zero_le_one.trans hN) hK]; ring

end BinSum

open BinSum in
theorem charge_le {δ : ℝ} (b : Bins δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω X Λ : Type} [Fintype Ω] [Fintype X] [Fintype Λ]
      (P Q : PairSample Ω X) (z : Λ → X) (ρ : ℝ), 0 ≤ ρ → marg P Q →
        mixing P Q z ρ → ∀ p : ℝ, 2 ≤ p → ∀ f : X → ℝ,
        charge P b p f ≤ charge Q b p f + C ^ p * ρ * mass z p f := by
  refine ⟨(2 * (b.N : ℝ) + 1) * (4 * b.K), ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (by linarith only [(Nat.cast_nonneg b.N : (0 : ℝ) ≤ ↑b.N)]) (by linarith only [b.K_ge])
  intro Ω X Λ _ _ _ P Q z ρ hρ hm hmix p hp f
  let s := Finset.univ.image (fun x : X => b.key (f x))
  have hs (x : X) : b.key (f x) ∈ s :=
    Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  rw [expand b p f P s hs, expand b p f Q s hs, hm (base b p f), add_assoc]
  refine add_le_add (le_refl _) ?_
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact total_error b p f hp P Q z ρ hρ hmix s hs

end GridJump
