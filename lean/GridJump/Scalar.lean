import GridJump.Bill
import GridJump.Geometric
import GridJump.Residual

/-! Uniform comparison of scalar p-energies. The two applications of the
pointwise approximation use the same bins, chosen independently of p. -/
noncomputable section
open scoped BigOperators
namespace GridJump

private lemma avg_le_comb {Ω X : Type} [Fintype Ω] (P : PairSample Ω X) (f g h : X → X → ℝ)
    (A B : ℝ) (bound : ∀ x y, f x y ≤ A * g x y + B * h x y) :
    avg P f ≤ A * avg P g + B * avg P h := by
  unfold avg
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun w _ => bound (P.x w) (P.y w)

/-- Compare the long experiment to the short experiment. Only the mixing
term depends on the dimension. -/
theorem scalar_bound {L ε : ℝ} (hL : 1 < L) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω X Λ : Type} [Fintype Ω] [Fintype X] [Fintype Λ]
      (P Q : PairSample Ω X) (z : Λ → X) (ρ : ℝ),
      0 ≤ ρ → marg P Q → mixing P Q z ρ → ∀ p : ℝ, 2 ≤ p → ∀ f : X → ℝ,
        eng P p f ≤ L ^ p * eng Q p f + ε ^ p * ends P p f +
          C ^ p * ρ * mass z p f := by
  let a := Real.sqrt L
  have ha : 1 < a := by simpa [a] using Real.sqrt_lt_sqrt zero_le_one hL
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have haa : a * a = L := Real.mul_self_sqrt (zero_le_one.trans hL.le)
  let e := ε / (a + 1)
  have he₀ : 0 < e := div_pos he (by positivity)
  have hee : a * e + e = ε := by
    rw [← add_one_mul]
    exact mul_div_cancel₀ ε (by positivity : a + 1 ≠ 0)
  obtain ⟨δ, hd, hd', hb⟩ := bill_approx ha he₀
  obtain ⟨b⟩ := bins_exist hd hd'
  obtain ⟨C, hC, hc⟩ := charge_le b
  refine ⟨a * C, one_le_mul_of_one_le_of_one_le ha.le hC, ?_⟩
  intro Ω X Λ _ _ _ P Q z ρ hρ hPQ hmix p hp f
  let d (x y : X) := |f x - f y| ^ p
  let v (x y : X) := |f x| ^ p + |f y| ^ p
  let k (x y : X) := bill b p (f x) (f y)
  have h₁ : eng P p f ≤ a ^ p * charge P b p f + e ^ p * ends P p f :=
    avg_le_comb P d k v _ _ fun x y => (hb b p hp (f x) (f y)).1
  have h₂ : charge Q b p f ≤ a ^ p * eng Q p f + e ^ p * ends Q p f :=
    avg_le_comb Q k d v _ _ fun x y => (hb b p hp (f x) (f y)).2
  have hm : ends P p f = ends Q p f := hPQ (fun x => |f x| ^ p)
  rw [← hm] at h₂
  have h₃ := hc P Q z ρ hρ hPQ hmix p hp f
  have h₄ : a ^ p * e ^ p + e ^ p ≤ ε ^ p := by
    have h := Real.add_rpow_le_rpow_add (mul_pos ha₀ he₀).le he₀.le
      (by linarith only [hp] : 1 ≤ p)
    rwa [hee, Real.mul_rpow ha₀.le he₀.le] at h
  have h₅ : 0 ≤ ends P p f :=
    Finset.expect_nonneg fun _ _ =>
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [← haa, Real.mul_rpow ha₀.le ha₀.le, Real.mul_rpow ha₀.le (zero_le_one.trans hC)]
  have ha' := Real.rpow_nonneg ha₀.le p
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ha', mul_le_mul_of_nonneg_left h₃ ha',
    mul_le_mul_of_nonneg_right h₄ h₅]

end GridJump
