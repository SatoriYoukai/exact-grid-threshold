import GridJump.Basic
import GridJump.Sample

/-! Coordinatewise lifting from scalar comparisons to the real sequence space. -/
noncomputable section
open scoped BigOperators
namespace GridJump

lemma summable_cost {p : ℝ} (hp : 2 ≤ p) (x y : SeqLp p) :
    Summable (fun i => |x.val i - y.val i| ^ p) := by
  have hp0 : 0 < p := by linarith
  have ht : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  have mem (v : SeqLp p) : Memℓp (E := fun _ : ℕ => ℝ) v.val (ENNReal.ofReal p) := by
    rw [memℓp_gen_iff ht]
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using v.property
  simpa only [Pi.sub_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
    ((mem x).sub (mem y)).summable ht

private lemma lift_hasSum_expect {ι : Type} [Fintype ι] (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (h : ∀ w, HasSum (f w) (a w)) :
    HasSum (fun i => 𝔼 w, f w i) (𝔼 w, a w) := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (hasSum_sum (s := Finset.univ) (f := f) (a := a) (fun w _ => h w)).div_const _

/-- Center all coordinates at the same point, then sum the scalar inequality.
The two endpoint terms each cost at most the bound on the centered mass. -/
theorem lift_bound {Ω Λ X : Type} [Fintype Ω] [Fintype Λ] [Nonempty Ω] [Nonempty Λ]
    (P Q : PairSample Ω X) (z : Λ → X) {p A B R lo hi M : ℝ}
    (hp : 2 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (h : ∀ f : X → ℝ, eng P p f ≤ A * eng Q p f + B * ends P p f + R * mass z p f)
    (F : X → SeqLp p) (x₀ : X)
    (hl : ∀ w, lo ≤ cost (F (P.x w)) (F (P.y w)))
    (hu : ∀ w, cost (F (Q.x w)) (F (Q.y w)) ≤ hi)
    (hm : ∀ x, cost (F x) (F x₀) ≤ M) :
    lo ≤ A * hi + B * (2 * M) + R * M := by
  let g (i : ℕ) (x : X) := (F x).val i - (F x₀).val i
  let d (x y : X) := cost (F x) (F y)
  have hcenter (x : X) : HasSum (fun i => |g i x| ^ p) (d x x₀) :=
    (summable_cost hp (F x) (F x₀)).hasSum
  have heng (S : PairSample Ω X) : HasSum (fun i => eng S p (g i)) (avg S d) := by
    refine lift_hasSum_expect (fun w i => |g i (S.x w) - g i (S.y w)| ^ p)
      (fun w => d (S.x w) (S.y w)) ?_
    intro w
    simp only [g, sub_sub_sub_cancel_right]
    exact (summable_cost hp (F (S.x w)) (F (S.y w))).hasSum
  have hends : HasSum (fun i => ends P p (g i))
      (avg P (fun x y => d x x₀ + d y x₀)) :=
    lift_hasSum_expect (fun w i => |g i (P.x w)| ^ p + |g i (P.y w)| ^ p)
      (fun w => d (P.x w) x₀ + d (P.y w) x₀)
      (fun w => (hcenter (P.x w)).add (hcenter (P.y w)))
  have hmass : HasSum (fun i => mass z p (g i)) (𝔼 t, d (z t) x₀) :=
    lift_hasSum_expect (fun t i => |g i (z t)| ^ p) (fun t => d (z t) x₀)
      (fun t => hcenter (z t))
  have hsum := hasSum_le (fun i => h (g i)) (heng P)
    ((((heng Q).mul_left A).add (hends.mul_left B)).add (hmass.mul_left R))
  have hlo : lo ≤ avg P d := by
    unfold avg
    exact Finset.le_expect Finset.univ_nonempty (fun w _ => hl w)
  have hhi : avg Q d ≤ hi := by
    unfold avg
    exact Finset.expect_le Finset.univ_nonempty (fun w _ => hu w)
  have he : avg P (fun x y => d x x₀ + d y x₀) ≤ 2 * M := by
    unfold avg
    rw [two_mul]
    exact Finset.expect_le Finset.univ_nonempty
      (fun w _ => add_le_add (hm (P.x w)) (hm (P.y w)))
  have hz : (𝔼 t, d (z t) x₀) ≤ M :=
    Finset.expect_le Finset.univ_nonempty (fun t _ => hm (z t))
  exact (hlo.trans hsum).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hhi hA)
      (mul_le_mul_of_nonneg_left he hB)) (mul_le_mul_of_nonneg_left hz hR))

end GridJump
