import GridJump.Canonical
import GridJump.Lift

/-! Equivalence of the scaled power inequalities with the product of Lipschitz constants. -/
noncomputable section
open scoped Classical
namespace GridJump

variable {m n : ℕ} {p : ℝ}

/-- The usual distance on the real sequence space. -/
def seqDist (x y : SeqLp p) : ℝ := cost x y ^ p⁻¹

private theorem cost_nonneg' (x y : SeqLp p) : 0 ≤ cost x y :=
  tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

theorem seqDist_nonneg (x y : SeqLp p) : 0 ≤ seqDist x y :=
  Real.rpow_nonneg (cost_nonneg' x y) _

theorem seqDist_pow (hp : 2 ≤ p) (x y : SeqLp p) : seqDist x y ^ p = cost x y :=
  Real.rpow_inv_rpow (cost_nonneg' x y) (by linarith : p ≠ 0)

theorem seqDist_self (hp : 2 ≤ p) (x : SeqLp p) : seqDist x x = 0 := by
  have hp' : p ≠ 0 := by linarith
  simp [seqDist, cost, Real.zero_rpow hp', Real.zero_rpow (inv_ne_zero hp')]

theorem seqDist_pos (hp : 2 ≤ p) {x y : SeqLp p} (h : x ≠ y) :
    0 < seqDist x y := by
  have hne : ∃ i, x.val i ≠ y.val i := by
    by_contra! he
    exact h (Subtype.ext (funext he))
  obtain ⟨i, hi⟩ := hne
  have hc : 0 < cost x y :=
    (summable_cost hp x y).tsum_pos (fun _ => Real.rpow_nonneg (abs_nonneg _) _) i
      (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hi)) _)
  exact Real.rpow_pos_of_pos hc _

abbrev DistinctPair (m n : ℕ) := {q : Grid m n × Grid m n // q.1 ≠ q.2}

def forwardLip (f : Grid m n → SeqLp p) : ℝ :=
  ⨆ q : DistinctPair m n, seqDist (f q.val.1) (f q.val.2) / gd q.val.1 q.val.2

/-- For an injection, pairs in the image are indexed by their distinct preimages. -/
def inverseLip (f : Grid m n → SeqLp p) : ℝ :=
  ⨆ q : DistinctPair m n, gd q.val.1 q.val.2 / seqDist (f q.val.1) (f q.val.2)

/-- The singleton convention is separate from either supremum. -/
def distortion (f : Grid m n → SeqLp p) : ℝ :=
  if Nonempty (DistinctPair m n) then forwardLip f * inverseLip f else 1

private theorem finite_le_sup {ι : Type} [Finite ι] (g : ι → ℝ) (i : ι) :
    g i ≤ ⨆ j, g j :=
  le_ciSup (Set.finite_range g).bddAbove i

variable {f : Grid m n → SeqLp p}

private theorem forward_ratio_le (f : Grid m n → SeqLp p) {x y : Grid m n} (h : x ≠ y) :
    seqDist (f x) (f y) / gd x y ≤ forwardLip f :=
  finite_le_sup (fun q : DistinctPair m n =>
    seqDist (f q.val.1) (f q.val.2) / gd q.val.1 q.val.2) ⟨(x,y), h⟩

private theorem inverse_ratio_le (f : Grid m n → SeqLp p) {x y : Grid m n} (h : x ≠ y) :
    gd x y / seqDist (f x) (f y) ≤ inverseLip f :=
  finite_le_sup (fun q : DistinctPair m n =>
    gd q.val.1 q.val.2 / seqDist (f q.val.1) (f q.val.2)) ⟨(x,y), h⟩

private theorem inverseLip_pos (hp : 2 ≤ p) (hf : Function.Injective f)
    (h : Nonempty (DistinctPair m n)) : 0 < inverseLip f := by
  obtain ⟨⟨⟨x,y⟩, hxy⟩⟩ := h
  exact (div_pos (zero_lt_one.trans_le (one_le_gd hxy))
    (seqDist_pos hp (hf.ne hxy))).trans_le (inverse_ratio_le f hxy)

theorem one_le_distortion (hp : 2 ≤ p) (hf : Function.Injective f) :
    1 ≤ distortion f := by
  by_cases h : Nonempty (DistinctPair m n)
  · rw [distortion, if_pos h]
    obtain ⟨⟨⟨x,y⟩, hxy⟩⟩ := h
    have hd : 0 < gd x y := zero_lt_one.trans_le (one_le_gd hxy)
    have he := seqDist_pos hp (hf.ne hxy)
    calc
      1 = seqDist (f x) (f y) / gd x y * (gd x y / seqDist (f x) (f y)) := by
        rw [div_mul_div_cancel₀ hd.ne', div_self he.ne']
      _ ≤ forwardLip f * inverseLip f :=
        mul_le_mul (forward_ratio_le f hxy) (inverse_ratio_le f hxy)
          (div_pos hd he).le ((div_pos he hd).le.trans (forward_ratio_le f hxy))
  · simp [distortion, h]

private theorem bounds_iff (hp : 2 ≤ p) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    (x y : Grid m n) (u v : SeqLp p) :
    (t * gd x y ≤ seqDist u v ∧ seqDist u v ≤ t * (c * gd x y)) ↔
    (t ^ p * gd x y ^ p ≤ cost u v ∧ cost u v ≤ t ^ p * (c * gd x y) ^ p) := by
  have hp' : 0 < p := by linarith
  have hd := gd_nonneg x y
  have he := seqDist_nonneg u v
  rw [← Real.rpow_le_rpow_iff (mul_nonneg ht.le hd) he hp',
    ← Real.rpow_le_rpow_iff he (mul_nonneg ht.le (mul_nonneg hc hd)) hp',
    seqDist_pow hp, Real.mul_rpow ht.le hd, Real.mul_rpow ht.le (mul_nonneg hc hd)]

/-- Each injection gives a certificate at its own distortion, with scale
the reciprocal of its inverse Lipschitz constant before taking powers. -/
theorem distortion_mem (hp : 2 ≤ p) (hf : Function.Injective f) :
    distortion f ∈ distortions m n p := by
  have hc := one_le_distortion hp hf
  have hscale : ∃ t : ℝ, 0 < t ∧ ∀ x y : Grid m n, x ≠ y →
      t * gd x y ≤ seqDist (f x) (f y) ∧
      seqDist (f x) (f y) ≤ t * (distortion f * gd x y) := by
    by_cases h : Nonempty (DistinctPair m n)
    · have hi := inverseLip_pos hp hf h
      refine ⟨(inverseLip f)⁻¹, inv_pos.mpr hi, ?_⟩
      intro x y hxy
      constructor
      · exact (inv_mul_le_iff₀ hi).mpr
          ((div_le_iff₀ (seqDist_pos hp (hf.ne hxy))).mp (inverse_ratio_le f hxy))
      · rw [distortion, if_pos h, mul_comm (forwardLip f), mul_assoc (inverseLip f),
          inv_mul_cancel_left₀ hi.ne']
        exact (div_le_iff₀ (zero_lt_one.trans_le (one_le_gd hxy))).mp (forward_ratio_le f hxy)
    · exact ⟨1, zero_lt_one, fun x y hxy => (h ⟨⟨(x,y), hxy⟩⟩).elim⟩
  obtain ⟨t, ht, h⟩ := hscale
  refine ⟨hc, f, t ^ p, hf, Real.rpow_pos_of_pos ht _, ?_⟩
  intro x y
  apply (bounds_iff hp ht (zero_le_one.trans hc) x y (f x) (f y)).mp
  by_cases hxy : x = y
  · subst y
    simp only [gd_self, seqDist_self hp, mul_zero, le_refl, and_self]
  · exact h x y hxy

/-- Conversely, a scaled certificate bounds the product of the two suprema. -/
theorem distortion_le_of_realizes (hp : 2 ≤ p) {s c : ℝ} (hc : 1 ≤ c)
    (hr : Realizes p c f s) : distortion f ≤ c := by
  obtain ⟨hf, hs, hbounds⟩ := hr
  by_cases h : Nonempty (DistinctPair m n)
  · rw [distortion, if_pos h]
    let t := s ^ p⁻¹
    have ht : 0 < t := Real.rpow_pos_of_pos hs _
    have ht' : t ^ p = s := Real.rpow_inv_rpow hs.le (by linarith : p ≠ 0)
    have hxy (x y : Grid m n) :
        t * gd x y ≤ seqDist (f x) (f y) ∧ seqDist (f x) (f y) ≤ t * (c * gd x y) := by
      apply (bounds_iff hp ht (zero_le_one.trans hc) x y (f x) (f y)).mpr
      rw [ht']
      exact hbounds x y
    have hL : forwardLip f ≤ t * c := by
      unfold forwardLip
      apply ciSup_le
      rintro ⟨⟨x,y⟩, hne⟩
      apply (div_le_iff₀ (zero_lt_one.trans_le (one_le_gd hne))).mpr
      rw [mul_assoc]
      exact (hxy x y).2
    have hI : inverseLip f ≤ t⁻¹ := by
      unfold inverseLip
      apply ciSup_le
      rintro ⟨⟨x,y⟩, hne⟩
      apply (div_le_iff₀ (seqDist_pos hp (hf.ne hne))).mpr
      exact (le_inv_mul_iff₀ ht).mpr (hxy x y).1
    calc
      _ ≤ t * c * t⁻¹ := mul_le_mul hL hI (inverseLip_pos hp hf h).le
        (mul_nonneg ht.le (zero_le_one.trans hc))
      _ = c := by rw [mul_comm t c, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
  · rwa [distortion, if_neg h]

/-- Equality of infima. No optimal injection is assumed to exist. -/
theorem cp_eq_sInf_distortion (hm : 0 < m) (hn : 0 < n) (hp : 2 ≤ p) :
    cp m n p = sInf (Set.range fun f : Grid m n ↪ SeqLp p => distortion f) := by
  have hne := distortions_nonempty hm hn hp
  have hbd : BddBelow (distortions m n p) := ⟨1, fun _ h => h.1⟩
  have hsub : (Set.range fun f : Grid m n ↪ SeqLp p => distortion f) ⊆ distortions m n p := by
    rintro _ ⟨f, rfl⟩
    exact distortion_mem hp f.injective
  apply le_antisymm
  · obtain ⟨_, _, f, _, hf, _⟩ := hne
    let g : Grid m n ↪ SeqLp p := ⟨f, hf⟩
    exact le_csInf ⟨distortion g, g, rfl⟩ (fun _ h => csInf_le hbd (hsub h))
  · apply le_csInf hne
    rintro c ⟨hc, f, s, hr⟩
    let g : Grid m n ↪ SeqLp p := ⟨f, hr.1⟩
    exact (csInf_le (hbd.mono hsub) (Set.mem_range_self g)).trans
      (distortion_le_of_realizes hp hc hr)

theorem pAlpha_eq_sInf_distortion (α : ℕ) (hm : 0 < m) (hn : 0 < n) :
    pAlpha α m n = sInf {p : ℝ | 2 ≤ p ∧
      sInf (Set.range fun f : Grid m n ↪ SeqLp p => distortion f) < α} := by
  unfold pAlpha
  apply congrArg sInf
  ext p
  simp only [feasible, Set.mem_ofPred_eq]
  exact and_congr_right fun hp => by rw [cp_eq_sInf_distortion hm hn hp]

end GridJump
