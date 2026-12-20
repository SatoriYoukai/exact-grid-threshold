import GridJump.Bins

/-! Signed geometric bins with a uniform bound on the number of nearby bins.
Zero is represented exactly and has no neighbours. -/

noncomputable section
namespace GridJump

private abbrev GeoIndex := Option (ℤ × Bool)

private def geoValue (r : ℝ) : GeoIndex → ℝ
  | none => 0
  | some i => if i.2 then r ^ i.1 else -(r ^ i.1)

private theorem geo_abs {r : ℝ} (hr : 0 < r) (i : ℤ × Bool) :
    |geoValue r (some i)| = r ^ i.1 := by
  rcases i with ⟨n, b⟩
  cases b
  · change |-(r ^ n)| = r ^ n
    rw [abs_neg]
    exact abs_of_pos (zpow_pos hr n)
  · exact abs_of_pos (zpow_pos hr n)

private theorem geo_round {δ : ℝ} (hd : 0 < δ) (x : ℝ) :
    ∃ i : GeoIndex, |geoValue (1 + δ) i| ≤ |x| ∧
      |x - geoValue (1 + δ) i| ≤ δ * |x| := by
  by_cases hx : x = 0
  · exact ⟨none, by simp [geoValue, hx]⟩
  have hr : (1 : ℝ) < 1 + δ := by linarith
  obtain ⟨n, hlow, hhigh⟩ := exists_mem_Ico_zpow (abs_pos.mpr hx) hr
  have hr0 := zero_lt_one.trans hr
  rw [zpow_add₀ hr0.ne', zpow_one] at hhigh
  have hbound : |x| - (1 + δ) ^ n ≤ δ * |x| := by
    linarith only [hhigh, mul_le_mul_of_nonneg_left hlow hd.le]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · refine ⟨some (n, false), ?_, ?_⟩
    · rw [geo_abs hr0]
      exact hlow
    · change |x - -((1 + δ) ^ n)| ≤ δ * |x|
      have he : x - -((1 + δ) ^ n) = -(|x| - (1 + δ) ^ n) := by
        rw [abs_of_neg hneg]
        ring
      rw [he, abs_neg, abs_of_nonneg (sub_nonneg.mpr hlow)]
      exact hbound
  · refine ⟨some (n, true), ?_, ?_⟩
    · rw [geo_abs hr0]
      exact hlow
    · change |x - (1 + δ) ^ n| ≤ δ * |x|
      rw [abs_of_pos hpos] at hlow hbound ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
      exact hbound

private def geoNear (M : ℤ) : GeoIndex → Finset GeoIndex
  | none => ∅
  | some i => (Finset.Icc (i.1 - M) (i.1 + M) ×ˢ
      (Finset.univ : Finset Bool)).image some

private theorem geo_mem (M : ℤ) (i j : ℤ × Bool) :
    some j ∈ geoNear M (some i) ↔ i.1 - M ≤ j.1 ∧ j.1 ≤ i.1 + M := by
  simp [geoNear, Finset.mem_product]

private theorem geo_symm (M : ℤ) (i j : GeoIndex) :
    j ∈ geoNear M i ↔ i ∈ geoNear M j := by
  cases i with
  | none => cases j <;> simp [geoNear]
  | some i =>
    cases j with
    | none => simp [geoNear]
    | some j =>
      rw [geo_mem, geo_mem]
      omega

private theorem geo_degree (M : ℤ) (i : GeoIndex) :
    (geoNear M i).card ≤ (M + 1 + M).toNat * (Finset.univ : Finset Bool).card := by
  cases i with
  | none => simp [geoNear]
  | some i =>
    rw [geoNear]
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_product, Int.card_Icc,
      show i.1 + M + 1 - (i.1 - M) = M + 1 + M by omega, le_refl]

private theorem geo_close {r : ℝ} (hr : 1 < r) (M : ℤ) (i j : GeoIndex)
    (h : j ∈ geoNear M i) : |geoValue r i| ≤ r ^ M * |geoValue r j| := by
  cases i with
  | none => simp [geoNear] at h
  | some i =>
    cases j with
    | none => simp [geoNear] at h
    | some j =>
      have hr0 := zero_lt_one.trans hr
      rw [geo_mem] at h
      rw [geo_abs hr0, geo_abs hr0, ← zpow_add₀ hr0.ne']
      exact zpow_le_zpow_right₀ hr.le (by omega)

private theorem geo_far {r δ : ℝ} (hr : 1 < r) (hd : 0 < δ)
    (M : ℤ) (hM : δ⁻¹ ≤ r ^ M) (i j : GeoIndex) (h : j ∉ geoNear M i) :
    min |geoValue r i| |geoValue r j| ≤ δ * max |geoValue r i| |geoValue r j| := by
  have hr0 := zero_lt_one.trans hr
  have step (u v : ℤ) (huv : M + u ≤ v) : r ^ u ≤ δ * r ^ v := by
    calc
      r ^ u ≤ (δ * r ^ M) * r ^ u :=
        le_mul_of_one_le_left (zpow_pos hr0 u).le ((inv_le_iff_one_le_mul₀' hd).mp hM)
      _ = δ * r ^ (M + u) := by rw [mul_assoc, zpow_add₀ hr0.ne']
      _ ≤ δ * r ^ v := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hr.le huv) hd.le
  have hnonneg : 0 ≤ δ * max |geoValue r i| |geoValue r j| :=
    mul_nonneg hd.le ((abs_nonneg _).trans (le_max_left _ _))
  cases i with
  | none =>
    refine (min_le_left _ _).trans ?_
    simpa only [geoValue, abs_zero] using hnonneg
  | some i =>
    cases j with
    | none =>
      refine (min_le_right _ _).trans ?_
      simpa only [geoValue, abs_zero] using hnonneg
    | some j =>
      rw [geo_abs hr0, geo_abs hr0]
      have hout : ¬ (i.1 - M ≤ j.1 ∧ j.1 ≤ i.1 + M) := mt (geo_mem M i j).mpr h
      have hsplit : M + i.1 ≤ j.1 ∨ M + j.1 ≤ i.1 := by omega
      rcases hsplit with hij | hji
      · exact (min_le_left _ _).trans ((step _ _ hij).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le))
      · exact (min_le_right _ _).trans ((step _ _ hji).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le))

/-- A single choice of bins works at every scale and for both signs. -/
theorem bins_exist {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) : Nonempty (Bins δ) := by
  have hr : (1 : ℝ) < 1 + δ := by linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt δ⁻¹ hr
  have hM : δ⁻¹ ≤ (1 + δ) ^ (m : ℤ) := by rw [zpow_natCast]; exact hm.le
  obtain ⟨key, hkey⟩ := Classical.axiomOfChoice (geo_round hd)
  exact ⟨{
    I := GeoIndex
    key := key
    rep := geoValue (1 + δ)
    near := geoNear m
    K := (1 + δ) ^ (m : ℤ)
    N := ((m : ℤ) + 1 + m).toNat * (Finset.univ : Finset Bool).card
    K_ge := ((one_le_inv₀ hd).mpr hd').trans hM
    below := fun x => (hkey x).1
    err := fun x => (hkey x).2
    symm := geo_symm m
    degree := geo_degree m
    close := geo_close hr m
    far := geo_far hr hd m hM
  }⟩

end GridJump
