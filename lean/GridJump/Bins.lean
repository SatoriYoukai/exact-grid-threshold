import GridJump.Sample

/-! A geometric discretization of signed numbers. -/
noncomputable section
open scoped BigOperators
namespace GridJump

structure Bins (δ : ℝ) where
  I : Type
  key : ℝ → I
  rep : I → ℝ
  near : I → Finset I
  K : ℝ
  N : ℕ
  K_ge : 1 ≤ K
  below : ∀ x : ℝ, |rep (key x)| ≤ |x|
  err : ∀ x : ℝ, |x - rep (key x)| ≤ δ * |x|
  symm : ∀ i j, j ∈ near i ↔ i ∈ near j
  degree : ∀ i, (near i).card ≤ N
  close : ∀ i j, j ∈ near i → |rep i| ≤ K * |rep j|
  far : ∀ i j, j ∉ near i → min |rep i| |rep j| ≤ δ * max |rep i| |rep j|

variable {δ : ℝ}

open Classical in
def price (b : Bins δ) (p : ℝ) (i j : b.I) : ℝ :=
  if j ∈ b.near i then |b.rep i - b.rep j| ^ p else |b.rep i| ^ p + |b.rep j| ^ p

def bill (b : Bins δ) (p x y : ℝ) : ℝ := price b p (b.key x) (b.key y)

def charge {Ω X : Type} [Fintype Ω] (P : PairSample Ω X) (b : Bins δ) (p : ℝ) (f : X → ℝ) : ℝ :=
  avg P (fun x y => bill b p (f x) (f y))

end GridJump
