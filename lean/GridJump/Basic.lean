import Mathlib

/-! Real sequence spaces, finite grids and strict distortion thresholds. -/
noncomputable section
open scoped BigOperators
namespace GridJump

abbrev Grid (m n : ℕ) := Fin n → Fin m

def gd {m n : ℕ} (x y : Grid m n) : ℝ :=
  ((Finset.univ.sup fun i : Fin n => Nat.dist (x i).val (y i).val : ℕ) : ℝ)

abbrev SeqLp (p : ℝ) := {f : ℕ → ℝ // Summable (fun i => |f i| ^ p)}

def cost {p : ℝ} (x y : SeqLp p) : ℝ := ∑' i, |x.val i - y.val i| ^ p

/-- A scale certificate in the p-th power of the metric. -/
def Realizes {m n : ℕ} (p c : ℝ) (f : Grid m n → SeqLp p) (s : ℝ) : Prop :=
  Function.Injective f ∧ 0 < s ∧ ∀ x y,
    s * gd x y ^ p ≤ cost (f x) (f y) ∧
    cost (f x) (f y) ≤ s * (c * gd x y) ^ p

def distortions (m n : ℕ) (p : ℝ) : Set ℝ :=
  {c | 1 ≤ c ∧ ∃ (f : Grid m n → SeqLp p) (s : ℝ), Realizes p c f s}

def cp (m n : ℕ) (p : ℝ) : ℝ := sInf (distortions m n p)

def feasible (α m n : ℕ) : Set ℝ := {p | 2 ≤ p ∧ cp m n p < α}

def pAlpha (α m n : ℕ) : ℝ := sInf (feasible α m n)

end GridJump

