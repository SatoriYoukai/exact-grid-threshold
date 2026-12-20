import Mathlib

/-! A comparison of two finite uniform experiments with matching marginals. -/
noncomputable section
open scoped BigOperators
namespace GridJump

structure PairSample (Ω X : Type) where
  x : Ω → X
  y : Ω → X

variable {Ω X Λ : Type} [Fintype Ω] [Fintype Λ]

def avg (P : PairSample Ω X) (f : X → X → ℝ) : ℝ := 𝔼 w, f (P.x w) (P.y w)

def mass (z : Λ → X) (p : ℝ) (f : X → ℝ) : ℝ := 𝔼 t, |f (z t)| ^ p

def marg (P Q : PairSample Ω X) : Prop :=
  ∀ f : X → ℝ, avg P (fun x y => f x + f y) = avg Q (fun x y => f x + f y)

def mixing (P Q : PairSample Ω X) (z : Λ → X) (ρ : ℝ) : Prop :=
  ∀ f g : X → ℝ,
    |avg P (fun x y => f x * g y) - avg Q (fun x y => f x * g y)| ≤
      ρ * ((𝔼 t, f (z t) ^ 2) + (𝔼 t, g (z t) ^ 2))

def eng (P : PairSample Ω X) (p : ℝ) (f : X → ℝ) : ℝ :=
  avg P (fun x y => |f x - f y| ^ p)

def ends (P : PairSample Ω X) (p : ℝ) (f : X → ℝ) : ℝ :=
  avg P (fun x y => |f x| ^ p + |f y| ^ p)

end GridJump
