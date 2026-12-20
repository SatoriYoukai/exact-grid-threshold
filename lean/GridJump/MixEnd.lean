import GridJump.Mix
import GridJump.Bessel

noncomputable section
open scoped BigOperators
namespace GridJump

theorem trial_mixing (D n : ℕ) [NeZero D] [NeZero n] :
    mixing (long D n) (short D n) center ((D : ℝ)^2 / n) :=
  trial_mixing_of_bound D n (fun f => delta_bound f)

end GridJump
