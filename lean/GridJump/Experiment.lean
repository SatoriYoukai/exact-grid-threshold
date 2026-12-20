import GridJump.Basic
import GridJump.Sample

noncomputable section
open scoped BigOperators
namespace GridJump

abbrev Bits (n : ℕ) := Fin n → Fin 2
abbrev Center (D n : ℕ) := Grid D n × Bits n
abbrev Trial (D n : ℕ) := Fin n × Grid D n × Bits n × Bits n × Fin 2

variable {D n : ℕ}

def base (e : Grid D n) (b : Bits n) : Grid (D+1) n :=
  fun i => ⟨(e i).val + (b i).val, by have he := (e i).isLt; have hb := (b i).isLt; omega⟩

def center (w : Center D n) : Grid (D+1) n := base w.1 w.2

def side (i : Fin n) (e : Grid D n) (b : Bits n) (a : Fin 2) : Grid (D+1) n :=
  Function.update (base e b) i (if a = 0 then 0 else Fin.last D)

def short (D n : ℕ) : PairSample (Trial D n) (Grid (D+1) n) where
  x w := side w.1 w.2.1 w.2.2.1 w.2.2.2.2
  y w := side w.1 w.2.1 w.2.2.2.1 w.2.2.2.2

def long (D n : ℕ) : PairSample (Trial D n) (Grid (D+1) n) where
  x w := side w.1 w.2.1 w.2.2.1 w.2.2.2.2
  y w := side w.1 w.2.1 w.2.2.2.1 (1 - w.2.2.2.2)

def delta (f : Grid (D+1) n → ℝ) (i : Fin n) (e : Grid D n) : ℝ :=
  𝔼 b : Bits n, (f (side i e b 1) - f (side i e b 0))

end GridJump
