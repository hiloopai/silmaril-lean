module

public import Silmaril.SSA.WitnessCuts.Binary.Thms
public import Silmaril.SSA.RecordBasis.Example.Thms

/-! Independent loop comparisons in Neel Krishnaswami's standard
heap model. One round introduces a fresh ghost address. -/

@[expose] public noncomputable section
namespace SSA.WitnessCuts.Binary.Example
open SSA.Std Ref BasePreservation.Escape Conservativity.Sequential

abbrev I := model ℕ
abbrev A : sig.LTy := .arr Addr

def exit : LTyR I [] A := .arr Addr .top .none

def entry (n : ℕ) : LTyR I [] A := .arr Addr (RecordBasis.Example.cell n) .none

def seed : RTm I [] A (.lab A) := .fst (.pair .stoup .top)

/-- Either return the location or recur on the same input. -/
def run : Reg sig [Addr] (.prod A A) :=
  .op SEOp.ch .unit (.case (.var .z)
    (.app (.fst .stoup) (.var (.s (.s .z)))) (.app (.snd .stoup) (.var (.s (.s .z)))))

def round : Lbl sig [] (.prod A A) A := .lam run

def ghost : RTm I [] (.prod A A) (.lab A) := .lam (.new (embed I run).wk)

def left := RTm.fix seed (embed I round)

def right := RTm.fix .stoup ghost

def focus : Spine := .fix .leaf .leaf

end SSA.WitnessCuts.Binary.Example
