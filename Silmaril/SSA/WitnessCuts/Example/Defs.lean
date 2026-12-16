module

public import Silmaril.SSA.WitnessCuts.Thms

/-! # A recursive client of Neel Krishnaswami's standard heap calculus

The scheduler can pass the first address to a handler or re-enter
the loop with both addresses. The handler in the cut uses the witness.
-/

@[expose] public noncomputable section
namespace SSA.WitnessCuts.Example
open SSA.Std Ref BasePreservation.Escape Conservativity.Sequential

abbrev Arg : sig.Ty := .prod Addr Addr
abbrev Ret : sig.LTy := .arr Addr
abbrev Entry : sig.LTy := .arr Arg
abbrev I := model ℕ

def first {Γ : Ctx sig} (v : Tm sig .pure Γ Arg) : Tm sig .pure Γ Addr :=
  .letpair v (.var (.s .z))

def round (Γ : Ctx sig) : Lbl sig Γ (.prod Ret Entry) Entry :=
  .lam (.op SEOp.ch .unit (.case (.var .z)
    (.app (.fst .stoup) (first (.var (.s (.s .z)))))
    (.app (.snd .stoup) (.var (.s (.s .z))))))

def left : RTm I [] Ret (.lab Entry) :=
  .fix (.slet (.lam (.app .stoup (.var .z))) .stoup) (embed I (round []))

def middle : RTm I [Addr] Ret (.lab Entry) :=
  .fix (.slet (.lam (.app .stoup (.var (.s .z)))) .stoup) (embed I (round [Addr]))

def right : RTm I [] Ret (.lab Entry) :=
  .fix (.slet .stoup .stoup) (embed I (.slet .stoup (round [])))

def exit : LTyR I [] Ret := .arr Addr .top .one

def handler (P : Assn I [Addr]) : LTyR I [Addr] Ret :=
  .arr Addr ((Assn.eqTop (.var .z)).and P.wk) .none

def entry (P : Assn I [Addr]) : LTyR I [Addr] Entry :=
  .arr Arg ((Assn.eq (first (.var .z)) (.var (.s .z))).and P.wk) .none

def structureOfCut : Spine := .fix (.slet .leaf .independent) .leaf

end SSA.WitnessCuts.Example
