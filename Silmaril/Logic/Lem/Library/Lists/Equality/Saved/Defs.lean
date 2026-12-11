module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Comparison.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Thms
public import Silmaril.Logic.Lem.Library.Lists.Equality.Thms

/-! # Recognizing the polymorphic fold stored for List.listEqualBy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Equality.Saved

open Core Elaboration Recursion.Spine.Ordered
open Standard.VerifiedTargets.Emitted.Comparison (Match match?)
open scoped Core

abbrev elt : Ty 1 := .param 0
abbrev items : Ty 1 := .list elt
abbrev ty := (Basic.cmpTy elt).arr (Basic.cmpTy items)
abbrev state := items.prod ty

variable (w : World) {d} {Γ : Ctx 1 d}

def base : Term w.frag Γ ty :=
  .lam (.lam (.lam (lem_app% (inspect w.data w.lists elt ty)
    [.var 0, .lam (.lam (.lam (.bool true))), .lam (.lam (.lam (.lam (.lam (.bool false))))),
     .var 2, .var 1, .var 0])))

/-- The fold state is the left tail and a function taking the original
three parameters. The inner inspection selects the right tail. -/
def step : Term w.frag Γ (elt.arr (state.arr state)) :=
  .lam (.lam (lem_app% ((Data.pair items ty).map w.data)
    [lem_app% ((Core.Lists.cons elt).map w.lists) [.var 1, .app ((Data.fst items ty).map w.data) (.var 0)],
     .lam (.lam (.lam (lem_app% (inspect w.data w.lists elt ty)
       [.var 0, .lam (.lam (.lam (.bool false))),
        .lam (.lam (.lam (.lam (.lam (lem_app% ((Data.cond .bool).map w.data)
           [lem_app% (.var 2) [.var 9, .var 4],
            lem_app% (.app ((Data.snd items ty).map w.data) (.var 8))
              [.var 2, .app ((Data.fst items ty).map w.data) (.var 8), .var 3], .bool false]))))),
        .var 2, .var 1, .var 0])))]))

def body : Body w.frag ⟨1,ty⟩ :=
  .lam (.lam (lem_app% ((Data.snd items ty).map w.data)
    [lem_app% ((Core.Lists.foldr elt state).map w.lists)
      [step w, lem_app% ((Data.pair items ty).map w.data) [((Core.Lists.nil elt).map w.lists), base w],
       .var 0], .var 1, .var 0]))

/-- Conjunction has already lowered to a conditional. Require the retained
body (including its recursive call) at its entire scheme. -/
abbrev Checked := Match ["List","listEqualBy"] (body w)

def check? : Option (Checked w) := match? ["List","listEqualBy"] (body w)

end Silmaril.Logic.Lem.Library.Lists.Equality.Saved
