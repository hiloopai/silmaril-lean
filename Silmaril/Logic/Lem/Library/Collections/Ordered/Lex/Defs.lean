module

public import Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Comparison.Defs

/-! # The polymorphic fold stored for List.lexicographicCompareBy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Ordered.Lex
open Core Elaboration Consumer
open Recursion.Spine.Ordered (inspect)
open Standard.VerifiedTargets.Emitted.Comparison (cond)
open ToIsabelle.Basic.Order (tags)
open scoped Core

abbrev items := elem.list
abbrev fn := ty items
abbrev state := items.prod fn

variable {w : World} (T : Standard.VerifiedTargets.Emitted.Order.Inputs w) {d} {Γ : Ctx 1 d}

/-- Exhaustive coordinates from the original three constructors. -/
def labels : Ordering ≃ Label w := Equiv.ulift.symm.trans T.view.symm

def tag (o : Ordering) : Term w.frag Γ result :=
  .global ⟨_, (T.ctor o).val, fun _ => .bool⟩

def hit (o : Ordering) (x : Term w.frag Γ result) : Term w.frag Γ .bool :=
  let test := Datatype.Group.useOp T.ops Datatype.Adapter.anchor (0 : Fin 1) (tags.symm o) (fun _ => .bool) .test
  cond (.app test x) (.bool true) (.bool false)

/-- The compiled match retains the first row as its unreachable fallback. -/
def rows (x tail : Term w.frag Γ result) : Term w.frag Γ result :=
  cond (hit T .lt x) (tag T .lt)
    (cond (hit T .gt x) (tag T .gt) (cond (hit T .eq x) tail (tag T .lt)))

def base : Term w.frag Γ fn :=
  .lam (.lam (.lam (lem_app% (inspect w.data w.lists elem fn)
    [.var 0, .lam (.lam (.lam (tag T .eq))), .lam (.lam (.lam (.lam (.lam (tag T .lt))))),
     .var 2, .var 1, .var 0])))

/-- The accumulator holds the left tail and the recursive function.
The right tail is bound by the second list inspection. -/
def step : Term w.frag Γ (elem.arr (state.arr state)) :=
  .lam (.lam (lem_app% ((Data.pair items fn).map w.data)
    [lem_app% ((Core.Lists.cons elem).map w.lists) [.var 1, .app ((Data.fst items fn).map w.data) (.var 0)],
     .lam (.lam (.lam (lem_app% (inspect w.data w.lists elem fn)
       [.var 0, .lam (.lam (.lam (tag T .gt))),
        .lam (.lam (.lam (.lam (.lam (rows T (lem_app% (.var 2) [.var 9, .var 4])
          (lem_app% (.app ((Data.snd items fn).map w.data) (.var 8))
            [.var 2, .app ((Data.fst items fn).map w.data) (.var 8), .var 3])))))),
        .var 2, .var 1, .var 0])))]))

def body : Body w.frag ⟨1, fn⟩ :=
  .lam (.lam (lem_app% ((Data.snd items fn).map w.data)
    [lem_app% ((Core.Lists.foldr elem state).map w.lists)
      [step T, lem_app% ((Data.pair items fn).map w.data) [((Core.Lists.nil elem).map w.lists), base T],
       .var 0], .var 1, .var 0]))

def orderingJob : Job → Bool
  | .install s d _ => s.path == ["Basic_classes"] && Directives.Linker.OrderingTokens.schema d.val
  | _ => false

abbrev key : Key := ["List", "lexicographicCompareBy"]
abbrev Checked := Standard.VerifiedTargets.Emitted.Comparison.Match key (body T)

def check? : Option (Checked T) := Standard.VerifiedTargets.Emitted.Comparison.match? key (body T)

end Silmaril.Logic.Lem.Library.Collections.Ordered.Lex
