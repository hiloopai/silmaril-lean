module

public import Silmaril.Logic.Lem.Pattern.Partial.Parameter.Check
public import Silmaril.Logic.Lem.Pattern.Partial.Function.Thms

/-! # Check the original function rows before choosing its fallback -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Function
open Core Elaboration Linker

variable {P : Profile} {q r : Rules} {D : TypeModel} (part : Component (Partial.Function.rules P q) r D)
  {w : World} (hr : w.rules = some r) (lib : Imports w.frame) (ev : P.Evidence w.frame)
  {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}

def check (go : Recur w ns ps) (keys : Option (Keys.Context w ns ps))
    (span : Surface.Span) (row : Surface.Pattern × Surface.Expr) (rest : Expression.Rows)
    (hint : Option (Ty ps.length)) : Check (Synth w ns ps ls Γ (.cases none (row :: rest))) :=
  Parameter.checkRows hr lib ev go keys span row.1 [] (row :: rest) hint (.cases none (row :: rest))
    fun l s ts b cs u aligned arities law => part.rules.2.2.2 _ _ _ _ _ _ _ _ _
      (.inr (.cases (row :: rest) (by simp) lib ev l s ts b cs u aligned arities law))

def hooks (supply : (w : World) → w.rules = some r → w.types = D → Imports w.frame × P.Evidence w.frame) :
    Hooks (some r) D where
  expression w hr hd ns ps go ls Γ e hint :=
    match e with
    | ⟨span, .cases none (row :: rows)⟩ =>
      let (lib, h) := supply w hr hd
      some (check (ns := ns) (ps := ps) (ls := ls) (Γ := Γ) part hr lib h go none span row rows hint)
    | _ => none
  expressionGroup w hr hd ns ps go ls Γ δ e hint group :=
    match e with
    | ⟨span, .cases none (row :: rows)⟩ =>
      let (lib, h) := supply w hr hd
      let k : Option (Keys.Context w ns ps) := some ⟨go, ls, Γ, δ, group⟩
      let plain : Recur w ns ps := fun xs ctx t a => go xs ctx (δ.forward (ls := ls) xs ctx) t a none
      Keys.checkResult δ ⟨span, .cases none (row :: rows)⟩ group
        (some (check part hr lib h plain k span row rows hint))
    | _ => none

end Silmaril.Logic.Lem.Pattern.Partial.Function
