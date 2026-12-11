module

public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Check
public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Check
public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Constructor
public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Resolver

/-! # Checked datatype and record hooks for the standard Lem file linker -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

def Runtime.expression {P : Prepared} {w : World} (C : Runtime P w) : ExpressionHook w
  | ns, ps, go, ls, Γ, ⟨span, node⟩, hint =>
    match eq : project ns ls node with
    | some ⟨body, h⟩ => some <| do
      let e := {span, val := body : Surface.Expr}
      let ⟨a, u⟩ ← go ls Γ e hint
      let child := (e, u.term)
      return ⟨a, C.checked u.term [premise child]
        (Step.split (w := w.frame) (ps := ps) (ls := ls) child h) (Runtime.lowerOne e u)⟩
    | none => match node with
      | .field e p => some (C.selectTerminal go e p (Projects.terminal eq))
      | .record base fs => some (C.recordExpr go Γ span base fs hint)
      | .ident p =>
        if !ls.contains p.root.val && P.sized ns p then some (C.constructor Γ p hint) else none
      | .app fn x => C.application Γ go fn x hint
      | _ => none

/-- Keep both the expected record key and the scope of each supplied
field. Multi-argument constructors can constrain each earlier slot. -/
def Runtime.expressionGroup {P : Prepared} {w : World} (C : Runtime P w) : GroupExpressionHook w
  | _, _, go, _, Γ, δ, ⟨span, .record base fs⟩, hint, group =>
    some (C.recordExprKeys Γ go δ span base fs hint group)
  | _, _, go, _, Γ, δ, ⟨_, .app f x⟩, hint, group =>
    Runtime.groupedApplication Γ go δ f x hint group
  | _, _, _, _, _, _, _, _, _ => none

/-- Use with Adapter.combine or supply an inclusion from the shared policy. -/
def Prepared.adapter (P : Prepared) (t : Surface.Target) : Elaboration.Adapter (P.rules t) P.types :=
  fun r i => {
    plan := P.plan
    install w hr hd s d p _ := P.install r i.rules.2.2.1 w hr hd s d p
    expressionGroup _ hr hd := Runtime.expressionGroup ⟨t, r, hr, hd, hd.symm ▸ i⟩
    expression _ hr hd := Runtime.expression ⟨t, r, hr, hd, hd.symm ▸ i⟩ }

/-- Convenience entry point for this component alone. Combined clients prepare
the same set of files and pass their combined hooks to linkFilesWith. -/
def linkSources (t : Surface.Target) (I : TypeModel) (sources : Sources) :
    Check (Σ P : Prepared, SourceDevelopmentWith (P.rules t) P.types sources) :=
  match h : parseSources sources with
  | .error e => .error e
  | .ok fs => do
    let P ← prepare t I fs
    let dev ← linkFilesWith (P.rules t) P.types (P.adapter t).hooks fs
    return ⟨P, fs, h, dev⟩

end Silmaril.Logic.Lem.Datatype.Adapter
