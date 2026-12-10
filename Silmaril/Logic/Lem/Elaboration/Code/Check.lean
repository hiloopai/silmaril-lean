module

public import Silmaril.Logic.Lem.Elaboration.Code.Defs
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Check obligations against the preceding definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

structure Definition (w : World) (ns : Namespace) (e : Surface.Expr) (spec : Option Signature) where
  sig : Signature
  body : Checked w ns sig.params [] Fin.elim0 e.val sig.result
  agrees : Agrees spec sig

def checkDefinitionWith (fuel : Nat) (w : World) (hook : ExpressionHook w) (ns : Namespace) (e : Surface.Expr) :
    (spec : Option Signature) → Check (Definition w ns e spec)
  | some sig => do return ⟨sig, ← checkBodyWith fuel w hook ns sig e, rfl⟩
  | none => do
    let ⟨a, t⟩ ← synthWith w hook ns [] fuel [] Fin.elim0 e none
    return ⟨⟨[], a⟩, t, rfl⟩

def compileWith (fuel : Nat) (w : World) (hooks : Hooks w.rules w.types) :
    (jobs : List Job) → Check (Σ v, Code w jobs v)
  | [] => .ok ⟨w, .done w⟩
  | .install s d p :: jobs => do
    let recur := fun ps => synthWith w (hooks.expression w rfl rfl) s.visible ps fuel
    let some result := hooks.install w rfl rfl s d p recur
      | reject d.span "planned declaration has no typed installer"
    let i ← result
    if ok : p.provided s w i.world then
      let ⟨v, rest⟩ ← compileWith fuel i.world (hooks.forward i.extension) jobs
      return ⟨v, .install i ok rest⟩
    else reject d.span "adapter failed to supply a fresh symbol at its declared signature"
  | .definition k ns spec e :: jobs =>
    match h : w.lookup k with
    | some _ => reject e.span s!"duplicate global identity {repr k}"
    | none => (checkDefinitionWith fuel w (hooks.expression w rfl rfl) ns e spec).bind fun d => do
      let ⟨v, rest⟩ ← compileWith fuel (w.extend k d.sig.scheme d.body.term) hooks jobs
      return ⟨v, .defn d.sig d.body d.agrees h rest⟩
  | .claim _ ns _ e :: jobs =>
    (checkBodyWith fuel w (hooks.expression w rfl rfl) ns ⟨[], .bool⟩ e).bind fun t => do
      let ⟨v, rest⟩ ← compileWith fuel w hooks jobs
      return ⟨v, .claim t rest⟩

def checkDefinition (fuel : Nat) (w : World) :=
  checkDefinitionWith fuel w (({} : Hooks w.rules w.types).expression w rfl rfl)

def compile (fuel : Nat) (w : World) := compileWith fuel w {}

end Silmaril.Logic.Lem.Elaboration
