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

def checkDefinition (fuel : Nat) (w : World) (ns : Namespace) (e : Surface.Expr) :
    (spec : Option Signature) → Check (Definition w ns e spec)
  | some sig => do return ⟨sig, ← checkBody fuel w ns sig e, rfl⟩
  | none => do
    let ⟨a, t⟩ ← synth w ns [] fuel [] Fin.elim0 e none
    return ⟨⟨[], a⟩, t, rfl⟩

def compile (fuel : Nat) (w : World) : (jobs : List Job) → Check (Σ v, Code w jobs v)
  | [] => .ok ⟨w, .done w⟩
  | .definition k ns spec e :: jobs =>
    match h : w.lookup k with
    | some _ => reject e.span s!"duplicate global identity {repr k}"
    | none => (checkDefinition fuel w ns e spec).bind fun d => do
      let ⟨v, rest⟩ ← compile fuel (w.extend k d.sig.scheme d.body.term) jobs
      return ⟨v, .defn d.sig d.body d.agrees h rest⟩
  | .claim _ ns _ e :: jobs =>
    (checkBody fuel w ns ⟨[], .bool⟩ e).bind fun t => do
      let ⟨v, rest⟩ ← compile fuel w jobs
      return ⟨v, .claim t rest⟩

end Silmaril.Logic.Lem.Elaboration
