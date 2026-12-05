module

import Silmaril.Cerberus.Bmc.CoreStoreValue.Thms
import Silmaril.Cerberus.Bmc.CoreActionMetadata.Defs
import Silmaril.Cerberus.Elaboration.Constants.Defs
meta import Silmaril.Cerberus.Bmc.CoreStoreValue.Defs
meta import Silmaril.Cerberus.Bmc.CoreActionMetadata.Defs

namespace Silmaril.Tests.Cerberus.BmcCoreStoreValue

open Silmaril.Cerberus
open Core.Dynamics Bmc.CoreStoreValue

private def file : Program := ⟨none, .normal, ∅, ∅, ∅, [], ∅, ∅, ∅, ∅, ∅⟩
private def valueSym : Sym := ⟨⟨[]⟩, 2, .id "definition"⟩
private def valueRef : Sym := ⟨⟨[]⟩, 2, .id "use"⟩
private def ptr : TypedPure := .mk [] (.object .pointer) (.sym ⟨⟨[]⟩, 3, .none⟩)
private def intType : Ctype := .mk [] (.basic (.integer (.signed .int)))
private def literal (n : Int) : TypedPure := .mk [] (.loaded .integer) (.val (.loaded (.specified (.integer n))))
private def symbol : TypedPure := .mk [] (.loaded .integer) (.sym valueRef)
private def storeOf (ty : Ctype) (rhs : TypedPure) : StoreSyntax Unit :=
  .mk .pos (.mk .unknown () (.store false (.mk [] .ctype (.val (.ctype ty))) ptr rhs .na))
private def store := storeOf intType
private def use (v : Val) : Env := (∅ : Env).insert valueSym v

#guard evaluate file ∅ (store (literal (-17))) == some (-17)
#guard evaluate file (use (.loaded (.specified (.integer 63)))) (store symbol) == some 63
#guard evaluate file (use (.loaded (.specified (.integer (-4))))) (store symbol) == some (-4)
#guard (evaluate file ∅ (store symbol)).isNone
#guard (evaluate file (use (.object (.integer 63))) (store symbol)).isNone
#guard (evaluate file (use (.loaded (.unspecified intType))) (store symbol)).isNone
#guard (evaluate file ∅ (store (.mk [] (.loaded .integer) (.val (.loaded (.unspecified intType)))))).isNone
#guard (evaluate file ∅ (store (.mk [] (.loaded .integer) (.ctor .specified [])))).isNone
#guard (evaluate file ∅ (storeOf (.mk [] (.basic (.integer (.unsigned .int)))) (literal 5))).isNone
#guard (evaluate file ∅ (store (.mk [] (.object .integer) (.val (.loaded (.specified (.integer 5))))))).isNone

example (n : Int) : operand (store (literal n)) = some (Elaboration.Constants.loadedInteger n) := rfl

-- The same source tree supplies occurrence IDs/static metadata and the actual
-- RHSs. The concrete environment supplies the symbol value, not its syntax.
private abbrev Expr := Core.Expr Codec.wireModel Unit Core.BaseType Sym
private def body : Expr := .mk [] (.sseq (.mk [] (.base (none, .unit)))
  (.mk [] (.action (store (literal (-17))))) (.mk [] (.action (store symbol))))
private def idsOf : Bmc.CoreActionMetadata.Ids
  | [0] => some 22
  | [1] => some 9
  | _ => none

#guard match Bmc.CoreActionMetadata.generate (σ := Unit) (fun _ => none) idsOf body ⟨[], [], []⟩ with
  | none => false
  | some g =>
    let leaves := Bmc.CoreActionMetadata.occurrences [] body
    let env := use (.loaded (.specified (.integer 63)))
    g.rows.map (fun (path, entry) => (entry.id, (leaves.lookup path).bind (evaluate file env))) ==
      [(22, some (-17)), (9, some 63)]

-- The resolved value agrees with Core evaluation at every positive depth.
example (env : Env) (n : Int) (depth : Nat)
    (h : env.lookup valueRef = some (.loaded (.specified (.integer n)))) :
    evaluate file env (store symbol) = some n := by
  apply (evaluate_iff file env (store symbol) n depth).mpr
  refine ⟨.mk [] () (.sym valueRef), (operand_iff _ _).mp rfl, ?_⟩
  simp [evalUpdate, h]
  rfl

end Silmaril.Tests.Cerberus.BmcCoreStoreValue
