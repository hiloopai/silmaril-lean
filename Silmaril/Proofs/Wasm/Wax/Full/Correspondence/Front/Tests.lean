module

public import Silmaril.Wasm.Wax.Full.Correspondence.Front.Thms
import Silmaril.Wasm.Wax.Full.Parse.BlockComment.Thms
import Silmaril.Wasm.Wax.Full.LexInt.Steps.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Correspondence.Front

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Correspondence

public theorem partialFieldGap (selection : Options → Source → Source → Prop) :
    parseString "/**/" = .ok [] ∧ ¬ Front (partialFieldGrammar selection) := by
  let s := "/**/"
  have success : lexString s = .ok #[⟨.eof,⟨4,4⟩⟩] := by
    apply Parse.BlockComment.lex_eq (xs := []) (Parse.Fields.bytes s)
    · exact Parse.BlockComment.Steps.block (tail := []) .last rfl .done
    · exact LexInt.Steps.end_rule (by simp)
  constructor
  · change parseBytes s.toUTF8 = _
    unfold lexString at success
    simp only [parseBytes, success]
    exact Parse.Fields.parseTokens_eq Parse.Fields.simple .nil (l := ⟨4,4⟩) rfl
  intro h
  obtain ⟨xs,ht,_⟩ := ((front_iff_stages.mp h).lexical s _).mp success
  have win : Lex.best (Parse.Fields.source s.toList).chars 0 = some (.blockComment,2) :=
    Parse.BlockComment.best rfl rfl
  cases ht with
  | quoted q _ => cases q <;> simp_all
  | _ => simp_all

end Silmaril.Proofs.Wasm.Wax.Full.Correspondence.Front
