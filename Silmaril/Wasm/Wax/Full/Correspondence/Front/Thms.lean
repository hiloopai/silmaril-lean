module

public import Silmaril.Wasm.Wax.Full.Correspondence.Front.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Fields.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Correspondence.Front.Composition

public section

namespace Silmaril.Wasm.Wax.Full.Correspondence

/-- Necessary and sufficient obligations for the full contract. In particular
no separate proof about invalid byte inputs is required of a grammar. -/
theorem front_iff_stages {g : Grammar} : Front g ↔ FrontStages g :=
  Proofs.Wasm.Wax.Full.Correspondence.Front.stages_iff

variable {s : String} {raw : Source}

variable {selection : Options → Source → Source → Prop}

open Parse.Fields in
/-- Build a whole-file witness directly from the existing located judgments. -/
theorem partialFieldGrammar.ofBody {xs : List LToken}
    (ht : Lexemes (source s.toList) 0 xs) (hb : Body (WithLiterals Simple) xs raw) :
    (partialFieldGrammar selection).raw s raw := by
  let l : Loc := ⟨s.toUTF8.size,s.toUTF8.size⟩
  exact ⟨(xs ++ [LToken.mk .eof l]).toArray, ⟨xs, ht, by simp [l]⟩, xs, l, hb, by simp⟩

/-- Positive parsing coverage. Absence of a derivation says nothing about rejection. -/
theorem partialFieldGrammar.parse (h : (partialFieldGrammar selection).raw s raw) :
    parseString s = .ok raw :=
  Proofs.Wasm.Wax.Full.Correspondence.Front.partialFieldRaw h

end Silmaril.Wasm.Wax.Full.Correspondence
