module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Null.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Thms
import Silmaril.Proofs.Logic.Lem.Library.Lists.Inline.Null

/-! # A polymorphic equation for the parsed Isabelle null replacement -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Null
open Core

theorem ordinary (δ : TyEnv 1) (l : List (δ 0).carrier) :
    finalWorld.runtime _ original.symbol δ l = l.isEmpty :=
  Proofs.ordinary δ l

theorem test (δ : TyEnv 1) (l : List (δ 0).carrier) :
    @Term.value _ finalWorld.types _ _ finalWorld.runtime replacement.term δ l = true ↔ l = [] :=
  Proofs.test δ l

theorem agrees :
    @Term.value _ finalWorld.types _ _ finalWorld.runtime replacement.term =
      finalWorld.runtime _ original.symbol := by
  funext δ xs
  exact Bool.eq_iff_iff.mpr ((test δ xs).trans (List.isEmpty_iff.symm.trans
    (congrArg (· = true) (ordinary δ xs).symm).to_iff))

theorem found : finalWorld.lookup ["List", "null"] = some ⟨_, original.symbol⟩ :=
  Proofs.found

@[expose] noncomputable def certificate : Directives.Linker.Verified finalWorld visible ["List", "null"] rhs :=
  ⟨sig, replacement, original.symbol, found, agrees⟩

theorem after {v : Elaboration.World} (e : Elaboration.Extension finalWorld v) :
    Directives.Linker.Denotes v.frame v.frame ["List", "null"] sig (replacement.term.map e.hom) := by
  have h : Directives.Linker.Denotes finalWorld.frame finalWorld.frame ["List", "null"] sig replacement.term :=
    ⟨rfl, original.symbol, found, agrees.symm⟩
  exact h.map (.id finalWorld) e

end Silmaril.Logic.Lem.Library.Lists.Inline.Null
