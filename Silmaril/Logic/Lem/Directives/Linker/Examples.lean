module

public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Directives.Linker.Combinators
public import Silmaril.Logic.Lem.Directives.Linker.Thms
public import Silmaril.Logic.Lem.Shallow.Thms
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Kernel replay of inline expansion from two Lem files -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Examples
open Elaboration Shallow

/-- Adding the token interpretations changes no declaration rules. -/
theorem combinators_account (t : Surface.Target) (node : Surface.DeclNode) :
    Accounts t ((rules t).union (combinators t) rfl) node :=
  Accounts.union (q := combinators t) .self ⟨fun h => False.elim h, fun h => False.elim h⟩ rfl

/-- Function.lem lines 27–28 at Lem revision 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. -/
def inputs := lem_files% [
  "use.lem" => "open import Function assert first : const true false",
  "function.lem" => "val const : forall 'a 'b. 'a -> 'b -> 'a
let inline const x y = x"]

def project := lem_link% inputs with (rules .isabelle) Core.TypeModel.unit
  (adapter .isabelle Core.TypeModel.unit).hooks

def first := lem_claim% project.development ["Use", "first"]

theorem checked : linkSourcesWith _ _ (adapter .isabelle Core.TypeModel.unit).hooks _ = .ok project :=
  inputs.link_ok (by decide +kernel)

theorem expanded : first.claim.term = .bool true := by lem_rfl

theorem holds : first.Holds := by
  rw [NamedClaim.Holds, Claim.run, expanded]
  rfl

end Silmaril.Logic.Lem.Directives.Linker.Examples
