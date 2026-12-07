module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Alloc.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Call.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample
open Iris Iris.BI Borrow

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem pointee_subtype : LayoutPointeeSubtype external locals sourceType targetType := by
  let outer : Ty Scope := .var .here
  let field (κ : LftTerm Scope) :=
    LayoutPointee.product (.cons (.plain outer) (.cons (.shared κ (.plain .integer)) .nil))
  exact .via (field long) (field short) (.product (.cons (.refl (.plain outer))
    (.cons (.shared (.externalEdge List.mem_cons_self) (.refl (.plain .integer))) .nil)))

theorem width_syntax_distinct : (.sizeOf sourceType : LayoutWidth Scope) ≠ .sizeOf targetType := by
  simp [sourceType, targetType, payload, long, short]

theorem extraction : LayoutExtract external locals (site.inputs signature) input frame :=
  ((LayoutExtract.box_here argumentPath pointee_subtype []).further (x := linear)).further (x := callable)

theorem site_inputs_singleton :
    site.inputs signature = [argumentPath.hasty (.box targetType)] := by
  rfl

theorem transfer : LayoutIncl (external.replace Substitution.weakenVal) (locals.replace Substitution.weakenVal)
    (site.result signature :: frame.subst Substitution.weakenVal) contract.demand :=
  .frameRight (frame.subst Substitution.weakenVal)
    (.owningSubtype (.box returnPath returnType) (.slice returnPath .full returnType) (.refl returnType))

private theorem external_certificate :
    signature.ExternalCertificate site.selected external locals [short] slots := by
  let edge : LftTerm (.lft :: Scope) × LftTerm (.lft :: Scope) :=
    (.var .here, short.replace Substitution.weakenLft)
  have available : LifetimeIncl (freshCallEdges [short] ++ external.replace Substitution.weakenLft)
      (locals.replace Substitution.weakenLft) edge.1 edge.2 := .externalEdge List.mem_cons_self
  exact ⟨[edge, edge], rfl, .cons available (.cons available .nil)⟩

theorem program_valid (env : Env GF Scope) (valid : slots.Valid env) : ⊢ program.at env := by
  have live : ∀ κ ∈ [short], LifetimeAlive external locals κ := by
    intro κ member
    exact (List.mem_singleton.mp member).symm ▸
      .localEntry List.mem_cons_self (fun _ impossible => nomatch impossible)
  exact layout_call_of_slots signature site [short] contract.demand
    List.mem_cons_self live external_certificate extraction List.mem_cons_self transfer env valid

theorem checked_at_width (env : Env GF Ambient) (width : Nat) : ⊢ program.at (atWidth env width) := by
  apply program_valid
  intro i requirements declared
  cases i with
  | here => cases declared; rfl
  | there _ => cases declared

theorem continuation_post (env : Env GF Scope) (r : Silmaril.Semantics.Rust.RustBelt.CPS.Value) :
    (contract.interp env).inputs #v[r] =
      let ty := (targetType.interp env).ty
      .hasty r.toExpr (ownPtrOwnership ty.size ty.size ty.own) :: frame.interp env := by
  let extended := env.extend (s := .val) r
  let ty := ((targetType.subst Substitution.weakenVal).interp extended).ty
  change .hasty r.toExpr (ownPtrOwnership ty.size ty.size ty.own) ::
    (frame.subst Substitution.weakenVal).interp extended = _
  simp only [ty, Ty.interp_subst, LayoutResources.interp_subst, extended, Substitution.environment_weakenVal]

theorem return_delete_valid : returnedDelete.Valid GF :=
  layout_delete _ _ returnPath (.sizeOf returnType) (.sizeOf returnType) (.typed returnType)
    (fun _ => ⟨rfl, rfl⟩)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample
