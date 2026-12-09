module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Call.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Call.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Let.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.LayoutCallExample
open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem read_extract : LayoutExtract external locals readInstruction.input readSource readFrame := by
  let field : LayoutResource Scope := .hastyLayout fieldPath (.owned allocation (.plain (.box payload)))
  have unfoldProduct : LayoutIncl external locals readSource [callable, firstField, field, otherOwner, flagOwner] :=
    .frameLeft [callable] (.frameRight [otherOwner, flagOwner] (.split mode productPath fields))
  have select : [callable, firstField, field, otherOwner, flagOwner].Perm (field :: readFrame) :=
    List.perm_middle (a := field) (l₁ := [callable, firstField]) (l₂ := [otherOwner, flagOwner])
  exact unfoldProduct.trans (.trans (.perm select)
    (.frameRight readFrame (.ownedContents fieldPath allocation (.box payload))))

theorem call_extract : LayoutExtract (external.replace Substitution.weakenVal) (locals.replace Substitution.weakenVal) (site.inputs callSignature)
    (readInstruction.output ++ readFrame.subst Substitution.weakenVal) (callFrame.subst Substitution.weakenVal) := by
  let argument : LayoutResource ReadScope :=
    .plain (.hasty (.root (.var .here)) (.box (payload.subst Substitution.weakenVal)))
  let rest := [callable, readAccess.output fieldPath, firstField].map (LayoutResource.subst Substitution.weakenVal)
  let flagEntry := flagOwner.subst Substitution.weakenVal
  let otherEntry := otherOwner.subst Substitution.weakenVal
  let emptyField := (readAccess.output fieldPath).subst Substitution.weakenVal
  let fnEntry := callable.subst Substitution.weakenVal
  let firstEntry := firstField.subst Substitution.weakenVal
  have order : ([emptyField, argument, fnEntry, firstEntry, otherEntry, flagEntry] : LayoutResources ReadScope).Perm
      (argument :: flagEntry :: rest ++ [otherEntry]) :=
    ((List.Perm.swap argument emptyField _).trans
      ((List.Perm.swap fnEntry emptyField _).cons argument)).trans
      ((List.perm_middle (a := flagEntry) (l₁ := [fnEntry, emptyField, firstEntry, otherEntry])
        (l₂ := [])).cons argument)
  have borrow := (LayoutIncl.borrow (E := external) (L := locals)
    otherPath (.cells 1) (.plain .integer) lifetime).subst Substitution.weakenVal
  have inputs : site.inputs callSignature = [argument, flagEntry] := rfl
  unfold LayoutExtract
  rw [inputs]
  exact LayoutIncl.trans (.perm order) (.frameLeft (argument :: flagEntry :: rest) borrow)

theorem payload_requirements :
    payload.callRequirements slots = some ⟨[lifetime, lifetime],
      [(lifetime, parent), (lifetime, lifetime), (lifetime, lifetime)]⟩ :=
  rfl

theorem external_certificate : signature.ExternalCertificate selection external locals [lifetime] slots := by
  let child := lifetime.replace Substitution.weakenLft
  let target := parent.replace Substitution.weakenLft
  let fresh : LftTerm (.lft :: Scope) := .var .here
  let available := freshCallEdges [lifetime] ++ external.replace Substitution.weakenLft
  let callerLocals := locals.replace Substitution.weakenLft
  have callerEdge : LifetimeIncl available callerLocals child target :=
    .externalEdge (List.mem_cons_of_mem _ List.mem_cons_self)
  have selfEdge : LifetimeIncl available callerLocals child child := .refl child
  have lentEdge : LifetimeIncl available callerLocals fresh child := .externalEdge List.mem_cons_self
  refine ⟨[(child, target),
    (child, target), (child, child), (child, child), (fresh, child), (fresh, child), (fresh, target),
    (child, target), (child, child), (child, child), (fresh, child), (fresh, child)], rfl, ?_⟩
  have result : ExternalSat available callerLocals
      [(child, target), (child, child), (child, child), (fresh, child), (fresh, child)] :=
    .cons callerEdge (.cons selfEdge (.cons selfEdge (.cons lentEdge (.cons lentEdge .nil))))
  exact .cons callerEdge (.cons callerEdge (.cons selfEdge (.cons selfEdge
    (.cons lentEdge (.cons lentEdge (.cons (.trans lentEdge callerEdge) result))))))

theorem concrete_compatible (width : Nat) : slots.Compatible (instantiateType width) SlotRequirements.empty := by
  intro i req defined
  cases i with
  | here => cases defined; rfl
  | there _ => cases defined

private theorem call_tail_at (env : Env GF ReadScope) (valid : (slots.weaken .val).Valid env) :
    ⊢ (readInstruction.tailJudgment [receiver] readFrame site.code).at env := by
  let k := receiver.subst Substitution.weakenVal
  let live := lifetime.replace Substitution.weakenVal
  have alive : ∀ κ ∈ [live], LifetimeAlive (external.replace Substitution.weakenVal)
      (locals.replace Substitution.weakenVal) κ := by
    intro κ mem
    exact (List.mem_singleton.mp mem).symm ▸
      .localEntry List.mem_cons_self (fun _ impossible => nomatch impossible)
  have checked : callSignature.ExternalCertificate site.selected (external.replace Substitution.weakenVal)
      (locals.replace Substitution.weakenVal) [live] (slots.weaken .val) := by
    simpa only [callSignature, site, live, selection, Vector.map_singleton, List.map_cons, List.map_nil] using
      external_certificate.subst_of_slots Substitution.weakenVal (slots.weaken_compatible .val)
  apply layout_call_of_slots (GF := GF) (E := external.replace Substitution.weakenVal)
    (L := locals.replace Substitution.weakenVal)
    (C := [k]) (rest := callFrame.subst Substitution.weakenVal)
    callSignature site [live] k.demand _ alive checked call_extract List.mem_cons_self (.perm (.refl _)) env valid
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem tail_code (env : Env GF Scope) (result : Value) :
    site.code.interp (env.extend (s := .val) result) =
      (tail.resolve env).code.interp (env.extend (s := .val) result) := by
  rw [LetTail.interp_result]
  have stable (v : Value) (name : String) (replacement : Expr) :
      v.toExpr.subst name replacement = v.toExpr :=
    subst_eq_self_of_closed _ name replacement v.closed (by simp)
  have markerStable (name : String) (replacement : Expr) : endLifetimeExpr.subst name replacement = endLifetimeExpr :=
    subst_eq_self_of_closed _ name replacement (scope := []) (by rfl) (by simp)
  simp [LayoutCallSite.code, site, LayoutCode.interp, LayoutPath.interp, Path.interp,
    callPaths, endCallCont, endCallBody, Expr.substBinder, tail, LayoutLetTail.resolve, LetTail.interp,
    closeCaptures, Expr.letIn, Expr.subst, Expr.substEach, Binder.names, Binder.name?, stable, markerStable]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem program_valid (env : Env GF Scope) (valid : slots.Valid env) : ⊢ program.at env :=
  layout_let_captures_extract_at readInstruction tail [receiver] readSource readFrame site.code env
    (readAccess.deref fieldPath (.box payload) env)
    (fun arg => call_tail_at (env.extend (s := .val) arg) (valid.weaken (b := .val) arg))
    (tail_code env) (read_extract.interp env)

theorem checked_at_width (env : Env GF Ambient) (n : Nat) : ⊢ program.at (atWidth env n) :=
  program_valid (atWidth env n) (by
    have instantiated : Substitution.environment (instantiateType n) env = atWidth env n :=
      Substitution.environment_single (b := .type) (concrete n) env
    rw [← instantiated]
    exact (concrete_compatible n).valid_environment (SlotRequirements.empty_valid env))

theorem continuation_post (env : Env GF Scope) (result : Value) :
    (receiver.interp env).inputs #v[result] =
      .hasty result.toExpr (Typing.packedBox (payload.interp env).ty) :: callFrame.interp env := by
  change .hasty result.toExpr (Shared.OwnedPointer.packedBox
      ((payload.subst Substitution.weakenVal).interp (env.extend (s := .val) result)).ty).own ::
    (callFrame.subst Substitution.weakenVal).interp (env.extend (s := .val) result) = _
  rw [LayoutResources.interp_subst, Ty.interp_subst, Substitution.environment_weakenVal, Shared.OwnedPointer.packedBox_own]
  rfl

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample
