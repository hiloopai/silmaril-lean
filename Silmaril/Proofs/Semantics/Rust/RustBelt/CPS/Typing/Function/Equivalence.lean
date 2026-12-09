module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Subtype.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Transport.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS.Typing
open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem external_sat_subset (E required : ExternalCtx) (L : LocalCtx) (incl : required ⊆ E) :
    ExternalCtxSat (GF := GF) E L required :=
  external_sat_of_inclusions E L required (fun _ member => lctx_lft_incl_external E L (incl member))

private theorem subtype_append (E extra : ExternalCtx) (L : LocalCtx) {a b : PackedType GF}
    (sub : subtype E L a b) : subtype (E ++ extra) L a b := by
  have sat := external_sat_subset (GF := GF) (E ++ extra) E L (fun _ member => List.mem_append_left _ member)
  intro q
  iintro HL
  ihave #Hsub := sub q $$ HL
  ihave #Hsat := sat q $$ HL
  iintro !> #HE
  ihave #Hprefix := Hsat $$ HE
  iapply Hsub $$ Hprefix

theorem fn_eqtype {A : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (source target : A → FunctionParams GF n)
    (args : ∀ x, List.Forall₂ (eqtype E L) (target x).args.toList (source x).args.toList)
    (result : ∀ x, eqtype E L (source x).result (target x).result)
    (external : ∀ x call, (source x).external call = (target x).external call) :
    eqtype E L (packedFunction source) (packedFunction target) := by
  have forward (a b : A → FunctionParams GF n)
      (args : ∀ x, List.Forall₂ (eqtype E L) (b x).args.toList (a x).args.toList)
      (result : ∀ x, eqtype E L (a x).result (b x).result)
      (external : ∀ x call, (a x).external call = (b x).external call) :
      subtype E L (packedFunction a) (packedFunction b) := by
    apply fn_subtype_map E L a b id
    intro x call
    let extra := (b x).external call
    refine ⟨?_, (args x).imp (fun h => subtype_append E extra L h.1), subtype_append E extra L (result x).1⟩
    rw [id_eq, external x call]
    exact external_sat_subset _ _ _ (fun _ member => List.mem_append_right _ member)
  refine ⟨forward source target args result external, forward target source ?_ ?_ ?_⟩
  · exact fun x => (args x).symm (fun same => ⟨same.2, same.1⟩)
  · exact fun x => ⟨(result x).2, (result x).1⟩
  · exact fun x call => (external x call).symm

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
