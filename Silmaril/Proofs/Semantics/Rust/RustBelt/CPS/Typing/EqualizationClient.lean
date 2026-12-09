module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Variance.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed Lifetime
open CPS.Typing.Shared.UniqueRef
open Iris Iris.BI Iris.Std

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem type_jump_equalized_unique (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (frame : TypeCtx GF) (κ parent : Lft) (ty : PackedType GF) (k v : Value)
    (member : (⟨k, L, 1, fun args => .hasty args[0].toExpr (packedUniqueRef parent ty).own :: frame⟩ :
      ContCtxEntry GF) ∈ C) :
    ⊢ typedBody E ((κ, [parent]) :: L) C (.hasty v.toExpr (packedUniqueRef κ ty).own :: frame)
      (.app k.toExpr [v.toExpr]) := by
  let E' := equalizedExternal E κ parent
  let source := packedUniqueRef κ ty
  let target := packedUniqueRef parent ty
  let entry : ContCtxEntry GF := ⟨k, L, 1, fun args => .hasty args[0].toExpr target.own :: frame⟩
  have eqLft : LocalLifetimeEq (GF := GF) E' L κ parent :=
    equalized_external_lft_eq E L κ parent
  have refl := subtype_refl E' L ty
  have eqRef := uniq_proper E' L κ parent ty ty eqLft ⟨refl, refl⟩
  have convert : TypeCtxIncl E' L [.hasty v.toExpr source.own] [.hasty v.toExpr target.own] :=
    subtype_tctx_incl E' L v.toExpr source.own target.own (subtype_ownership E' L source target eqRef.1)
  apply type_equivalize_lft E L C _ κ parent _
  exact type_jump E' C entry [v.toExpr] (Vector.singleton v) (.cons (.inr rfl) .nil) member
    (tctx_incl_frame_r E' L frame convert)

private theorem fresh_intersection_ne_parent (parent : Lft) (a : AtomicLft) :
    lifetimeWithParents [parent] a ≠ parent := by
  induction parent using ListPerm.ind with
  | mk names =>
    intro equal
    simp only [lifetimeWithParents, List.foldr_cons, List.foldr_nil, lft_intersect,
      static, disjUnion_empty_right] at equal
    change ListPerm.ofList (names ++ [a]) = ListPerm.ofList names at equal
    have perm : (names ++ [a]).Perm names := Quotient.exact equal
    simpa using perm.length_eq

theorem equalized_fresh_parent_loan (parent : Lft) (q : Qp) :
    ⊢ lftCtx -∗ lft_tok (GF := GF) G.atomicName q parent ={⊤}=∗
      ∃ a : AtomicLft, ⌜lifetimeWithParents [parent] a ≠ parent⌝ ∗
        lifetimeIncl (lifetimeWithParents [parent] a) parent ∗
        lifetimeIncl parent (lifetimeWithParents [parent] a) ∗
        ∃ p : Qp, lft_tok G.atomicName p (lifetimeWithParents [parent] a) ∗
          (lft_tok G.atomicName p (lifetimeWithParents [parent] a) ={⊤}=∗ lft_tok G.atomicName q parent) := by
  iintro #HLft Hparent
  have registered : lftCtx (GF := GF) = recursive_lifetime_ctx G.atomicName G.intersectionName := rfl
  ihave #Hregistry := HLft
  isimp only [registered] at Hregistry
  imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ CoPset.subseteq_top $$ Hregistry with
    ⟨%a, Hfresh, #Hend⟩
  let κ := lifetimeWithParents [parent] a
  ihave Hentry : iprop(localLifetimeAt (GF := GF) 1 κ [parent]) $$ [Hfresh]
  · iunfold localLifetimeAt
    iexists ({a} : Lft)
    iframe Hfresh Hend
    ipureintro
    rfl
  imod lctx_equalize_lft 1 κ parent $$ HLft Hentry with ⟨#Hforward, #Hback⟩
  have incl : lifetimeIncl (GF := GF) parent κ = lft_incl G.atomicName parent κ := rfl
  ihave #Hincl := Hback
  isimp only [incl] at Hincl
  imod lft_incl_acc G.atomicName parent κ q ⊤ CoPset.subseteq_top $$ Hincl Hparent with
    ⟨%p, Hloan, Hclose⟩
  imodintro
  iexists a
  isplitl []
  · ipureintro
    exact fresh_intersection_ne_parent parent a
  iframe Hforward Hback
  iexists p
  iframe

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
