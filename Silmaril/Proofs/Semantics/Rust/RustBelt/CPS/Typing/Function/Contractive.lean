module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Contractive.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing Iris Iris.BI Iris.Std Iris.OFE Lifetime Packed Shared

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem boxed_own_dist {index : Nat} {a b : PackedType GF} (near : typeDist2 index a b)
    (tid : NaInvPoolName) (vs : List Value) : packedBox a tid vs ≡{index}≡ packedBox b tid vs := by
  unfold packedBox
  rw [near.1]
  unfold boxOwnership
  split
  · apply sep_ne.ne _ .rfl
    apply Contractive.distLater_dist (f := BIBase.later)
    intro step before
    exact exists_ne fun values => sep_ne.ne .rfl (near.2.1 tid values step before)
  · exact .rfl

private theorem boxed_entry_dist {index : Nat} {a b : PackedType GF} (near : typeDist2 index a b)
    (tid : NaInvPoolName) (p : Expr) :
    typeCtxEntry tid (.hasty p (packedBox a)) ≡{index}≡ typeCtxEntry tid (.hasty p (packedBox b)) := by
  unfold typeCtxEntry
  exact exists_ne fun value => sep_ne.ne .rfl (boxed_own_dist near tid [value])

private theorem boxed_context_dist {index : Nat} {a b : List (PackedType GF)}
    (near : List.Forall₂ (typeDist2 index) a b) (tid : NaInvPoolName) (args : List Value) :
    typeCtx tid (args.zipWith (fun v ty => .hasty v.toExpr (packedBox ty)) a) ≡{index}≡
      typeCtx tid (args.zipWith (fun v ty => .hasty v.toExpr (packedBox ty)) b) := by
  induction near generalizing args with
  | nil => exact .rfl
  | cons head _ ih =>
    cases args with
    | nil => exact .rfl
    | cons v vs => exact sep_ne.ne (boxed_entry_dist head tid v.toExpr) (ih vs)

private theorem return_context_dist {index : Nat} {a b : PackedType GF} (near : typeDist2 index a b)
    (tid : NaInvPoolName) (κ : Lft) (k : Value) :
    contCtx tid [returnCont κ k (packedBox a)] ≡{index}≡ contCtx tid [returnCont κ k (packedBox b)] := by
  rw [(cctx_interp_singleton tid (returnCont κ k (packedBox a))).to_eq,
    (cctx_interp_singleton tid (returnCont κ k (packedBox b))).to_eq]
  unfold contCtxEntry returnCont
  refine forall_ne fun args => wand_ne.ne .rfl (wand_ne.ne .rfl (wand_ne.ne ?_ .rfl))
  exact sep_ne.ne (boxed_entry_dist near tid args[0].toExpr) .rfl

private theorem function_body_dist {arity index : Nat} {source target : FunctionParams GF arity}
    (near : FunctionParams.Rel (typeDist2 index) source target)
    (κ : Lft) (k : Value) (args : Vector Value arity) (e : Expr) :
    typedBody (source.external κ) [(κ, [])] [returnCont κ k (packedBox source.result)]
        (functionInputs source args) e ≡{index}≡
      typedBody (target.external κ) [(κ, [])] [returnCont κ k (packedBox target.result)]
        (functionInputs target args) e := by
  unfold typedBody
  rw [near.2.2 κ]
  apply forall_ne
  intro tid
  refine wand_ne.ne .rfl (wand_ne.ne .rfl (wand_ne.ne .rfl (wand_ne.ne .rfl (wand_ne.ne ?_ (wand_ne.ne ?_ .rfl)))))
  · exact return_context_dist near.2.1 tid κ k
  · exact (boxed_context_dist near.1 tid args.toList).symm

private theorem mixed_later_below {a b : PackedType GF} {index step : Nat} (h : step < index)
    (near : typeDist2Later index a b) : typeDist2 step a b := by
  cases index with
  | zero => omega
  | succ index =>
    refine ⟨near.1, fun tid vs m hm => near.2.1 tid vs m (by omega), ?_⟩
    intro κ tid l
    exact (near.2.2 κ tid l).le (by omega)

private theorem function_own_later {A : Type} {arity index : Nat}
    {source target : A → FunctionParams GF arity}
    (near : ∀ x, FunctionParams.Rel (typeDist2Later index) (source x) (target x))
    (tid : NaInvPoolName) (vs : List Value) :
    functionOwnership source tid vs ≡{index}≡ functionOwnership target tid vs := by
  unfold functionOwnership
  refine exists_ne fun self => exists_ne fun ret => exists_ne fun params => exists_ne fun body =>
    exists_ne fun closed => sep_ne.ne .rfl ?_
  apply Contractive.distLater_dist (f := BIBase.later)
  intro step before
  refine forall_ne fun x => forall_ne fun κ => forall_ne fun k => forall_ne fun args =>
    intuitionistically_ne.ne (function_body_dist ?_ κ k args (functionBody self ret params body closed k args))
  have rel := near x
  exact ⟨rel.1.imp (mixed_later_below before), mixed_later_below before rel.2.1, rel.2.2⟩

theorem fn_type_contractive {A : Type} {arity index : Nat}
    {source target : A → FunctionParams GF arity}
    (near : ∀ x, FunctionParams.Rel (typeDist2Later index) (source x) (target x)) :
    typeDist2 index (packedFunction source) (packedFunction target) := by
  unfold typeDist2
  change 1 = 1 ∧ (∀ tid vs, DistLater index (functionOwnership source tid vs) (functionOwnership target tid vs)) ∧
    (∀ κ tid l, fracturedShared (functionOwnership source) κ tid l ≡{index}≡
      fracturedShared (functionOwnership target) κ tid l)
  refine ⟨rfl, ?_, ?_⟩
  · intro tid vs step before
    exact (function_own_later near tid vs).le (Nat.le_of_lt before)
  · intro κ tid l
    change fracturedShared (functionOwnership source) κ tid l ≡{index}≡
      fracturedShared (functionOwnership target) κ tid l
    unfold fracturedShared
    refine exists_ne fun vs => sep_ne.ne .rfl ?_
    exact Contractive.distLater_dist (f := BIBase.later) (fun step before =>
      (function_own_later near tid vs).le (Nat.le_of_lt before))

theorem fn_type_ne {A : Type} {arity index : Nat}
    {source target : A → FunctionParams GF arity}
    (near : ∀ x, FunctionParams.Rel (fun a b => a ≡{index}≡ b) (source x) (target x)) :
    packedFunction source ≡{index}≡ packedFunction target := by
  apply typeDist2_distLater (n := index + 1) ?_ index (Nat.lt_succ_self index)
  apply fn_type_contractive
  intro x
  have rel := near x
  exact ⟨rel.1.imp dist_typeDist2, dist_typeDist2 rel.2.1, rel.2.2⟩

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
