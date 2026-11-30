module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Adequacy.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Iris.BI Iris.ProgramLogic Lifetime

/-- Every derived body is closed under its declared CPS variable scope. -/
theorem body_closed {ret returnL scope T e localCont L} (derivation : Body ret returnL scope T e localCont L) : e.Closed scope :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.body_closed derivation

section
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Lower the syntactic case parts to the existing semantic tag, payload,
and padding context at the corresponding closed CPS paths. -/
theorem case_parts_interp (env : Environment) (p : Expr) (n : Nat)
    (variants : List Layout) (payload : Layout) (rest : Context) :
    Context.interp (GF := GF) env (caseParts p n variants payload ++ rest) =
      ownedSumParts (env.close p) n (interpVariants variants) payload.interp (Context.interp env rest) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.case_parts_interp env p n variants payload rest

/-- The closed paths agree with the frozen prefix-sum offsets, including
zero-width fields. All slices keep the original allocation denominator. -/
theorem product_parts_interp (env : Environment) (p : Expr) (n : Nat) (fields : List Layout) (off : Nat) :
    Context.interp (GF := GF) env (productParts p n fields off) =
      hastyPtrOffsets (env.close p) (ownProductPointer n) (interpVariants fields) off :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.product_parts_interp env p n fields off

/-- Interpret permutation, split-field projection and nonempty product
merge as the existing hasty extraction judgment. -/
theorem extract_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {p : Expr} {owner : Slot} {T rest : Context} (extract : Extract p owner T rest) :
    TypeCtxExtractHasty E L (env.close p) (owner.own (GF := GF)) (Context.interp env T) (Context.interp env rest) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.extract_interp E L env extract

/-- Transfer the exact declared inputs, preserving blocked entries at their original paths. -/
theorem extract_inputs_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {T inputs : Context} (take : ExtractInputs T inputs) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T) (Context.interp env inputs) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.extract_inputs_interp E L env take

/-- Substitution instantiates each declared slot at its actual argument value.
The slot's ownership predicate, blocked status and lifetime are retained. -/
theorem argument_context_interp {n : Nat} (env : Environment) (names : Vector String n)
    (slots : Vector Slot n) (args : Vector Value n)
    (values : ∀ (i : Nat) (hi : i < n), env.close (.var names[i]) = args[i].toExpr) :
    Context.interp (GF := GF) env (argumentContext names slots) = ownedInputs slots args :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.argument_context_interp env names slots args values

/-- Lower the syntactic product steps to linear context inclusion. -/
theorem product_context_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {T U : Context} (step : ProductContext T U) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T) (Context.interp env U) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.product_context_interp E L env step

/-- Ordinary path extraction selects hasty resources, including through product rules. -/
theorem extract_hasty {p : Expr} {slot : Slot} {T rest : Context}
    (take : Extract p slot T rest) : slot.isHasty :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.extract_hasty take

/-- Lower initialized-box borrowing to frozen `tctx_borrow` with its frame. -/
theorem borrow_box_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {p : Expr} {ty : Layout} {T rest : Context} (κ : Lft)
    (take : Extract p (.whole (.initialized ty)) T rest) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T)
      (Context.interp env ((p, .unique κ ty) :: (p, .blockedBox κ ty) :: rest)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.borrow_box_interp E L env κ take

/-- Syntactic recovery agrees with the checked semantic unblocking policy. -/
theorem unblock_context_interp (κ : Lft) (env : Environment) (T : Context) :
    Context.interp (GF := GF) env (unblockContext κ T) = unblockEntries κ (Context.interp env T) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.unblock_context_interp κ env T

/-- The syntactic lookup supplies the exact closed value, lifetime context and input contract. -/
theorem continuation_lookup_interp {returnL : LocalCtx} {ret name : String} {env : Environment}
    {K : LocalTargets} {C : ContCtx GF} {entryL : LocalCtx} {n : Nat} {slots : Vector Slot n}
    (matching : ContinuationsInterp returnL ret env K C) (lookup : K.Lookup name entryL slots) :
    ∃ k : Value, env.close (.var name) = k.toExpr ∧ ownedEntry entryL slots k ∈ C :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.continuation_lookup_interp matching lookup

/-- Interpret the required contracts in their declared order using the available entries. -/
theorem continuation_context_interp {returnL : LocalCtx} {ret : String} {env : Environment}
    {available required : LocalTargets} {C : ContCtx GF}
    (matching : ContinuationsInterp returnL ret env available C) (incl : available.Incl required) :
    ∃ D : ContCtx GF, ContinuationsInterp returnL ret env required D ∧ D ⊆ C :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.continuation_context_interp matching incl

/-- The semantic weakening in frozen
[`incl_cctx_incl`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont_context.v#L80-84). -/
theorem cont_ctx_subset (tid : NaInvPoolName) {C D : ContCtx GF} (included : D ⊆ C) :
    contCtx tid C ⊢ contCtx tid D :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.cont_ctx_subset tid included

/-- A local-context permutation preserves the full token and ending wand of every entry. -/
theorem local_lifetime_interp {L U : LocalCtx} (incl : LocalLifetimeIncl L U) :
    localCtx (GF := GF) L ⊣⊢ localCtx U :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.local_lifetime_interp incl

/-- The local-lifetime component of frozen F-consequence. -/
theorem typed_body_lifetime_incl (E : ExternalCtx) {L U : LocalCtx} (incl : LocalLifetimeIncl L U)
    (C : ContCtx GF) (T : TypeCtx GF) (e : Expr) :
    typedBody E U C T e ⊢ typedBody E L C T e :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.typed_body_lifetime_incl E incl C T e

/-- Interpret a body under its ordered lexical continuation context. -/
theorem body_typed_with_locals {ret returnL scope T e localCont L} (derivation : Body ret returnL scope T e localCont L)
    (E : ExternalCtx) (C : ContCtx GF) (env : Environment) (names : env.names.Perm scope)
    (matching : ContinuationsInterp returnL ret env localCont C) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ⊢ typedBody E L C (Context.interp env T) (env.close e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.body_typed_with_locals derivation E C env
    names matching pathsBound

/-- Theorem 7.1 for the owned derivation fragment. Interpret the exact variable
scope and linear context with the outer return as the only initial target. -/
theorem body_typed {ret scope T e L} (derivation : Body ret L scope T e) (E : ExternalCtx)
    (k : Value) (env : Environment) (names : env.names.Perm scope)
    (retValue : env.close (.var ret) = k.toExpr) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ⊢ typedBody E L [returnEntry L k] (Context.interp (GF := GF) env T) (env.close e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.body_typed derivation E k env
    names retValue pathsBound

end

/-- The closed nullary CPS function with its unary return parameter. -/
def mainValue {ret : String} {e : Expr} (derivation : MainDerivation ret e) : Value :=
  .recursive .anon [.named ret] e (body_closed (derivation static))

/-- A derivation with only the return binder and an empty input context
inhabits the frozen main type. -/
theorem main_typed {GF : BundledGFunctors} [TypeG GF] {ret : String} {e : Expr}
    (derivation : MainDerivation ret e) : TypedVal (GF := GF) (mainValue derivation) mainType :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.main_typed derivation

/-- Theorem 7.2 for any syntactically derived closed main in the fragment. -/
theorem main_sound {ret : String} {e : Expr} (derivation : MainDerivation ret e)
    {reached : Config} (reach : Reaches ([entry (mainValue derivation)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  typed_val_soundness_closed (fun [inst : TypeG typeSigma] => @main_typed typeSigma inst _ _ derivation) reach

/-- Closed adequacy with the frozen trivial postcondition. -/
theorem main_adequate {ret : String} {e : Expr} (derivation : MainDerivation ret e) :
    adequate .NotStuck (entry (mainValue derivation)) Heap.empty (fun _ _ => True) :=
  ⟨fun _ _ _ _ => trivial, fun t σ thread _ reach mem =>
    (main_sound derivation (reached := (t, σ)) reach).2 thread mem⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
