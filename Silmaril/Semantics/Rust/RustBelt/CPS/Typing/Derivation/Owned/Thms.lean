module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeInclusion.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Adequacy.Thms

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Iris.BI Iris.ProgramLogic Lifetime

/-- Every core instruction is closed under its syntactic path scope. -/
theorem instruction_closed {scope L required input rhs output}
    (instr : Instruction scope L required input rhs output) : rhs.Closed scope :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.instruction_closed instr

/-- Every derived body is closed under its declared CPS variable scope. -/
theorem body_closed {ret returnL scope T e localCont L returnTy required} (derivation : Body ret returnL scope T e localCont L returnTy required) : e.Closed scope :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.body_closed derivation

section
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The selected contract uses one captured and selected environment for
the ordered inputs, result and frozen `FP_wf` clauses. -/
theorem recursive_callable_instantiation_interp {n : Nat} (signature : RecursiveCallable n)
    (selected : Vector Lft signature.binders) :
    (SignatureScheme.recursiveCallable signature).interp (GF := GF) selected =
      ⟨scopedFunctionExternal (signature.ambient ++ selected) ⟨[], []⟩
          signature.inputs signature.result signature.declared,
        signature.inputs.interp (signature.ambient ++ selected) ⟨[], []⟩ signature.interp,
        signature.result.interp (signature.ambient ++ selected) ⟨[], []⟩ signature.interp⟩ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.recursive_callable_instantiation_interp signature selected

/-- Syntactic caller witnesses discharge the original scoped contract at
the fresh call lifetime. -/
theorem recursive_callable_external_sat {n : Nat} (signature : RecursiveCallable n)
    (selected : Vector Lft signature.binders) (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E)
    (borrows : CallBorrowLifetimes L required
      ((SignatureScheme.recursiveCallable signature).instantiate selected).borrowLifetimes)
    (declared : CallOutlives L required
      ((SignatureScheme.recursiveCallable signature).instantiate selected).requiredOutlives) (fresh : Lft) :
    Packed.ExternalCtxSat (GF := GF) (callExternal E (L.map Prod.fst) fresh) L
      (scopedFunctionExternal (signature.ambient ++ selected) ⟨[], []⟩ signature.inputs signature.result
        signature.declared fresh) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.recursive_callable_external_sat
    signature selected E L available borrows declared fresh

/-- The scoped fixpoint and its callable contract agree as packed types,
including the selected external context, ordered inputs and result. -/
theorem recursive_callable_scheme_interp {n : Nat} (signature : RecursiveCallable n) :
    signature.interp (GF := GF) = packedFunction (SignatureScheme.recursiveCallable signature).interp :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.recursive_callable_scheme_interp signature

/-- A boxed unique return selects an exact slot already present at the
same path, lifetime, and pointee type. -/
theorem extract_boxed_unique_mem {p : Expr} {κ : Lft} {ty : Layout} {T rest : Context}
    (take : Extract p (.whole (.unique κ ty)) T rest) :
    (p, .whole (.unique κ ty)) ∈ T :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.extract_boxed_unique_mem take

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

/-- Close each unique field path at the packed prefix-sum offset, with
the original product borrow lifetime on every entry. -/
theorem product_unique_parts_interp (env : Environment) (p : Expr) (κ : Lft)
    (fields : List Layout) (off : Nat) :
    Context.interp (GF := GF) env (productUniqueParts p κ fields off) =
      hastyPtrOffsets (env.close p) (uniqueProductPointer κ) (interpVariants fields) off :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.product_unique_parts_interp env p κ fields off

/-- Interpret the ordered shared fields at their prefix-sum paths. -/
theorem product_shared_parts_interp (env : Environment) (p : Expr) (κ : Lft)
    (fields : List Layout) (off : Nat) :
    Context.interp (GF := GF) env (productSharedParts p κ fields off) =
      hastyPtrOffsets (env.close p) (sharedProductPointer κ) (interpVariants fields) off :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.product_shared_parts_interp env p κ fields off

/-- Interpret permutation, owned and unique split-field projection, and
nonempty owned product merge as the existing hasty extraction judgment. -/
theorem extract_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {p : Expr} {owner : Slot} {T rest : Context} (extract : Extract p owner T rest) :
    TypeCtxExtractHasty E L (env.close p) (owner.own (GF := GF)) (Context.interp env T) (Context.interp env rest) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.extract_interp E L env extract

/-- Extract in declared argument order and retain the linear result frame. -/
theorem extract_inputs_frame_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {T inputs frame : Context} (take : ExtractInputs T inputs frame) :
    TypeCtxExtractCtx E L (Context.interp (GF := GF) env inputs)
      (Context.interp env T) (Context.interp env frame) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.extract_inputs_frame_interp E L env take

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

omit GF in
/-- A blocked unique loan cannot be selected by any hasty extraction. -/
theorem blocked_unique_not_extractable {p : Expr} {short long : Lft} {ty : Layout}
    {T rest : Context} : ¬ Extract p (.blockedUnique short long ty) T rest :=
  fun take => Bool.noConfusion (extract_hasty take)

omit GF in
/-- The original shared view stays out of hasty extraction while blocked. -/
theorem blocked_shared_not_extractable {p : Expr} {long : Lft} {ty : Layout}
    {T rest : Context} : ¬ Extract p (.blockedShared long ty) T rest :=
  fun take => Bool.noConfusion (extract_hasty take)

/-- The retained original appears only when its own blocker ends. -/
theorem unblock_shared_self (long : Lft) (ty : Layout) :
    Slot.unblock long (.blockedShared long ty) = .shared long ty := by
  simp [Slot.unblock]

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
theorem continuation_lookup_interp {returnTy : FunctionArgument} {returnL : LocalCtx} {ret name : String} {env : Environment}
    {K : LocalTargets} {C : ContCtx GF} {entryL : LocalCtx} {n : Nat} {slots : Vector Slot n}
    (matching : ContinuationsInterp returnL ret env K C returnTy) (lookup : K.Lookup name entryL slots) :
    ∃ k : Value, env.close (.var name) = k.toExpr ∧ ownedEntry entryL slots k ∈ C :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.continuation_lookup_interp matching lookup

/-- Closing a plugged template separates the captured paths from the
resolved argument values. The entry order and slots are preserved. -/
theorem context_template_interp {n : Nat} (template : ContextTemplate n) (env capturedEnv : Environment)
    (paths : Vector Expr n) (values : Vector Value n)
    (captures : ∀ p ∈ template.captures, env.close p = capturedEnv.close p)
    (arguments : ∀ i : Fin n, env.close paths[i.val] = values[i.val].toExpr) :
    Context.interp (GF := GF) env (template.plug paths) = template.interp capturedEnv values :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.context_template_interp template env capturedEnv
    paths values captures arguments

/-- Evaluating the actual jump paths preserves the interpreted template,
including entries at offsets from those arguments. -/
theorem context_template_eval_interp {n : Nat} (template : ContextTemplate n) (env : Environment)
    (paths : Vector Expr n) (values : Vector Value n) (tid : NaInvPoolName)
    (args : ∀ i : Fin n, evalPath (env.close paths[i.val]) = some values[i.val]) :
    typeCtx tid (Context.interp (GF := GF) env (template.plug paths)) =
      typeCtx tid (template.interp env values) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.context_template_eval_interp template env paths values tid args

/-- Source contracts can substitute evaluated paths, but retain their number
of resource entries for every argument vector. -/
theorem LocalContract.interp_length_eq {n : Nat} (contract : LocalContract n) (env : Environment)
    (first second : Vector Value n) :
    (contract.interp (GF := GF) env first).length = (contract.interp (GF := GF) env second).length := by
  cases contract <;> simp [LocalContract.interp, ContextTemplate.interp, ownedInputs, Context.interp]

/-- A fresh symbolic return can be replaced by the actual F-call result. -/
theorem result_template_interp (template : ContextTemplate 1) (env : Environment)
    (name : String) (result : Value) (fresh : name ∉ env.names)
    (captures : ∀ path ∈ template.captures, PathBound env.names path) :
    Context.interp (GF := GF) (env ++ [(name, result)]) (template.plug #v[.var name]) =
      template.interp env #v[result] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.result_template_interp template env name result fresh captures

/-- A source F-call target resolves to the unary semantic continuation
with the same result-indexed input context and entry lifetimes. -/
theorem call_target_interp {ret : String} {returnL L : LocalCtx} {returnTy : FunctionArgument}
    {K : LocalTargets} {C : ContCtx GF} {env : Environment} {label : String} {input : ContextTemplate 1}
    (matching : ContinuationsInterp returnL ret env K C returnTy)
    (target : CallTarget ret returnL returnTy K label L input) :
    ∃ (k : Value) (out : Vector Value 1 → TypeCtx GF),
      env.close (.var label) = k.toExpr ∧ (⟨k, L, 1, out⟩ : ContCtxEntry GF) ∈ C ∧
      (∀ path ∈ input.captures, PathBound env.names path) ∧
      (∀ r, out (Vector.singleton r) = input.interp env (Vector.singleton r)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.call_target_interp matching target

/-- Interpret the required contracts in their declared order using the available entries. -/
theorem continuation_context_interp {returnTy : FunctionArgument} {returnL : LocalCtx} {ret : String} {env : Environment}
    {available required : LocalTargets} {C : ContCtx GF}
    (matching : ContinuationsInterp returnL ret env available C returnTy) (incl : available.Incl required) :
    ∃ D : ContCtx GF, ContinuationsInterp returnL ret env required D returnTy ∧ D ⊆ C :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.continuation_context_interp matching incl

/-- The finite type interpretation agrees with the source width calculation. -/
theorem core_type_width (ty : CoreType) : (ty.interp (GF := GF)).size = ty.width :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.core_type_width ty

/-- The legacy and finite type representations have the same ownership in a box. -/
theorem core_contents_own (ty : CoreType) : (Contents.ofCore ty).own (GF := GF) = ty.interp.own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.core_contents_own ty

/-- A view at either reference mode has the full packed interpretation. -/
theorem core_slot_entry (kind : BorrowKind) (κ : Lft) (ty : CoreType) (p : Expr) :
    (kind.coreSlot κ ty).entry (GF := GF) p = .hasty p (kind.type κ ty).interp.own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.core_slot_entry kind κ ty p

/-- Syntactic replacement of the single type variable commutes with interpretation. -/
theorem unfold_body_interp (self : CoreType) (body : RecursiveBody) :
    (unfoldBody self body).interp (GF := GF) = body.interp self.interp :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.unfold_body_interp self body

/-- Argument and result conversions preserve the callable's actual arity. -/
theorem callback_subtype_arity {L : LocalCtx} {E : ExternalCtx} {source target : CallbackScheme}
    (sub : ArgumentSubtype L E (.callback source) (.callback target)) : source.arity = target.arity :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.callback_subtype_arity sub

/-- The ordered function judgment recurses through callable argument and
result positions, interpreting each in both packed fields. -/
theorem argument_subtype_interp (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {a b : FunctionArgument} (sub : ArgumentSubtype L required a b) :
    Packed.subtype E L (a.interp (GF := GF)) b.interp :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.argument_subtype_interp E L available sub

/-- Interpret syntactic function variance and specialization in both packed fields. -/
theorem function_subtype_interp (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx} {n : Nat}
    (available : required ⊆ E) {source target : FunctionScheme n} (sub : FunctionSubtype L required source target) :
    Packed.subtype E L (packedFunction (source.interp (GF := GF))) (packedFunction target.interp) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.function_subtype_interp E L available sub

/-- A recursive callable conversion can be used at the folded value's type. -/
theorem recursive_callable_subtype_interp (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {n : Nat} {source target : RecursiveCallable n}
    (sub : FunctionSubtype L required (.recursiveCallable source) (.recursiveCallable target)) :
    Packed.subtype E L (source.interp (GF := GF)) target.interp := by
  rw [recursive_callable_scheme_interp source, recursive_callable_scheme_interp target]
  exact function_subtype_interp E L available sub

/-- The finite rule derivation establishes full packed subtyping, including sharing. -/
theorem core_subtype_interp (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {a b : CoreType} (sub : CoreSubtype L required a b) :
    Packed.subtype E L (a.interp (GF := GF)) b.interp :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.core_subtype_interp E L available sub

/-- Interpret syntactic layout subtyping in both packed ownership and sharing. -/
theorem layout_incl_interp (E : ExternalCtx) (L : LocalCtx) {a b : Layout} (sub : LayoutIncl a b) :
    Packed.subtype E L (a.interp (GF := GF)) b.interp :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.layout_incl_interp E L sub

/-- Interpret a slot conversion at the same path. -/
theorem slot_incl_interp (E : ExternalCtx) (L : LocalCtx) (p : Expr) {required : ExternalCtx}
    (available : required ⊆ E) {source target : Slot} (sub : ContinuationSlotIncl L required source target) :
    TypeCtxIncl E L [source.entry (GF := GF) p] [target.entry p] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.slot_incl_interp E L p available sub

/-- Interpret ordered context inclusion using the current local lifetime context. -/
theorem context_incl_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment) {required : ExternalCtx}
    (available : required ⊆ E) {T U : Context} (incl : ContextIncl L required T U) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T) (Context.interp env U) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.context_incl_interp E L env available incl

/-- Inclusion preserves the scope of all output paths. -/
theorem context_incl_bound {scope L E T U} (incl : ContextIncl L E T U)
    (bound : ∀ a ∈ T, PathBound scope a.1) : ∀ a ∈ U, PathBound scope a.1 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.context_incl_bound incl bound

/-- Interpret the contravariant slot witnesses on the same argument vector. -/
theorem continuation_inputs_interp (E : ExternalCtx) (L : LocalCtx) {n : Nat}
    {required : ExternalCtx} (available : required ⊆ E) {offered expected : Vector Slot n}
    (incl : List.Forall₂ (ContinuationSlotIncl L required) offered.toList expected.toList)
    (args : Vector Value n) :
    TypeCtxIncl E L (ownedInputs (GF := GF) offered args) (ownedInputs expected args) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.continuation_inputs_interp E L available incl args

/-- Lower syntax-only continuation consequence to frozen context implication. -/
theorem continuation_consequence_interp (E : ExternalCtx) {returnTy : FunctionArgument}
    {returnL : LocalCtx} {ret : String} {env : Environment}
    {available offered : LocalTargets} {C : ContCtx GF} {required : ExternalCtx}
    (edges : required ⊆ E) (matching : ContinuationsInterp returnL ret env available C returnTy)
    (incl : LocalTargets.Consequence available offered required) :
    ∃ D : ContCtx GF, ContinuationsInterp returnL ret env offered D returnTy ∧ ContCtxIncl E C D :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.continuation_consequence_interp E edges matching incl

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

/-- Reborrow at the selected path and keep the exact original borrow in a
blocked entry. The remaining context passes through the inclusion. -/
theorem reborrow_unique_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {p : Expr} {ty : Layout} {T rest : Context} {short long : Lft} {required : ExternalCtx}
    (available : required ⊆ E) (incl : LifetimeInclusion L required short long)
    (take : Extract p (.unique long ty) T rest) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T)
      (Context.interp env ((p, .unique short ty) :: (p, .blockedUnique short long ty) :: rest)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.reborrow_unique_interp E L env available incl take

/-- A finite lifetime witness lends a semantic token and returns the local fraction. -/
theorem call_lifetime_interp (E : ExternalCtx) {required : ExternalCtx} {L : LocalCtx} {κ : Lft}
    (available : required ⊆ E) (proof : CallLifetime L κ required) :
    LocalLifetimeAlive (GF := GF) E L κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.call_lifetime_interp E available proof

/-- Substitution resolves the ordered argument and result lifetimes used by
`FP_wf`, including repeated indices and fixed lifetimes. -/
theorem instantiated_borrow_lifetimes {n m : Nat}
    (signature : FunctionSignature n (.indexed m)) (selected : Vector Lft m) :
    ((FunctionScheme.forLifetimes signature).instantiate selected).borrowLifetimes =
      signature.borrowLifetimes.map (LifetimeRef.resolve selected) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.instantiated_borrow_lifetimes signature selected

/-- The resolved declarations, well-formedness and outlives edges occur in
the order required by frozen `FP_wf`. -/
theorem instantiated_external {n m : Nat} (signature : FunctionSignature n (.indexed m))
    (selected : Vector Lft m) (call : Lft) :
    ((FunctionScheme.forLifetimes signature).instantiate selected).external call =
      let resolve := LifetimeRef.resolve selected
      let edge := fun (κ, target) => (resolve κ, resolve target)
      signature.declaredOutlives.map edge ++ signature.argWf.map edge ++
        signature.argLifetimes.map (fun ref => (call, resolve ref)) ++ signature.result.wfEdges.map edge ++
        signature.result.lifetimes.map (fun ref => (call, resolve ref)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.instantiated_external signature selected call

/-- A unique result at an absent lifetime fails the instantiated call-site witness. -/
theorem instantiated_result_rejects_fresh {n m : Nat} {signature : FunctionSignature n (.indexed m)}
    (selected : Vector Lft m) {L : LocalCtx} {ref : LifetimeRef m} {ty : Layout}
    (fresh : LifetimeRef.resolve selected ref ∉ L.map Prod.fst) (result : signature.result = .unique ref ty) :
    ¬ ((FunctionScheme.forLifetimes signature).instantiate selected).borrowLifetimes ⊆ L.map Prod.fst :=
  FunctionSignature.call_local_result_rejected (ty := ty) fresh
    (by simp [SignatureScheme.instantiate, SignatureArgument.mapLifetime, result])

/-- A singleton box at a different resolved lifetime cannot supply the declared
return slot. The comparison uses the selected vector, regardless of caller order. -/
theorem instantiated_result_rejects_mismatch {n m : Nat} {signature : FunctionSignature n (.indexed m)}
    (selected : Vector Lft m) {p : Expr} {i j : Fin m} {ty : Layout}
    (result : signature.result = .unique (.bound i) ty) (different : selected[i] ≠ selected[j]) :
    ¬ Extract p (.whole ((FunctionScheme.forLifetimes signature).instantiate selected).result.contents)
      [(p, .whole (.unique selected[j] ty))] [] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.instantiated_result_rejects_mismatch
    selected result different

/-- A boxed callable and the CPS contract recovered by unpacking it
have identical size, ownership and sharing interpretations. -/
theorem callback_interp (scheme : CallbackScheme) :
    scheme.interp (GF := GF) = packedFunction scheme.toScheme.interp :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.callback_interp scheme

/-- The boxed callback and its unboxed callee slot interpret the same
guarded function contract at every instantiation of its own binder. -/
theorem callback_own (scheme : CallbackScheme) :
    (scheme.interp (GF := GF)).own = functionOwnership scheme.toScheme.interp :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.callback_own scheme

/-- Frozen [`type_letcall`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L364-373)
combines caller inclusion evidence for declared edges with the fresh-to-local edges. -/
theorem call_external_sat {n : Nat} (signature : FunctionSignature n) (E : ExternalCtx) (L : LocalCtx)
    {required : ExternalCtx} (available : required ⊆ E)
    (borrowsLive : signature.borrowLifetimes ⊆ L.map Prod.fst)
    (declared : CallOutlives L required signature.requiredOutlives) (fresh : Lft) :
    Packed.ExternalCtxSat (GF := GF) (callExternal E (L.map Prod.fst) fresh) L (signature.external fresh) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.call_external_sat signature E L
    available borrowsLive declared fresh

/-- The fresh call lifetime can reach an external borrow through a caller
local and a syntactic inclusion. Its generated edge uses that composition. -/
theorem call_external_sat_with_inclusion {n : Nat} (signature : FunctionSignature n) (E : ExternalCtx) (L : LocalCtx)
    {required : ExternalCtx} (available : required ⊆ E)
    (borrowsLive : CallBorrowLifetimes L required signature.borrowLifetimes)
    (declared : CallOutlives L required signature.requiredOutlives) (fresh : Lft) :
    Packed.ExternalCtxSat (GF := GF) (callExternal E (L.map Prod.fst) fresh) L (signature.external fresh) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.call_external_sat_with_inclusion signature E L
    available borrowsLive declared fresh

/-- A certified fork subcontext excludes direct and boxed unique loans
and both blocked-owner forms at every path. -/
theorem send_context_excludes_loans {input : OwnedDerivation.Context} {p : Expr} {κ parent : Lft} {ty : Layout}
    (send : ∀ entry ∈ input, SendSlot entry.2) :
    (p, .unique κ ty) ∉ input ∧ (p, .whole (.unique κ ty)) ∉ input ∧
      (p, .blockedBox κ ty) ∉ input ∧ (p, .blockedUnique κ parent ty) ∉ input :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.send_context_excludes_loans send

/-- Every layout in the owned grammar has the frozen structural Send law. -/
theorem layout_send (layout : Layout) : Packed.Send (layout.interp (GF := GF)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.layout_send layout

/-- Every structurally copyable ordered capture list has persistent semantic ownership. -/
theorem capture_context_copy (env : Environment) (input : Context)
    (copy : ∀ entry ∈ input, CopySlot entry.2) (tid : NaInvPoolName) :
    Persistent (typeCtx tid (Context.interp (GF := GF) env input)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.capture_context_copy env input copy tid

/-- Transport exactly the certified child entries to the receiving pool index. -/
theorem send_context_interp (env : Environment) (input : Context)
    (send : ∀ entry ∈ input, SendSlot entry.2) (sender receiver : NaInvPoolName) :
    typeCtx sender (Context.interp (GF := GF) env input) ⊢ typeCtx receiver (Context.interp env input) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.send_context_interp env input send sender receiver

/-- The full frozen Copy law for the owned unit, sum and product grammar. -/
theorem layout_copy (layout : Layout) : PackedCopy (layout.interp (GF := GF)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.layout_copy layout

/-- Interpret the same-lifetime shared view with its exact framed context. -/
theorem share_unique_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {required : ExternalCtx} {p : Expr} {κ : Lft} {ty : Layout} {T rest : Context}
    (available : required ⊆ E) (live : CallLifetime L κ required)
    (take : Extract p (.unique κ ty) T rest) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T)
      (Context.interp env ((p, .shared κ ty) :: rest)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.share_unique_interp E L env available live take

/-- Shared entries alone cannot supply a whole box or an owning slice to a write. -/
theorem shared_context_no_write_destination {T rest : Context} {p : Expr} {slot : Slot}
    (onlyShared : ∀ entry ∈ T, ∃ κ ty, entry.2 = .shared κ ty) (owning : slot.isOwner) :
    ¬ Extract p slot T rest :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.shared_context_no_write_destination onlyShared owning

/-- Interpret any certified source transition using the frozen Read contract. -/
theorem read_access_interp (E : ExternalCtx) {required : ExternalCtx} {L : LocalCtx}
    {src out : Slot} {ty : Contents} (available : required ⊆ E) (read : ReadAccess L required src ty out) :
    ⊢ typedRead E L (src.own (GF := GF)) ty.own out.own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.read_access_interp E available read

/-- Interpret any certified destination transition using the frozen Write contract. -/
theorem write_access_interp (E : ExternalCtx) {required : ExternalCtx} {L : LocalCtx}
    {dst out : Slot} {ty : Contents} (available : required ⊆ E) (write : WriteAccess L required dst ty out) :
    ⊢ typedWrite E L (dst.own (GF := GF)) ty.width ty.own out.own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.write_access_interp E available write

/-- Interpret the source input/output judgment from its syntax-only proof. -/
theorem instruction_typed {scope L required input rhs output}
    (instr : Instruction scope L required input rhs output) (E : ExternalCtx)
    (available : required ⊆ E) (env : Environment) (names : env.names.Perm scope) :
    ⊢ typedInstruction E L (Context.interp (GF := GF) env input) (env.close rhs) (output.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.instruction_typed instr E available env names

/-- Interpret a body under its ordered lexical continuation context. -/
theorem body_typed_with_locals {ret returnL scope T e localCont L returnTy required} (derivation : Body ret returnL scope T e localCont L returnTy required)
    (E : ExternalCtx) (C : ContCtx GF) (env : Environment) (names : env.names.Perm scope)
    (matching : ContinuationsInterp returnL ret env localCont C returnTy) (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (available : required ⊆ E := by simp) :
    ⊢ typedBody E L C (Context.interp env T) (env.close e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.body_typed_with_locals derivation E available C env
    names matching pathsBound

/-- Interpret a client derivation using separate value-typing proofs for its
named import prefix. The frame and lexical continuation context stay in
the body judgment. -/
theorem body_typed_with_imports {ret returnL scope T e localCont L returnTy required}
    (bindings : List (ImportDecl × Value))
    (derivation : Body ret returnL scope (importContext (bindings.map Prod.fst) ++ T)
      e localCont L returnTy required)
    (E : ExternalCtx) (C : ContCtx GF) (env : Environment) (names : env.names.Perm scope)
    (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (importsBound : ∀ binding ∈ bindings, binding.1.name ∈ scope)
    (resolved : ∀ binding ∈ bindings, env.close (.var binding.1.name) = binding.2.toExpr)
    (hasty : ∀ binding ∈ bindings, binding.1.slot.isHasty)
    (typed : TypedImports (GF := GF) bindings) (available : required ⊆ E := by simp) :
    ⊢ typedBody E L C (Context.interp env T) (env.close e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.body_typed_with_imports bindings
    derivation E C env names matching pathsBound importsBound resolved hasty typed available

/-- Interpret the supported source body with the outer return as its only
initial target, at the same local lifetime context. -/
theorem body_typed {ret scope T e L returnTy required}
    (derivation : Body ret L scope T e [] L returnTy required) (E : ExternalCtx)
    (k : Value) (env : Environment) (names : env.names.Perm scope)
    (retValue : env.close (.var ret) = k.toExpr) (pathsBound : ∀ a ∈ T, PathBound scope a.1)
    (available : required ⊆ E := by simp) :
    ⊢ typedBody E L [returnEntry L k returnTy] (Context.interp (GF := GF) env T) (env.close e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.body_typed derivation E k env
    names retValue pathsBound available

end

/-- The closed nullary CPS function with its unary return parameter. -/
def mainValue {ret : String} {e : Expr} (derivation : MainDerivation ret e) : Value :=
  .recursive .anon [.named ret] e (body_closed (derivation static))

theorem main_value_to_expr {ret : String} {e : Expr} (derivation : MainDerivation ret e) :
    (mainValue derivation).toExpr = .recursive .anon [.named ret] e := by rfl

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

theorem linked_main_closed {bindings : List (ImportDecl × Value)} {ret : String} {e : Expr}
    (derivation : OpenMainDerivation (bindings.map Prod.fst) ret e) :
    ((importEnvironment bindings).close e).Closed [ret] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.linked_main_closed derivation

/-- Link the supplied closed values by capture-avoiding CPS substitution. -/
def linkedMainValue {bindings : List (ImportDecl × Value)} {ret : String} {e : Expr}
    (derivation : OpenMainDerivation (bindings.map Prod.fst) ret e) : Value :=
  .recursive .anon [.named ret] ((importEnvironment bindings).close e) (linked_main_closed derivation)

/-- A source-derived client and separately checked imports establish the
frozen semantic main premise. -/
theorem linked_main_typed {GF : BundledGFunctors} [TypeG GF]
    {bindings : List (ImportDecl × Value)} {ret : String} {e : Expr}
    (derivation : OpenMainDerivation (bindings.map Prod.fst) ret e)
    (typed : TypedImports (GF := GF) bindings) :
    TypedVal (GF := GF) (linkedMainValue derivation) mainType :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.linked_main_typed derivation typed

/-- Empty-heap safety and race freedom for every reachable linked-client
configuration, in any bundle supporting the frozen entry and the imports. -/
theorem linked_main_sound {GF : BundledGFunctors} [TypePreG GF]
    {bindings : List (ImportDecl × Value)} {ret : String} {e : Expr}
    (derivation : OpenMainDerivation (bindings.map Prod.fst) ret e)
    (typed : ∀ [TypeG GF], TypedImports (GF := GF) bindings)
    {reached : Config} (reach : Reaches ([entry (linkedMainValue derivation)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  typed_val_soundness (fun [inst : TypeG GF] => linked_main_typed derivation (@typed inst)) reach

/-- Empty-heap non-stuck adequacy for the linked entry with the frozen
trivial postcondition. -/
theorem linked_main_adequate {GF : BundledGFunctors} [TypePreG GF]
    {bindings : List (ImportDecl × Value)} {ret : String} {e : Expr}
    (derivation : OpenMainDerivation (bindings.map Prod.fst) ret e)
    (typed : ∀ [TypeG GF], TypedImports (GF := GF) bindings) :
    adequate .NotStuck (entry (linkedMainValue derivation)) Heap.empty (fun _ _ => True) :=
  ⟨fun _ _ _ _ => trivial, fun t σ thread _ reach mem =>
    (linked_main_sound (GF := GF) derivation typed (reached := (t, σ)) reach).2 thread mem⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
