module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI Borrow

variable {Γ Δ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Widths in source resource descriptions. Type size is read in the
current sorted valuation, including for an outer type variable. -/
inductive LayoutWidth (Γ : List VarSort) where
  | cells : Nat → LayoutWidth Γ
  | sizeOf : Ty Γ → LayoutWidth Γ
  | add : LayoutWidth Γ → LayoutWidth Γ → LayoutWidth Γ
  | sub : LayoutWidth Γ → LayoutWidth Γ → LayoutWidth Γ

noncomputable def LayoutWidth.interp (env : Env GF Γ) : LayoutWidth Γ → Nat
  | .cells n => n
  | .sizeOf ty => (ty.interp env).ty.size
  | .add a b => a.interp env + b.interp env
  | .sub a b => a.interp env - b.interp env

def LayoutWidth.subst (σ : Substitution Γ Δ) : LayoutWidth Γ → LayoutWidth Δ
  | .cells n => .cells n
  | .sizeOf ty => .sizeOf (ty.subst σ)
  | .add a b => .add (a.subst σ) (b.subst σ)
  | .sub a b => .sub (a.subst σ) (b.subst σ)

/-- A width-dependent offset lowers to the existing CPS offset with an
integer literal computed in the sorted valuation. -/
structure LayoutPath (Γ : List VarSort) where
  base : Path Γ
  offset : Option (LayoutWidth Γ)

noncomputable def LayoutPath.interp (env : Env GF Γ) (path : LayoutPath Γ) : Expr :=
  match path.offset with
  | none => path.base.interp env
  | some width => .binOp .offset (path.base.interp env) (.lit (.int (width.interp env : Int)))

def LayoutPath.subst (σ : Substitution Γ Δ) (path : LayoutPath Γ) : LayoutPath Δ :=
  ⟨path.base.subst σ, path.offset.map (LayoutWidth.subst σ)⟩

inductive LayoutContents (Γ : List VarSort) where
  | typed : Ty Γ → LayoutContents Γ
  | uninit : LayoutWidth Γ → LayoutContents Γ

noncomputable def LayoutContents.interp (env : Env GF Γ) : LayoutContents Γ → Nat × Ownership GF
  | .typed ty => let t := (ty.interp env).ty; (t.size, t.own)
  | .uninit width => let n := width.interp env; (n, uninitOwnership n)

def LayoutContents.subst (σ : Substitution Γ Δ) : LayoutContents Γ → LayoutContents Δ
  | .typed ty => .typed (ty.subst σ)
  | .uninit width => .uninit (width.subst σ)

mutual
  /-- Packed pointees for layout paths. Products retain field order, and
  each pointer can contain a layout-dependent pointee. -/
  inductive LayoutType (Γ : List VarSort) where
    | plain : Ty Γ → LayoutType Γ
    | owned : LayoutWidth Γ → LayoutType Γ → LayoutType Γ
    | unique : LftTerm Γ → LayoutType Γ → LayoutType Γ
    | shared : LftTerm Γ → LayoutType Γ → LayoutType Γ
    | product : LayoutTypes Γ → LayoutType Γ

  inductive LayoutTypes (Γ : List VarSort) where
    | nil : LayoutTypes Γ
    | cons : LayoutType Γ → LayoutTypes Γ → LayoutTypes Γ
end

mutual
  noncomputable def LayoutType.interp (env : Env GF Γ) : LayoutType Γ → Packed.PackedType GF
    | .plain ty => (ty.interp env).ty
    | .owned allocation ty => Shared.OwnedPointer.packedOwnPtr (allocation.interp env) (ty.interp env)
    | .unique κ ty => Shared.UniqueRef.packedUniqueRef (env.resolveLft κ) (ty.interp env)
    | .shared κ ty => Packed.sharedRef (env.resolveLft κ) (ty.interp env)
    | .product fields => Packed.packedProduct (fields.interp env)

  noncomputable def LayoutTypes.interp (env : Env GF Γ) : LayoutTypes Γ → List (Packed.PackedType GF)
    | .nil => []
    | .cons ty fields => ty.interp env :: fields.interp env
end

mutual
  def LayoutType.subst (σ : Substitution Γ Δ) : LayoutType Γ → LayoutType Δ
    | .plain ty => .plain (ty.subst σ)
    | .owned allocation ty => .owned (allocation.subst σ) (ty.subst σ)
    | .unique κ ty => .unique (κ.replace σ) (ty.subst σ)
    | .shared κ ty => .shared (κ.replace σ) (ty.subst σ)
    | .product fields => .product (fields.subst σ)

  def LayoutTypes.subst (σ : Substitution Γ Δ) : LayoutTypes Γ → LayoutTypes Δ
    | .nil => .nil
    | .cons ty fields => .cons (ty.subst σ) (fields.subst σ)
end

/-- An owned slice carries its allocation denominator independently of its
own width. A plain entry keeps its original sorted interpretation. -/
inductive LayoutResource (Γ : List VarSort) where
  | plain : Resource Γ → LayoutResource Γ
  | hasty : LayoutPath Γ → Ty Γ → LayoutResource Γ
  | hastyLayout : LayoutPath Γ → LayoutType Γ → LayoutResource Γ
  | blockedLayout : LayoutPath Γ → LftTerm Γ → LayoutType Γ → LayoutResource Γ
  | owned : LayoutPath Γ → LayoutWidth Γ → LayoutContents Γ → LayoutResource Γ

/-- At an ordinary path keep the ordinary resource representation. This
also lets an instruction result feed a call directly from its value slot. -/
def LayoutPath.hasty (path : LayoutPath Γ) (ty : Ty Γ) : LayoutResource Γ :=
  match path.offset with
  | none => .plain (.hasty path.base ty)
  | some _ => .hasty path ty

noncomputable def LayoutResource.interp (env : Env GF Γ) : LayoutResource Γ → TypeCtxEntry GF
  | .plain entry => entry.interp env
  | .hasty path ty => .hasty (path.interp env) (ty.interp env).ty.own
  | .hastyLayout path ty => .hasty (path.interp env) (ty.interp env).own
  | .blockedLayout path κ ty => .blocked (path.interp env) (env.resolveLft κ) (ty.interp env).own
  | .owned path allocation contents =>
    let (width, own) := contents.interp env
    .hasty (path.interp env) (ownPtrOwnership (allocation.interp env) width own)

def LayoutResource.subst (σ : Substitution Γ Δ) : LayoutResource Γ → LayoutResource Δ
  | .plain entry => .plain (entry.subst σ)
  | .hasty path ty => .hasty (path.subst σ) (ty.subst σ)
  | .hastyLayout path ty => .hastyLayout (path.subst σ) (ty.subst σ)
  | .blockedLayout path κ ty => .blockedLayout (path.subst σ) (κ.replace σ) (ty.subst σ)
  | .owned path allocation contents => .owned (path.subst σ) (allocation.subst σ) (contents.subst σ)

abbrev LayoutResources (Γ : List VarSort) := List (LayoutResource Γ)

noncomputable def LayoutResources.interp (env : Env GF Γ) (entries : LayoutResources Γ) : TypeCtx GF :=
  entries.map (LayoutResource.interp env)

def LayoutResources.subst (σ : Substitution Γ Δ) (entries : LayoutResources Γ) : LayoutResources Δ :=
  entries.map (LayoutResource.subst σ)

/-- The actual argument vector binds values in the layout demand. Size
expressions in that demand still see the ambient type and lifetime slots. -/
structure LayoutContinuation (Γ : List VarSort) where
  target : Val Γ
  entry : LocalLifetimes Γ
  arity : Nat
  demand : LayoutResources (vals Γ arity)

noncomputable def LayoutContinuation.interp (entry : LayoutContinuation Γ) (env : Env GF Γ) : ContCtxEntry GF :=
  ⟨env.resolveVal entry.target, entry.entry.interp env, entry.arity,
    fun args => entry.demand.interp (env.extendVals args)⟩

def LayoutContinuation.subst (entry : LayoutContinuation Γ) (σ : Substitution Γ Δ) : LayoutContinuation Δ :=
  ⟨entry.target.replace σ, entry.entry.replace σ, entry.arity, entry.demand.subst (σ.liftVals entry.arity)⟩

abbrev LayoutContinuations (Γ : List VarSort) := List (LayoutContinuation Γ)

noncomputable def LayoutContinuations.interp (entries : LayoutContinuations Γ) (env : Env GF Γ) : ContCtx GF :=
  entries.map (·.interp env)

/-- Captured layout widths are closed as signed integer literals using the
caller valuation, before opening the runtime result binder. -/
structure LayoutLetTail (Γ : List VarSort) where
  binder : Binder
  body : Expr
  captures : List (String × (Val Γ ⊕ LayoutWidth Γ))
  fresh : ∀ x ∈ captures.map Prod.fst, x ∉ Binder.names [binder]
  closed : body.Closed (Binder.names [binder] ++ captures.map Prod.fst)

noncomputable def LayoutLetTail.resolve (tail : LayoutLetTail Γ) (env : Env GF Γ) : LetTail Γ :=
  ⟨tail.binder, tail.body, tail.captures.map (fun (name, capture) => (name, match capture with
    | .inl value => value
    | .inr width => .literal (.lit (.int (width.interp env : Int))))),
    by simpa only [List.map_map, Function.comp_def] using tail.fresh,
    by simpa only [List.map_map, Function.comp_def] using tail.closed⟩

def LayoutLetTail.subst (tail : LayoutLetTail Γ) (σ : Substitution Γ Δ) : LayoutLetTail Δ :=
  ⟨tail.binder, tail.body, tail.captures.map (fun (name, capture) =>
    (name, capture.map (·.replace σ) (·.subst σ))),
    by simpa only [List.map_map, Function.comp_def] using tail.fresh,
    by simpa only [List.map_map, Function.comp_def] using tail.closed⟩

/-- Model-internal elaboration of layout-dependent operands into the
existing CPS expressions. -/
inductive LayoutCode (Γ : List VarSort) where
  | plain : Code Γ → LayoutCode Γ
  | readOne : LayoutPath Γ → LayoutCode Γ
  | assignOne : LayoutPath Γ → LayoutPath Γ → LayoutCode Γ
  | memcpy : LayoutPath Γ → LayoutWidth Γ → LayoutPath Γ → LayoutCode Γ
  | sumUnit : Nat → LayoutPath Γ → LayoutCode Γ
  | sumAssign : Nat → LayoutPath Γ → LayoutPath Γ → LayoutCode Γ
  | sumMemcpy : Nat → LayoutPath Γ → LayoutWidth Γ → LayoutPath Γ → LayoutCode Γ
  | new : LayoutWidth Γ → LayoutCode Γ
  | delete : LayoutWidth Γ → LayoutPath Γ → LayoutCode Γ
  | call {n : Nat} : LayoutPath Γ → Vector (LayoutPath Γ) n → Val Γ → LayoutCode Γ
  | letIn : LayoutCode Γ → LetTail Γ → LayoutCode Γ
  | letLayout : LayoutCode Γ → LayoutLetTail Γ → LayoutCode Γ
  | newLifetime : LayoutCode Γ → LayoutCode Γ
  | endLifetime : LayoutCode Γ → LayoutCode Γ

def LayoutCode.jump {n : Nat} (target : Val Γ) (args : Vector (Path Γ) n) : LayoutCode Γ :=
  .plain (.jump target args)

noncomputable def LayoutCode.interp (code : LayoutCode Γ) (env : Env GF Γ) : Expr :=
  match code with
  | .plain code => code.interp env
  | .readOne address => .read .na1 (address.interp env)
  | .assignOne dst rhs => .write .na1 (dst.interp env) (rhs.interp env)
  | .memcpy dst width src =>
    memcpyExpr (dst.interp env) (.lit (.int (width.interp env : Int))) (src.interp env)
  | .sumUnit tag dst => sumUnitExpr (tag : Int) (dst.interp env)
  | .sumAssign tag dst src => sumAssignExpr (tag : Int) (dst.interp env) (src.interp env)
  | .sumMemcpy tag dst width src =>
    sumMemcpyExpr (tag : Int) (width.interp env : Int) (dst.interp env) (src.interp env)
  | .new width => newExpr (width.interp env : Int)
  | .delete width addr => deleteExpr (width.interp env : Int) (addr.interp env)
  | .call callee args target =>
    callPaths (callee.interp env) (args.toList.map (LayoutPath.interp env)) (env.resolveVal target)
  | .letIn rhs tail => .letIn tail.binder (rhs.interp env) (tail.interp env)
  | .letLayout rhs tail => .letIn tail.binder (rhs.interp env) ((tail.resolve env).interp env)
  | .newLifetime body => .letIn .anon newLifetimeExpr (body.interp env)
  | .endLifetime body => .letIn .anon endLifetimeExpr (body.interp env)

def LayoutCode.subst (code : LayoutCode Γ) (σ : Substitution Γ Δ) : LayoutCode Δ :=
  match code with
  | .plain code => .plain (code.subst σ)
  | .readOne address => .readOne (address.subst σ)
  | .assignOne dst rhs => .assignOne (dst.subst σ) (rhs.subst σ)
  | .memcpy dst width src => .memcpy (dst.subst σ) (width.subst σ) (src.subst σ)
  | .sumUnit tag dst => .sumUnit tag (dst.subst σ)
  | .sumAssign tag dst src => .sumAssign tag (dst.subst σ) (src.subst σ)
  | .sumMemcpy tag dst width src => .sumMemcpy tag (dst.subst σ) (width.subst σ) (src.subst σ)
  | .new width => .new (width.subst σ)
  | .delete width addr => .delete (width.subst σ) (addr.subst σ)
  | .call callee args target => .call (callee.subst σ) (args.map (LayoutPath.subst σ)) (target.replace σ)
  | .letIn rhs tail => .letIn (rhs.subst σ) (tail.subst σ)
  | .letLayout rhs tail => .letLayout (rhs.subst σ) (tail.subst σ)
  | .newLifetime body => .newLifetime (body.subst σ)
  | .endLifetime body => .endLifetime (body.subst σ)

structure LayoutBodyJudgment (Γ : List VarSort) where
  external : Edges Γ
  localLifetimes : LocalLifetimes Γ
  continuations : LayoutContinuations Γ
  input : LayoutResources Γ
  code : LayoutCode Γ

noncomputable def LayoutBodyJudgment.at (body : LayoutBodyJudgment Γ) (env : Env GF Γ) : IProp GF :=
  typedBody (body.external.interp env) (body.localLifetimes.interp env)
    (body.continuations.interp env) (body.input.interp env) (body.code.interp env)

def LayoutBodyJudgment.Valid (body : LayoutBodyJudgment Γ) (GF : BundledGFunctors) [TypeG GF] : Prop :=
  ∀ env : Env GF Γ, ⊢ body.at env

def LayoutBodyJudgment.subst (body : LayoutBodyJudgment Γ) (σ : Substitution Γ Δ) : LayoutBodyJudgment Δ :=
  ⟨body.external.replace σ, body.localLifetimes.replace σ, body.continuations.map (·.subst σ),
    body.input.subst σ, body.code.subst σ⟩

/-- Layout instruction output is scoped under its actual result value. -/
structure LayoutInstructionJudgment (Γ : List VarSort) where
  external : Edges Γ
  localLifetimes : LocalLifetimes Γ
  input : LayoutResources Γ
  code : LayoutCode Γ
  output : LayoutResources (.val :: Γ)

noncomputable def LayoutInstructionJudgment.at (instr : LayoutInstructionJudgment Γ)
    (env : Env GF Γ) : IProp GF :=
  typedInstruction (instr.external.interp env) (instr.localLifetimes.interp env)
    (instr.input.interp env) (instr.code.interp env)
    (fun result => instr.output.interp (env.extend (s := .val) result))

def LayoutInstructionJudgment.Valid (instr : LayoutInstructionJudgment Γ) (GF : BundledGFunctors)
    [TypeG GF] : Prop :=
  ∀ env : Env GF Γ, ⊢ instr.at env

def LayoutInstructionJudgment.subst (instr : LayoutInstructionJudgment Γ) (σ : Substitution Γ Δ) :
    LayoutInstructionJudgment Δ :=
  ⟨instr.external.replace σ, instr.localLifetimes.replace σ, instr.input.subst σ,
    instr.code.subst σ, instr.output.subst (σ.lift .val)⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
