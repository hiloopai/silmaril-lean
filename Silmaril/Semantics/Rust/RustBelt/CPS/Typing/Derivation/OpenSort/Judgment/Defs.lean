module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Substitution.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI Lifetime

variable {Γ Δ : List VarSort} {n m : Nat}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Continuation argument slots follow the order of the value vector. -/
def vals (Γ : List VarSort) : Nat → List VarSort
  | 0 => Γ
  | n + 1 => .val :: vals Γ n

def Env.extendVals (env : Env GF Γ) : {n : Nat} → Vector Value n → Env GF (vals Γ n)
  | 0, _ => env
  | _ + 1, args => (env.extendVals args.tail).extend (s := .val) args.head

def Env.resolveVal (env : Env GF Γ) (a : Val Γ) : Value := a.interp env.lookup

def Substitution.liftVals (σ : Substitution Γ Δ) : (n : Nat) → Substitution (vals Γ n) (vals Δ n)
  | 0 => σ
  | n + 1 => Substitution.lift (σ.liftVals n) .val

abbrev Resources (Γ : List VarSort) := List (Resource Γ)

noncomputable def Resources.interp (env : Env GF Γ) (entries : Resources Γ) : TypeCtx GF :=
  entries.map (Resource.interp env)

def Resources.subst (σ : Substitution Γ Δ) (entries : Resources Γ) : Resources Δ :=
  entries.map (Resource.subst σ)

/-- A fixed-shape source demand whose paths may refer to the actual supplied
arguments. The entry lifetimes and the target are in the outer context. -/
structure Continuation (Γ : List VarSort) where
  target : Val Γ
  entry : LocalLifetimes Γ
  arity : Nat
  demand : Resources (vals Γ arity)

abbrev Continuations (Γ : List VarSort) := List (Continuation Γ)

noncomputable def Continuation.interp (entry : Continuation Γ) (env : Env GF Γ) : ContCtxEntry GF :=
  ⟨env.resolveVal entry.target, entry.entry.interp env, entry.arity,
    fun args => entry.demand.interp (env.extendVals args)⟩

def Continuation.subst (entry : Continuation Γ) (σ : Substitution Γ Δ) : Continuation Δ :=
  ⟨entry.target.replace σ, entry.entry.replace σ, entry.arity, entry.demand.subst (σ.liftVals entry.arity)⟩

noncomputable def Continuations.interp (entries : Continuations Γ) (env : Env GF Γ) : ContCtx GF :=
  entries.map (·.interp env)

def Continuations.subst (entries : Continuations Γ) (σ : Substitution Γ Δ) : Continuations Δ :=
  entries.map (·.subst σ)

/-- Preserve ambient variables under one value binder. -/
def Substitution.weakenVal : Substitution Γ (.val :: Γ) :=
  fun {s} (i : Var Γ s) => Term.var s (.there i)

/-- Preserve ambient variables under one lifetime binder. -/
def Substitution.weakenLft : Substitution Γ (.lft :: Γ) :=
  fun {s} (i : Var Γ s) => Term.var s (.there i)

def reindexCaptures (σ : Substitution Γ Δ) (captures : List (String × Val Γ)) :
    List (String × Val Δ) :=
  captures.map (fun (x, a) => (x, a.replace σ))

/-- A named or anonymous result binder with a lexically captured tail.
The freshness condition keeps the ambient capture table disjoint from
the result binder. Inner binders retain the frozen shadowing behavior. -/
structure LetTail (Γ : List VarSort) where
  binder : Binder
  body : Expr
  captures : List (String × Val Γ)
  fresh : ∀ x ∈ captures.map Prod.fst, x ∉ Binder.names [binder]
  closed : body.Closed (Binder.names [binder] ++ captures.map Prod.fst)

def LetTail.subst (tail : LetTail Γ) (σ : Substitution Γ Δ) : LetTail Δ :=
  ⟨tail.binder, tail.body, reindexCaptures σ tail.captures,
    by simpa only [reindexCaptures, List.map_map, Function.comp_def] using tail.fresh,
    by simpa only [reindexCaptures, List.map_map, Function.comp_def] using tail.closed⟩

def LetTail.boundCapture (binder : Binder) : List (String × Val (.val :: Γ)) :=
  match binder with
  | .anon => []
  | .named x => [(x, .var .here)]

private theorem LetTail.boundCapture_names (binder : Binder) :
    (LetTail.boundCapture (Γ := Γ) binder).map Prod.fst = Binder.names [binder] := by
  cases binder <;> rfl

/-- Named CPS templates close over their sorted capture table. Raw jumps
and calls use an ordered vector of sorted paths. -/
inductive Code (Γ : List VarSort) where
  | template (expr : Expr) (captures : List (String × Val Γ))
      (closed : expr.Closed (captures.map Prod.fst))
  | jump {n : Nat} (target : Val Γ) (args : Vector (Path Γ) n)
  | call {n : Nat} (callee : Path Γ) (args : Vector (Path Γ) n) (ret : Val Γ)
  | letIn (rhs : Code Γ) (tail : LetTail Γ)
  | newLifetime (tail : Code Γ)
  | endLifetime (tail : Code Γ)

def LetTail.code (tail : LetTail Γ) : Code (.val :: Γ) :=
  .template tail.body (LetTail.boundCapture tail.binder ++ reindexCaptures Substitution.weakenVal tail.captures) (by
    simpa only [List.map_append, LetTail.boundCapture_names, reindexCaptures, List.map_map, Function.comp_def]
      using tail.closed)

def closeCaptures (env : Env GF Γ) (captures : List (String × Val Γ)) (expr : Expr) : Expr :=
  captures.foldr (fun (name, a) body => body.subst name (env.resolveVal a).toExpr) expr

/-- Close ambient captures while leaving the runtime result binder open. -/
def LetTail.interp (tail : LetTail Γ) (env : Env GF Γ) : Expr :=
  closeCaptures env tail.captures tail.body

def Code.interp (code : Code Γ) (env : Env GF Γ) : Expr :=
  match code with
  | .template expr captures _ => closeCaptures env captures expr
  | .jump target args => .app (env.resolveVal target).toExpr (args.toList.map (Path.interp env))
  | .call callee args ret => callPaths (callee.interp env) (args.toList.map (Path.interp env))
      (env.resolveVal ret)
  | .letIn rhs tail => .letIn tail.binder (rhs.interp env) (tail.interp env)
  | .newLifetime tail => .letIn .anon newLifetimeExpr (tail.interp env)
  | .endLifetime tail => .letIn .anon endLifetimeExpr (tail.interp env)

def Code.subst (code : Code Γ) (σ : Substitution Γ Δ) : Code Δ :=
  match code with
  | .template expr captures closed =>
    .template expr (reindexCaptures σ captures) (by
      simpa only [reindexCaptures, List.map_map, Function.comp_def] using closed)
  | .jump target args => .jump (target.replace σ) (args.map (Path.subst σ))
  | .call callee args ret => .call (callee.subst σ) (args.map (Path.subst σ)) (ret.replace σ)
  | .letIn rhs tail => .letIn (rhs.subst σ) (tail.subst σ)
  | .newLifetime tail => .newLifetime (tail.subst σ)
  | .endLifetime tail => .endLifetime (tail.subst σ)

structure BodyJudgment (Γ : List VarSort) where
  external : Edges Γ
  localLifetimes : LocalLifetimes Γ
  continuations : Continuations Γ
  input : Resources Γ
  code : Code Γ

noncomputable def BodyJudgment.at (j : BodyJudgment Γ) (env : Env GF Γ) : IProp GF :=
  typedBody (j.external.interp env) (j.localLifetimes.interp env)
    (j.continuations.interp env) (j.input.interp env) (j.code.interp env)

/-- As in paper §7, the sort valuation is outside the entailment and
the thread and spatial hypotheses are inside it. -/
def BodyJudgment.Valid (j : BodyJudgment Γ) (GF : BundledGFunctors) [TypeG GF] : Prop :=
  ∀ env : Env GF Γ, ⊢ j.at env

def BodyJudgment.subst (j : BodyJudgment Γ) (σ : Substitution Γ Δ) : BodyJudgment Δ :=
  ⟨j.external.replace σ, j.localLifetimes.replace σ, j.continuations.subst σ,
    j.input.subst σ, j.code.subst σ⟩

structure InstructionJudgment (Γ : List VarSort) where
  external : Edges Γ
  localLifetimes : LocalLifetimes Γ
  input : Resources Γ
  code : Code Γ
  output : Resources (.val :: Γ)

noncomputable def InstructionJudgment.at (j : InstructionJudgment Γ) (env : Env GF Γ) : IProp GF :=
  typedInstruction (j.external.interp env) (j.localLifetimes.interp env)
    (j.input.interp env) (j.code.interp env)
    (fun result => j.output.interp (env.extend (s := .val) result))

def InstructionJudgment.Valid (j : InstructionJudgment Γ) (GF : BundledGFunctors) [TypeG GF] : Prop :=
  ∀ env : Env GF Γ, ⊢ j.at env

def InstructionJudgment.subst (j : InstructionJudgment Γ) (σ : Substitution Γ Δ) : InstructionJudgment Δ :=
  ⟨j.external.replace σ, j.localLifetimes.replace σ, j.input.subst σ, j.code.subst σ,
    j.output.subst (σ.lift .val)⟩

/-- The instruction's output sees the result slot. The ambient
lifetimes, continuations and residual resources are weakened into it. -/
def LetTail.judgment (tail : LetTail Γ) (instr : InstructionJudgment Γ)
    (C : Continuations Γ) (frame : Resources Γ) : BodyJudgment (.val :: Γ) :=
  let σ : Substitution Γ (.val :: Γ) := Substitution.weakenVal
  ⟨instr.external.replace σ, instr.localLifetimes.replace σ, C.subst σ,
    instr.output ++ frame.subst σ, tail.code⟩

def InstructionJudgment.letBody (instr : InstructionJudgment Γ) (tail : LetTail Γ)
    (C : Continuations Γ) (input : Resources Γ) : BodyJudgment Γ :=
  ⟨instr.external, instr.localLifetimes, C, input, .letIn instr.code tail⟩

/-- The bound environment of the body in frozen function ownership.
The fresh-call slot precedes the selected lifetimes. The return target is
introduced before the ordered argument vector. -/
abbrev CallScope (Γ : List VarSort) (lifetimes arity : Nat) :=
  vals (.val :: .lft :: lfts Γ lifetimes) arity

def Env.enterCall (env : Env GF Γ) (selected : Vector Lft m) (call : Lft)
    (ret : Value) (args : Vector Value n) : Env GF (CallScope Γ m n) :=
  (((env.extendLfts selected).extend (s := .lft) call).extend (s := .val) ret).extendVals args

def Substitution.liftCall (σ : Substitution Γ Δ) (lifetimes arity : Nat) :
    Substitution (CallScope Γ lifetimes arity) (CallScope Δ lifetimes arity) :=
  Substitution.liftVals (Substitution.lift (Substitution.lift (σ.liftLfts lifetimes) .lft) .val) arity

noncomputable def BodyJudgment.callAt (j : BodyJudgment (CallScope Γ m n)) (env : Env GF Γ)
    (selected : Vector Lft m) (call : Lft) (ret : Value) (args : Vector Value n) : IProp GF :=
  j.at (env.enterCall selected call ret args)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
