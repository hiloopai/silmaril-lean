module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Recursive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI Lifetime

variable {Γ : List VarSort} {m n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

mutual
  /-- Syntax evidence for the Copy and Send demands on a captured type.
  Callable types are admissible independently of their argument and result types. -/
  inductive CaptureTy (Γ : List VarSort) : Ty Γ → Prop where
    | traits {ty : Ty Γ} : HasTrait [] .copy ty → HasTrait [] .send ty → CaptureTy Γ ty
    | boolean : CaptureTy Γ .boolean
    | integer : CaptureTy Γ .integer
    | uninit (width : Nat) : CaptureTy Γ (.uninit width)
    | function {m n : Nat} (sig : CallSignature Γ m n) : CaptureTy Γ sig.type
    /-- The reference is Copy and its pointee must support sharing across threads. -/
    | shared {κ : LftTerm Γ} {ty : Ty Γ} :
        HasTrait [] .sync ty → CaptureTy Γ (.shared κ ty)
    | product {n : Nat} {fields : Types Γ n} :
        CaptureTypes Γ fields → CaptureTy Γ (.product fields)
    | sum {n : Nat} {variants : Types Γ n} :
        CaptureTypes Γ variants → CaptureTy Γ (.sum variants)

  inductive CaptureTypes (Γ : List VarSort) : {n : Nat} → Types Γ n → Prop where
    | nil : CaptureTypes Γ .nil
    | cons {n : Nat} {ty : Ty Γ} {rest : Types Γ n} :
        CaptureTy Γ ty → CaptureTypes Γ rest → CaptureTypes Γ (.cons ty rest)
end

/-- Frozen CopyC/SendC formation for ordered hasty captures. -/
inductive CaptureContext (Γ : List VarSort) : Resources Γ → Prop where
  | nil : CaptureContext Γ []
  | cons {path : Path Γ} {ty : Ty Γ} {tail : Resources Γ} :
      CaptureTy Γ ty → CaptureContext Γ tail → CaptureContext Γ (.hasty path ty :: tail)

/-- A function's lexical capture table is closed before its own binders
are installed. The named self slot is optional. -/
structure FunctionIntro (Γ : List VarSort) (n : Nat) where
  self : Binder
  ret : String
  params : Vector Binder n
  body : Expr
  captures : List (String × Val Γ)
  fresh : ∀ x ∈ captures.map Prod.fst, x ∉ Binder.names (self :: .named ret :: params.toList)
  closed : body.Closed (Binder.names (self :: .named ret :: params.toList) ++ captures.map Prod.fst)

def FunctionIntro.code (fn : FunctionIntro Γ n) : Code Γ :=
  .template (.funRec fn.self fn.params.toList (.named fn.ret) fn.body) fn.captures (by
    exact fn.closed)

def FunctionIntro.closedBody (fn : FunctionIntro Γ n) (env : Env GF Γ) : Expr :=
  closeCaptures env fn.captures fn.body

theorem FunctionIntro.closedBody_closed (fn : FunctionIntro Γ n) (env : Env GF Γ) :
    (fn.closedBody env).Closed (Binder.names (fn.self :: .named fn.ret :: fn.params.toList)) :=
  closeCaptures_closed env fn.captures fn.body _
    (closed_weaken _ fn.closed (fun _ h => List.mem_append.mpr (Or.symm (List.mem_append.mp h))))

def FunctionIntro.value (fn : FunctionIntro Γ n) (env : Env GF Γ) : Value :=
  .recursive fn.self (.named fn.ret :: fn.params.toList) (fn.closedBody env) (fn.closedBody_closed env)

/-- Instantiate the runtime binders by the frozen simultaneous right fold. -/
def FunctionIntro.instantiate (fn : FunctionIntro Γ n) (env : Env GF Γ)
    (self ret : Value) (args : Vector Value n) : Expr :=
  let code := fn.closedBody env
  (code.substValues (fn.self :: .named fn.ret :: fn.params.toList)
    (self :: ret :: args.toList)).getD code

/-- Uniform body premise at the chosen signature and actual runtime values.
The published rule retains persistent external facts from the introduction
site and gives the body a singleton local context for the call lifetime. -/
noncomputable def FunctionIntro.bodyAt (fn : FunctionIntro Γ n)
    (sig : CallSignature Γ m n) (capturedE : Edges Γ) (resources : Resources Γ) (env : Env GF Γ)
    (selected : Vector Lft m) (fresh : Lft) (self ret : Value) (args : Vector Value n) : IProp GF :=
  let fp := sig.interp env
  let param := fp selected
  typedBody (param.external fresh ++ capturedE.interp env) [(fresh, [])]
    [returnCont fresh ret (packedBox param.result)]
    (functionSelfInputs fn.self fp self ++ (functionInputs param args ++ resources.interp env))
    (fn.instantiate env self ret args)

def FunctionIntro.BodyValid (fn : FunctionIntro Γ n)
    (sig : CallSignature Γ m n) (capturedE : Edges Γ) (resources : Resources Γ)
    (GF : BundledGFunctors) [TypeG GF] : Prop :=
  ∀ (env : Env GF Γ) (selected : Vector Lft m) (fresh : Lft) (self ret : Value) (args : Vector Value n),
    ⊢ fn.bodyAt sig capturedE resources env selected fresh self ret args

def FunctionIntro.instruction (fn : FunctionIntro Γ n) (sig : CallSignature Γ m n)
    (E : Edges Γ) (L : LocalLifetimes Γ) (resources : Resources Γ) : InstructionJudgment Γ :=
  ⟨E, L, resources, fn.code, [.hasty (.root (.var .here)) (sig.type.rename (fun i => .there i))]⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
