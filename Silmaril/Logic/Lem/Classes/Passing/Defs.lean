module

public import Silmaril.Logic.Lem.Classes.Resolution.Defs
public import Silmaril.Logic.Lem.Indreln.Binders.Defs

/-! # Dictionary passing for resolved rank-one expressions and instance methods -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes
open Core Indreln.Binders

variable {F G : Fragment} {n d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k} {a : Ty n}

def Class.signature (c : Class) (i : c.Field) : Qualified :=
  ⟨⟨1, (c.methods.get i).2⟩, [⟨c, 0⟩]⟩

/-- Source symbols carry their plain schemes during inference. No model
of the source fragment at arbitrary unconstrained instances is assumed. -/
inductive Symbol (F : Fragment) : Core.Scheme → Type where
  | plain {s} (c : F.Const s) : Symbol F s
  | qualified (q : Qualified) (c : F.Const q.lower) : Symbol F q.plain
  | method (c : Class) (i : c.Field) : Symbol F ⟨1, (c.methods.get i).2⟩
  | inlineMethod (c : Class) (i : c.Field) (alt : F.Const (c.signature i).lower) :
      Symbol F (c.signature i).plain

def source (F : Fragment) : Fragment := ⟨Symbol F⟩

def Symbol.map (f : Hom F G) : Hom (source F) (source G)
  | _, .plain c => .plain (f _ c)
  | _, .qualified s c => .qualified s (f _ c)
  | _, .method c i => .method c i
  | _, .inlineMethod c i alt => .inlineMethod c i (f _ alt)

variable {s : Core.Scheme}

def Symbol.needs : {s : Core.Scheme} → Symbol F s → List (Requirement s.arity)
  | _, .plain _ => []
  | _, .qualified q _ => q.needs
  | _, .method c _ => [⟨c, 0⟩]
  | _, .inlineMethod c i _ => (c.signature i).needs

def Symbol.signature (u : Symbol F s) : Qualified := ⟨s, u.needs⟩

theorem Class.field_at (c : Class) (i : c.Field) (σ : Fin 1 → Ty n) :
    c.field (σ 0) i = (c.methods.get i).2.subst σ := by
  unfold field
  congr 1
  exact funext fun j => congrArg σ (Subsingleton.elim _ _)

def Symbol.lower (ops : Hom Data.fragment F) : {s : Core.Scheme} → (u : Symbol F s) →
    (σ : Fin s.arity → Ty n) →
    (∀ i, Term F Γ (u.signature.domains σ i)) → Term F Γ (s.body.subst σ)
  | _, .plain c, σ, _ => .global ⟨_, c, σ⟩
  | _, .qualified q c, σ, xs => q.apply c σ xs
  | _, .method c i, σ, xs =>
      c.field_at i σ ▸ Dictionary.project ops (xs (0 : Fin 1)) i
  | _, .inlineMethod c i alt, σ, xs =>
    if isParam (σ (0 : Fin 1)) then (c.signature i).apply alt σ xs
    else c.field_at i σ ▸ Dictionary.project ops (xs (0 : Fin 1)) i

structure Backend (F : Fragment) where
  data : Hom Data.fragment F
  instances : List (Entry F)
  depth : Nat

/-- Transport registered symbols through a Core signature extension. -/
def Backend.map (B : Backend F) (f : Hom F G) : Backend G :=
  ⟨B.data.comp f, B.instances.map (Entry.map f), B.depth⟩

/-- Local dictionary indices, keyed by the whole constraint. -/
abbrev Bindings (Γ : Ctx n d) := (q : Requirement n) → Option {i // Γ i = q.goal.dict}

def Bindings.env (b : Bindings Γ) : Given F Γ :=
  fun q => (b q).map (fun ⟨i, h⟩ => h ▸ Term.var i)

def Bindings.push (b : Bindings Γ) (a : Ty n) : Bindings (Γ.push a) :=
  fun q => (b q).map (fun ⟨i, h⟩ => ⟨i.succ, h⟩)

namespace Backend
variable (B : Backend F)

/-- Instantiate the constrained symbol with the same substitution used
by inference and supply its dictionaries in signature order. -/
def use (env : Given F Γ) (u : Symbol F s) (σ : Fin s.arity → Ty n) :
    Option (Term F Γ (s.body.subst σ)) :=
  (collect fun i => synth B.instances B.depth env (u.signature.goals σ i)).map (u.lower B.data σ)

/-- The source and destination contexts differ by leading dictionary binders. -/
def translate {d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k} {a : Ty n}
    (r : Ren Γ Δ) (b : Bindings Δ) : Term (source F) Γ a → Option (Term F Δ a)
  | .var i => some (r.var i)
  | .bool v => some (.bool v)
  | .global ref => B.use b.env ref.sym ref.args
  | .lam t => (translate (r.push _) (b.push _) t).map Term.lam
  | .app f x => do return .app (← translate r b f) (← translate r b x)

/-- Search reaches a decision at every use site. A decided search may
report a missing instance. No restriction on unrelated goals is needed. -/
def Decided {d : Nat} {Γ : Ctx n d} {a : Ty n} : Term (source F) Γ a → Prop
  | .var _ | .bool _ => True
  | .global ref => ∀ i, resolve B.instances B.depth ((Symbol.signature ref.sym).goals ref.args i) ≠
      .exhausted
  | .lam t => Decided t
  | .app f x => Decided f ∧ Decided x

def prerequisites (g : Goal n) : Option (List (Requirement n)) :=
  match resolve B.instances B.depth g with
  | .found p => some p.requirements
  | _ => none

/-- Infer the residual parameter constraints before abstracting dictionaries. -/
def requirements {d : Nat} {Γ : Ctx n d} {a : Ty n} :
    Term (source F) Γ a → Option (List (Requirement n))
  | .var _ | .bool _ => some []
  | .global ref => do
    let qs ← collect fun i => B.prerequisites ((Symbol.signature ref.sym).goals ref.args i)
    return (List.ofFn qs).flatten
  | .lam t => requirements t
  | .app f x => do return (← requirements f) ++ (← requirements x)

end Backend

/-- General result type version of the Boolean telescope abstraction. -/
def abstractArgs {k : Nat} {Γ : Ctx n k} : {d : Nat} → (ts : Ctx n d) →
    Term F (under Γ ts) a → Term F Γ (Ty.arrows ts a)
  | 0, _, t => t
  | _ + 1, ts, t => .lam (abstractArgs (Fin.tail ts) t)

def Qualified.ctx (q : Qualified) := under Fin.elim0 (q.domains Ty.param)

def Qualified.bindings (q : Qualified) : Bindings q.ctx := fun p =>
  if h : q.needs.idxOf p < q.needs.length then
    let i : Fin q.needs.length := ⟨q.needs.idxOf p, h⟩
    let j := inner Fin.elim0 (q.domains Ty.param) i
    have e : q.needs.get i = p := List.getElem_idxOf h
    some ⟨j.1, j.2.trans (congrArg (fun q => q.goal.dict) e)⟩
  else none

abbrev Body (F : Fragment) (s : Core.Scheme) := Term F (Fin.elim0 : Ctx s.arity 0) s.body

namespace Backend
variable (B : Backend F)

def body (q : Qualified) {a : Ty q.plain.arity} (t : Term (source F) Fin.elim0 a) :
    Option (Term F q.ctx a) :=
  B.translate (outer Fin.elim0 (q.domains Ty.param)) q.bindings t

def close (q : Qualified) (t : Body (source F) q.plain) : Option (Body F q.lower) :=
  if q.Valid then (B.body q t).map (abstractArgs (q.domains Ty.param)) else none

def check (q : Qualified) (e : Inference.Expr (source F) 0) : Option (Body F q.lower) := do
  let t ← Inference.check Fin.elim0 e q.plain.body
  B.close q t

abbrev Declaration (F : Fragment) := (q : Qualified) × Body F q.lower

/-- Insert the residual constraint prefix of a generalized plain body. -/
def qualify (s : Core.Scheme) (t : Body (source F) s) : Option (Declaration F) := do
  let ps ← B.requirements t
  let q := Qualified.mk s ps.eraseDups
  let out ← B.close q t
  return ⟨q, out⟩

def infer (e : Inference.Expr (source F) 0) : Option (Declaration F) := do
  let ⟨s, t⟩ ← Inference.generalize e
  B.qualify s t

/-- Check all methods at their specialized types under just the declared
dictionary parameters. The new instance is not yet in the table. -/
def factory (r : Profile) (methods : r.cls.Field → Inference.Expr (source F) 0) :
    Option (Body F r.builder.lower) := do
  if r.Valid then
    let fields ← collect fun i => do
      let t ← Inference.check Fin.elim0 (methods i) (r.cls.field r.spec.plain.body i)
      B.body r.spec t
    return abstractArgs (r.spec.domains Ty.param) (Dictionary.pack B.data fields)
  else none

end Backend

/-- Independent dictionary-passing rules. Every inserted argument needs
both ordered instance evidence and a derivation of its Core dictionary. -/
inductive Translates (ops : Hom Data.fragment F) (rs : List (Entry F)) :
    {d k : Nat} → {Γ : Ctx n d} → {Δ : Ctx n k} → {a : Ty n} →
    Ren Γ Δ → Bindings Δ → Term (source F) Γ a → Term F Δ a → Prop where
  | var {d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
      (r : Ren Γ Δ) (b : Bindings Δ) (i) : Translates ops rs r b (.var i) (r.var i)
  | bool {d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
      (r : Ren Γ Δ) (b : Bindings Δ) (v) : Translates ops rs r b (.bool v) (.bool v)
  | global {d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
      (r : Ren Γ Δ) (b : Bindings Δ) {s : Core.Scheme} (u : Symbol F s) (σ : Fin s.arity → Ty n)
      (xs : ∀ i, Term F Δ (u.signature.domains σ i)) :
      (∀ i, ∃ p : Evidence F (u.signature.goals σ i), Selected rs p ∧ Builds b.env p (xs i)) →
      Translates ops rs r b (.global ⟨s, u, σ⟩) (u.lower ops σ xs)
  | lam {d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
      {r : Ren Γ Δ} {b : Bindings Δ} {dom : Ty n} {t u} :
      Translates ops rs (r.push dom) (b.push dom) t u → Translates ops rs r b (.lam t) (.lam u)
  | app {d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
      {r : Ren Γ Δ} {b : Bindings Δ} {f x t u} :
      Translates ops rs r b f t → Translates ops rs r b x u → Translates ops rs r b (.app f x) (.app t u)

/-- An inferred body preserves the resolved input before dictionary insertion. -/
def BodyOf (B : Backend F) (q : Qualified) (e : Inference.Expr (source F) 0)
    {a : Ty q.plain.arity} (u : Term F q.ctx a) : Prop :=
  ∃ t : Term (source F) Fin.elim0 a, Inference.forget t.erase = e ∧
    Translates B.data B.instances (outer Fin.elim0 (q.domains Ty.param)) q.bindings t u

def Implements (B : Backend F) (q : Qualified) (e : Inference.Expr (source F) 0)
    (t : Body F q.lower) : Prop :=
  q.Valid ∧ ∃ u : Term F q.ctx q.plain.body,
    BodyOf B q e u ∧ abstractArgs (q.domains Ty.param) u = t

def ImplementsInstance (B : Backend F) (r : Profile)
    (methods : r.cls.Field → Inference.Expr (source F) 0) (t : Body F r.builder.lower) : Prop :=
  r.Valid ∧ ∃ xs : ∀ i, Term F r.spec.ctx (r.cls.field r.spec.plain.body i),
    (∀ i, BodyOf B r.spec (methods i) (xs i)) ∧
      abstractArgs (r.spec.domains Ty.param) (Dictionary.pack B.data xs) = t

end Silmaril.Logic.Lem.Classes
