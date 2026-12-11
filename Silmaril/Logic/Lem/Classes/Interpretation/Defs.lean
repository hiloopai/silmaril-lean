module

public import Silmaril.Logic.Lem.Classes.Passing.Defs

/-! # Interpreting a resolved Lem expression at an ordered instance table

Evaluate factories at their selected instances and read fields from
dictionary values. Only the target signature has a Core interpretation.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes
open Core

variable {T : TypeModel} {F : Fragment} {n d : Nat} {Γ : Ctx n d} {δ : TyEnv n}

/-- Partial assignments allow an abstract constraint to be absent. -/
abbrev Values (T : TypeModel) (δ : TyEnv n) := (p : Requirement n) → Option (Val δ p.goal.dict)

def Bindings.values (b : Bindings Γ) (ρ : Env δ Γ) : Values T δ :=
  fun p => (b p).map fun ⟨i, h⟩ => h ▸ ρ i

/-- Move dictionary slots along a type-preserving renaming. Keys stay fixed. -/
def Bindings.rename {k} {Δ : Ctx n k} (b : Bindings Γ) (r : Indreln.Binders.Ren Γ Δ) : Bindings Δ :=
  fun p => (b p).map fun ⟨i, h⟩ => ⟨(r i).1, (r i).2.trans h⟩

def Qualified.arguments (q : Qualified) {δ : TyEnv q.plain.arity} (ds : Env δ (q.domains Ty.param)) :
    Values T δ := q.bindings.values (Indreln.Binders.extend (fun j => j.elim0) ds)

/-- Apply the interpretation of a specialized global to dictionary values. -/
def Qualified.invoke (q : Qualified) (M : Model F) (δ : TyEnv n) (c : F.Const q.lower)
    (σ : Fin q.plain.arity → Ty n) (ds : Env δ (q.domains σ)) : Val δ (q.plain.body.subst σ) :=
  Curried.uncurry δ (q.domains σ) (q.plain.body.subst σ)
    (q.subst_lower σ ▸ (Ref.mk q.lower c σ).eval M δ) ds

def Symbol.meaning (M : Model F) (δ : TyEnv n) : {s : Core.Scheme} → (u : Symbol F s) →
    (σ : Fin s.arity → Ty n) → Env δ (u.signature.domains σ) → Val δ (s.body.subst σ)
  | _, .plain c, σ, _ => (Ref.mk _ c σ).eval M δ
  | _, .qualified q c, σ, ds => q.invoke M δ c σ ds
  | _, .method c i, σ, ds => c.field_at i σ ▸ Dictionary.get δ (ds (0 : Fin 1)) i
  | _, .inlineMethod c i alt, σ, ds =>
    if isParam (σ (0 : Fin 1)) then (c.signature i).invoke M δ alt σ ds
    else c.field_at i σ ▸ Dictionary.get δ (ds (0 : Fin 1)) i

/-- Realize an evidence tree directly, without generating terms. -/
def Evidence.interpret (M : Model F) (δ : TyEnv n) (dicts : Values T δ) :
    {g : Goal n} → Evidence F g → Option (Val δ g.dict)
  | _, .need p => dicts p
  | g, .use r σ eq cs => do
    let ds ← collect (fun i => (cs i).interpret M δ dicts)
    have h : r.profile.builder.plain.body.subst σ = g.dict :=
      (r.profile.cls.subst_dict r.profile.spec.plain.body σ).trans (congrArg Goal.dict eq)
    return h ▸ r.profile.builder.invoke M δ r.factory σ ds

/-- Compositional meaning of the typed source term under a fixed table.
The global clause requires selected evidence, independently of search
depth, for every argument. Lambdas must agree on every input. -/
def Denotes (M : Model F) (rs : List (Entry F)) (δ : TyEnv n) (dicts : Values T δ) :
    {d : Nat} → {Γ : Ctx n d} → {a : Ty n} → Term (source F) Γ a → Env δ Γ → Val δ a → Prop
  | _, _, _, Term.var i, ρ, v => v = ρ i
  | _, _, _, Term.bool b, _, v => v = b
  | _, _, _, Term.global ⟨_, u, σ⟩, _, v =>
    ∃ ds, (∀ i, ∃ p : Evidence F ((Symbol.signature u).goals σ i),
      Selected rs p ∧ p.interpret M δ dicts = some (ds i)) ∧ v = Symbol.meaning M δ u σ ds
  | _, _, _, Term.lam t, ρ, f => ∀ x, Denotes M rs δ dicts t (ρ.push x) (f x)
  | _, _, _, Term.app t u, ρ, v =>
    ∃ f x, Denotes M rs δ dicts t ρ f ∧ Denotes M rs δ dicts u ρ x ∧ v = f x

/-- The second table preserves the selected evidence at the specialized
uses in this term. Unused entries may change arbitrarily. -/
def Retains (rs ts : List (Entry F)) :
    {d : Nat} → {Γ : Ctx n d} → {a : Ty n} → Term (source F) Γ a → Prop
  | _, _, _, Term.var _ | _, _, _, Term.bool _ => True
  | _, _, _, Term.global ⟨_, u, σ⟩ =>
    ∀ i (p : Evidence F ((Symbol.signature u).goals σ i)), Selected rs p → Selected ts p
  | _, _, _, Term.lam t => Retains rs ts t
  | _, _, _, Term.app f x => Retains rs ts f ∧ Retains rs ts x

end Silmaril.Logic.Lem.Classes
