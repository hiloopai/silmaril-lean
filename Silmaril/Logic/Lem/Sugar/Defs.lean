module

public import Silmaril.Logic.Lem.Sugar.Sets.Defs

/-! # Resolved Lem expression forms and their relational semantics -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar
open Core Pattern

variable {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F} {n : Nat}

/-- The caller fixes one polymorphic unspecified value before checking
incomplete cases. There is no distinguished monadic failure operation. -/
abbrev arbitraryScheme : Scheme := ⟨1, .param 0⟩

def arbitrary {d} {Γ : Ctx n d} (c : F.Const arbitraryScheme) (r : Ty n) : Term F Γ r :=
  .global ⟨arbitraryScheme, c, fun _ => r⟩

/-- One result segment per input occurrence, including empty segments. -/
inductive Segments {α β : Type} (step : α → List β → Prop) : List α → List β → Prop where
  | nil : Segments step [] []
  | cons {x xs ys zs} : step x ys → Segments step xs zs → Segments step (x :: xs) (ys ++ zs)

/-- Children have already been checked at monotypes. A binder's input is in
the enclosing scope. Only the remaining expression sees the pattern names. -/
inductive Expr (M : Model F) : Locals n → Ty n → Type where
  | core {l a} (t : Term F l.ctx a) : Expr M l a
  | neg {l} (t : Term F l.ctx .bool) : Expr M l .bool
  | binary {l} (op : Connective) (p q : Term F l.ctx .bool) : Expr M l .bool
  | list {l a} (ts : List (Term F l.ctx a)) : Expr M l (.list a)
  | empty {l} (a : Ty n) : Expr M l (setTy a)
  | set {l a} (Q : EqualityAt M a) (ts : List (Term F l.ctx a)) : Expr M l (setTy a)
  | box {l a} (k : Sets.Codec M) (inner : Expr M l (setTy a)) : Expr M l (Sets.ty a)
  | guard {l b} (pred : Term F l.ctx .bool) (yes no : Expr M l b) : Expr M l b
  | collect {l a b} (xs : Term F l.ctx (.list a)) (p : Pat M a)
      (rest : Expr M (p.scope l) (.list b)) : Expr M l (.list b)
  | image {l a b} (dom : Domain M l.ctx a) (p : Pat M a)
      (rest : Expr M (p.scope l) (setTy b)) : Expr M l (setTy b)
  | quant {l a} (universal : Bool) (dom : Domain M l.ctx a) (p : Pat M a)
      (rest : Expr M (p.scope l) .bool) : Expr M l .bool
  | bind {l a m r} (op : Term F l.ctx (.arr m (.arr (.arr a r) r)))
      (action : Term F l.ctx m) (p : Pat M a) (total : p.irrefutable = true)
      (rest : Expr M (p.scope l) r) : Expr M l r
  | bindCase {l a m r} (op : Term F l.ctx (.arr m (.arr (.arr a r) r)))
      (action : Term F l.ctx m) (p : Pat M a) (miss : F.Const arbitraryScheme)
      (rest : Expr M (p.scope l) r) : Expr M l r

def Sets.Representation.pack {l : Locals n} {a : Ty n} :
    (r : Sets.Representation M) → Expr M l (setTy a) → Expr M l (r.type a)
  | .predicate, e => e
  | .nominal k, e => .box k e

namespace Expr

def lower (L : Library M) : {l : Locals n} → {b : Ty n} → Expr M l b → Term F l.ctx b
  | _, _, .core t => t
  | _, _, .neg t => L.neg t
  | _, _, .binary op p q => lem_app% (L.binary op) [p, q]
  | _, _, .list ts => L.literal _ ts
  | _, _, .empty _ => .lam (.bool false)
  | _, _, .set Q ts => L.setLiteral Q ts
  | _, _, .box k inner => .app k.write (lower L inner)
  | _, _, .guard g yes no => branch L.data g (lower L yes) (lower L no)
  | _, _, .collect xs p rest =>
    L.concatMap xs (L.matching p (lower L rest) (some (L.literal _ [])))
  | _, _, .image dom p rest =>
    dom.union L (L.matching p (lower L rest) (some (.lam (.bool false))))
  | _, _, .quant u dom p rest =>
    .app (if u then dom.every L else dom.someWhere L)
      (L.matching p (lower L rest) (some (.bool u)))
  | _, _, .bind op action p _ rest => lem_app% op [action, L.matching p (lower L rest) none]
  | _, r, .bindCase op action p miss rest =>
    lem_app% op [action, L.matching p (lower L rest) (some (arbitrary miss r))]

/-- Meaning before macro expansion, relative to Core children and the resolved
bind operation. A refutable comprehension pattern contributes no values on a miss. -/
def Denotes (δ : TyEnv n) :
    {l : Locals n} → {b : Ty n} → Expr M l b → Env δ l.ctx → Val δ b → Prop
  | _, _, .core t, ρ, v => t.eval M δ ρ = v
  | _, _, .neg t, ρ, v => v = true ↔ ¬ t.eval M δ ρ = true
  | _, _, .binary op p q, ρ, v => v = true ↔ op.holds (p.eval M δ ρ = true) (q.eval M δ ρ = true)
  | _, _, .list ts, ρ, v => ts.map (fun t => t.eval M δ ρ) = v
  | _, _, .empty _, _, v => ∀ y, v y = false
  | _, _, .set _ ts, ρ, v => ∀ y, v y = true ↔ ∃ t ∈ ts, t.eval M δ ρ = y
  | _, _, .box k inner, ρ, v => Denotes δ inner ρ (k.members δ _ v)
  | _, _, .guard g yes no, ρ, v =>
    if (show Bool from g.eval M δ ρ) then Denotes δ yes ρ v else Denotes δ no ρ v
  | l, _, .collect xs p rest, ρ, v =>
    Segments (fun x ys => (∃ σ, p.Matches δ x l ρ σ ∧ Denotes δ rest σ ys) ∨
      ((¬ ∃ σ, p.Matches δ x l ρ σ) ∧ ys = [])) (xs.eval M δ ρ) v
  | l, _, .image dom p rest, ρ, v =>
    ∀ y, v y = true ↔ ∃ x σ s, dom.mem δ ρ x ∧ p.Matches δ x l ρ σ ∧
      Denotes δ rest σ s ∧ s y = true
  | l, _, .quant u dom p rest, ρ, v => v = true ↔
    if u then ∀ x σ, dom.mem δ ρ x → p.Matches δ x l ρ σ → Denotes δ rest σ true
    else ∃ x σ, dom.mem δ ρ x ∧ p.Matches δ x l ρ σ ∧ Denotes δ rest σ true
  | l, _, .bind op action p _ rest, ρ, v =>
    ∃ k, (∀ x σ, p.Matches δ x l ρ σ → Denotes δ rest σ (k x)) ∧
      op.eval M δ ρ (action.eval M δ ρ) k = v
  | l, r, .bindCase op action p miss rest, ρ, v =>
    ∃ k, (∀ x σ, p.Matches δ x l ρ σ → Denotes δ rest σ (k x)) ∧
      (∀ x, (¬ ∃ σ, p.Matches δ x l ρ σ) → k x = M arbitraryScheme miss (fun _ => r.denote δ)) ∧
      op.eval M δ ρ (action.eval M δ ρ) k = v

end Expr
end Silmaril.Logic.Lem.Sugar
