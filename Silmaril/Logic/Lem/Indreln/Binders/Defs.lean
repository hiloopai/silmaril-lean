module

public import Mathlib.Data.Fin.Tuple.Basic
public import Silmaril.Logic.Lem.Core.Thms
public import Silmaril.Logic.Lem.Core.Curried.Thms

/-! # Binding a telescope in Core

Index zero in an argument list is the first argument. Core lambdas push
at zero, so the last introduced variable is nearest. The two inclusions
below keep earlier variables and newly bound variables separate.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Binders

open Core

variable {T : TypeModel} {n d k l : Nat} {F : Fragment} {Γ : Ctx n d} {Δ : Ctx n k} {Θ : Ctx n l}
  {a : Ty n} {δ : TyEnv n}

/-- Use a declaration under its own telescope of type parameters. -/
def global (c : F.Const ⟨n, a⟩) : Term F Γ a :=
  (Ref.mk ⟨n, a⟩ c Ty.param).term a.subst_id

/-- A type-preserving renaming of local variables. -/
abbrev Ren (Γ : Ctx n d) (Δ : Ctx n k) :=
  ∀ i, {j // Δ j = Γ i}

def Ren.var (r : Ren Γ Δ) (i : Fin d) : Term F Δ (Γ i) :=
  (r i).2 ▸ Term.var (r i).1

def Ren.pull (r : Ren Γ Δ) (ρ : Env δ Δ) : Env δ Γ :=
  fun i => (r i).2 ▸ ρ (r i).1

def Ren.comp (r : Ren Γ Δ) (s : Ren Δ Θ) : Ren Γ Θ :=
  fun i => ⟨(s (r i).1).1, (s (r i).1).2.trans (r i).2⟩

def Ren.push (r : Ren Γ Δ) (a : Ty n) : Ren (Γ.push a) (Δ.push a) :=
  Fin.cases ⟨0, rfl⟩ (fun i => ⟨(r i).1.succ, (r i).2⟩)

def rename {d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k} {a : Ty n}
    (r : Ren Γ Δ) : Term F Γ a → Term F Δ a
  | .var i => r.var i
  | .global c => .global c
  | .bool b => .bool b
  | .app t u => .app (rename r t) (rename r u)
  | .lam t => .lam (rename (r.push _) t)

/-- Recursive addition in binder introduction order. -/
def depth (k : Nat) : Nat → Nat
  | 0 => k
  | d + 1 => depth (k + 1) d

def under {k : Nat} (Γ : Ctx n k) : {d : Nat} → Ctx n d → Ctx n (depth k d)
  | 0, _ => Γ
  | _ + 1, ts => under (Γ.push (ts 0)) (Fin.tail ts)

def outer {k : Nat} (Γ : Ctx n k) : {d : Nat} → (ts : Ctx n d) → Ren Γ (under Γ ts)
  | 0, _ => fun i => ⟨i, rfl⟩
  | _ + 1, ts => fun i => outer (Γ.push (ts 0)) (Fin.tail ts) i.succ

def inner {k : Nat} (Γ : Ctx n k) : {d : Nat} → (ts : Ctx n d) → Ren ts (under Γ ts)
  | 0, _ => fun i => i.elim0
  | _ + 1, ts => Fin.cases (outer (Γ.push (ts 0)) (Fin.tail ts) 0)
      (inner (Γ.push (ts 0)) (Fin.tail ts))

def extend {k : Nat} {Γ : Ctx n k} (ρ : Env δ Γ) :
    {d : Nat} → {ts : Ctx n d} → Env δ ts → Env δ (under Γ ts)
  | 0, _, _ => ρ
  | _ + 1, _, xs => extend (ρ.push (xs 0)) (Fin.tail xs)

/-- Curried relation type, with Boolean result even at arity zero. -/
abbrev predTy (ts : Ctx n d) : Ty n := Ty.arrows ts .bool

abbrev applyPred (ts : Ctx n d) : Val δ (predTy ts) → Env δ ts → Bool :=
  Curried.uncurry δ ts .bool

def lams {k : Nat} {Γ : Ctx n k} : {d : Nat} → (ts : Ctx n d) →
    Term F (under Γ ts) .bool → Term F Γ (predTy ts)
  | 0, _, t => t
  | _ + 1, ts, t => .lam (lams (Fin.tail ts) t)

end Silmaril.Logic.Lem.Indreln.Binders
