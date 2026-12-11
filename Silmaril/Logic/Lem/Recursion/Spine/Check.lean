module

public import Silmaril.Logic.Lem.Recursion.Spine.Defs

/-! # Proof-producing check for saturation through the decreasing argument -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core Indreln.Binders

variable {n d l : Nat} {F : Fragment} {a b t : Ty n} {Γ : Ctx n d} {Δ : Ctx n l}

def sameVar (u v : Term F Γ b) : Option (PLift (u = v)) :=
  match hu : u.erase, hv : v.erase with
  | .var i, .var j =>
    if eq : i = j then some ⟨Term.erase_injective (hu.trans (eq ▸ hv.symm))⟩ else none
  | _, _ => none

structure Checked (pos : Focus a t) (c : Context F a t Γ Δ) (u : Term (F.sum (decl t)) Γ b) where
  term : Term F Δ b
  mode : Option (Focus a b)
  proof : Uses pos c u term mode

variable (pos : Focus a t) (c : Context F a t Γ Δ)

def checkedSelf (r : Ref (F.sum (decl t)) n)
    (h : r = ⟨⟨n, t⟩, .inr .fresh, Ty.param⟩) : Checked pos c (.global r) :=
  let eq : r.type = t := by rw [h]; exact t.subst_id
  have same : r.term eq = self (Γ := Γ) t := by cases h; rfl
  let u : Checked pos c (r.term eq) := same.symm ▸ ⟨c.answer, some pos, .recur c⟩
  let undo {x y : Ty n} (e : x = y) (v : Term (F.sum (decl t)) Γ x)
      (q : Checked pos c (e ▸ v)) : Checked pos c v := by cases e; exact q
  undo eq (.global r) u

def ref : (r : Ref (F.sum (decl t)) n) → Option (Checked pos c (.global r))
  | ⟨s, .inl x, σ⟩ => some ⟨.global ⟨s, x, σ⟩, none, .old c (.global ⟨s, x, σ⟩)⟩
  | ⟨_, .inr .fresh, σ⟩ =>
    if h : ∀ j, σ j = Ty.param j then
      some (checkedSelf pos c _ (congrArg (Ref.mk (F := F.sum (decl t)) ⟨n, t⟩ (.inr .fresh)) (funext h)))
    else none

/-- A successful comparison must certify equality of typed terms. -/
abbrev Compare (F : Fragment) (n : Nat) :=
  ∀ {d : Nat} {Γ : Ctx n d} {b : Ty n} (u v : Term F Γ b), Option (PLift (u = v))

def applyWith (same : Compare (F.sum (decl t)) n) {y : Ty n} : {x : Ty n} → (mode : Option (Focus a (.arr x y))) →
    {f : Term (F.sum (decl t)) Γ (.arr x y)} → {u : Term (F.sum (decl t)) Γ x} →
    (g : Term F Δ (.arr x y)) → Uses pos c f g mode →
    (v : Term F Δ x) → Uses pos c u v none → Option (Checked pos c (.app f u))
  | _, none, _, _, fn, h, v, hv => some ⟨.app fn v, none, .app h hv⟩
  | _, some (.next _ r), _, _, fn, h, v, hv => some ⟨.app fn v, some r, .more h hv⟩
  | _, some (.here _), _, u, fn, h, v, hv => do
    let ⟨eq⟩ ← same u c.tail
    return ⟨.app fn v, none, by cases eq; exact .smaller h hv⟩

def apply {y : Ty n} : {x : Ty n} → (mode : Option (Focus a (.arr x y))) →
    {f : Term (F.sum (decl t)) Γ (.arr x y)} → {u : Term (F.sum (decl t)) Γ x} →
    (g : Term F Δ (.arr x y)) → Uses pos c f g mode →
    (v : Term F Δ x) → Uses pos c u v none → Option (Checked pos c (.app f u)) :=
  applyWith pos c sameVar

def projectWith (same : Compare (F.sum (decl t)) n) {d l : Nat} {Γ : Ctx n d} {Δ : Ctx n l} (ctx : Context F a t Γ Δ) {b : Ty n}
    (u : Term (F.sum (decl t)) Γ b) : Option (Checked pos ctx u) :=
  match u with
  | .var i => some ⟨_, none, .old ctx (.var i)⟩
  | .bool x => some ⟨_, none, .old ctx (.bool x)⟩
  | .global r => ref pos ctx r
  | .lam body => do
    let ⟨t, none, h⟩ ← projectWith same (ctx.push _) body | none
    return ⟨.lam t, none, .lam h⟩
  | .app f u => do
    let g ← projectWith same ctx f
    let ⟨v, none, hv⟩ ← projectWith same ctx u | none
    applyWith pos ctx same g.mode g.term g.proof v hv

def project {d l : Nat} {Γ : Ctx n d} {Δ : Ctx n l} (ctx : Context F a t Γ Δ) {b : Ty n}
    (u : Term (F.sum (decl t)) Γ b) : Option (Checked pos ctx u) :=
  projectWith pos sameVar ctx u

end Silmaril.Logic.Lem.Recursion.Spine
