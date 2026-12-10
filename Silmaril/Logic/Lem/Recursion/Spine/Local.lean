module

public import Silmaril.Logic.Lem.Recursion.Spine.Source

/-! # Checking a source arm before instantiation of its recursive symbol -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine
open Core Indreln.Binders
open Directives.Inline (shift Sub subst)

namespace Local

variable {F : Fragment} {n d k l : Nat} {a b t : Ty n}
  {Γ : Ctx n d} {Δ : Ctx n k} {Θ : Ctx n l}

/-- A variable of the original arm is either still a variable or is
the local function at its declared type. No other substitution is
allowed. Both cases retain the exact image for the `Uses` proof. -/
inductive Slot (u : Term (F.sum (decl t)) Γ b) where
  | old (i : Fin d) (e : Γ i = b) (ok : u = e ▸ .var i)
  | recur (e : t = b) (ok : u = e ▸ self t)

private theorem renameRef (r : Ref F n) (e : r.type = b) (ρ : Ren Γ Δ) :
    rename ρ (r.term e) = r.term e := by cases e; rfl

def Slot.shifted {u : Term (F.sum (decl t)) Γ b} (c : Ty n) :
    Slot u → Slot (rename (shift Γ c) u)
  | .old i e h => .old i.succ e (by subst b; cases h; rfl)
  | .recur e h => .recur e (by subst b; cases h; exact renameRef ..)

def Slot.check (pos : Focus a t) (ctx : Context F a t Γ Δ)
    {u : Term (F.sum (decl t)) Γ b} : Slot u → Checked pos ctx u
  | .old i e h => ⟨e ▸ ctx.ren.var i, none, by subst b; cases h; exact .old ctx (.var i)⟩
  | .recur e h => ⟨e ▸ ctx.answer, some (e ▸ pos), by subst b; cases h; exact .recur ctx⟩

abbrev Slots (s : Sub (F.sum (decl t)) Θ Γ) := ∀ i, Slot (s i)

def Slots.push {s : Sub (F.sum (decl t)) Θ Γ} (h : Slots s) (c : Ty n) : Slots (s.push c) :=
  Fin.cases (.old 0 rfl rfl) (fun i => (h i).shifted c)

def Slots.initial : Slots (F := F) (t := t) (Θ := Γ.push t) (Γ := Γ) (Fin.cases (self t) Term.var) :=
  Fin.cases (.recur rfl rfl) (fun i => .old i rfl rfl)

/-- Inspect the local reference before replacing it with a typed global.
The judgment still refers to the term after substitution. -/
def project {d k l : Nat} {Γ : Ctx n d} {Δ : Ctx n k} {Θ : Ctx n l} {b : Ty n}
    (pos : Focus a t) (ctx : Context F a t Γ Δ)
    {s : Sub (F.sum (decl t)) Θ Γ} (h : Slots s) (u : Term F Θ b) :
    Option (Checked pos ctx (subst s (u.map Hom.left))) :=
  match u with
  | .var i => some ((h i).check pos ctx)
  | .bool x => some ⟨_, none, .old ctx (.bool x)⟩
  | .global r => some ⟨_, none, .old ctx (.global r)⟩
  | .lam body => do
    let ⟨v, none, hv⟩ ← project pos (ctx.push _) (h.push _) body | none
    return ⟨.lam v, none, .lam hv⟩
  | .app f x => do
    let g ← project pos ctx h f
    let ⟨v, none, hv⟩ ← project pos ctx h x | none
    apply pos ctx g.mode g.term g.proof v hv

end Local

/-- Produce the same certificate as `Spine.compile`, without having
to reduce the identity instantiation of a nominal type in the step. -/
def Plan.compile {v s b} (o : Plan v s b) : Option (Compiled o.arms) := do
  let ⟨z, hz⟩ ← Reify.oldTerm (G := decl o.sig.result) Fin.elim0 o.sig.result o.arms.nil.erase
  let u := o.pos.restore o.split.reuses o.atHead
  let ⟨c, none, hc⟩ ← Local.project o.pos (context v.frag o.elt o.sig.result) Local.Slots.initial u | none
  return ⟨z, c, Term.erase_injective hz, hc⟩

end Silmaril.Logic.Lem.Recursion.Spine
