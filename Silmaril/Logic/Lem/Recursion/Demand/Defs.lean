module

public import Silmaril.Logic.Lem.Recursion.Reify.Thms
public import Silmaril.Logic.Lem.Directives.Inline.Defs

/-! # Preserving conditional demand when reifying a Core expression -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion

open Core Directives Indreln.Binders

variable {F : Fragment} {n k d l : Nat} {S : Signature n k} {Γ : Ctx n d} {Δ : Ctx n l} {a b : Ty n}

/-- Substitute ordinary terms into a demand tree. A call binds its answer. -/
def Body.subst {d l : Nat} {Γ : Ctx n d} {Δ : Ctx n l} {b : Ty n}
    (σ : Inline.Sub F Γ Δ) : Body F S Γ b → Body F S Δ b
  | .ret t => .ret (Inline.subst σ t)
  | .branch c y z => .branch (Inline.subst σ c) (y.subst σ) (z.subst σ)
  | .call i x next => .call i (Inline.subst σ x) (next.subst (σ.push _))

def Body.weaken (a : Ty n) (t : Body F S Γ b) : Body F S (Γ.push a) b :=
  t.subst (Inline.shift Γ a).var

/-- Demand only the selected arm once the guard has returned. -/
def Body.choose {d : Nat} {Γ : Ctx n d} :
    Body F S Γ .bool → Body F S Γ b → Body F S Γ b → Body F S Γ b
  | .ret c, y, z => .branch c y z
  | .branch p u v, y, z => .branch p (u.choose y z) (v.choose y z)
  | .call i x t, y, z => .call i x (t.choose (y.weaken _) (z.weaken _))

/-- Apply an old function to one recursive answer. -/
def Body.applyResult (i : Fin k) (u : Term F Γ (.arr (S.cod i) b)) (arg : Term F Γ (S.dom i)) :
    Body F S Γ b :=
  .call i arg (.ret (.app (rename (Inline.shift Γ (S.cod i)) u) (.var 0)))

def conditional (data : Hom Data.fragment F) (test : Term (F.sum S.fragment) Γ .bool)
    (yes no : Term (F.sum S.fragment) Γ b) : Term (F.sum S.fragment) Γ b :=
  .app (.app (.app ((Data.cond b).map (data.comp Hom.left)) test) yes) no

/-- Only a conditional linked to the supplied data primitive may split
demand. An ordinary call still demands its result before the continuation. -/
inductive Demand (data : Hom Data.fragment F) (S : Signature n k) :
    {d : Nat} → {Γ : Ctx n d} → {b : Ty n} →
    Term (F.sum S.fragment) Γ b → Body F S Γ b → Prop where
  | ordinary {d : Nat} {Γ : Ctx n d} {b : Ty n} {t : Term (F.sum S.fragment) Γ b} {r} :
      Reifies F S t r → Demand data S t r
  | branch {d : Nat} {Γ : Ctx n d} {b : Ty n}
      {test : Term (F.sum S.fragment) Γ .bool} {yes no : Term (F.sum S.fragment) Γ b} {p r s} :
      Demand data S test p → Demand data S yes r → Demand data S no s →
      Demand data S (conditional data test yes no) (p.choose r s)
  | applied {d : Nat} {Γ : Ctx n d} {b : Ty n}
      (i : Fin k) (u : Term F Γ (.arr (S.cod i) b)) (arg : Term F Γ (S.dom i)) :
      Demand data S (.app (u.map Hom.left) (S.apply i arg)) (.applyResult i u arg)
  | call {d : Nat} {Γ : Ctx n d} {b : Ty n} (i : Fin k) (arg : Term F Γ (S.dom i))
      {next : Term (F.sum S.fragment) (Γ.push (S.cod i)) b} {r} :
      Demand data S next r → Demand data S ((S.apply i arg).letIn next) (.call i arg r)

/-- Recognize an old function applied to one saturated recursive call.
Matching erased terms checks the actual linked symbols and type instances. -/
def reifyApplied (data : Hom Data.fragment F) (t : Term (F.sum S.fragment) Γ b) :
    Option {r // Demand data S t r} :=
  match ht : t.erase with
  | .app fn val => do
    let ⟨i, arg, eq⟩ ← Reify.call (F := F) (S := S) Γ val
    let ⟨u, hu⟩ ← Reify.oldTerm (F := F) (G := S.fragment) Γ (.arr (S.cod i) b) fn
    have same : Term.app (u.map Hom.left) (S.apply i arg) = t :=
      Term.erase_injective ((congrArg₂ Linked.app hu eq).trans ht.symm)
    return ⟨.applyResult i u arg, same ▸ .applied i u arg⟩
  | _ => none

end Silmaril.Logic.Lem.Recursion
