module

public import Silmaril.Logic.Lem.Directives.Inline.Defs
public import Silmaril.Logic.Lem.Elaboration.World.Defs
public import Silmaril.Logic.Lem.Recursion.Thms

/-! # Structural descent in one position of a curried Lem function -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core Indreln.Binders

variable {n d l : Nat} {F : Fragment} {a b t : Ty n}

/-- Arguments on either side of the selected list may vary independently. -/
inductive Focus (a : Ty n) : Ty n → Type where
  | here (b : Ty n) : Focus a (.arr (.list a) b)
  | next (b : Ty n) {c : Ty n} (rest : Focus a c) : Focus a (.arr b c)

def Focus.index : {t : Ty n} → Focus a t → Nat
  | _, .here _ => 0
  | _, .next _ r => r.index + 1

variable {I : TypeModel} {δ : TyEnv n}

/-- Equality at a fixed list and *all* other arguments. -/
def Focus.At (xs : List (Val δ a)) : {t : Ty n} → Focus a t → Val δ t → Val δ t → Prop
  | _, .here _, f, g => f xs = g xs
  | _, .next _ r, f, g => ∀ x, r.At xs (f x) (g x)

/-- Supply the list to the internal recursion as soon as the caller
reaches its position, keeping the exported scheme unchanged. -/
def Focus.diagonal : {t : Ty n} → Focus a t → (List (Val δ a) → Val δ t) → Val δ t
  | _, .here _, f => fun xs => f xs xs
  | _, .next _ r, f => fun x => r.diagonal fun xs => f xs x

/-- Remove just the focused argument. All other quantification
is represented by equality at a (possibly higher-order) function type. -/
def Focus.rest : {t : Ty n} → Focus a t → Ty n
  | _, .here b => b
  | _, .next b r => .arr b r.rest

/-- Restore a shadowed list parameter without using its value. -/
def Focus.ignore : {t : Ty n} → (p : Focus a t) → Val δ p.rest → Val δ t
  | _, .here _, f => fun _ => f
  | _, .next _ r, f => fun x => r.ignore (f x)

def Focus.insert {d : Nat} {Γ : Ctx n d} : {t : Ty n} → (p : Focus a t) →
    Term F Γ p.rest → Term F Γ t
  | _, .here _, f => .lam (rename (Directives.Inline.shift Γ (.list a)) f)
  | _, .next b r, f => .lam (r.insert (.app (rename (Directives.Inline.shift Γ b) f) (.var 0)))

def Focus.stepType (p : Focus a t) : Bool → Ty n
  | false => t
  | true => p.rest

def Focus.restoreValue (p : Focus a t) : (shadow : Bool) → Val δ (p.stepType shadow) → Val δ t
  | false, f => f
  | true, f => p.ignore f

def Focus.restore {Γ : Ctx n d} (p : Focus a t) : (shadow : Bool) → Term F Γ (p.stepType shadow) → Term F Γ t
  | false, f => f
  | true, f => p.insert f

abbrev decl (t : Ty n) := Elaboration.single ⟨n, t⟩

variable {Γ : Ctx n d} {Δ : Ctx n l}

def self (t : Ty n) : Term (F.sum (decl t)) Γ t :=
  (Ref.mk (F := F.sum (decl t)) ⟨n, t⟩ (.inr .fresh) Ty.param).term t.subst_id

/-- The inverse image of the original tail and a smaller curried answer.
Under a binder both move by one, independently of source names. -/
structure Context (F : Fragment) (a t : Ty n) (Γ : Ctx n d) (Δ : Ctx n l) where
  tail : Term (F.sum (decl t)) Γ (.list a)
  ren : Ren Γ Δ
  answer : Term F Δ t

def Context.push (c : Context F a t Γ Δ) (b : Ty n) : Context F a t (Γ.push b) (Δ.push b) :=
  ⟨rename (Directives.Inline.shift Γ b) c.tail, c.ren.push b,
    rename (Directives.Inline.shift Δ b) c.answer⟩

/-- A partial spine may only be used as the function of an application.
It becomes an ordinary term exactly upon receiving the designated tail. -/
inductive Uses (pos : Focus a t) : {d l : Nat} → {Γ : Ctx n d} → {Δ : Ctx n l} →
    Context F a t Γ Δ → {b : Ty n} →
    Term (F.sum (decl t)) Γ b → Term F Δ b → Option (Focus a b) → Prop where
  | old {d l : Nat} {Γ : Ctx n d} {Δ : Ctx n l} {b : Ty n} (c : Context F a t Γ Δ) (u : Term F Γ b) :
      Uses pos c (u.map Hom.left) (rename c.ren u) none
  | recur {d l : Nat} {Γ : Ctx n d} {Δ : Ctx n l} (c : Context F a t Γ Δ) : Uses pos c (self t) c.answer (some pos)
  | lam {d l : Nat} {Γ : Ctx n d} {Δ : Ctx n l} {b : Ty n} {c : Context F a t Γ Δ} {u v} :
      Uses pos (c.push b) u v none → Uses pos c (.lam u) (.lam v) none
  | app {d l : Nat} {Γ : Ctx n d} {Δ : Ctx n l} {c : Context F a t Γ Δ} {f g u v} :
      Uses pos c f g none → Uses pos c u v none → Uses pos c (.app f u) (.app g v) none
  | more {d l : Nat} {Γ : Ctx n d} {Δ : Ctx n l} {b : Ty n} {c : Context F a t Γ Δ} {f g u v r} :
      Uses pos c f g (some (.next b r)) → Uses pos c u v none →
      Uses pos c (.app f u) (.app g v) (some r)
  | smaller {d l : Nat} {Γ : Ctx n d} {Δ : Ctx n l} {b : Ty n} {c : Context F a t Γ Δ} {f g v} :
      Uses pos c f g (some (.here b)) → Uses pos c c.tail v none →
      Uses pos c (.app f c.tail) (.app g v) none

def related (xs : List (Val δ a)) (mode : Option (Focus a b)) (f g : Val δ b) : Prop :=
  match mode with
  | none => f = g
  | some p => p.At xs f g

end Silmaril.Logic.Lem.Recursion.Spine
