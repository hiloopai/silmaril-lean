module

public import Silmaril.Machine.MemInterface.Thms
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Relational adapters for dependent interfaces

A request can be observed even when no reply can be adapted. The order compares
both kinds of observation. A reply carries the command indices of both fibers,
so composition can use the same intermediate command on the outward and return
paths. These are stateless relations on individual exchanges.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface

universe uCmd uReply vCmd vReply wCmd wReply

-- The result sort uses the maximum, but the two levels index different fields of Interface.
set_option linter.checkUnivs false in
/-- A category tag for the same dependent interfaces. Keep this a regular
definition so instance search distinguishes it from `Interface`. -/
def RelInterface := Interface.{uCmd, uReply}

/-- Retag the interface without changing its commands or replies. -/
def RelInterface.ofInterface (A : Interface.{uCmd, uReply}) : RelInterface.{uCmd, uReply} := A

/-- Forget the category tag. -/
def RelInterface.toInterface (X : RelInterface.{uCmd, uReply}) : Interface.{uCmd, uReply} := X

@[simp] theorem RelInterface.toInterface_ofInterface (A : Interface.{uCmd, uReply}) :
    (RelInterface.ofInterface A).toInterface = A := rfl

@[simp] theorem RelInterface.ofInterface_toInterface (X : RelInterface.{uCmd, uReply}) :
    RelInterface.ofInterface X.toInterface = X := rfl

namespace Interface

/-- A relation on commands and a supported, contravariant relation on replies. -/
structure RelHom (A : Interface.{uCmd, uReply}) (B : Interface.{vCmd, vReply}) where
  /-- Command `c` may be forwarded as `d`. -/
  request : A.Cmd → B.Cmd → Prop
  /-- For this command pair, a reply from `B` may be returned to `A`. -/
  reply : (c : A.Cmd) → (d : B.Cmd) → B.Reply d → A.Reply c → Prop
  /-- Every reply has a matching request. An allowed pair may have no replies. -/
  support : ∀ {c d rB rA}, reply c d rB rA → request c d

namespace RelHom

open CategoryTheory

variable {A : Interface.{uCmd, uReply}} {B : Interface.{vCmd, vReply}}
variable {C : Interface.{wCmd, wReply}}

@[ext] theorem ext {R S : RelHom A B}
    (hreq : ∀ c d, R.request c d ↔ S.request c d)
    (hrep : ∀ c d rB rA, R.reply c d rB rA ↔ S.reply c d rB rA) : R = S := by
  cases R; cases S; congr 1
  · funext c d; exact propext (hreq c d)
  · funext c d b a; exact propext (hrep c d b a)

/-- Unions and intersections act on both graphs. For an empty intersection
both predicates hold everywhere, so even its replies have request support. -/
instance : CompleteLattice (RelHom A B) where
  le R S := (∀ c d, R.request c d → S.request c d) ∧
    (∀ c d rB rA, R.reply c d rB rA → S.reply c d rB rA)
  le_refl _ := ⟨fun _ _ h => h, fun _ _ _ _ h => h⟩
  le_trans _ _ _ h k :=
    ⟨fun c d => k.1 c d ∘ h.1 c d, fun c d b a => k.2 c d b a ∘ h.2 c d b a⟩
  le_antisymm _ _ h k :=
    ext (fun c d => ⟨h.1 c d, k.1 c d⟩) (fun c d b a => ⟨h.2 c d b a, k.2 c d b a⟩)
  bot := ⟨fun _ _ => False, fun _ _ _ _ => False, fun h => h⟩
  bot_le _ := ⟨fun _ _ => False.elim, fun _ _ _ _ => False.elim⟩
  top := ⟨fun _ _ => True, fun _ _ _ _ => True, fun h => h⟩
  le_top _ := ⟨fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  sup R S := {
    request := fun c d => R.request c d ∨ S.request c d
    reply := fun c d b a => R.reply c d b a ∨ S.reply c d b a
    support := fun h => h.imp R.support S.support }
  le_sup_left _ _ := ⟨fun _ _ => Or.inl, fun _ _ _ _ => Or.inl⟩
  le_sup_right _ _ := ⟨fun _ _ => Or.inr, fun _ _ _ _ => Or.inr⟩
  sup_le _ _ _ h k :=
    ⟨fun _ _ p => p.elim (h.1 _ _) (k.1 _ _),
     fun _ _ _ _ p => p.elim (h.2 _ _ _ _) (k.2 _ _ _ _)⟩
  inf R S := {
    request := fun c d => R.request c d ∧ S.request c d
    reply := fun c d b a => R.reply c d b a ∧ S.reply c d b a
    support := fun h => ⟨R.support h.1, S.support h.2⟩ }
  inf_le_left _ _ := ⟨fun _ _ => And.left, fun _ _ _ _ => And.left⟩
  inf_le_right _ _ := ⟨fun _ _ => And.right, fun _ _ _ _ => And.right⟩
  le_inf _ _ _ h k :=
    ⟨fun _ _ p => ⟨h.1 _ _ p, k.1 _ _ p⟩, fun _ _ _ _ p => ⟨h.2 _ _ _ _ p, k.2 _ _ _ _ p⟩⟩
  sSup F := {
    request := fun c d => ∃ R ∈ F, R.request c d
    reply := fun c d b a => ∃ R ∈ F, R.reply c d b a
    support := fun ⟨R, hR, h⟩ => ⟨R, hR, R.support h⟩ }
  isLUB_sSup _ :=
    ⟨fun R hR => ⟨fun _ _ h => ⟨R, hR, h⟩, fun _ _ _ _ h => ⟨R, hR, h⟩⟩,
     fun _ h => ⟨fun _ _ ⟨_, hR, p⟩ => (h hR).1 _ _ p,
                 fun _ _ _ _ ⟨_, hR, p⟩ => (h hR).2 _ _ _ _ p⟩⟩
  sInf F := {
    request := fun c d => ∀ R ∈ F, R.request c d
    reply := fun c d b a => ∀ R ∈ F, R.reply c d b a
    support := fun h R hR => R.support (h R hR) }
  isGLB_sInf _ :=
    ⟨fun R hR => ⟨fun _ _ h => h R hR, fun _ _ _ _ h => h R hR⟩,
     fun _ h => ⟨fun _ _ p _ hR => (h hR).1 _ _ p,
                 fun _ _ _ _ p _ hR => (h hR).2 _ _ _ _ p⟩⟩

/-- Graph of a total adapter. The command equality transports the incoming
reply to the fiber on which `replyMap` is defined. -/
def ofHom (f : Hom A B) : RelHom A B where
  request c d := d = f.cmdMap c
  reply c d rB rA := ∃ h : d = f.cmdMap c, f.replyMap c (h ▸ rB) = rA
  support := fun ⟨h, _⟩ => h

/-- The graph of the identity adapter. -/
def id (A : Interface) : RelHom A A := ofHom (𝟙 A)

/-- Forward requests through `R` then `S`. The return path witnesses a
single intermediate command `d` and a single reply in its fiber. -/
def comp (R : RelHom A B) (S : RelHom B C) : RelHom A C where
  request c e := ∃ d, R.request c d ∧ S.request d e
  reply c e rC rA := ∃ d rB, R.reply c d rB rA ∧ S.reply d e rC rB
  support := fun ⟨d, _, hR, hS⟩ => ⟨d, R.support hR, S.support hS⟩

end RelHom
end Interface
end Silmaril.Machine.MemInterface
