module

public import Silmaril.Machine.MemInterface.Thms
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Defs.Lattice

/-!
# Partial adapters between dependent interfaces

A request may be defined even if none of its replies can be adapted.
Keeping both graphs makes this distinction observable under extension,
intersection and compatible union. No decidability of either domain is assumed.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.Interface

/-- A partial forward command map and, at each defined command pair, a
partial backward map on replies. -/
structure PartialHom (A B : Interface) : Type where
  /-- Command `c` is sent as `d`. -/
  request : A.Cmd → B.Cmd → Prop
  /-- At `(c, d)`, a reply from B is translated into a reply for A. -/
  reply : (c : A.Cmd) → (d : B.Cmd) → B.Reply d → A.Reply c → Prop
  support : ∀ {c d rB rA}, reply c d rB rA → request c d
  request_unique : ∀ {c d d'}, request c d → request c d' → d = d'
  reply_unique : ∀ {c d rB rA rA'}, reply c d rB rA → reply c d rB rA' → rA = rA'

namespace PartialHom

variable {A B : Interface}

@[ext]
theorem ext {f g : PartialHom A B}
    (hreq : ∀ c d, f.request c d ↔ g.request c d)
    (hrep : ∀ c d rB rA, f.reply c d rB rA ↔ g.reply c d rB rA) : f = g := by
  have hr : f.request = g.request := by funext c d; exact propext (hreq c d)
  have hs : f.reply = g.reply := by funext c d b a; exact propext (hrep c d b a)
  cases f; cases g; cases hr; cases hs; rfl

/-- Extension preserves every request and every indexed reply witness. -/
instance : PartialOrder (PartialHom A B) where
  le f g := (∀ {c d}, f.request c d → g.request c d) ∧
    (∀ {c d rB rA}, f.reply c d rB rA → g.reply c d rB rA)
  le_refl _ := ⟨fun h => h, fun h => h⟩
  le_trans _ _ _ h k := ⟨fun x => k.1 (h.1 x), fun x => k.2 (h.2 x)⟩
  le_antisymm _ _ h k := ext (fun _ _ => ⟨h.1, k.1⟩) (fun _ _ _ _ => ⟨h.2, k.2⟩)

/-- Both graphs of the least adapter are empty. -/
instance : OrderBot (PartialHom A B) where
  bot := {
    request := fun _ _ => False
    reply := fun _ _ _ _ => False
    support := False.elim
    request_unique := False.elim
    reply_unique := False.elim }
  bot_le _ := ⟨False.elim, False.elim⟩

/-- Intersect the graphs independently, retaining a shared request even
when the reply graphs are disjoint. -/
instance : SemilatticeInf (PartialHom A B) where
  inf f g := {
    request := fun c d => f.request c d ∧ g.request c d
    reply := fun c d b a => f.reply c d b a ∧ g.reply c d b a
    support := fun h => ⟨f.support h.1, g.support h.2⟩
    request_unique := fun h k => f.request_unique h.1 k.1
    reply_unique := fun h k => f.reply_unique h.1 k.1 }
  inf_le_left _ _ := ⟨And.left, And.left⟩
  inf_le_right _ _ := ⟨And.right, And.right⟩
  le_inf _ _ _ h k := ⟨fun x => ⟨h.1 x, k.1 x⟩, fun x => ⟨h.2 x, k.2 x⟩⟩

/-- Outputs must agree on overlapping inputs in each graph. Once the
command outputs agree, the reply inputs have the same type `B.Reply d`. -/
structure Compatible (f g : PartialHom A B) : Prop where
  request : ∀ {c d d'}, f.request c d → g.request c d' → d = d'
  reply : ∀ {c d rB rA rA'}, f.reply c d rB rA → g.reply c d rB rA' → rA = rA'

/-- Take the union of both graphs when neither has conflicting outputs. -/
def union (f g : PartialHom A B) (h : Compatible f g) : PartialHom A B where
  request c d := f.request c d ∨ g.request c d
  reply c d b a := f.reply c d b a ∨ g.reply c d b a
  support x := x.imp f.support g.support
  request_unique x y := x.elim
    (fun u => y.elim (f.request_unique u) (h.request u))
    (fun v => y.elim (fun u => (h.request u v).symm) (g.request_unique v))
  reply_unique x y := x.elim
    (fun u => y.elim (f.reply_unique u) (h.reply u))
    (fun v => y.elim (fun u => (h.reply u v).symm) (g.reply_unique v))

/-- Issue just one request, with no reply adaptation. -/
def requestOnly (c : A.Cmd) (d : B.Cmd) : PartialHom A B where
  request c' d' := c' = c ∧ d' = d
  reply _ _ _ _ := False
  support := False.elim
  request_unique x y := x.2.trans y.2.symm
  reply_unique := False.elim

/-- Graph of a total adapter. The request equality transports the B-reply
to the index expected by `replyMap`. -/
def ofHom (f : Hom A B) : PartialHom A B where
  request c d := f.cmdMap c = d
  reply c d rB rA := ∃ h : f.cmdMap c = d, f.replyMap c (h.symm ▸ rB) = rA
  support x := x.elim fun h _ => h
  request_unique x y := x.symm.trans y
  reply_unique x y := x.elim fun _ hx => y.elim fun _ hy => hx.symm.trans hy

end PartialHom

end Silmaril.Machine.MemInterface.Interface
