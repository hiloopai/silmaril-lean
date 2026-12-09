module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Generic dependent interface category

A **dependent interface** `Interface` packages a type of commands and a reply
type for each command.  The command/reply decomposition is structurally analogous
to the `outcome` / continuation style of Sail's concurrency interface
(rems-project/sail e9e7eb3..., lib/concurrency_interface/read_write_v2.sail),
where each operation returns a typed result to the caller.

A morphism `A ⟶ B` sends commands forward (`cmdMap : A.Cmd → B.Cmd`) and
adapts replies contravariantly (`replyMap : ∀ c, B.Reply (cmdMap c) → A.Reply c`).
This categorical structure — identity, composition, and the functor laws — is our
own construction; it is not part of the Sail source.  Intuitively a morphism
"simulates" A through B: each A-command is enacted as a B-command and the
B-reply is converted back to what A expects.  This is the standard arena / lens
structure at the simple (non-dependent) level.

Command and reply types live in independent universes. Each pair of levels
gives a category. Raw adapters and their composition may also cross levels.

This file defines:
- `Interface`: dependent interface (Cmd, Reply)
- `Interface.Hom`: morphisms (forward cmdMap, contravariant replyMap)
- `Interface.instCategory`: the Category instance
- `Interface.Hom.ext_of_eq`: extensionality for morphisms with equal command maps
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface

open CategoryTheory

universe uCmd uReply vCmd vReply wCmd wReply

/-- A **Sail-style dependent interface**: a type of commands and, for each
command, the type of replies the caller receives back from the system. -/
structure Interface : Type (max uCmd uReply + 1) where
  /-- The type of commands that can be issued. -/
  Cmd   : Type uCmd
  /-- The reply type for each command. -/
  Reply : Cmd → Type uReply

namespace Interface

/-- A morphism of interfaces `A ⟶ B` consists of a forward command map and a
contravariant reply adapter: every A-command is enacted as a B-command, and the
B-reply is converted back to what A expects.

This is our categorical construction: `cmdMap` picks the B-command for each
A-command, and `replyMap` translates the B-result back to the A-caller. -/
structure Hom (A : Interface.{uCmd, uReply}) (B : Interface.{vCmd, vReply}) where
  /-- Forward map on commands: each A-command maps to a B-command. -/
  cmdMap   : A.Cmd → B.Cmd
  /-- Contravariant adapter on replies: a B-reply for `cmdMap c` gives an
  A-reply for `c`. -/
  replyMap : ∀ (c : A.Cmd), B.Reply (cmdMap c) → A.Reply c

/-- Compose adapters even when their three interfaces use different universes. -/
def Hom.comp {A : Interface.{uCmd, uReply}} {B : Interface.{vCmd, vReply}}
    {C : Interface.{wCmd, wReply}} (f : Hom A B) (g : Hom B C) : Hom A C :=
  ⟨g.cmdMap ∘ f.cmdMap, fun c r => f.replyMap c (g.replyMap (f.cmdMap c) r)⟩

/-- The category of dependent interfaces for a fixed pair of universes.

Identity: the identity morphism maps each command to itself and each reply to
itself.  Composition: `f ≫ g` applies `f` then `g` on commands, and applies the
reply adapters in reverse order.  All laws hold by definitional reduction. -/
instance instCategory : Category Interface.{uCmd, uReply} where
  Hom   := Hom
  id  _ := ⟨id, fun _ r => r⟩
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Extensionality for interface morphisms: if two morphisms have the same command
map, and their reply adapters agree up to transport along that equality, they are
equal.

The `hcmd ▸ r` transport carries `r : B.Reply (f.cmdMap c)` to
`B.Reply (g.cmdMap c)` via `hcmd`; in practice callers prove each `hrep c r` by
`cases c <;> exact rfl`.  Using `exact rfl` rather than the `rfl` tactic matters:
the `rfl` tactic uses reducible transparency and cannot unfold `def`s or
`instance`s without `@[reducible]`; `exact rfl` uses semireducible (default)
transparency and can unfold regular `def`s and `instance`s such as `fenceHom`
and `instCategory`, making both sides reduce to the same value on each arm. -/
theorem Hom.ext_of_eq {A : Interface.{uCmd, uReply}} {B : Interface.{vCmd, vReply}} {f g : Hom A B}
    (hcmd : ∀ c, f.cmdMap c = g.cmdMap c)
    (hrep  : ∀ c r, f.replyMap c r = g.replyMap c (hcmd c ▸ r)) : f = g := by
  obtain ⟨fcmd, frep⟩ := f; obtain ⟨gcmd, grep⟩ := g
  have hcmd' : fcmd = gcmd := funext hcmd
  subst hcmd'
  exact congrArg (Hom.mk fcmd) (funext fun c => funext fun r => hrep c r)

end Interface

end Silmaril.Machine.MemInterface
