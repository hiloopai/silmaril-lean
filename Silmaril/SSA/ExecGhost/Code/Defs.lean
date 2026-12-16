module

public import Silmaril.SSA.ExecGhost.Choice.Thms
public import Silmaril.SSA.ExecGhost.Observation.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Parts.Thms

/-!
# Separate computational and logical contexts

Neel Krishnaswami, *ssa-v2*, notes/concurrent/ghost.md. The variable
distinction follows Ghalayini and Krishnaswami (ICFP 2023). This is a
new Silmaril presentation by guarded control-flow blocks.
-/

@[expose] public section

namespace SSA.ExecGhost

open Nom

/-- The only thread annotations are the fork pre/post and lock invariant. -/
def Marks (F : Type) : ThrKind → Type
  | .fork => F × F
  | .newlock => F
  | _ => Unit

def attach {𝔸 F : Type} : (k : ThrKind) → k.Arg 𝔸 → Marks F k → k.ArgF 𝔸 F
  | .fork, _, m => m
  | .newlock, _, m => m
  | .stop, v, _ => v
  | .join, v, _ => v
  | .detach, v, _ => v
  | .acquire, v, _ => v
  | .release, v, _ => v
  | .destroy, v, _ => v

/-- An instruction and its successor labels. No formulas or ghost
environment occur in the type. Both fork results have successors. -/
inductive Bare (𝔸 : Type) (S : ActSig.{0}) (C X : Type) where
  | bot
  | ret (x : X)
  | act (k : S.Kind) (v : S.Arg k) (next : S.Ret k → C)
  | thread (k : ThrKind) (v : k.Arg 𝔸) (next : k.Ret 𝔸 → C)

variable {𝔸 W Sorts F C G H X : Type} {S : ActSig.{0}} {El : Sorts → Type}
  [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]

/-- The graph is indexed by the computational label and environment C.
An observation extends only H. Only its predicate, the annotations and
the logical environment sent to the next block can consult H. -/
inductive Block (𝔸 : Type) (S : ActSig.{0}) {Sorts : Type} (El : Sorts → Type) (W F C G X : Type)
    [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W] : Type → Type 1 where
  | bot {H : Type} : Block 𝔸 S El W F C G X H
  | ret {H : Type} (x : X) : Block 𝔸 S El W F C G X H
  | act {H : Type} (k : S.Kind) (v : S.Arg k) (next : S.Ret k → C) (env : H → S.Ret k → G) :
      Block 𝔸 S El W F C G X H
  | thread {H : Type} (k : ThrKind) (v : k.Arg 𝔸) (mark : H → Marks F k)
      (next : k.Ret 𝔸 → C) (env : H → k.Ret 𝔸 → G) : Block 𝔸 S El W F C G X H
  | observe {H : Type} (s : Sorts) (P : H → Fam 𝔸 (El s) W) (body : Block 𝔸 S El W F C G X (H × El s)) :
      Block 𝔸 S El W F C G X H

/-- A label may store any tuple or tagged sum of computational variables.
Pure lets, tests and jumps are functions of these variables. -/
abbrev Graph (𝔸 : Type) (S : ActSig.{0}) {Sorts : Type} (El : Sorts → Type) (W F C G X : Type)
    [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W] := C → Block 𝔸 S El W F C G X G

/-- Total erasure includes every ordinary action, even a specification action. -/
def Block.erase {H : Type} : Block 𝔸 S El W F C G X H → Bare 𝔸 S C X
  | .bot => .bot
  | .ret x => .ret x
  | .act k v next _ => .act k v next
  | .thread k v _ next _ => .thread k v next
  | .observe _ _ body => body.erase

/-- A set of generators suffices to test both attributes. Join of
effects (including the effect of a graph) is union. -/
inductive Generator (S : ActSig.{0}) where
  | action (k : S.Kind)
  | thread (k : ThrKind)
  | observe

def Exec (run : S.Kind → Prop) (E : Set (Generator S)) : Prop :=
  ∀ k, .action k ∈ E → run k

def Real (E : Set (Generator S)) : Prop := .observe ∉ E

def Block.effect {H : Type} : Block 𝔸 S El W F C G X H → Set (Generator S)
  | .bot | .ret _ => ∅
  | .act k _ _ _ => {.action k}
  | .thread k _ _ _ _ => {.thread k}
  | .observe _ _ body => insert .observe body.effect

def Bare.effect : Bare 𝔸 S C X → Set (Generator S)
  | .bot | .ret _ => ∅
  | .act k _ _ => {.action k}
  | .thread k _ _ => {.thread k}

def Graph.effect (r : Graph 𝔸 S El W F C G X) : Set (Generator S) :=
  ⋃ c, (r c).effect

def Graph.erase (r : Graph 𝔸 S El W F C G X) : C → Bare 𝔸 S C X :=
  fun c => (r c).erase

/-- Interpret the two graphs in one ambient signature to use the
pinned scheduler. Bare blocks can only select base or thread nodes. -/
noncomputable def Bare.round (El : Sorts → Type) (W : Type)
    [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W] :
    Bare 𝔸 S C X → Thread 𝔸 (ghostSig 𝔸 S El W) (X ⊕ C)
  | .bot => ⊥
  | .ret x => Tree.ret (.inl x)
  | .act k v next => Tree.node ⟨.inl (.inl k), v⟩ fun b => Tree.ret (.inr (next b))
  | .thread k v next => Tree.node ⟨.inr k, v⟩ fun b => Tree.ret (.inr (next b))

noncomputable def Block.round {H : Type} : Block 𝔸 S El W F C G X H → H →
    Tree (thrSigF 𝔸 F (ghostSig 𝔸 S El W)).R (X ⊕ (C × G))
  | .bot, _ => ⊥
  | .ret x, _ => Tree.ret (.inl x)
  | .act k v next env, g =>
    Tree.node ⟨.inl (.inl k), v⟩ fun b => Tree.ret (.inr (next b, env g b))
  | .thread k v mark next env, g =>
    Tree.node ⟨.inr k, attach k v (mark g)⟩ fun b => Tree.ret (.inr (next b, env g b))
  | .observe s P body, g =>
    Tree.node ⟨.inl (.inr (.observe s)), P g⟩ fun b => body.round (g, b)

noncomputable def Graph.den (r : Graph 𝔸 S El W F C G X) (cg : C × G) :
    Tree (thrSigF 𝔸 F (ghostSig 𝔸 S El W)).R X :=
  Tree.dagger (fun z : C × G => (r z.1).round z.2) cg

noncomputable def Graph.bare (r : Graph 𝔸 S El W F C G X) (c : C) :
    Thread 𝔸 (ghostSig 𝔸 S El W) X :=
  Tree.dagger (fun z => (r.erase z).round El W) c

end SSA.ExecGhost
