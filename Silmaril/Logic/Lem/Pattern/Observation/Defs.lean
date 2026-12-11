module

public import Silmaril.Logic.Lem.Core.Defs

/-! # Boolean observations for finite pattern coverage proofs -/

@[expose] public section

namespace Silmaril.Logic.Lem.Pattern

open Core

/-- Paths name a bit in the decomposition of one input. -/
abbrev Path := List Bool
abbrev Bits := Path → Bool

def Bits.node (tag : Bool) (left right : Bits) : Bits
  | [] => tag
  | false :: p => left p
  | true :: p => right p

def Bits.zero : Bits := fun _ => false

def Bits.prod (left right : Bits) : Bits := .node false left right

def Bits.nat : Nat → Bits
  | 0 => .zero
  | k+1 => .node true (.nat k) .zero

def Bits.list {α : Type} (elem : α → Bits) : List α → Bits
  | [] => .zero
  | x :: xs => .node true (.prod (elem x) (.list elem xs)) .zero

/-- One interpretation per nominal head, shared by all rows. Observations are
used in proofs only. The executable coverage algorithm never inspects a carrier. -/
class Observations [I : TypeModel] where
  named : (c : TypeCtor) → (sizes : Fin c.numArity → Nat) → (args : Fin c.arity → HOL.Pointed) →
    ((i : Fin c.arity) → (args i).carrier → Bits) → (I.interpret c sizes args).carrier → Bits

instance (priority := low) [TypeModel] : Observations where
  named _ _ _ _ _ := .zero

def observe [TypeModel] [Observations] {n : Nat} (δ : TyEnv n) : (a : Ty n) → Val δ a → Bits
  | .bool, x => .node x .zero .zero
  | .nat, x => .nat x
  | .prod a b, x => .prod (observe δ a x.1) (observe δ b x.2)
  | .list a, x => .list (observe δ a) x
  | .named c sizes args, x =>
    Observations.named c sizes (fun i => (args i).denote δ) (fun i => observe δ (args i)) x
  | .arr .., _ | .param _, _ => .zero

/-- A conjunction of finite path tests. The empty conjunction accepts every input. -/
abbrev Cube := List (Path × Bool)

def Cube.accepts (c : Cube) (bits : Bits) : Prop := ∀ t ∈ c, bits t.1 = t.2

def Cube.under (p : Path) (c : Cube) : Cube := c.map fun t => (p ++ t.1, t.2)

def Cube.successors : Nat → Cube
  | 0 => []
  | k + 1 => ([], true) :: Cube.under [false] (successors k)

def Cube.numeral (k : Nat) : Cube := successors k ++ [(List.replicate k false, false)]

end Silmaril.Logic.Lem.Pattern
