module

public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Defs
public import Silmaril.Logic.Lem.Indreln.Examples.Defs

/-! # Reconstruct the two predicate jobs of indreln2.lem -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Arithmetic

open Core Source Source.Comparison
open Elaboration (Key World Scope Publication)

variable {D : TypeModel} (Q : Adapter.Full D) (t : Surface.Target) (w : World)
  (s : Scope) (d : Surface.Decl) (p : Publication) (u : Scope) (e : Surface.Decl) (q : Publication)

/-- The second reference names the predicate produced by the first
installation. No inferred or requested mode is inserted into the source. -/
structure Chain where
  paths : s.path = ["Indreln2"] ∧ u.path = ["Indreln2"]
  constructors : Hom Peano.fragment w.frag
  zero : w.lookup ["Indreln2", "Z"] = some ⟨_, constructors _ .z⟩
  succ : w.lookup ["Indreln2", "S"] = some ⟨_, constructors _ .s⟩
  first : Reconstructed t w s d p constructors add
  plainAdd : ¬ generates first.batch.group.members
  second : Reconstructed t (first.world Q plainAdd) u e q first.hom mul
  plainMul : ¬ generates second.batch.group.members

def Chain.symbol? (key : Key) (ty : Scheme) :
    Option {c : w.frag.Const ty // w.lookup key = some ⟨ty, c⟩} :=
  match w.lookup key with
  | none => none
  | some ⟨r, c⟩ =>
    if h : r = ty then some ⟨h ▸ c, by cases h; rfl⟩ else none

def chain? : Option (Chain Q t w s d p u e q) := do
  if paths : s.path = ["Indreln2"] ∧ u.path = ["Indreln2"] then
    let z ← Chain.symbol? w ["Indreln2", "Z"] ⟨0, Peano.declared⟩
    let succ ← Chain.symbol? w ["Indreln2", "S"] ⟨0, .arr Peano.declared Peano.declared⟩
    let f : Hom Peano.fragment w.frag := fun _ x => match x with
      | .z => z.val
      | .s => succ.val
    let a ← reconstruct? t w s d p f add
    if ha : generates a.batch.group.members then none else
      let b ← reconstruct? t (a.world Q ha) u e q a.hom mul
      if hb : generates b.batch.group.members then none
      else return ⟨paths, f, z.property, succ.property, a, ha, b, hb⟩
  else none

variable {Q t w s d p u e q} (c : Chain Q t w s d p u e q)

def Chain.numeral : Nat → Peano.Carrier w.types :=
  Peano.numeral (@Model.reduct w.types _ _ c.constructors w.runtime)

def Chain.world := c.second.world Q c.plainMul

abbrev Chain.ternaryScheme : Scheme := ⟨0, predicateTypes ternary 0⟩

def Chain.addSymbol : c.world.frag.Const Chain.ternaryScheme := c.second.hom _ (.inl (.inr (.rel 0)))

def Chain.mulSymbol : c.world.frag.Const Chain.ternaryScheme := c.second.hom _ (.inr (.rel 0))

/-- The designated values of the named predicate symbols, at the
carriers in the preceding world. -/
def Chain.value (symbol : c.world.frag.Const Chain.ternaryScheme) :
    Peano.Carrier w.types → Peano.Carrier w.types → Peano.Carrier w.types → Bool :=
  c.world.runtime Chain.ternaryScheme symbol Fin.elim0

end Silmaril.Logic.Lem.Indreln.Examples.Arithmetic
