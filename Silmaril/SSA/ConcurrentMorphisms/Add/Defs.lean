module

public import Silmaril.SSA.ConcurrentMorphisms.Pools.Thms
public import Silmaril.SSA.PoolBisimCounter.Thms

/-!
# Splitting an atomic addition of resources

An example in Neel Krishnaswami's *ssa-v2* model. Reuse the additive
separation algebra and formula semantics of `Silmaril.SSA.PoolBisimCounter`.
-/

@[expose] public section

namespace SSA.ConcurrentMorphisms.Add

open Nom Ref.ImplementationMaps
open scoped Silmaril.SSA.PoolBisimCounter

/-- The instruction takes an amount and returns the amount added. -/
abbrev sig : ActSig := ⟨Unit, fun _ => ℕ, fun _ => ℕ⟩

def inc (n : ℕ) : sig.Act := ⟨(), n⟩

def machine : Machine ℤ sig ℕ where
  step a w := some {Res.mk ∅ (a.arg, w + a.arg)}

/-- Split the argument into two amounts and add the two returned values. -/
noncomputable def code : Code sig sig := fun a =>
  Tree.bind (Tree.op (inc (a.arg / 2))) fun x =>
  Tree.bind (Tree.op (inc (a.arg - a.arg / 2))) fun y =>
  Tree.ret (x + y)

/-- The client chooses the starting resources for each argument. -/
def post (P : sig.Act → Set ℕ) (a : sig.Act) : Set (sig.R a × ℕ) :=
  {z | z.1 = a.arg ∧ ∃ h ∈ P a, z.2 = h + a.arg}

end SSA.ConcurrentMorphisms.Add
