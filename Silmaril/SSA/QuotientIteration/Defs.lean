module

public import Silmaril.SSA.PoolBisim.Defs

/-!
# Iteration on open-pool classes

**Neel Krishnaswami**, *SSA v2*, concurrent calculus (P4), (P7), (G4).
The safe domain and the descent to pool classes are new Silmaril work.
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
-/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- The hypotheses of the source's pool congruence rules. -/
structure Hypotheses (M : Machine 𝔸 S W) (sem : F → Set (Part 𝔸 W F)) : Prop where
  w1 : NomSepAlg.W1 𝔸 W
  persistent : ∀ a, M.PersAct a
  equivariant : M.Equivariant
  noInvent : M.NoInvent
  formulas : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ)

/-- Determined-split safety with no initial resources. The main thread may
return any value or diverge. It cannot stop. Forked children may stop. -/
def Safe (M : Machine 𝔸 S W) (sem : F → Set (Part 𝔸 W F))
    (m : FsTree 𝔸 (thrSigF 𝔸 F S) X) : Prop :=
  ∃ D, Pool.SafeRet M sem D m.val emp

/-- A single finitely supported family of safe representatives, covering
every input. Individual finite supports alone are insufficient. -/
def Lift (f : X → PoolClass M sem Y) (g : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y) : Prop :=
  FsTree.Adm g ∧ ∀ x, Safe M sem (g x) ∧ toPool M sem (g x) = f x

/-- An arrow is an actual function to the existing open-pool quotient.
Its safety and admissibility witness is proof-irrelevant. -/
structure Arrow (M : Machine 𝔸 S W) (sem : F → Set (Part 𝔸 W F))
    (X Y : Type u) [Nominal 𝔸 X] [Nominal 𝔸 Y] where
  run : X → PoolClass M sem Y
  lifts : ∃ g, Lift run g

namespace Arrow

def ofTree (g : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y)
    (adm : FsTree.Adm g) (safe : ∀ x, Safe M sem (g x)) : Arrow M sem X Y :=
  ⟨fun x => toPool M sem (g x), g, adm, fun x => ⟨safe x, rfl⟩⟩

noncomputable def rep (f : Arrow M sem X Y) := f.lifts.choose

theorem rep_spec (f : Arrow M sem X Y) : Lift f.run f.rep := f.lifts.choose_spec

end Arrow
end Silmaril.SSA.QuotientIteration
