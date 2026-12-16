module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Thms
public import Silmaril.SSA.Refinement.Observations.Examples.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.Krishnaswami.Model.Heap.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.4, 4.6,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
Silmaril countermodels for the role of I0. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace SSA.Refinement.ClosedOutcomes.Examples

open Nom SepAlg Pool
open scoped ProdAlg Pointwise
open Observations.Examples (World sem)

local instance tokens : SepAlg (Tok ℕ PUnit) :=
  (inferInstance : NomSepAlg ℕ (Tok ℕ PUnit)).toSepAlg

local instance parts : SepAlg (Part ℕ World PUnit) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ World PUnit)).toSepAlg

abbrev Reply := PUnit.{1} ⊕ PUnit.{1}

abbrev sig : ActSig where
  Kind := Bool
  Arg _ := PUnit
  Ret _ := Reply

abbrev choose : sig.Act := ⟨true, .unit⟩
abbrev wait : sig.Act := ⟨false, .unit⟩

/-- Both actions are defined in every world. Only the choice returns a reply. -/
def machine : Machine ℕ sig World where
  step a w := if a.kind then some {o | ∃ b, o = Res.mk ∅ (b, w)} else some ∅

abbrev Plain := Tree sig.R (Val ℕ)
abbrev Program := Tree (thrSigF ℕ PUnit sig).R (Val ℕ)
abbrev Config := Cfg ℕ sig World PUnit (Val ℕ)

def zero : Plain := Tree.ret (.num 0)
def blocked : Plain := Tree.node wait fun _ => zero

/-- A state-preserving choice between an empty action followed by return and immediate return. -/
def branch : Plain := Tree.node choose (Sum.elim (fun _ => blocked) (fun _ => zero))

abbrev idle := Pool.Env.still (Val ℕ) (emp : Part ℕ World PUnit)

/-- Start one thread with all tables empty. -/
abbrev initial (c : Program) : Config := Cfg.closed 0 c emp

/-- The parent can take a genuine step before reaching bottom. -/
def tick : Program := Tree.node ⟨.inl true, .unit⟩ fun _ => ⊥

/-- The child receives the empty resource and the parent keeps the handle. -/
def parallel (child : Program) : Program :=
  Tree.node ⟨.inr .fork, (.unit, .unit)⟩ (Sum.elim (fun _ => tick) (fun _ => child))

end SSA.Refinement.ClosedOutcomes.Examples
