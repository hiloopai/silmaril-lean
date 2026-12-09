module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Registration.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.Registration

open Core Core.Dynamics Preexec PreexecCat
open Silmaril.Compiler.Core.Verified.GlobalReader
open Skeleton (Upstream Emission)

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {u : Upstream} {es : List Emission}
  {v w : Vertex (preexec a l tid)}

theorem emissionEqProof (r : Leaf g u es v) (s : Leaf g u es w) :
    r.binding.1 = s.binding.1 ↔ r.normalizedKey = s.normalizedKey := by
  constructor
  · intro h
    have hi := r.identity.symm.trans ((congrArg Emission.identity h).trans s.identity)
    simp only [Leaf.normalizedKey, hi]
  · intro h
    have hr := congrArg Prod.fst h
    have hp := GuardJoin.Occurrence.code_injective (congrArg Prod.snd h)
    apply Eq.symm (r.unique _ s.emitted (Or.inr (Or.inr ?_)))
    rw [r.identity, s.identity]
    exact Prod.ext hr hp

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.Registration
