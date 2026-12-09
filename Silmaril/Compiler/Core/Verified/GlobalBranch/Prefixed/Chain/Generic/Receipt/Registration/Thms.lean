module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Registration.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.PinnedLeafRegistration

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

/-- In one provenance input, normalized rooted occurrences name exactly the
same checked leaf registrations as the pinned emitter. -/
theorem Leaf.emission_eq_iff (r : Leaf g u es v) (s : Leaf g u es w) :
    r.binding.1 = s.binding.1 ↔ r.normalizedKey = s.normalizedKey := emissionEqProof r s

/-- Pinned emission UID equality agrees with normalized occurrence equality;
this does not assert numerical equality across the two namespaces. -/
theorem Leaf.uid_eq_iff (r : Leaf g u es v) (s : Leaf g u es w) :
    r.binding.1.uid = s.binding.1.uid ↔ r.normalizedKey = s.normalizedKey :=
  ⟨fun h => (r.emission_eq_iff s).mp (r.unique _ s.emitted (.inl h)).symm,
    fun h => congrArg Emission.uid ((r.emission_eq_iff s).mpr h)⟩

/-- The same partial registration identifies the pin's action-map key. -/
theorem Leaf.aid_eq_iff (r : Leaf g u es v) (s : Leaf g u es w) :
    r.binding.1.aid = s.binding.1.aid ↔ r.normalizedKey = s.normalizedKey :=
  ⟨fun h => (r.emission_eq_iff s).mp (r.unique _ s.emitted (.inr (.inl h))).symm,
    fun h => congrArg Emission.aid ((r.emission_eq_iff s).mpr h)⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.Registration
