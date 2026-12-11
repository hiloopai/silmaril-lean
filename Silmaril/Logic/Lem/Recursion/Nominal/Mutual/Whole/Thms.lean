module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Recovery
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Whole.Recovery

/-! # Coverage and alignment on original recursive declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
  {w v : World} {p : Publication} {f : Extension w v}
  {r : Elaboration.Rules} {want : Elaboration.Key → Bool}
  {D : TypeModel} {fs : List Surface.File} {dev : DevelopmentWith r D fs} {k : Elaboration.Key}

/-- Apply to the actual installation extension in a typed script.
Authorization and selectedness are inputs. Tree identity and the
primitive interpretation are conclusions. -/
theorem authorized (owner : Written.Owns P r want) (hr : w.rules = some r)
    (ok : Reconstruction.Authorized w v s d p) (need : Requested want s d p) :
    Ready P r.target f s d p :=
  Proofs.authorized owner hr ok need

theorem linkedAt (l : Mutual.Site dev k) (owner : Written.Owns P r want) (hit : want k) :
    Nonempty (Linked l P) :=
  Proofs.linked l owner hit

theorem linked (l : Mutual.Site dev k) (owner : Written.Owns P r) :
    Nonempty (Linked l P) := linkedAt l owner rfl

theorem Group.inhabited (g : Group P t f s d p) : 0 < (Reconstruction.Whole.operands d.val).length :=
  Proofs.inhabited g

theorem Group.covered (g : Group P t f s d p) : Reconstruction.Whole.Covered (contract P t) f s d p :=
  covered_iff.mpr (ready_iff.mpr ⟨g⟩)

theorem Linked.lookup {l : Mutual.Site dev k} (b : Linked l P) :
    dev.world.lookup k = some ⟨_, (b.group.exports.after b.later).symbol b.index⟩ :=
  (congrArg dev.world.lookup b.key).symm.trans ((b.group.exports.after b.later).found b.index)

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
