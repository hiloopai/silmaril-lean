module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar

open Iris Iris.BI
open CallResource.Public (Token)

variable {GF : BundledGFunctors} [TagView.Resource GF]
local bi (IProp GF)

/-- The scalar relation shared by the public world and the guarded result
slice. The latter has no public-call authority and refutes paired call IDs. -/
def withCalls (tags : GName) (callIds : CallId → CallId → IProp GF) :
    Sparse.Scalar → Sparse.Scalar → IProp GF
  | _, .poison => iprop(True)
  | .integer x, .integer y => iprop(⌜x = y⌝)
  | .function f, .function g => iprop(⌜f = g⌝)
  | .pointer l t, .pointer m u => iprop(⌜l = m ∧ t = u⌝ ∗ TagView.Fragment tags t .publicTag)
  | .callId c, .callId d => callIds c d
  | _, _ => iprop(False)

variable [CallResource.Public.Resource GF]

/-- The frozen public scalar cases over the actual numeric sparse scalars.
Pointer and call-ID equality carry the corresponding persistent fragments. -/
def Related (tags publicCalls : GName) : Sparse.Scalar → Sparse.Scalar → IProp GF :=
  withCalls tags (fun c d => iprop(⌜c = d⌝ ∗ Token publicCalls c))

instance related_persistent (tags publicCalls : GName) (target source : Sparse.Scalar) :
    Persistent (Related (GF := GF) tags publicCalls target source) := by
  cases target <;> cases source <;> simp only [Related, withCalls] <;> infer_instance

/-- The observable equality/refinement after erasing public fragments. -/
def Observation (target source : Sparse.Scalar) : Prop :=
  target = source ∨ source = .poison

/-- The frozen public-byte clause at an admitted location. A physical target
lookup determines the related physical source lookup and scalar resource. -/
def At (tags publicCalls : GName) (t s : Sparse.State) (loc : Location) : IProp GF :=
  iprop(□ ∀ target : Sparse.Scalar, ⌜t.heap loc = some target⌝ -∗
    ∃ source : Sparse.Scalar, ⌜s.heap loc = some source⌝ ∗ Related tags publicCalls target source)

instance at_persistent (tags publicCalls : GName) (t s : Sparse.State) (loc : Location) :
    Persistent (At (GF := GF) tags publicCalls t s loc) := by
  unfold At
  infer_instance

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar
