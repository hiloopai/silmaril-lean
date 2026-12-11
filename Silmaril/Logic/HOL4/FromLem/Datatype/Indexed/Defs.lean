module

public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Thms
public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Thms

@[expose] public section

/-! # Indexed members in the HOL4 family of rooms

A recursive edge may change the member, widths and type arguments.
Each finite component sees exactly the requested instances. The whole
family is interpreted from one Standard link. -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed

open Lem
open Lem.Datatype (Group Header)
open Lem.Datatype.Indexed (Carrier Labels Results Label)
export Lem.Standard.Variant.Indexed (Exported exports? imports link)

variable {ss : Elaboration.Sources} (d : Lem.Standard.Linked .hol ss)
  {H : Header} {G : Group H} {heads : H.Index → Core.TypeCtor} {L : Labels G heads}
  (h : L.Realizes d.development.world.types) (V : Family.Supply)

/-- Read a generated HOL4 definition for each anonymous operation in
its own room. The stem does not designate a published constructor. -/
noncomputable def operations : @Core.Model d.development.world.types L.fragment :=
  letI := d.development.world.types
  fun s z δ => Family.read (V s.arity) (Indreln.Binders.global (link d h s z))
    "datatype" d.development.world.runtime δ

/-- Apply the interpreted curried constructor at its own assignment. -/
noncomputable def build (i : H.Index) (q : Lem.Datatype.Indexed.Instance (heads i)) (c : G.Tag i) :
    @Core.Curried.Args _ d.development.world.types _ q.2 (L.args i q.1 c) →
      Carrier d.development.world.types (heads i) q :=
  letI := d.development.world.types
  Core.Curried.uncurry q.2 _ _ (operations d h V _ (.ctor i c q.1) q.2)

/-- A simultaneous fold of the interpreted constructors. Each child
is visited at the instance computed by its own edge. -/
def Clauses {R : Results heads} (b : L.Branches d.development.world.types R)
    (f : (i : H.Index) → (q : Lem.Datatype.Indexed.Instance (heads i)) → Carrier d.development.world.types (heads i) q → R i q) : Prop :=
  letI := d.development.world.types
  ∀ i q c xs, f i q (build d h V i q c xs) =
    b i q c (fun j => Label.mapChildren q f (L.slot i c j) (h.ready i c j) (xs j))

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed
