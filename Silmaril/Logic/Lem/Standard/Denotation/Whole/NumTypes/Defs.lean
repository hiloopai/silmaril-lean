module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs

/-! # Protected nullary type declarations in Lem's Num module -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes
open Core Elaboration Library

abbrev head : String → TypeCtor := Scalar.head ["Num"]

/-- The independent specification for Standard’s pointed carriers.
Float heads preserve bits. No floating-point or printer law follows. -/
inductive Represents : String → HOL.Pointed → Prop where
  | natural : Represents "natural" ⟨Nat, 0⟩
  | int : Represents "int" ⟨Int, 0⟩
  | integer : Represents "integer" ⟨Int, 0⟩
  | int32 : Represents "int32" ⟨BitVec 32, 0⟩
  | int64 : Represents "int64" ⟨BitVec 64, 0⟩
  | rational : Represents "rational" ⟨Rat, 0⟩
  | real : Represents "real" ⟨ℝ, 0⟩
  | float32 : Represents "float32" ⟨BitVec 32, 0⟩
  | float64 : Represents "float64" ⟨BitVec 64, 0⟩

/-- The scalar installer exports just a head. The general datatype
installer also publishes its explicit empty parameter profile. -/
def publication (name : String) : Publication where
  types := [head name]
  typeBindings := if head name ∈ Scalar.heads then []
    else [(name, (Datatype.Source.profile []).nominal ["Num"] name)]

/-- Require a single transition. Its primitive term table is outside
this type-only contract. -/
def transition {w v : World} (name : String) : Extension w v → Bool
  | .id _ => decide (head name ∈ Scalar.heads)
  | .install .. => decide (head name ∉ Scalar.heads)
  | _ => false

/-- An older transparent binding must not override the new nominal. -/
def resolves (ns : Namespace) (x : String) : Prop :=
  ns.typeAt [x] = some (head x) ∧ ns.typeBindingAt [x] = (publication x).typeBindings.lookup x

instance (ns : Namespace) (x : String) : Decidable (resolves ns x) := by unfold resolves; infer_instance

/-- The actual type declaration, its entire publication, and both
namespace views immediately after the job. -/
structure Header {w v : World} (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) where
  name : Surface.Name
  written : d.val = .types [⟨name, [], none, .opaque⟩]
  path : s.path = ["Num"]
  known : head name.val ∈ Standard.fixed
  published : pub = publication name.val
  valid : pub.valid s
  effect : transition name.val f
  visible : resolves (s.install pub d.val).visible name.val
  exported : resolves (s.install pub d.val).exports name.val

variable {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}

def header? (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) :
    Option (Header f s d pub) :=
  match src : d.val with
  | .types [⟨x, [], none, .opaque⟩] =>
    if h : s.path = ["Num"] ∧ head x.val ∈ Standard.fixed ∧
        pub = publication x.val ∧ pub.valid s ∧ transition x.val f then
      let out := s.install pub d.val
      if look : resolves out.visible x.val ∧ resolves out.exports x.val then
        some ⟨x, src, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, look.1, look.2⟩
      else none
    else none
  | _ => none

def contract : Reconstruction.Whole.Contract :=
  fun f s d p _ => Nonempty (Header f s d p)

def Header.installation (h : Header f s d pub) : Reconstruction.Whole.Installation contract f s d pub :=
  have no : (Reconstruction.Whole.operands d.val).length = 0 := by rw [h.written]; rfl
  ⟨fun j => (j.cast no).elim0, ⟨h⟩, fun j => (j.cast no).elim0⟩

/-- Interpret the actual source name at every type assignment. -/
def Denotes (D : TypeModel) (name : String) : Prop :=
  ∀ n (δ : TyEnv n), Represents name (@Ty.denote _ D δ (Scalar.atom ["Num"] name))

def meaning : Meaning contract :=
  fun {_ _} {f} {s d pub} _ N => ∀ h : Header f s d pub, Denotes N.types h.name.val

def law : Reconstruction.Whole.Contract.Law contract :=
  fun {_ v} {_} {_ _ _} i => meaning i (Development.runtime v)

end Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes
