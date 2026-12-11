module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Headers
public import Silmaril.Logic.Lem.Indreln.Source.Positive.Thms
public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Thms

/-! # One open, simultaneous source group at every admitted length -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized
open Core Reconstruction.Expression
open Elaboration (Frame Namespace World)
open Numeric.Source (Params)

/-- Fixed before reading clauses. Extensions can use the lexical size
names and the current assignment in their typing and emission rules. -/
structure Operands (F : Fragment) (ps : List String) where
  forms : Forms ps
  code : Handler forms (Site.Code F)
  ok : Condition forms F

abbrev Language := (w : Frame) → Namespace → (ps : Params) →
  Numeric.Assignment ps.sizes.length → Operands w.frag ps.types

def ordinary : Language := fun _ _ ps _ => ⟨Reconstruction.Expression.ordinary ps.types, noForms, fun _ _ => True⟩

variable {w : World} {ns : Namespace} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {L : Language} {T : TypeModel}

namespace Headers
variable (b : Headers ns ms)

/-- The assignment is part of symbol identity even if two erased types
coincide. Each slice is the ordinary simultaneous predicate signature. -/
def fragment : Fragment := ⟨fun s => (v : b.Index) × Symbol (b.sig v) s⟩

def slice (v : b.Index) : Hom (declarations (b.sig v)) b.fragment := fun _ c => ⟨v, c⟩

def includeMember (i : Fin ms.length) : Hom (b.scheme i).fragment b.fragment
  | _, .mk ν h =>
    let v : b.Index := ⟨ν, h⟩
    (b.specializes v i).symm ▸ (b.slice v _ (.rel i))

def family (i : Fin ms.length) : Numeric.Family b.fragment :=
  ⟨_, _, b.scheme i, b.includeMember i⟩

/-- Read a published predicate in curried form after specializing the
complete family. The cast only reassociates erasure with the arrows. -/
def observe (M : @Model T b.fragment) (v : b.Index) (i : Fin ms.length)
    (δ : TyEnv b.params.types.length) : Val δ (predicateTypes (b.sig v) i) :=
  b.specializes v i ▸ M _ ((b.family i).symbol v.val v.property) δ

end Headers

structure Family (L : Language) (w : World) (ns : Namespace)
    (ms : List Surface.Relation) (rs : List Surface.Rule) where
  header : Headers ns ms
  populated : Nonempty header.Index
  group : ∀ v : header.Index,
    let o := L w.frame ns header.params v.val
    Positive.Group w ns header.params.types ms rs (header.sig v) (header.annotation v) o.forms o.code
  meets : ∀ v, (group v).Meets (L w.frame ns header.params v.val).ok

namespace Family
variable (f : Family L w ns ms rs)

abbrev operands (v : f.header.Index) := L w.frame ns f.header.params v.val

/-- The whole operator must be monotone at every size and type
assignment. This premise concerns the preceding model alone. -/
def Admitted (M : @Model T w.frag) : Prop :=
  ∀ v δ, Monotone (Indreln.Positive.consequences M δ (f.group v).clauses)

noncomputable def model (M : @Model T w.frag) (h : f.Admitted M) : @Model T f.header.fragment
  | _, ⟨v, c⟩ => Indreln.Positive.model M (f.group v).clauses (h v) _ c

/-- One ordinary definition batch over the earlier fragment with full
quantification. There is no bound on the number of assignments. -/
def definitions : Definitions (Indreln.Compile.language w.frag) f.header.fragment
  | _, ⟨v, c⟩ => Indreln.Positive.Compile.definitions (f.group v).clauses _ c

end Family
end Silmaril.Logic.Lem.Indreln.Source.Sized
