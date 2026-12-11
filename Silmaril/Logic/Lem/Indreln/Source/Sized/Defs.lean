module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Headers
public import Silmaril.Logic.Lem.Indreln.Source.Positive.Batch
public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Thms

/-! # One open, simultaneous source group at every admitted length -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized
open Core Reconstruction.Expression
open Elaboration (Frame Namespace World)
open Numeric.Source (Params)

/-- Use the same source dialect as an ordinary positive declaration,
indexed by the lexical length names and their assignment. -/
abbrev Dialect (D : TypeModel) := (names : List String) → Numeric.Assignment names.length → Positive.Dialect D

def ordinary (D : TypeModel) : Dialect D := fun _ _ => .ordinary D

variable {w : World} {ns : Namespace} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {D : TypeModel} {L : Dialect D} {T : TypeModel}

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

def forms (L : Dialect D) (w : World) (v : b.Index) : Forms b.params.types :=
  (L b.params.sizes v.val).forms w.frame ns b.params.types

end Headers

structure Family (L : Dialect D) (w : World) (ns : Namespace)
    (ms : List Surface.Relation) (rs : List Surface.Rule) where
  header : Headers ns ms
  populated : Nonempty header.Index
  code : ∀ v, Handler (header.forms L w v) (Site.Code w.frag)
  ok : ∀ v, Condition (header.forms L w v) w.frag
  group : ∀ v : header.Index, Positive.Group w ns header.params.types ms rs
    (header.sig v) (header.annotation v) (header.forms L w v) (code v)
  meets : ∀ v, (group v).Meets (ok v)

namespace Family
variable (f : Family L w ns ms rs)

def value (v : f.header.Index) (types : w.types = D) (δ : TyEnv f.header.params.types.length) :
    Handler (f.header.forms L w v) (@Site.Value _ w.types δ) :=
  (L f.header.params.sizes v.val).value w.frame types ns f.header.params.types δ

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
