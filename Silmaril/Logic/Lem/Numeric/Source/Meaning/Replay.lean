module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs
public import Silmaril.Logic.Lem.Elaboration.World.Carriers

/-! # Kernel replay of vector symbols on Standard's carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Replay
open Core
open Elaboration (Component World Rules Hooks Namespace)
open Reconstruction.Expression
variable {t : Surface.Target} {r : Rules} {B D : TypeModel} {w : World}

/-- An extensional equality of carriers is evidence on the symbol.
Casting the entire primitive map would block kernel comparison. -/
def operations (i : Component (Adapter.rules t B) r D) (e : D = Vector.types B)
    (hr : w.rules = some r) (hd : w.types = D) : Adapter.Operations B w r :=
  Adapter.operationsAt e.symm i hr hd

theorem operations_eq (i : Component (Adapter.rules t B) r D) (e : D = Vector.types B)
    (hr : w.rules = some r) (hd : w.types = D) :
    Adapter.operations (cast (congrArg (Component (Adapter.rules t B) r) e) i) hr (hd.trans e) =
      operations i e hr hd := (Adapter.operationsAt_eq e.symm i hr hd).symm

def numeric (t : Surface.Target) (B : TypeModel) {D} (e : Vector.types B = D) :
    Elaboration.Adapter (Adapter.rules t B) D := Adapter.adapterUsing e

theorem numeric_eq (t : Surface.Target) (B : TypeModel) {D} (e : Vector.types B = D) :
    (Standard.atCarriers (Adapter.adapter t B) e).val = numeric t B e := by cases e; rfl

variable (p : Standard.Prepared t) (i : Component p.rules r p.types)

def dispatch : {g : Elaboration.Adapter (Adapter.rules t p.types) p.types // g = p.numericDispatch} :=
  ⟨p.numericDispatch, rfl⟩

/-- Standard now uses the reducible embedding directly. -/
def hooks : {h : Hooks (some r) p.types // h = p.adapter r i} :=
  ⟨p.adapter r i, rfl⟩

variable (b : Read.Mixed.WorldAt r p.types) (ps : List String) (ns : Namespace)

def embed : Hom Vector.fragment b.world.frag :=
  letI := Vector.types p.types
  (operations (p.numericPart.trans i) p.vectors.symm b.rules_eq b.types_eq).vec.hom

theorem embed_eq : Read.Mixed.embed (Read.Mixed.standardWith p i b) = embed p i b := rfl

def vectors {ps} (f g : Hom Vector.fragment w.frag) (e : f = g) :
    Read.Proposer w (X := Closed ps) (Vectors.code f) Vectors.ready :=
  fun q u => (Vectors.proposer g q u).map fun a =>
    ⟨a.count, a.sites, a.tag, a.children, by rw [e]; exact a.emits, a.ready⟩

theorem vectors_eq {ps} (f g : Hom Vector.fragment w.frag) (e : f = g) :
    Vectors.proposer (ps := ps) f = vectors f g e := by
  cases e; funext q u; unfold vectors
  cases Vectors.proposer f q u <;> rfl

/-- Same proposals, including the original children and exact emission proof. -/
def proposer (fuel : Nat) (h : Hooks (some r) p.types) :
    {next : Read.Proposer b.world (Read.Combined.Under.code p i b ps ns)
      (Read.Combined.Under.ready p i b ps ns) // next = Read.Combined.Under.proposer p i b ps ns fuel h} :=
  ⟨Read.Combined.Under.proposer p i b ps ns fuel h, rfl⟩

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Replay
