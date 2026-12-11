module

public import Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive.Whole
public import Silmaril.Logic.Lem.Library.Basic.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Installation.Defs
public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Standard
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs

/-! # Whole evidence for the polymorphic Basic_classes comparisons -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Basic.Installation
open Core Elaboration

variable {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}

/-- The same scoped scheme check precedes both kinds of publication. -/
structure Header (o : Op) (s : Scope) (d : Surface.Decl) (p : Publication) where
  name : Surface.Name
  ty : Surface.Scheme
  sig : Signature
  written : d.val = .spec name none ty
  owner : s.path = ["Basic_classes"]
  spelled : name.val = o.name
  available : s.available o.name = true
  typed : SpecifiesIn s.visible ty sig
  scheme : sig.scheme = o.scheme
  published : p = o.publication sig

theorem Header.spec {o} (a : Header o s d p) : Specifies s o d.val := by
  rw [a.written]; exact .intro a.owner a.spelled a.available a.typed a.scheme

theorem Header.empty {o} (a : Header o s d p) : Reconstruction.Whole.operands d.val = [] := by
  rw [a.written]; rfl

def header? (o : Op) (s : Scope) (p : Publication) : (d : Surface.Decl) → Option (Header o s d p)
  | ⟨l, .spec x none ty⟩ => do
    if src : s.path = ["Basic_classes"] ∧ x.val = o.name ∧ s.available o.name = true then
      let ⟨sig, h⟩ ← (signatureIn s.visible (1 + l.stop.offset - l.start.offset) ty).toOption
      if ok : sig.scheme = o.scheme ∧ p = o.publication sig then
        return ⟨x, ty, sig, rfl, src.1, src.2.1, src.2.2, h, ok.1, ok.2⟩
      else none
    else none
  | _ => none

namespace Pair
open Unavailable.Inactive.Whole (Unchanged unchanged?)

def contract (t : Surface.Target) : Reconstruction.Whole.Contract :=
  fun {w _} _ s d p _ => Adapter.prover t = true ∧ Nonempty (Header .pairBy s d p) ∧ w.vacant Op.pairBy.key

def law (t : Surface.Target) : Reconstruction.Whole.Contract.Law (contract t) :=
  fun {_ _ f _ _ _} _ => Unchanged f

/-- No comparison body on either prover. Require the actual identity
extension, even if the containing policy would allow other changes. -/
def check? (t : Surface.Target) (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) :
    Option (PLift (∃ x : Reconstruction.Whole.Installation (contract t) f s d p, law t x)) := do
  let a ← header? .pairBy s p d
  let ⟨unchanged⟩ ← unchanged? f
  if ok : Adapter.prover t = true ∧ w.vacant Op.pairBy.key then
    let zero := congrArg List.length a.empty
    return ⟨⟨fun i => (i.cast zero).elim0, ⟨ok.1, ⟨a⟩, ok.2⟩, fun i => (i.cast zero).elim0⟩, unchanged⟩
  else none

def reader {r : Rules} {D : TypeModel} : Reconstruction.Whole.InstallReaderAt (law r.target) (some r) D :=
  fun {_ s d p} _ _ i => check? r.target i.extension s d p

end Pair

/-- The full predicate slot is part of the checked template. No
comparison, quantifier or user dictionary is evaluated here. -/
structure Binding (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) where
  header : Header .structural s d p
  lib : @Sugar.Library w.types _ w.runtime
  data : letI := w.types; lib.data.hom = w.data
  full : @Sugar.Full w.types _ w.runtime
  defines : Numbers.Installation.Defines Op.structural.key (structural lib full) f

def check? {r} (hr : w.rules = some r) (q : @Sugar.Full w.types _ w.runtime)
    (f : Extension w v) (s : Scope) (p : Publication) (d : Surface.Decl) : Option (Binding f s d p) := do
  let h ← header? .structural s p d
  let lib := Sugar.Library.mk (w.dataIncludes hr rfl) (w.listsIncludes hr rfl)
  let ⟨step⟩ ← Numbers.Installation.defines? Op.structural.key (structural lib q) f
  return ⟨h, lib, rfl, q, step⟩

def atInstallation? {t r} (a : Standard.Prepared t) (inc : Component a.rules r a.types)
    (hr : w.rules = some r) (hd : w.types = a.types) (i : CheckedInstallation w s d p) :
    Option (Binding i.extension s d p) := do
  guard (s.path == ["Basic_classes"] && p == structuralSite)
  let q ← (Sugar.Source.Meaning.kit a inc w hr hd).full?
  check? hr q i.extension s p d

def contract : Reconstruction.Whole.Contract := fun f s d p _ => Nonempty (Binding f s d p)

def Binding.installation (a : Binding f s d p) : Reconstruction.Whole.Installation contract f s d p :=
  let eq := congrArg List.length a.header.empty
  ⟨fun i => (Fin.cast eq i).elim0, ⟨a⟩, fun i => (Fin.cast eq i).elim0⟩

def Binding.quantifier (a : Binding f s d p) : Hom ⟨Indreln.Compile.Quantifier⟩ w.frag :=
  letI := w.types
  a.full.hom

/-- Only predicates testing the implication from x to y are passed
to the quantifier. All type assignments, including functions, occur. -/
def Binding.probe (a : Binding f s d p) (N : Interpretation w.frag)
    (δ : TyEnv 1) (x y : (δ 0).carrier) : Bool :=
  letI := N.types
  N.terms _ (a.quantifier _ .all) (fun _ => (Sugar.setTy (.param 0)).denote δ)
    (fun (k : (δ 0).carrier → Bool) => if k x then k y else true)

/-- Agreement with the designated full quantifier on these probes. -/
def Binding.agrees (a : Binding f s d p) (N : Interpretation w.frag) : Prop :=
  ∀ δ x y, a.probe N δ x y = a.probe (Development.runtime w) δ x y

def Correct (v : World) (N : Interpretation v.frag) :=
  Op.structural.Realized (Standard.Denotation.Whole.interpreted v N)

def meaning : Standard.Denotation.Whole.Meaning contract :=
  fun {_ v f s d p} _ N => Standard.Denotation.HasData v N →
    ∀ a : Binding f s d p, Correct v N ↔ a.agrees (N.reduct f.hom)

end Silmaril.Logic.Lem.Library.Basic.Installation
