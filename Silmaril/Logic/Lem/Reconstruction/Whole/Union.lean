module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Read

/-! # Combining installation contracts on the same original declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration

variable {C E : Contract} {L : Contract.Law C} {K : Contract.Law E}
  {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}

def Installation.left (x : Installation C f s d p) : Installation (Contract.union C E) f s d p :=
  ⟨x.plan, .inl x.authorized, x.trees⟩

def Installation.right (x : Installation E f s d p) : Installation (Contract.union C E) f s d p :=
  ⟨x.plan, .inr x.authorized, x.trees⟩

/-- At least one component authorizes *and* justifies these exact
trees and their plan. Overlapping contracts need not be disjoint. -/
def Contract.Law.union (L : Contract.Law C) (K : Contract.Law E) : Contract.Law (Contract.union C E) :=
  fun x => (∃ a, Installation.left a = x ∧ L a) ∨ (∃ b, Installation.right b = x ∧ K b)

theorem Installation.left_matches (x : Installation C f s d p) (h : L x) :
    Contract.Law.union L K x.left := .inl ⟨x, rfl, h⟩

theorem Installation.right_matches (x : Installation E f s d p) (h : K x) :
    Contract.Law.union L K x.right := .inr ⟨x, rfl, h⟩

def Profile.union (P : Profile) (E : Contract) : Profile := {P with install := Contract.union P.install E}

variable {P : Profile} {A : Alignment P} {r : Option Rules} {D : Core.TypeModel}

/-- Keep all expression handlers fixed. The extra component handles
installations only. Their operand forms live in their respective plans. -/
def Alignment.union (A : Alignment P) (K : Contract.Law E) : Alignment (P.union E) :=
  ⟨A.code, A.ok, Contract.Law.union A.install K⟩

def InstallReaderAt.union (left : InstallReaderAt L r D) (right : InstallReaderAt K r D) :
    InstallReaderAt (Contract.Law.union L K) r D :=
  fun hr hd i =>
    (left hr hd i).map (fun ⟨h⟩ => ⟨h.elim fun x hx => ⟨x.left, x.left_matches hx⟩⟩) <|>
    (right hr hd i).map (fun ⟨h⟩ => ⟨h.elim fun x hx => ⟨x.right, x.right_matches hx⟩⟩)

def InstallReader.atTypes (m : InstallReader L r) (D : Core.TypeModel) : InstallReaderAt L r D :=
  fun hr _ => m hr

def InstallReader.union (left : InstallReader L r) (right : InstallReader K r) :
    InstallReader (Contract.Law.union L K) r :=
  fun {w} {_ _ _} hr i =>
    InstallReaderAt.union (InstallReader.atTypes left w.types) (InstallReader.atTypes right w.types) hr rfl i

def ReaderAt.union (R : ReaderAt A r D) (right : InstallReaderAt K r D) : ReaderAt (A.union K) r D :=
  ⟨R.expression, InstallReaderAt.union R.install right⟩

def Reader.union (R : Reader A r) (right : InstallReader K r) : Reader (A.union K) r :=
  ⟨R.expression, InstallReader.union R.install right⟩

end Silmaril.Logic.Lem.Reconstruction.Whole
