module

public import Silmaril.Formats.Parser.Per.Category.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.Parser.Per.Category

open CategoryTheory
open Silmaril.Formats.Parser

/-- `S` with the empty PER. -/
def emptyOn (S : Type) : PerObj.{0} := ⟨S, CarrierPER.ofPER (Silmaril.Formats.PER.empty S)⟩

/-- The empty quotient maps to anything. -/
def fromEmptyQuotient (S : Type) (Y : Silmaril.Formats.PerCat) :
    PerObj.toPerCat.obj (emptyOn S) ⟶ Y :=
  InducedCategory.homMk (TypeCat.ofHom fun q =>
    Quotient.lift (fun x : {s // (emptyOn S).per.toPER.Dom s} => (x.2 : False).elim)
      (fun x _ _ => (x.2 : False).elim) q)

theorem toPerCat_not_full : ¬ PerObj.toPerCat.Full := by
  intro hFull
  obtain ⟨f, _⟩ := PerObj.toPerCat.map_surjective (fromEmptyQuotient Unit
    (PerObj.toPerCat.obj (emptyOn Empty)))
  exact (f.toFun () : Empty).elim

theorem toPerCat_not_faithful : ¬ PerObj.toPerCat.Faithful := by
  intro hFaithful
  let f : emptyOn Bool ⟶ emptyOn Bool := ⟨id, fun _ _ h => h⟩
  let g : emptyOn Bool ⟶ emptyOn Bool := ⟨not, fun _ _ h => (h : False).elim⟩
  have hfg : PerObj.toPerCat.map f = PerObj.toPerCat.map g := by
    apply InducedCategory.hom_ext
    ext q
    induction q using Quotient.inductionOn with
    | _ x => exact (x.2 : False).elim
  have := congrArg PerObj.Hom.toFun (PerObj.toPerCat.map_injective hfg)
  exact Bool.noConfusion (congrFun this true)

end Silmaril.Proofs.Formats.Parser.Per.Category
