module

public import Silmaril.Logic.Lem.Core.Library.Defs

/-! # Carrier of the opaque two-parameter Lem map type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections

open Core

abbrev mapHead : TypeCtor := ⟨["Map"], "map", 2, 0⟩

def mapTy {n} (a b : Ty n) : Ty n :=
  .named mapHead Fin.elim0 (args₂ a b)

/-- Slot zero is the key and slot one is the value. -/
theorem mapTy_eq {n} (a b : Ty n) :
    mapTy a b = .named mapHead Fin.elim0 (fun i => if i.val = 0 then a else b) := by
  apply congrArg (Ty.named mapHead Fin.elim0)
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Partial functions, as in Isabelle. The finite-domain part has a
finite-map representation. This carrier alone imposes no finiteness. -/
def mapMeaning : mapHead.Meaning := fun _ args =>
  ⟨(args 0).carrier → Option (args 1).carrier, fun _ => none⟩

def Maps (D : TypeModel) : Prop := D.interpret mapHead = mapMeaning

theorem maps_bind (D : TypeModel) : Maps (D.bind mapHead mapMeaning) :=
  TypeModel.bind_self ..

theorem Maps.carrier {D : TypeModel} (h : Maps D) {n} (δ : TyEnv n) (a b : Ty n) :
    Val δ (mapTy a b) = (Val δ a → Option (Val δ b)) :=
  congrArg (fun f : mapHead.Meaning =>
    (f Fin.elim0 (fun i => (args₂ a b i).denote δ)).carrier) h

end Silmaril.Logic.Lem.Library.Collections
