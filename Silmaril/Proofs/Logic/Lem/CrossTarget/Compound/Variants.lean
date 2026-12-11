module

public import Silmaril.Logic.Lem.Standard.Variant.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Thms

namespace Silmaril.Logic.Lem.CrossTarget.Compound.Proofs

open Core Elaboration
open Datatype.Adapter (Schema anchor scheme)
open Standard.Variant (Exported)
open ToIsabelle.Variant.Regular (callable callable_apply args)
variable {g : Schema} {i : g.header.Index} {c : g.group.Tag i} {name : String}

private theorem constructor_eq {w : World} (a : Exported w g) (size : g.header.lengths = 0)
    (tag : (g.group.body i).constructorName c = some name) {z : w.frag.Const (scheme g.group i c)}
    (lookup : w.lookup (g.header.modulePath ++ [name]) = some ⟨_, z⟩) :
    w.runtime _ z = a.layout.model _ (.op anchor i c .ctor) := by
  let _ := w.types
  funext δ
  let e := fun t => Equiv.refl (g.header.values w.types anchor δ t)
  apply (callable a.layout e i c (Equiv.refl (Val δ (g.header.self anchor i)))).injective
  funext ys
  obtain ⟨xs, rfl⟩ := (args a.layout e i c).surjective ys
  erw [callable_apply, callable_apply]
  exact (a.atSymbol size tag lookup δ xs).trans (Curried.uncurry_curry δ _ _ _ xs).symm

private theorem native {D E : TypeModel} (eq : D = E) (a : g.group.Realizes D) (b : g.group.Realizes E) :
    HEq (a.model _ (.op anchor i c .ctor)) (b.model _ (.op anchor i c .ctor)) := by cases eq; rfl

public theorem constructors {l r : World} (types : l.types = r.types)
    (a : Exported l g) (b : Exported r g) (size : g.header.lengths = 0)
    (tag : (g.group.body i).constructorName c = some name)
    {x : l.frag.Const (scheme g.group i c)} {y : r.frag.Const (scheme g.group i c)}
    (left : l.lookup (g.header.modulePath ++ [name]) = some ⟨_, x⟩)
    (right : r.lookup (g.header.modulePath ++ [name]) = some ⟨_, y⟩) :
    HEq (l.runtime _ x) (r.runtime _ y) := by
  rw [constructor_eq a size tag left, constructor_eq b size tag right]
  exact native types a.layout b.layout

end Silmaril.Logic.Lem.CrossTarget.Compound.Proofs
