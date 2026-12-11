module

public import Silmaril.Logic.Lem.Directives.Refactoring.Families.Defs

public section
namespace Silmaril.Logic.Lem.Directives.Refactoring
open Core Elaboration
open Standard.Variant (Exported)
open Datatype.Adapter (Schema)

namespace Families.Proofs
variable {l r : World} {n m : Nat} {a : Numeric.Scheme n m}

variable {g : Schema} {i : g.header.Index} {c : g.group.Tag i} {name : String}

theorem exports (h : Exported l g) (size : g.header.lengths ≠ 0)
    (tag : (g.group.body i).constructorName c = some name) :
    Datatype.Adapter.ExposesFamily l.frame h.layout i c name := by
  simpa only [Datatype.Adapter.Exports, ite_eq_right size] using h.exports _ _ _ tag

private theorem native {D E : TypeModel} (types : D = E)
    (x : g.group.Realizes D) (y : g.group.Realizes E) :
    Interpretation.mk D x.model = Interpretation.mk E y.model := by cases types; rfl

theorem constructors (eq : l.types = r.types) (x : Exported l g) (y : Exported r g)
    (size : g.header.lengths ≠ 0) (tag : (g.group.body i).constructorName c = some name)
    (plain : CrossTarget.ambiguous (g.group.ctorScheme i c).body = false) :
    Agrees l r (g.header.modulePath ++ [name]) (g.header.modulePath ++ [name]) := by
  obtain ⟨f, hf⟩ := exports x size tag
  obtain ⟨h, hh⟩ := exports y size tag
  let k := (g.group.ctorFamily i c).hom
  let _ := l.types
  let a := f.hom
  have left : (Development.runtime l).reduct a = Interpretation.mk l.types x.layout.model :=
    congrArg (Interpretation.mk l.types) f.agrees
  let _ := r.types
  let b := h.hom
  have right : (Development.runtime r).reduct b = Interpretation.mk r.types y.layout.model :=
    congrArg (Interpretation.mk r.types) h.agrees
  exact ⟨_, _, g.group.ctorScheme i c, k.comp a, k.comp b, hf, hh, rfl, plain,
    congrArg (fun m => m.reduct k) (left.trans ((native eq x.layout y.layout).trans right.symm))⟩

variable {p q : Key} {x : Hom a.fragment l.frag} {y : Hom a.fragment r.frag}

theorem reduct (h : Agrees l r p q) (hx : At l p x) (hy : At r q y) :
    (Development.runtime l).reduct x = (Development.runtime r).reduct y := by
  obtain ⟨_, _, _, _, _, a, b, _, _, e⟩ := h
  cases Option.some.inj (a.symm.trans hx)
  cases Option.some.inj (b.symm.trans hy)
  exact e

end Families.Proofs
end Silmaril.Logic.Lem.Directives.Refactoring
