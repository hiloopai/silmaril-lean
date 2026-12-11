module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Thms
public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Thms
public import Silmaril.Logic.Lem.Standard.Variant.Thms

/-! # Matching ground specializations to actual Standard exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Variant.Indexed.Ground
open Core Datatype Datatype.Indexed
open Datatype.Indexed.Ground (Plan Checked back argsBack)

variable {S : Datatype.Indexed.Schema} {P : Plan S.heads} (C : Checked P S.labels)

abbrev schema : Adapter.Schema := ⟨P.header, C.fields.group⟩

/-- Match the generated schema against a complete checked installation,
including constructor order, argument grouping and protected heads. -/
def exports? {t ss} (d : Standard.Linked t ss) : Option (PLift (Variant.Exported d.development.world (schema C))) := do
  let ds ← Standard.Variant.declaration? d P.path P.names
  if same : Variant.Unique d.prepared.groups (schema C) then
    return ⟨(ds.property.1.regular ds.property.2 same).elim fun r ops => ⟨r, ops⟩⟩
  else none

variable {D : TypeModel} (h : S.labels.Realizes D)

variable {t ss} (d : Standard.Linked t ss)
    (E : Variant.Exported d.development.world (schema C)) (same : Agrees S.header.old d.development.world.types D)

/-- Read the published curried function at the original indexed instance. -/
theorem published {i : P.header.Index} {c : C.fields.group.Tag i} {x : String}
    (name : (C.fields.group.body i).constructorName c = some x)
    {z : d.development.world.frag.Const (Adapter.scheme C.fields.group i c)}
    (found : d.development.world.lookup (P.path ++ [x]) = some ⟨_, z⟩)
    (δ : TyEnv 0) (xs : @Curried.Args _ d.development.world.types _ δ (C.fields.group.args Adapter.anchor i c)) :
    letI := d.development.world.types
    back same Adapter.anchor δ h E.layout i (Curried.uncurry δ _ _ (d.development.world.runtime _ z δ) xs) =
      h.make (P.origin i) (P.inst D i) (P.tags S.group i c) (argsBack same Adapter.anchor δ h E.layout i c xs) :=
  (congrArg _ (E.atSymbol rfl name found δ xs)).trans (Datatype.Indexed.Ground.back_make same _ δ h E.layout i c xs)

variable {u vs} (src : Standard.Linked u vs) (orig : Indexed.Exported src.development.world S)
  (agree : Agrees S.header.old d.development.world.types src.development.world.types)

/-- Compare an actual ground export with the original indexed constructor
in the imported pattern basis, including a numerically indexed symbol. -/
theorem constructors {i : P.header.Index} {c : C.fields.group.Tag i} {x : String}
    (name : (S.group.body (P.origin i)).constructorName (P.tags S.group i c) = some x)
    {z : d.development.world.frag.Const (Adapter.scheme C.fields.group i c)}
    (found : d.development.world.lookup (P.path ++ [x ++ P.suffix i]) = some ⟨_, z⟩)
    (δ : TyEnv 0) (xs : @Curried.Args _ d.development.world.types _ δ (C.fields.group.args Adapter.anchor i c)) :
    let q := P.inst src.development.world.types i
    let a := Indexed.link src orig.layout _ (.ctor (P.origin i) (P.tags S.group i c) q.1)
    back agree Adapter.anchor δ orig.layout E.layout i
      (@Curried.uncurry _ d.development.world.types δ _ _ _ (d.development.world.runtime _ z δ) xs) =
      @Curried.uncurry _ src.development.world.types q.2 _ _ _ (src.development.world.runtime _ a q.2)
        (argsBack agree Adapter.anchor δ orig.layout E.layout i c xs) := by
  intro q a; erw [published C orig.layout d E agree (C.fields.name i c name) found]
  let _ := src.development.world.types
  erw [show src.development.world.runtime _ a = orig.layout.model _ (.ctor _ _ _) from
    congrFun (congrFun (Indexed.imports src orig.layout).agrees _) _]; exact (orig.layout.ctor_eq _ q _ _).symm

end Silmaril.Logic.Lem.Standard.Variant.Indexed.Ground
