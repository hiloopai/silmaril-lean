module

public import Silmaril.Prelude.CUnion.Defs
public meta import Lean.Elab.SyntheticMVars

/-! Reindex an inductive's checked decomposition by its nominal tags. -/

public meta section
namespace Silmaril.CUnion.Derive
open Lean Meta

def valueInstances (name tag : Name) : MetaM (Array (Name × TSyntax `term)) := do
  let t := mkCIdent name
  let k := mkCIdent (name ++ `VariantFamily)
  let τ := mkCIdent tag
  let toI := mkCIdent (name ++ `variantIndex)
  let ofI := mkCIdent (name ++ `variantAt)
  let v := mkCIdent (name ++ `variant)
  let a := mkCIdent (name ++ `reflectedArms)
  let ss ← `((CReflect.shapeOf $t).variants)
  let eq ← `(((fun x y => decidable_of_iff ($toI x = $toI y)
    ⟨fun h => congrArg $ofI h, fun h => congrArg $toI h⟩) : DecidableEq $τ))
  let desc ← `(ValueFamily.Descriptor $t "variant")
  let fam ← `(ValueFamily.FamilyClass.const $desc $τ (fun x => Arms.Fields $a ($toI x)))
  let labels ← `((⟨fun _ => ⟨fun (x : $τ) => some (CReflect.Slots.name $ss ($toI x))⟩⟩ :
    ValueFamily.LabelsFamilyClass $desc))
  let order ← `((⟨fun _ => ⟨CReflect.Slots.count $ss, $toI, $ofI, fun _ => rfl, fun _ => rfl⟩⟩ :
    ValueFamily.OrderedFamilyClass $desc))
  let slots ← `((⟨rfl, fun _ => rfl, fun _ _ h => (Option.some.inj h).symm⟩ :
    ValueFamily.SlotMap $k $ss))
  let inject ← `((⟨fun (x : $τ) => Arms.put $a ($toI x)⟩ : ValueFamily.Union $t $k))
  let getTag ← `((⟨fun x => $ofI ($v x)⟩ : ValueFamily.GetTag $t $k))
  let payload ← `((⟨Arms.get $a⟩ : ValueFamily.Variant $t $k))
  let iso ← `((⟨fun x y =>
    congrArg (fun s : Sigma (Arms.Fields $a) => (⟨$ofI s.1, s.2⟩ : ValueFamily.Payload $k))
      (Arms.get_put $a ($toI x) y), Arms.put_get $a⟩ : ValueFamily.Coproduct $t $k))
  return #[(`instVariantTagEq, eq), (`instVariantFamily, fam), (`instVariantLabels, labels),
    (`instVariantOrder, order), (`instVariantSlots, slots), (`instUnion, inject),
    (`instGetTag, getTag), (`instVariant, payload), (`instCoproduct, iso)]

def variantLabels (name tag : Name) (keys : Array Name) : MetaM Expr := do
  let k := mkConst (name ++ `VariantFamily)
  let labels := keys.toList.map fun n => mkStrLit (n.toString (escape := true))
  let xs ← mkListLit (mkConst ``String) labels
  let distinct ← mkDecideProof (← mkAppM ``List.Nodup #[xs])
  let names ← mkAppM ``Tags.ofList #[xs, distinct]
  let agree ← withLocalDeclD `t (mkConst tag) fun t => do
    mkLambdaFVars #[t] (← mkEqRefl (← mkAppM ``ValueFamily.label? #[k, t]))
  mkAppM ``ValueFamily.Labels.ofInjective
    #[k, ← mkAppM ``Tags.value #[names], ← mkAppM ``Tags.injective #[names], agree]

end Silmaril.CUnion.Derive
