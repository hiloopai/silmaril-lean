module

public import Silmaril.Logic.Lem.Library.Strings.Emitted.Source
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import Silmaril.Proofs.Logic.Lem.Library.Strings.Emitted.Imports

/-! # Final-world equality in ordinary and guarded Standard links -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted.Source
open Elaboration

variable {t : Surface.Target} (p : Standard.Prepared t)
  {fs : List Surface.File}

abbrev guarded := (Lists.Unfoldr.rules t).union p.rules rfl

theorem governed {s l x ascii ty} (scope : s.path = ["Basic_classes"]) :
    Basic.Governed (guarded p) s ⟨l, .spec x ascii ty⟩ Basic.structuralSite :=
  Proofs.governed p scope

/-- Keep the syntax map reducible even when the table equality requires
extensionality. Only the proof needs transport. -/
def data (w : World) {T} (hd : w.types = T) (on : w.rules.isSome) :
    @Pattern.Includes T _ _ (w.runtimeAt hd) (@Core.Data.model T) :=
  letI := T
  ⟨w.data, by cases hd; exact w.dataLaw on⟩

def kit {r} (part : Component p.rules r p.types) (d : DevelopmentWith r p.types fs) :
    Patterns.Kit p.types (d.world.runtimeAt (d.files.extension.types_eq.trans p.scalars.eq_types.symm)) :=
  let i := p.expressionPart.trans part
  let hr := d.files.extension.rules_eq
  let hd := d.files.extension.types_eq.trans p.scalars.eq_types.symm
  let lib := p.scalars.eq_types.symm ▸ (p.scalarPart i).primitives
  let ops := includeThrough (d.world.includes hr hd) (includeThrough lib (Library.Adapter.ownBasis t p.types))
  let casesPart := p.casePart (p.syntaxPart i)
  let patterns := (Component.right (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns t p.types) rfl).trans casesPart
  let tests := (Pattern.Linker.imports patterns hr d.files.extension.types_eq).tests
  let transport := fun (T : Core.TypeModel) (h : d.world.types = T) =>
    (show @Pattern.Includes T _ _ (d.world.runtimeAt h) (@Pattern.Primitives.model T) by cases h; exact tests)
  ⟨Library.Adapter.Imports.scalar ops, d.world.listsIncludes hr hd, data d.world hd (by rw [hr]; rfl), transport _ hd⟩

def guarded? (d : DevelopmentWith (guarded p) p.types fs) : Option (Inputs d.world p.types) := do
  let op := Basic.Op.structural
  let x ← Shallow.value? d op.key op.scheme
  if key : x.key = op.key then
    if hit : d.files.jobs.any ToIsabelle.Basic.structuralJob then
      return ⟨d.files.extension.types_eq.trans p.scalars.eq_types.symm, ⟨x.symbol, by
        obtain ⟨_,_,_,_,_,job,scope⟩ := ToIsabelle.Basic.structural_job hit
        exact ⟨(Basic.installed d (governed p scope) job).2.2, (congrArg _ key.symm).trans x.found⟩⟩,
        kit p (Component.right (a := Lists.Unfoldr.rules t) (b := p.rules) rfl) d⟩
    else none
  else none

def standard? {ss} (d : Standard.Linked t ss) : Option (Inputs d.development.world d.prepared.types) :=
  (ToIsabelle.Basic.structural? d).map fun e =>
    ⟨d.development.files.extension.types_eq.trans d.prepared.scalars.eq_types.symm, e,
      kit d.prepared (.refl _) d.development⟩

end Silmaril.Logic.Lem.Library.Strings.Emitted.Source
