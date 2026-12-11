module

public import Silmaril.Logic.Lem.Standard.Variant.Thms

/-! # Named constructors and anonymous pattern operations in a Standard link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core Datatype

/-- Recover the anonymous operations from the link's certified basis.
Constructor names use the declaration's distinct publication channel. -/
def datatypeInputs {t ss} (d : Linked t ss) :
    Datatype.Adapter.Views d.prepared.groups d.development.world.frame :=
  let p := d.prepared
  let i := p.casePart (p.syntaxPart p.expressionPart)
  (p.views ((Elaboration.Component.left (a := p.viewRules)
    (b := Pattern.Linker.rulesWith p.patterns t p.types) rfl).trans i)
    _ d.development.files.extension.rules_eq d.development.files.extension.types_eq).data

abbrev Ctor (w : Elaboration.World) (g : Adapter.Schema)
    (i : g.header.Index) (c : g.group.Tag i) (x : String) :=
  {z : w.frag.Const (Adapter.scheme g.group i c) //
    w.lookup (g.header.modulePath ++ [x]) = some ⟨_, z⟩}

def ctor? {t ss} (d : Linked t ss) (g : Adapter.Schema)
    (i : g.header.Index) (c : g.group.Tag i) (x : String) : Option (Ctor d.development.world g i c x) := do
  let k := g.header.modulePath ++ [x]
  let e ← Shallow.value? d.development k (Adapter.scheme g.group i c)
  if h : e.key = k then return ⟨e.symbol, (congrArg _ h.symm).trans e.found⟩ else none

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
