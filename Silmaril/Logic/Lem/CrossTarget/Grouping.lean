module

public import Silmaril.Logic.Lem.CrossTarget.Signature
public import Silmaril.Logic.Lem.CrossTarget.Spine
public import Silmaril.Logic.Lem.Elaboration.Shape.Expression

/-! # Paired evidence for ambiguous products at an ordinary signed definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

variable {ss : Sources} {t : Surface.Target}

namespace Spine

/-- The declaring namespace retains a grouping at this precise scheme.
The original RHS independently justifies that grouping. -/
def GroupedBody (d : Spine t ss) (k : Key) (q : Shape.Binding) : Prop :=
  ∃ (ns : Namespace) (sig : Signature) (e : Surface.Expr) (g : Shape.Scheme sig.scheme),
    Job.definition k ns (some sig) e ∈ d.development.files.jobs ∧
    ns.schemeKey k sig.scheme = some g ∧
    Shape.Grouping d.development.world ns sig.params [] Fin.elim0 (.empty _) e.val g.val ∧
    profile d.development.world k = some (.value sig.scheme) ∧ q = ⟨sig.scheme, g⟩

def groupedBody? (d : Spine t ss) (k : Key) (fuel : Nat) :
    Option {q : Shape.Binding // GroupedBody d k q} :=
  let w := d.development.world
  d.development.files.jobs.attach.findSome? fun
    | ⟨.definition name ns (some sig) e, mem⟩ =>
      if key : name = k then
        if sigOk : profile w k = some (.value sig.scheme) then
          match decl : ns.schemeKey k sig.scheme with
          | none => none
          | some g => do
            let rhs ← Shape.readExpected w ns sig.params [] Fin.elim0 (.empty _) fuel e.val sig.result none
            if eq : rhs.val = g then
              some ⟨⟨sig.scheme, g⟩, ns, sig, e, g, key ▸ mem, decl, eq ▸ rhs.property, sigOk, rfl⟩
            else none
        else none
      else none
    | _ => none

def groupedPair? (h : Spine .hol ss) (i : Spine .isabelle ss) (k : Key) (fuel := 512) :
    Option {q : Shape.Binding // GroupedBody h k q ∧ GroupedBody i k q} := do
  let a ← groupedBody? h k fuel
  let b ← groupedBody? i k fuel
  if eq : b.val = a.val then some ⟨a.val, a.property, eq ▸ b.property⟩ else none

end Spine

abbrev GroupedBody (d : Standard.Linked t ss) := Spine.GroupedBody (Spine.standard d)
abbrev groupedBody? (d : Standard.Linked t ss) := Spine.groupedBody? (Spine.standard d)
abbrev groupedPair? (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :=
  Spine.groupedPair? (Spine.standard h) (Spine.standard i)

end Silmaril.Logic.Lem.CrossTarget
