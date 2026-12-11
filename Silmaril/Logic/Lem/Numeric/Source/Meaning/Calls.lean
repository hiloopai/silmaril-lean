module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Instances
public import Silmaril.Logic.Lem.Numeric.Adapter.Forward
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # Read admitted family references at a checked ordinary use -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Instances
open Reconstruction.Expression
open Elaboration (World Namespace Key components)
open Core (Term Ref)
variable (w : World) (ns : Namespace) {ps ls : List String} {Γ : Core.Ctx ps.length ls.length}

def ready : Condition (Instances (present w.frame) ns ps) w.frag := fun _ _ => True

/-- A candidate may supply hidden lengths. Recheck all ranges and compare
the actual symbol even when two assignments have the same Core scheme. -/
abbrev Sizes := Key → (f : Family w.frag) → Core.Scheme → Option (Assignment f.lengths)

def inferSizes : Sizes w := fun _ f s => do
  let obs : Adapter.Observations f.arity f.lengths s.arity 0 := [(f.scheme.body, Ty.ofCore .param s.body)]
  let inst ← (Adapter.select f.scheme [] obs default).toOption
  return fun i => (inst.sizes i).eval Fin.elim0

/-- Only the result type needs transport in computational fields.
Extensionally equal assignments need not reduce to the same function. -/
def offer {p : Surface.Path} (r t : Ref w.frag ps.length) (eq : r = t)
    (tag : Instances (present w.frame) ns ps ⟨ls, Γ, .ident p, r.type⟩ Fin.elim0)
    (emits : code tag (fun i => i.elim0) = .global r) :
    Read.Proposal w code (ready w ns) ⟨ls, Γ, .ident p, t.type⟩ (.global t) :=
  ⟨0, Fin.elim0, congrArg Ref.type eq ▸ tag, fun i => i.elim0, by cases eq; exact emits, trivial⟩

def atRef (p : Surface.Path) (r : Ref w.frag ps.length) (pick : Sizes w) :
    Option (Read.Proposal w code (ready w ns) ⟨ls, Γ, .ident p, r.type⟩ (.global r)) := do
  if free : ls.finIdxOf? p.root.val = none then
    let .ok ⟨key, name⟩ := ns.resolve p.root.span (components p) | none
    if Adapter.Constrained.marked ns key then none else
      match found : w.frame.familyAt key with
      | none => none
      | some f =>
        let some ν := pick key f r.scheme | none
        if ok : Satisfies f.scheme.ranges ν ∧ f.arity = r.scheme.arity then
          let τ : Fin f.arity → Core.Ty ps.length := fun i => r.args (Fin.cast ok.2 i)
          have known : present w.frame key f.profile := ⟨f.hom, found⟩
          let tag := Instances.ref (s := f.profile) (Γ := Γ) ν ok.1 τ free name known
          let ref : Ref w.frag ps.length := ⟨_, (inclusion known).val _ (.mk ν ok.1), τ⟩
          let some ⟨eq⟩ := Directives.Linker.sameRef w.symbolEq ref r | none
          return offer w ns ref r eq tag rfl
        else none
  else none

/-- The default recovers widths from the instantiated scheme *before*
ordinary substitution. Qualified uses require a class-aware reader. -/
def proposer (pick : Sizes w := inferSizes w) : Read.Proposer w (ps := ps) code (ready w ns)
  | ⟨_, _, .ident p, _⟩, .global r => atRef w ns p r pick
  | _, _ => none

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Instances
