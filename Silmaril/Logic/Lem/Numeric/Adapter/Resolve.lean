module

public import Silmaril.Logic.Lem.Numeric.Adapter.Match
public import Silmaril.Logic.Lem.Numeric.Adapter.Numeral

/-! # Canonical references inside a size-polymorphic body -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration (Key Frame Namespace Check reject components)

variable {n k : Nat} {cs : List (Constraint k)}

/-- This relation fixes the actual Core symbol at *every* caller assignment.
It does not refer to slot collection, the solver or the resolution algorithm. -/
inductive Reference (w : Frame)
    (ns : Namespace) (path : Surface.Path) (g : Global w.frag n cs) : Prop where
  | ordinary {x e} (τ : Fin e.1.arity → Ty n k) :
      ns.Resolves (components path) x → w.lookup x = some e →
      (∀ ν ok, (g.atSize ν ok).val = ⟨e.1, e.2, fun i => (τ i).erase ν⟩) →
      Reference w ns path g
  | numeric {x p} (τ : Fin p.arity → Ty n k) (σ : Fin p.lengths → Core.NumExpr k) :
      ns.Resolves (components path) x → w.familyAt x = some p →
      (valid : ∀ ν, Satisfies cs ν → Satisfies p.scheme.ranges (fun i => (σ i).eval ν)) →
      (∀ ν ok, (g.atSize ν ok).val = ⟨_, p.symbol _ (valid ν ok), fun i => (τ i).erase ν⟩) →
      Reference w ns path g

def resolution (w : Frame)
    (ns : Namespace) (s : Source.Signature) : Source.Resolution w.frag s :=
  { ns, valid := Reference w ns, numeral := Lifted w ns }

/-- A reserved ordinary symbol may have a different source scheme.
Sized constructors, in contrast, are published in the family table. -/
def resolveGuarded (w : Frame) (ns : Namespace) (s : Source.Signature)
    (reserved : Surface.Path → Bool) :
    Source.Resolve (resolution w ns s) := fun path ex => do
  let sp := path.root.span
  let ⟨x, hx⟩ ← ns.resolve sp (components path)
  match h : w.familyAt x with
  | some p =>
    let inst ← select p.scheme s.scheme.ranges (observe p.scheme.body ex) sp
    let g := p.global inst.types inst.sizes inst.admitted
    return ⟨g, .numeric inst.types inst.sizes hx h inst.admitted (fun _ _ => rfl)⟩
  | none =>
    if reserved path then reject sp "reserved ordinary symbol in numeric body"
    match he : w.lookup x with
    | none => reject sp s!"no preceding definition of {repr x}"
    | some e =>
      let scheme : Scheme e.1.arity 0 := ⟨[], Ty.ofCore .param e.1.body⟩
      let inst ← select scheme s.scheme.ranges (observe scheme.body ex) sp
      let g := Global.ofEntry e inst.types
      return ⟨g, .ordinary inst.types hx he (fun _ _ => rfl)⟩

def resolve (w : Frame) (ns : Namespace) (s : Source.Signature) :
    Source.Resolve (resolution w ns s) :=
  resolveGuarded w ns s (fun _ => false)

end Silmaril.Logic.Lem.Numeric.Adapter
