module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups
public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Rigid

/-! # Structural typing of generated list modes with rigid parameters -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
open Core Elaboration Indreln.Source
variable {g : Store} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}

abbrev Position (ms : List Surface.Relation) := Σ i, Functions ms i

def positions (ms : List Surface.Relation) : List (Position ms) :=
  (List.finRange ms.length).flatMap fun i =>
    (List.finRange (ms.get i).functions.length).map (Sigma.mk i)

def Position.name (p : Position ms) := functionName ms p.1 p.2

/-- The public modes share the group's parameter and constraint prefix.
Ordinary groups use `Exports.generated`. -/
def ModeBody {ps k} : Members ps k → Type
  | .plain .. => Empty
  | .qualified .. => Numeric.Ty ps.length 0
  | .sized h => Numeric.Ty ps.length h.names.length

/-- Copy the very same nominal requirements, in the common order
used to bind the original rules. Only the result scheme changes. -/
def signature {ps k} : (a : Members ps k) → ModeBody a → Numeric.Class.Qualified
  | .plain .., t => nomatch t
  | .qualified _ h, t => ⟨⟨⟨ps, []⟩, [], t⟩, (h.needs h.order.first).map .ordinary⟩
  | .sized h, t => ⟨⟨⟨ps, h.names⟩, h.ranges, t⟩, (h.needs h.order.first).map fun
      | .ordinary r => .ordinary r
      | .length key i dict => .length key i dict⟩

/-- Empty numeric telescopes have one assignment. Sized groups keep
every width, including those absent from the result. -/
def domain {ps k} : (a : Members ps k) → (t : ModeBody a) → a.Index ≃ Qualified.Width (signature a t)
  | .plain .., t => nomatch t
  | .qualified .., _ => ⟨fun _ => ⟨Fin.elim0, fun _ h => nomatch h⟩, fun _ => (), fun _ => rfl,
      fun _ => Subtype.ext (funext fun i => i.elim0)⟩
  | .sized .., _ => Equiv.refl _

def modeSite (h : Relations g s ms rs) (v : h.header.Index) (p : Position ms)
    (m : Request ms (h.sig v) p.1 p.2) : Qualified.RigidSite :=
  ⟨h.params, h.header.sizes v, h.header.dicts v,
    Adapter.modeCarrier m.val ((h.sig v) p.1).types (Adapter.named s.path (Adapter.witnessName ms p.1))⟩

/-- No search algorithm, carrier, or interpretation enters typing.
The declared domain and the public family must cover each other exactly. -/
structure Modes (h : Relations g s ms rs) where
  requested : Nonempty (Position ms)
  only : ∀ i : Fin ms.length, (ms.get i).witness = none ∧ (ms.get i).check = none
  distinct : (ms.map (·.name.val) ++ (positions ms).map Position.name).Nodup
  fresh : ∀ p : Position ms, g.Vacant (s.key p.name) ∧ s.available p.name
  calls : ∀ v k, ∃ xs, Calls (ps := h.params) (ms := ms) (h.sig v) (rs.get k).premise.val xs
  arguments : ∀ k e, e ∈ (rs.get k).args → Ordinary (List.ofFn (memberNames ms)) e.val
  mode : ∀ v (p : Position ms), Request ms (h.sig v) p.1 p.2
  lists : ∀ v p, (mode v p).val.choice = .list ∧ (mode v p).val.witness = false
  unambiguous : ∀ v, ((h.header.dicts v).map Prod.fst).Nodup
  body : Position ms → ModeBody h.header
  site : ∀ v p, Qualified.rigidSite (signature h.header (body p)) (domain h.header (body p) v) =
    modeSite h v p (mode v p)

namespace Modes
variable {h : Relations g s ms rs} (m : Modes h)

abbrev profile (p : Position ms) := signature h.header (m.body p)
abbrev index (p : Position ms) := domain h.header (m.body p)

def publication (_ : Modes h) : Publication :=
  let pred := h.header.publication (ms.map (·.name.val))
  {pred with families := pred.families ++ (positions ms).map Position.name}

def publish : Store :=
  let pred := h.header.publish g s (memberNames ms)
  {pred with
    numeric := ((positions ms).map fun p => .signature (s.key p.name) (m.profile p)) ++ pred.numeric
    rigidModes := ((positions ms).map fun p => s.key p.name) ++ pred.rigidModes}

abbrev result (v : h.header.Index) (p : Position ms) : Ty h.params.length :=
  (modeSite h v p (m.mode v p)).result

end Modes
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
