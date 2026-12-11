module

public import Silmaril.Logic.Lem.Directives.Inactive.Defs
import Silmaril.Proofs.Logic.Lem.Directives.Inactive

/-! # Positions in a single already linked source development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive
open Elaboration CrossTarget
attribute [local instance] Elaboration.instDecidableEqSpan
variable {ss : Sources} {t : Surface.Target}

/-- Source equality, including the original RHS. Coordinate equality
alone is insufficient for this conclusion. -/
theorem Site.atSource {d : Spine t ss} {path l node} (s : Site d path l)
    (src : (path, ⟨l, node⟩) ∈ declarations d.source.inputs) :
    s.scope.remaining.head? = some ⟨l, node⟩ := Proofs.exactSource s src

theorem Site.extensions {d : Spine t ss} {path l} (s : Site d path l) :
    Nonempty (Extension (World.start d.policy d.types) s.world) ∧ Nonempty (Extension s.world d.world) :=
  Proofs.world d.development.files s.origin s.reached

/-- Ordinary jobs cannot add a later factory or change an earlier
qualified profile. The ordered component histories are untouched. -/
theorem Site.notes {d : Spine t ss} {path l} (s : Site d path l) :
    HEq s.world.notes s.first.world.notes := Proofs.notes s

abbrev Position (t : Surface.Target) (l : Surface.Span) (s : Scope) (w : World) (js : List (Job × World)) :=
  {p : Scope × World // Walk t l s w js p.1 p.2}

/-- Replay only the common lexical actions. Installations and expression
checking are never rerun. Decline when the cursor would have to return
from a nested module or cannot align with the original jobs. -/
def walk (t : Surface.Target) (l : Surface.Span) (s : Scope) (w : World) (js : List (Job × World)) :
    Nat → Check (Position t l s w js)
  | 0 => reject l "inactive declaration search exhausted"
  | fuel+1 =>
    match rest : s.remaining with
    | [] => reject l "inactive declaration outside the current block"
    | ⟨span, node⟩ :: _ =>
      if here : span = l then .ok ⟨(s, w), .here rest here⟩
      else match node, rest with
        | .moduleDef x body, rem => (walk t l (s.enter x.val body) w js fuel).map
            fun p => ⟨p.val, .enter rem p.property⟩
        | node, rem => do
          let ⟨⟨(mid, jobs), act⟩⟩ ← (action fuel t s span node).map ULift.up
          if path : mid.path = s.path then
            match jobs, act, eq : js with
            | [], h, more =>
              let p ← walk t l mid w more fuel
              return ⟨p.val, eq.symm ▸ Walk.lexical rem h path p.property⟩
            | [j], h, (a, b) :: more =>
              if ok : agrees j a then
                let p ← walk t l mid b more fuel
                return ⟨p.val, eq.symm ▸ Walk.job rem h path ok p.property⟩
              else reject span "different ordinary job before inactive declaration"
            | _, _, _ => reject span "missing ordinary job before inactive declaration"
          else reject span "unexpected change of lexical block"

theorem Walk.extensions {d : Spine t ss} {l a s u} (m : a ∈ starts l d.development.files)
    (walk : Walk t l a.scope a.world a.steps s u) :
    Nonempty (Extension (World.start d.policy d.types) u) ∧ Nonempty (Extension u d.world) :=
  Proofs.world d.development.files m walk

def locate (d : Spine t ss) (path : Key) (l : Surface.Span) (fuel := 512) :
    Check (Site d path l) := do
  let some ⟨a, ha⟩ := (starts l d.development.files).attach.head?
    | reject l "missing file of inactive declaration"
  if pos : a.stop.all (fun next => l.stop.offset ≤ next.start.offset) ∧
      (atSpan d.source.inputs l).length = 1 then
    let ⟨(s, w), reached⟩ ← walk t l a.scope a.world a.steps fuel
    if owner : s.path = path then
      have origin := (Walk.extensions (d := d) ha reached).1
      return ⟨a, ha, pos.1, pos.2, s, owner, w, reached, origin.elim (·.rules_eq), origin.elim (·.types_eq)⟩
    else reject l "different module at inactive declaration"
  else reject l "ambiguous or overlapping inactive declaration"

end Silmaril.Logic.Lem.Directives.Inactive
