module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Batch
public import Silmaril.Logic.Lem.Numeric.Class.Standard

/-! # An additive policy with fixed Standard class inventories -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified
open Elaboration (Frame Scope World Component Extension Rules Publication Hooks NoteMap)
variable {t : Surface.Target} (p : Standard.Prepared t)

def context {r} (inc : Component (Numeric.Class.policy p) r p.types) (w : World) (on : w.rules = some r) :
    Context w :=
  let base := (Numeric.Class.base p).trans inc
  ⟨Numeric.Adapter.Constrained.site (p.classes.trans base) (p.qualifiedPart.trans base) on,
    ((Numeric.Class.part p).trans inc).readNotes on⟩

/-- Fix the projection of the complete preceding log. Neither
the supplier nor the semantic policy may choose another inventory. -/
structure Evidence (before after : Frame) (s : Scope) (d : Surface.Decl) (pub : Publication) where
  prev : World
  same : prev.frame = before
  r : Rules
  on : prev.rules = some r
  inc : Component (Numeric.Class.policy p) r p.types
  fixed : HEq inc.notes (NoteMap.left (A := (Numeric.Class.policy p).Note) (B := Empty))
  batch : Batch t prev (context p inc prev on) s d pub
  output : (batch.after ((Numeric.Class.part p).trans inc) on).frame = after

def policy : Rules where
  target := t
  declaration u s d pub v := Nonempty (Evidence p u v s d pub)

def rules := (Numeric.Class.policy p).union (policy p) rfl

def base : Component (Numeric.Class.policy p) (rules p) p.types :=
  .left (a := Numeric.Class.policy p) (b := policy p) rfl

def classes := (p.classes.trans (Numeric.Class.base p)).trans (base p)

def lengths := (Numeric.Class.part p).trans (base p)

variable {w : World} {s : Scope} {d : Surface.Decl} {pub : Publication} (on : w.rules = some (rules p))
  (b : Batch t w (context p (base p) w on) s d pub)

noncomputable def evidence : Evidence p w.frame (b.after (lengths p) on).frame s d pub :=
  ⟨w, rfl, rules p, on, base p, HEq.rfl, b, rfl⟩

noncomputable def install : Elaboration.Installation w s d pub :=
  ⟨_, b.extension (lengths p) on, rules p, on, .inr ⟨evidence p on b⟩⟩

abbrev Supply (t : Surface.Target) := (w : World) → (c : Context w) → (s : Scope) →
    (d : Surface.Decl) → (pub : Publication) → Source.Reader w s.visible → Option (Batch t w c s d pub)

/-- Run before the ordinary relation planner. All other declarations
and qualified calls use the existing Standard and class hooks. -/
noncomputable def over (supply : Supply t) : Hooks (some (rules p)) p.types :=
  let h : Hooks (some (rules p)) p.types := {
    plan
    install w hr _ s d pub go :=
      (supply w (context p (base p) w hr) s d pub go).map fun b => .ok (install p hr b) }
  h.orElse (Numeric.Class.standard p _ (base p))

end Silmaril.Logic.Lem.Indreln.Source.Qualified
