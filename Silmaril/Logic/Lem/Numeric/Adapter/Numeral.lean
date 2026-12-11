module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Check

/-! # Closed numeral premises in a symbolic declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
open Elaboration (World Frame Namespace NoteMap Check reject)
open Classes.Adapter (Note inventory Converted dictionaries)

/-- The original numeral has a common lowering derivation and a conversion
by the visible class instances in the same preceding world. -/
inductive Numeral : (w : Frame) → Namespace → (ps : List String) → String → Nat →
    (a : Core.Ty ps.length) → Core.Term w.frag Fin.elim0 a → Prop where
  | mk {policy base} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note)
      {hd : w.types = Library.Scalar.types base} (lib : Library.Adapter.Imports base w hd)
      {ns ps raw k a u} :
      Elaboration.Lowers w ns ps [] Fin.elim0 (.lit (.num raw k)) a u.erase →
      Converted (inventory ((w.notesFor hr).filterMap m.get?) ns).context ns lib
        (dictionaries [] Fin.elim0) k u →
      Numeral w.frame ns ps raw k a u

abbrev Numerals (w : Frame) (ns : Namespace) :=
  (ps : List String) → Surface.Span → (raw : String) → (k : Nat) → (a : Core.Ty ps.length) →
    Check {u // Numeral w ns ps raw k a u}

def Numerals.absent {w ns} : Numerals w ns := fun _ sp _ _ _ =>
  reject sp "unsupported Num.Numeral instance"

open Source (Locals ctx)
variable {s : Source.Signature} {F : Core.Fragment} {w : Frame} {ns : Namespace}

/-- Insert a closed checked term below symbolic binders. Its carrier must
agree with the requested type at every admitted size. -/
def liftClosed (ls : Locals s) {a : s.params.Ty} {b : Core.Ty s.params.types.length}
    (u : Core.Term F Fin.elim0 b) (same : ∀ ν, Satisfies s.scheme.ranges ν → b = a.erase ν) :
    Expr F s.scheme.ranges (ctx ls) a :=
  .leaf fun ν ok => same ν ok ▸ Indreln.Binders.rename (fun i => i.elim0) u

inductive Lifted (w : Frame) (ns : Namespace) (ls : Locals s) (raw : String) (k : Nat) (a : s.params.Ty) :
    Expr w.frag s.scheme.ranges (ctx ls) a → Prop where
  | mk {b u same} : Numeral w ns s.params.types raw k b u → Lifted w ns ls raw k a (liftClosed ls u same)

/-- The sample only proposes a carrier. Certify it before asking
the enclosing policy for an instance. -/
def Numerals.lift (nums : Numerals w ns) (sample : Assignment s.params.sizes.length)
    (ls : Locals s) (sp : Surface.Span) (raw : String) (k : Nat) (a : s.params.Ty) :
    Check {t // Lifted w ns ls raw k a t} := do
  let b := a.erase sample
  if stable : Solver.compatible s.scheme.ranges (Ty.ofCore .param b) a then
    let ⟨u, hu⟩ ← nums s.params.types sp raw k b
    have same := fun ν ok => (Ty.erase_rigid b ν).symm.trans (Solver.compatible_sound stable ν ok)
    return ⟨liftClosed ls u same, .mk hu⟩
  else reject sp "size-dependent numeral carrier"

end Silmaril.Logic.Lem.Numeric.Adapter
