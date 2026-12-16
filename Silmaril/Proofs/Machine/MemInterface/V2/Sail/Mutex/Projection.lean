module

public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Mutex.Proofs

open Silmaril.X86.MemoryModel.Tso
open Control V2.X86

variable {T Q S V : Type} [DecidableEq T]

theorem erase {H : Handler x86Interface T (XEvent T) S} {env : S → S → Prop}
    {vis : Visibility T S V} (frame : ∀ {t op s v u v'}, vis t op s v u v' → u = s)
    {P : Program interface T Q} {a b : Q × (S × Locks T V)} {es : List (WordEvent T)}
    (run : Visible.Runs (P.run (extend H env vis).handle (extend H env vis).base.env) a es b) :
    Visible.Runs ((Extension.hide P).run H env) (a.1, a.2.1)
      (Extension.expand (fun _ => []) es) (b.1, b.2.1) := by
  refine Extension.erase_visible (extend H env vis) P
    (Extension.frameProj ⟨S, H, env⟩ (Locks T V)) ?_ run
  intro t op r f s u h
  change Relation.ReflTransGen env s.1 u.1
  rw [frame h.2.2]

end Silmaril.Machine.MemInterface.V2.Sail.Mutex.Proofs
