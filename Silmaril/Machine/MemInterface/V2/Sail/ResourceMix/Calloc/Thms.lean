module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Calloc.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Heap.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ResourceMix.Calloc

/-! # Isolated lowering preserves the reply and the whole heap -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Calloc

variable {T L : Type} {m : Bulk.Mask} (enabled : m.set = true) (p : Alloc.Policy)
    (g : Guard T L) (t : T) (s : Alloc.Heap × L) (c : Alloc.Choice) (a : Alloc.ArraySize)

theorem past_of_backed (v : s.1.table.Valid) (h : g.Backed s) : Past g s := by
  intro r hr
  obtain ⟨b, live, eq⟩ := pin_live h hr
  exact eq ▸ (v.1 b live).2

/-- Includes overflow, zero size, allocation failure and excess capacity.
No assumption of a successful allocation or successful memset is needed. -/
theorem lower_eq (owned : g.owns t s.2 = true) (past : Past g s) :
    lower enabled p g t s c a = .done (Alloc.calloc p s.1 c a) :=
  Proofs.lower_eq enabled g t p s c a owned past

theorem blocked (closed : g.owns t s.2 = false) :
    lower enabled p g t s c a = .blocked := by simp [lower, closed]

/-- A success has a concrete expansion using the two tagged Sail handlers.
`Dialect.compile_iff` transports this path to the mixed SSA dialect. -/
theorem success_path {B : Interface.{0, 0}} {G : Type}
    (locks : Control.Handler B T G (Alloc.Heap × L)) (r : Alloc.Ref)
    (owned : g.owns t s.2 = true) (past : Past g s)
    (success : (Alloc.calloc p s.1 c a).1 = .ok (some r)) :
    Institution.path (realize.obj (withBulk p g locks m)) (word B G enabled t (Alloc.scaled a) r)
      s ((Alloc.calloc p s.1 c a).2, s.2) :=
  Proofs.success_path enabled g t locks p s c a r owned past success

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Calloc
