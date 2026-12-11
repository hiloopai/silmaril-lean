module

public import Silmaril.Machine.ArchFragment.X86.X87State.Thms
import Silmaril.Proofs.Machine.ArchFragment.X86.X87State.Stack.Slots

/-! # Structural x87 stack laws

These describe the actual writes, pushes and pops once an instruction has
chosen to perform them. No consistency between incoming tags and data is
required. A frame preserves the raw image even at an empty position.
-/

public section

namespace Silmaril.Machine.ArchFragment.X87State

open Silmaril.Numeric.Ieee754 (X87Extended80)

theorem written (s : State) (i : Fin 8) (v : X87Extended80) :
    (s.writeSt i v).st i = v ∧ (s.writeSt i v).empty i = false :=
  Proofs.Machine.ArchFragment.X86.X87State.Stack.written s i v

theorem write_other (s : State) (i j : Fin 8) (v : X87Extended80) (h : j ≠ i) :
    (s.writeSt i v).st j = s.st j ∧ (s.writeSt i v).empty j = s.empty j :=
  Proofs.Machine.ArchFragment.X86.X87State.Stack.write_other s i j v h

theorem push_written (s : State) (v : X87Extended80) :
    (s.push v).st 0 = v ∧ (s.push v).empty 0 = false :=
  Proofs.Machine.ArchFragment.X86.X87State.Stack.push_written s v

/-- The former ST(0) through ST(6) move up one logical position. -/
theorem push_shift (s : State) (v : X87Extended80) (i : Fin 7) :
    (s.push v).st i.succ = s.st i.castSucc ∧ (s.push v).empty i.succ = s.empty i.castSucc :=
  Proofs.Machine.ArchFragment.X86.X87State.Stack.push_shift s v i

theorem pop_empty (s : State) : s.pop.empty 7 = true :=
  Proofs.Machine.ArchFragment.X86.X87State.Stack.pop_empty s

/-- The former ST(1) through ST(7) move down one logical position. -/
theorem pop_shift (s : State) (i : Fin 7) :
    s.pop.st i.castSucc = s.st i.succ ∧ s.pop.empty i.castSucc = s.empty i.succ :=
  Proofs.Machine.ArchFragment.X86.X87State.Stack.pop_shift s i

/-- The eighth slot was overwritten and is now empty. All seven others survive. -/
theorem pop_push_frame (s : State) (v : X87Extended80) (i : Fin 7) :
    (s.push v).pop.st i.castSucc = s.st i.castSucc ∧
      (s.push v).pop.empty i.castSucc = s.empty i.castSucc := by
  obtain ⟨hv, he⟩ := pop_shift (s.push v) i
  obtain ⟨hv', he'⟩ := push_shift s v i
  exact ⟨hv.trans hv', he.trans he'⟩

/-! Physical tag updates preserve even inconsistent tags at other positions. -/

open Silmaril.X86.Features.Fpu (tagOf)
open Silmaril.X86.Features.Fpu.X87Ops (physTag)

theorem write_tag (s : State) (i q : Fin 8) (v : X87Extended80) :
    physTag (rebuild (s.writeSt i v)) q =
      if q = s.phys i then tagOf v.toBits else physTag (rebuild s) q :=
  Proofs.Machine.ArchFragment.X86.X87State.Stack.write_tag s i q v

theorem push_tag (s : State) (q : Fin 8) (v : X87Extended80) :
    physTag (rebuild (s.push v)) q =
      if q = s.phys 7 then tagOf v.toBits else physTag (rebuild s) q :=
  Proofs.Machine.ArchFragment.X86.X87State.Stack.push_tag s q v

theorem pop_tag (s : State) (q : Fin 8) :
    physTag (rebuild s.pop) q = if q = s.phys 0 then 3 else physTag (rebuild s) q :=
  Proofs.Machine.ArchFragment.X86.X87State.Stack.pop_tag s q

end Silmaril.Machine.ArchFragment.X87State
