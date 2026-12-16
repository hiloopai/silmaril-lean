module

public import Silmaril.SSA.MixedSafety.Stage.Defs

/-! Neel Krishnaswami's holding condition (ssa-v2, cas.md §8.2
item 4). History and protocol shares have different view bounds. -/

@[expose] public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] {V U : RA.View 𝔸}
  {a b z : Atomic.CMem 𝔸 F}

def Seen (V : RA.View 𝔸) (cells : Cells 𝔸 F) : Prop :=
  ∀ i c, cells.val i = some c → c.t0 ≤ V.ts i

def Current (V : RA.View 𝔸) (m : Atomic.CMem 𝔸 F) : Prop :=
  Cur V m.1 ∧ Seen V m.2

theorem current_emp (V : RA.View 𝔸) : Current V (emp : Atomic.CMem 𝔸 F) :=
  ⟨cur_emp V, fun _ _ he => by cases he⟩

theorem Current.mono (h : Current V a) (hu : V ≤ U) : Current U a :=
  ⟨h.1.mono hu, fun i c he => (h.2 i c he).trans (hu i)⟩

end Silmaril.SSA.MixedDerivations
