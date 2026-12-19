module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Defs
public import Silmaril.SSA.KrishnaswamiDec16.RA.Cur.Thms

/-! A single live byte beside an arbitrary passive RAV history. -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime

open Silmaril.X86.MemoryModel.Tso (Byte)
open SchedulerRA (value)

abbrev View := SSA.RA.View Nat
abbrev History := SSA.RAV.Mem Nat
abbrev Time := {k : Nat // 0 < k}

abbrev Data.view (s : Data) (t : Nat) : View := s.views.view (slot t)

def Data.stamp (s : Data) (t a : Nat) (b : Byte) (k : Time) : Data :=
  ⟨s.views.setView (slot t) ((s.view t).set a k), SSA.RAV.wr s.mem a k k.property (value b) (s.view t)⟩

/-- `t` covers the last time and the entire publication of this one byte.
There is no bound on the publications in the passive frame `g`. -/
def Holds (g : History) (s : Data) (t a : Nat) (b : Byte) : Prop :=
  a ∉ g.dom ∧ ∃ (k : Time) (V : View), s.mem = SSA.RAV.wr g a k k.property (value b) V ∧
    V.set a k ≤ s.view t

/-- Keys, payload names and view coordinates can all obstruct freshness. -/
def Fresh (s : Data) (a : Nat) : Prop :=
  a ∉ SSA.Nom.supp s.views ∧ a ∉ SSA.Nom.supp s.mem

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime
