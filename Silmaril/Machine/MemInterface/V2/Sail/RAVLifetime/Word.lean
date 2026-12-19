module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Cell
public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers.Defs

/-! Observations of a serial pair of dynamic workers. The load reply is open. -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime

open LifetimeOwnership
open Silmaril.X86.MemoryModel.Tso (Byte)

/-- The last eight turns, with the parent's load reply left to the machine. -/
def transfer (c : Cell) (j : Nat) (v : Byte) : List Event :=
  [.alloc 0 c 0, .sync 0 (.spawn j), .write j c 1, .sync j .finish, .sync 0 (.join j),
   .read 0 c v, .free 0 c, .sync 0 .finish]

def word (a b n i j : Nat) (v : Byte) : List Event :=
  Workers.first ⟨a, n⟩ i ++ transfer ⟨b, n + 1⟩ j v

theorem word_one (a b n i j : Nat) : word a b n i j 1 = Workers.word a b n i j := rfl

theorem word_length (a b n i j : Nat) (v : Byte) : (word a b n i j v).length = 13 := rfl

theorem word_binders (a b n i j : Nat) (v : Byte) :
    binders (word a b n i j v) = [{i}, {a}, ∅, ∅, {b}, {j}, ∅, ∅, ∅, ∅] := rfl

/-- Freshness in the shared namespace, including coordinates hidden by erasure. -/
structure Names (s : Data) (a b i j : Nat) : Prop where
  distinct : [i, a, b, j].Nodup
  root : 0 ∉ [i, a, b, j]
  outside : ∀ x ∈ [i, a, b, j], Fresh s x

def initial (V : View) (g : History) : Data := ⟨SSA.RAV.Views.init V, g⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime
