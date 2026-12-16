module

public import Silmaril.SSA.MixedSafety.Heap.Defs
import Silmaril.Proofs.SSA.MixedSafety.Heap

public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg
open scoped ProdAlg

variable {𝔸 H C Y : Type} [DecidableEq 𝔸] [NomSepAlg 𝔸 H] [NomSepAlg 𝔸 C] [Nominal 𝔸 Y]
  {P : Fam 𝔸 Y (H × C)}

theorem slice_functional (hp : NoCell P) : (slice P).Functional ↔ P.Functional :=
  Proofs.SSA.MixedSafety.slice_functional hp

theorem slice_reads (hp : NoCell P) (h : H) (c : C) (b : Y) :
    Reads (slice P) h b ↔ Reads P (h, c) b :=
  Proofs.SSA.MixedSafety.slice_reads hp h c b

/-- Includes faults from nonfunctional families. Removing cells from
the argument of the test and from the state preserves the whole read. -/
theorem slice_read (hp : NoCell P) (h : H) (c : C) :
    read (slice P) h = read P (h, c) := by
  apply Option.ext
  intro b
  rw [read_some, read_some, slice_functional hp, slice_reads hp h c b]

theorem liftHeap_read (P : Fam 𝔸 Y H) (h : H) (c : C) :
    read (liftHeap C P) (h, c) = read P h := by
  rw [← slice_read (heap_noCell (liftHeap_only P)), slice_liftHeap]

end Silmaril.SSA.MixedSafety
