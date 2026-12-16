module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Model.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Std.ModelBlock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ModelBlock.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem read_not_blocked (l : 𝔸) (w : Heap 𝔸) : (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w ≠ some ∅ :=
  proof_read_not_blocked l w

theorem write_not_blocked (l : 𝔸) (v : Val 𝔸) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w ≠ some ∅ :=
  proof_write_not_blocked l v w

theorem alloc_not_blocked (v : Val 𝔸) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.alloc, v⟩ w ≠ some ∅ :=
  proof_alloc_not_blocked v w

theorem free_not_blocked (l : 𝔸) (w : Heap 𝔸) : (machD16 𝔸).step ⟨SEOpD16.free, l⟩ w ≠ some ∅ :=
  proof_free_not_blocked l w

theorem flip_not_blocked (t : PUnit) (w : Heap 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.flip, t⟩ w ≠ some ∅ :=
  proof_flip_not_blocked t w

/-- **(I0) for the standard machine.** -/
theorem not_blocked (a : (asigD16 𝔸).Act) (w : Heap 𝔸) : (machD16 𝔸).step a w ≠ some ∅ :=
  proof_not_blocked a w

/-- **(I0) for the machine of threads of the standard model.** -/
theorem mt_not_blocked (a : (model 𝔸).sig.Act) (w : Heap 𝔸) :
    (model 𝔸).Mt.step a w ≠ some ∅ :=
  Ref.Model.mt_not_blocked not_blocked a w

end SC.Std

end SSA.Designated
