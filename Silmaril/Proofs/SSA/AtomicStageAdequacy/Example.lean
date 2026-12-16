module

public import Silmaril.SSA.AtomicStageAdequacy.Read.Thms
public import Silmaril.SSA.AtomicStageAdequacy.Typing.Thms
import Silmaril.SSA.MixedDesignations.Effects.Thms
import Silmaril.SSA.MixedDerivations.Effects.Thms

public section
namespace Silmaril.Proofs.SSA.AtomicStageAdequacy
open Silmaril.SSA.AtomicStageAdequacy
namespace Read
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Designated.Ref
open SSA.RAV.Atomic.Counting (IFam iapp iapp_smul)
open SSA.Designated.RAV.Atomic (iThr)
open Silmaril.SSA.AtomicStageAdequacy.Read
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- No effect, correctness or typing premise for this client at
Neel Krishnaswami's IFam/IFml instance. The assertion pairs the
result with the original address in a single-entry heap. -/
theorem triples (d : 𝔸) (v : Val 𝔸) :
    Triples ((program (iThr 𝔸)).den (((), d), v)) {Heap.single d v}
      (poolPost ((target (iThr 𝔸)).at (((), d), v)) Obs.none) := by
  obtain ⟨E⟩ := Silmaril.SSA.MixedDerivations.effects_exist
    (Silmaril.SSA.MixedDesignations.packThreads (iThr 𝔸))
  have h := derived (iThr 𝔸) iapp iapp_smul (Silmaril.SSA.MixedDesignations.indexEffects E)
    (fun _ _ _ _ => False) .part
  refine region (by unfold rules; decide) (by unfold rules; decide) (by unfold rules; decide)
    h (((), d), v) ?_
  rintro _ rfl
  exact initial (iThr 𝔸) d v

end Read

end Silmaril.Proofs.SSA.AtomicStageAdequacy
