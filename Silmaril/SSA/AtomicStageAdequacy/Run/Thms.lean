module

public import Silmaril.SSA.AtomicStageAdequacy.Read.Thms
public import Silmaril.SSA.MixedSCBounds.Ghost.Thms
import Silmaril.Proofs.SSA.AtomicStageAdequacy.Run

public section
namespace Silmaril.SSA.AtomicStageAdequacy
namespace Read
open _root_.SSA SSA.Nom SSA.RAV SSA.RAV.Atomic SSA.SepAlg SSA.Designated.Ref
open SSA.Designated.RAV.Atomic (interp)
open Silmaril.SSA.MixedSCBounds (sc)
open scoped ProdAlg

variable {𝔸 Fam : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  {N : sig.ThrDes} (T : ThrModel (interp 𝔸 Fam) N) (d : 𝔸) (v : Val 𝔸)

/-- When the projected heap has an entry at the specified
address, both pools can return the computational argument v
even if the ghost reply u differs.
The observation changes neither the input nor the view. -/
theorem exits {m : Mem 𝔸} {u : Val 𝔸} (V : RA.View 𝔸) (h : SSA.Sub (Heap.single d u) (erase m)) :
    let s := St.init (Tree.forget ((program T).den (((), d), v)))
    RPoolExitsV (machW 𝔸 Fam) (s, Views.init V) m ∅ v V m ∧
      (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolExits s (erase m) ∅ v (erase m) :=
  Proofs.SSA.AtomicStageAdequacy.Read.exits T d v V h

/-- Without the entry there is a physical fault on both pools,
despite functionality and the NoCell guard. -/
theorem faults_missing {m : Mem 𝔸} (V : RA.View 𝔸) (h : d ∉ (erase m).dom) :
    let s := St.init (Tree.forget ((program T).den (((), d), v)))
    RPoolFaults (machW 𝔸 Fam) (s, Views.init V) m ∧
      (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolFaults s (erase m) :=
  Proofs.SSA.AtomicStageAdequacy.Read.faults_missing T d v V h

end Read

end Silmaril.SSA.AtomicStageAdequacy
