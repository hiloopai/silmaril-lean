module

public import Silmaril.SSA.AtomicStageAdequacy.Read.Defs
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRules.Thms
import Silmaril.Proofs.SSA.AtomicStageAdequacy.Read

public section
namespace Silmaril.SSA.AtomicStageAdequacy
namespace Read
open _root_.SSA SSA.Nom SSA.RAV.Atomic SSA.SepAlg SSA.Designated.Ref
open SSA.Designated.RAV.Atomic (interp aSpecs)
open Silmaril.SSA.AtomicStageAdequacy.Read
open scoped ProdAlg

variable {𝔸 Fam : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  {N : sig.ThrDes} (T : ThrModel (interp 𝔸 Fam) N)
  (app : Fam → Val 𝔸 → T.Fml)
  (ha : ∀ (π : FinPerm 𝔸) (q : Fam) (v : Val 𝔸), app (π • q) (π • v) = π • app q v)

/-- The read is derivable with just four rules, for any
effect algebra and even the empty set of user axioms. -/
theorem derived (E : CEffAlg T) (Ax : CAx T) (μ : Mode) :
    SSA.Lockset.Ref.CDerOn (aSpecs T app ha) E Ax rules
      (.reg μ (target T) (program T) (pre T) (E.seq E.observe E.one)) :=
  Proofs.SSA.AtomicStageAdequacy.Read.derived T app ha E Ax μ

/-- A concrete bare holding in the precondition. -/
theorem initial (d : 𝔸) (v : Val 𝔸) :
    (((Heap.single d v, emp), emp), Obs.none) ∈ (pre T).sat (((), d), v) :=
  Proofs.SSA.AtomicStageAdequacy.Read.initial T d v

end Read

end Silmaril.SSA.AtomicStageAdequacy
