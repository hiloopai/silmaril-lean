module

public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.GhostLift.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunSafety.RA.Atomic.GhostLift

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostLift.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]

/-- The lift of a family of heaps is injective. -/
theorem liftW_injective {A : Type} [MulAction (FinPerm 𝔸) A] :
    Function.Injective (liftW Fam (A := A) (𝔸 := 𝔸)) :=
  proof_liftW_injective

theorem liftHom_inj : (liftHom (𝔸 := 𝔸) Fam).Inj :=
  proof_liftHom_inj

/-- The lift of a family of heaps is functional exactly if the family is. -/
theorem liftW_functional_iff {A : Type} [Nominal 𝔸 A] {𝓟 : SSA.Fam 𝔸 A (Heap 𝔸)} :
    (liftW Fam 𝓟).Functional ↔ 𝓟.Functional :=
  proof_liftW_functional_iff

/-- **The machine of the stage with the ghost step, read along the lift of the families, is the
machine of 5.3 (R2).** -/
theorem machW_restrict_liftHom :
    (machW 𝔸 Fam).restrict (liftHom (𝔸 := 𝔸) Fam).withView = machG 𝔸 :=
  proof_machW_restrict_liftHom

/-! ## The runs -/

section Runs

variable {X : Type} [Nominal 𝔸 X] {t : Tree (thrSig 𝔸 (gsig 𝔸)).R X} {𝒱 : Views 𝔸}
  {m m' : Mem 𝔸} {B : Finset 𝔸} {x : X} {V : RA.View 𝔸}

/-- **A tree with ghost operations over heaps, read along the lift, has on the machine of the
stage with the ghost step the `out_RA` it has on `machG`.** -/
theorem outR_liftHom (ht : HasSupp t) (𝒱 : Views 𝔸) (m : Mem 𝔸) :
    outR (machW 𝔸 Fam) (St.init (Tree.relabel₀ (liftHom Fam) liftHom_retBij t), 𝒱) m =
      outR (machG 𝔸) (St.init t, 𝒱) m :=
  (PRelab.init ht).outR_eq liftHom_inj machW_restrict_liftHom 𝒱 m

theorem faults_liftHom_iff (ht : HasSupp t) :
    RPoolFaults (machW 𝔸 Fam) (St.init (Tree.relabel₀ (liftHom Fam) liftHom_retBij t), 𝒱) m ↔
      RPoolFaults (machG 𝔸) (St.init t, 𝒱) m :=
  (PRelab.init ht).faults_iff liftHom_inj machW_restrict_liftHom

theorem exitsV_liftHom_iff (ht : HasSupp t) :
    RPoolExitsV (machW 𝔸 Fam) (St.init (Tree.relabel₀ (liftHom Fam) liftHom_retBij t), 𝒱) m B x
        V m' ↔
      RPoolExitsV (machG 𝔸) (St.init t, 𝒱) m B x V m' :=
  (PRelab.init ht).exitsV_iff liftHom_inj machW_restrict_liftHom

end Runs

end Atomic

end RAV

end SSA
