module

public import Silmaril.SSA.Refinement.Guarded.Laws.Defs
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
import Silmaril.SSA.Refinement.OpenLock.Whole.Thms

/-!
The five-clause case of Krishnaswami’s `SC/Conc/EqPoolNoEff` at `146c6de8`.

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

namespace Proofs

/-- The whole-lock example from the four-clause calculus still works
when both directions must match joint deadlock. -/
theorem noEffectTransfer (H : Conditions I) (Es : EffSem I) (π : Pred)
    {R : T.Fml} (hP : Precise T.sem R) : ¬ (H.outer T).KeepsEffAt Es π := by
  intro keep
  obtain ⟨ℓ⟩ := (inferInstance : Nonempty 𝔸)
  let p := cell W ℓ (LCell.full false R)
  let D : Finset 𝔸 := insert ℓ (supp p)
  let r : T.Tr PUnit := Tree.ret PUnit.unit
  let c := Pool.acquireN ℓ (Pool.releaseN ℓ r)
  have hp : supp p ⊆ D := Finset.subset_insert _ _
  have full : Join emp (cell W ℓ (LCell.full false R)) p := join_comm (join_emp _)
  have hr : Supports (↑D : Set 𝔸) r := Tree.supports_ret_iff.mpr (fun _ _ => rfl)
  have a : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c p :=
    Pool.safeD_acquire_release_ret hP full (Finset.mem_insert_self ..) hr
  have b : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D r p :=
    Machine.safeD_retRev hr trivial
  have he := Model.mt_equivariant (I := I) H.equivariant
  have eq := OpenLock.Whole.acquire_release H.support he T.sem_smul full
    (NoFault.Domain.of_safe a) (NoFault.Domain.of_safe b)
  have named {t : T.Tr PUnit} (hs : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D t p) :
      I.Mt.SafeDRev T.sem (Machine.namesPost Set.univ) (fun _ => ∅) D t p :=
    (hs.names he H.support T.sem_smul (fun _ _ => Set.smul_set_univ)
      (supports_emptyParts _) hs.supports hp).conseq (fun _ => subset_rfl) (fun _ _ h => h.1)
  have bad := keep (Q₀ := Set.univ) (Q₁ := Set.univ) subset_rfl a.supports hr hp
    ⟨named a, named b, eq⟩ (Machine.piSafe_retRev hr ((Es.laws π).ret _ _ _) ⟨trivial, hp⟩)
  exact Machine.not_piSafe_thr (k := .acquire) (fun _ hg => hg) bad

end Proofs

end Ref.Guarded

end SSA.Interpreted
