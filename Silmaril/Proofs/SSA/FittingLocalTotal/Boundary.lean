module

public import Silmaril.SSA.FittingLocalTotal.Defs
public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.TotClSound.Thms
public import Silmaril.SSA.RunEffects.Equivariance.Thms
import Silmaril.Proofs.SSA.FittingLocalTotal.Counter

/-! Necessity of fitting starts for Neel Krishnaswami's unrestricted P6 premise. -/

public section

namespace SSA.FittingEnds.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg
open SSA.Ref (scTotCl)
open Vaa55df56.Ref (TotClLocalEnds)
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}

private theorem perm_no_start (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
    {p : Part A W T.Fml} (h : ¬ Pool.HasStart I.sig Unit T.sem ∅ p) (π : FinPerm A) :
    ¬ Pool.HasStart I.sig Unit T.sem ∅ (π • p) := by
  have u : Supports (↑(∅ : Finset A) : Set A) (Tree.ret () : T.Tr Unit) :=
    Tree.supports_ret_iff.2 (fun _ _ => rfl)
  have le : Pool.LeRet I.Mt T.sem ∅ (Tree.ret () : T.Tr Unit) ⊥ p :=
    Pool.LeR.of_not_hasStart h u (fun τ _ => Tree.smul_bot τ)
  have le' := le.perm hw (Model.mt_equivariant he) T.sem_smul π
  rw [Tree.smul_ret, Tree.smul_bot, Finset.map_empty] at le'
  exact fun st => (Pool.hasStart_iff_ret_not_le_bot (M := I.Mt) u).1 st le'

/-- Necessity uses an equivariant semantic precondition on a closed self-loop.
The standard-heap example separately uses only the assertion constructors. -/
theorem all_start_of_ends (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
    (ends : TotClLocalEnds T)
    (p : Part A W T.Fml) : Pool.HasStart I.sig Unit T.sem ∅ p := by
  by_contra hn
  let F : CAssn T [] := ⟨fun _ => {q | ¬ Pool.HasStart I.sig Unit T.sem ∅ q.1},
    fun π _ _ h => perm_no_start he hw h π⟩
  let r := spin T [] .nil
  let L : LTyR T.parts [] (.arr .unit) := .arr .unit .top .one
  have valid : (scTotCl T).ValidReg L r F := by
    intro γ q mem D hg hk
    have u : supp (𝔸 := A) () ⊆ D := supp_subset (fun _ _ => rfl)
    have ret : (scTotCl T).safe (L.at γ) D (Tree.ret ()) q := SSA.Ref.scTotCl_ret u hk trivial
    apply SSA.Ref.scTotCl_sub_leRet hw hk _ ret
    refine Pool.LeR.of_not_hasStart ?_ ((CTm.supports_den r γ).mono (Finset.coe_subset.mpr hg))
      (Tree.supports_ret_iff.2 (fun _ _ => rfl))
    exact fun st => mem (st.mono (Finset.empty_subset D))
  have bot : r.den () = ⊥ := spin_den T _ _
  obtain ⟨_, _, _, _, _, total⟩ := ends (d := r) ⟨trivial, trivial⟩ valid () (p, Obs.none) hn
    (supp p) (supp_subset (fun _ _ => rfl)) (Finset.Subset.refl _)
  exact total.unfold.bot bot trivial

end SSA.FittingEnds.Proofs
