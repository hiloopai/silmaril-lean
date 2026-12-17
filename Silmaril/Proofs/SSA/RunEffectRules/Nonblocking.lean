module

public import Silmaril.SSA.RunJudgments.Sequence.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRBind.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Stop.Thms

/-! Specialize Neel Krishnaswami's 94785256 nonblocking theorem to a
typed continuation and to the stop of a child. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

/-- Recording the returned part's support discharges the continuation test. -/
theorem bind_nb : BindLaw T .nb := by
  intro X Y nx ny c d D p Mid _ support v nb next
  have named := v.names hw
  have valid : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p :=
    Pool.ValidRuns.bind hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) T.sem_smul support (Finset.Subset.refl D) named
      fun K x r incl hx hr => (next K x r incl (supp_subset (Tree.supports_of_ret hx)) hr.2 hr.1).1
  exact Pool.NbR.bind hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul support (Finset.Subset.refl D) named nb
    (fun K x r incl hx hr => (next K x r incl (supp_subset (Tree.supports_of_ret hx)) hr.2 hr.1).2) valid

/-- Route all returns to a principal stop with a specified deposit.
The original tree cannot stop as principal. Surviving children are allowed. -/
theorem bind_stop {X Y : Type} [Nominal A X] [Nominal A Y]
    {D : Finset A} {p : Part A W T.Fml} {Q : Set (Part A W T.Fml)} {c : T.Tr X}
    (v : Pool.ValidRuns I.Mt T.sem (fun _ => {y | y.2 ∈ Q}) (fun _ => ∅) D c p)
    (nb : Reserved.NbR I.Mt T.sem (fun _ => ∅) D c p) :
    Pool.ValidRuns I.Mt T.sem (fun _ => ∅) (fun _ => Q) D (c.bind fun _ => (Tree.stopT : T.Tr Y)) p ∧
      Reserved.NbR I.Mt T.sem (fun _ => Q) D (c.bind fun _ => (Tree.stopT : T.Tr Y)) p := by
  have v' := v.conseq (fun _ => subset_rfl) (fun _ => Set.empty_subset Q)
  have stop : ∀ K r, r ∈ Q → Pool.ValidRuns I.Mt T.sem (fun _ => ∅) (fun _ => Q) K
      (Tree.stopT : T.Tr Y) r := by
    intro K r h
    rw [Tree.stopT_eq]
    exact .stop (fun _ _ _ => subset_rfl) (by rw [← Tree.stopT_eq]; exact Tree.supports_stopT _) h
  have hd : FunSupports (↑D : Set A) (fun _ : X => (Tree.stopT : T.Tr Y)) :=
    fun σ _ _ => Tree.smul_stopT σ
  have valid := Pool.ValidRuns.bind hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul hd (Finset.Subset.refl D) v'
    (fun K _ r _ _ h => stop K r h)
  refine ⟨valid, Pool.NbR.bind hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul hd (Finset.Subset.refl D) v'
    (Pool.NbR.stop_mono nb (fun _ => Set.empty_subset Q)) ?_
    (valid.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))⟩
  intro K _ r _ _ h
  have hs := stop K r h
  rw [Tree.stopT_eq] at hs ⊢
  exact Reserved.nb_stop hs

end SSA.RunEffects.Judgment.Proofs
