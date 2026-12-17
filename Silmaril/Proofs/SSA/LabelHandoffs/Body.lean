module

public import Silmaril.Proofs.SSA.LabelHandoffs.Filter

@[expose] public noncomputable section
namespace SSA.LabelHandoffs.Proofs
open Ref Nom SSA.Std BaseStructure BasePreservation.Escape SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
    {A : sig.Ty} {σ : Subst Γ Δ} {b : Bool}

open BasePreservation.AddressTest

variable {D : Names N Δ}

theorem lift (h : D.Covers σ) : D.wk.Covers (σ.lift (A := A)) := by
  rintro ⟨δ, x⟩
  rw [Model.substEnv_lift, supp_prod, supp_prod, Finset.union_right_comm]
  exact Finset.union_subset_union (h δ) (Finset.Subset.refl _)

private def test (D : Names N Δ) : Assn (model N) (A :: Δ) := D.carried.and .emp

private theorem within (h : D.Covers σ) : Within 0 (σ.lift (A := A)) (test D) := by
  apply (within_zero_iff (U := test D) (fun _ _ p => p.2)).mpr
  rintro ⟨δ,x⟩ ⟨e, _⟩
  rw [Model.substEnv_lift, supp_prod, supp_prod]
  exact Finset.union_subset ((h δ).trans (Finset.union_subset_union (Finset.Subset.refl _) e))
    Finset.subset_union_right

private theorem begin_body (P : Assn (model N) (A :: Δ)) :
    (P.and D.carried).Entails (P.star (test D)) :=
  fun _ w h => ⟨w, emp, h.1, ⟨h.2, rfl⟩, join_emp w⟩

private theorem end_body (L : LTyR (model N) Γ l) :
    SubD ((D.outputs b (L.substS σ)).wk (A := A))
      (((Names.arg.outputs b L.wk).substS σ.lift).star (test D)) := by
  cases b <;> induction L with
  | top => exact .top
  | prod _ _ a c => exact .prod a c
  | arr B P φ =>
    apply SubD.arr _ (Fx.le_refl _)
    rintro ⟨⟨δ, x⟩, z⟩ w ⟨p, _, hp, ⟨e, rfl⟩, j⟩
    rw [join_func j (join_emp p)]
    first
    | change p ∈ P.sat (((model N).substEnv σ.lift (δ,x)).1, z) at hp
      rwa [Model.substEnv_lift] at hp
    | change p ∈ P.sat (((model N).substEnv σ.lift (δ,x)).1, z) ∧
        supp (𝔸 := N) ((model N).substEnv σ.lift (δ,x)).2 ⊆ supp z at hp
      rw [Model.substEnv_lift] at hp
      exact ⟨hp.1, Finset.Subset.trans e hp.2⟩

variable {L : LTyR (model N) Γ l} {P : Assn (model N) (A :: Γ)}
    {r s : RTm (model N) (A :: Γ) l .reg} {φ : Fx} {m : Mode}

theorem lambda (a : Proven (.reg m (Names.arg.outputs b L.wk) r P φ)) (h : D.Covers σ) :
    Proven (.lab m (D.outputs b (L.substS σ)) ((RTm.lam r).subst σ)
      (D.inputs ((LTyR.arr A P φ).substS σ))) := by
  rw [LTyR.substS_arr]
  have d := transport a σ.lift (within h)
  exact .lam ((d.conseq (begin_body _)).narrowReg (end_body L))

theorem bodies (a : Proven (.eqReg (Names.arg.outputs b L.wk) r s P)) (h : D.Covers σ) :
    Proven (.eqLab (D.outputs b (L.substS σ)) ((RTm.lam r).subst σ) ((RTm.lam s).subst σ)
      (D.inputs ((LTyR.arr A P φ).substS σ))) := by
  rw [LTyR.substS_arr]
  have d := transport a σ.lift (within h)
  exact .congLam ((d.conseqEq (begin_body _)).narrowEq (end_body L))

end SSA.LabelHandoffs.Proofs
