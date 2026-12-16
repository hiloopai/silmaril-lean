module

public import Silmaril.Proofs.SSA.BasePreservation.AddressTest.Address

/-! Split the fresh and previously visible cases for an added location.
Both typing branches retain exactly the same grade. -/

public section

namespace SSA.BasePreservation.AddressTest.Proofs

open Ref Nom SSA.Std SepAlg BaseStructure Escape CallDomain
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {r t : RTm (model N) Γ l .reg}
  {ε : Fx} {μ : Mode}

private theorem visible (δ : (model N).env (Addr :: Γ))
    (h : ((except P.wk Assn.fresh).sat δ).Nonempty) :
    supp (𝔸 := N) δ ⊆ supp ((model N).substEnv (Subst.ofRen Ren.wk) δ) := by
  obtain ⟨γ, a⟩ := δ
  obtain ⟨w, _, hn⟩ := h
  change ¬ Disjoint (supp (𝔸 := N) (a : N)) (supp γ) at hn
  rw [supp_name, Finset.disjoint_singleton_left, not_not] at hn
  rw [Model.substEnv_ofRen, Model.renEnv_wk, supp_cons γ (A := Addr) a, supp_name]
  exact Finset.union_subset (fun _ h => h) (Finset.singleton_subset_iff.mpr hn)

private theorem split (R S : Assn (model N) Γ) : R.Entails ((R.and S).or (except R S)) :=
  fun γ w h => (Classical.em (w ∈ S.sat γ)).imp (fun hh => ⟨h, hh⟩) (fun hh => ⟨h, hh⟩)

theorem fresh_eq (d : Proven (.eqReg L r t P)) :
    Proven (wk Addr (.eqReg L r t P)) ↔
      Proven (.eqReg (L.wk (A := Addr)) r.wk t.wk (P.wk.and Assn.fresh)) := by
  refine ⟨fun h => .conseqEq h (fun _ _ a => a.1), fun h => ?_⟩
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr))
  have q := point_eq (transport d) (σ := σ) (D := except P.wk Assn.fresh)
    (by rw [Assn.substS_ofRen, ← Assn.wk_eq_ren]; exact fun _ _ a => a.1) visible
  simp only [σ, ← wk_eq_subst, LTyR.substS_ofRen, ← LTyR.wk_eq_ren] at q
  exact .conseqEq (.orEq h q) (split _ _)

theorem fresh_reg (d : Proven (.reg μ L r P ε)) :
    Proven (wk Addr (.reg μ L r P ε)) ↔
      Proven (.reg μ (L.wk (A := Addr)) r.wk (P.wk.and Assn.fresh) ε) := by
  refine ⟨fun h => .conseq h (fun _ _ a => a.1), fun h => ?_⟩
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr))
  have q := point_reg (transport d) (σ := σ) (D := except P.wk Assn.fresh)
    (by rw [Assn.substS_ofRen, ← Assn.wk_eq_ren]; exact fun _ _ a => a.1) visible
  simp only [σ, ← wk_eq_subst, LTyR.substS_ofRen, ← LTyR.wk_eq_ren] at q
  exact .conseq (.or h q) (split _ _)

end SSA.BasePreservation.AddressTest.Proofs
