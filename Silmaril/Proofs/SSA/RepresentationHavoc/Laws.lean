module

public import Silmaril.SSA.RepresentationHavoc.Defs
import Silmaril.SSA.Krishnaswami.Ref.RulesTotal.Thms
import Silmaril.Proofs.SSA.RepresentationHavoc.Transport

public section

namespace SSA.Ref.RepresentationHavoc.Proofs

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
include hE hI hW hW2

/-- The removed part itself witnesses room for the refill. -/
private theorem refill {K : LTyR I Γ k} {P Q : Assn I Γ} {r : RTm I Γ k .reg}
    (prec : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : ValidReg .tot K r (P.star Q) Fx.none) :
    ValidReg .tot K (RTm.havoc Q r) (P.star Q) Fx.none := by
  have room : Assn.Room (Q.wk (A := .unit)) (Q.wk.wk (A := .unit)) :=
    fun _ p hp _ w j => ⟨PUnit.unit, p, hp, w, j⟩
  have hr : ValidReg .tot K.wk.wk (r.wk.wk : RTm I (.unit :: .unit :: Γ) k .reg)
      ((Q.wk.wk.star P.wk.wk).and (Assn.eqTop .unit).wk) Fx.none := by
    rintro ⟨⟨γ, x⟩, y⟩
    rw [RTm.den_wk, RTm.den_wk, LTyR.post_wk, LTyR.post_wk]
    apply Machine.holdsL_none_iff.mpr
    refine ((h γ).mono ?_).1
    rintro _ ⟨⟨a, b, ha, hb, j⟩, _⟩
    exact ⟨b, a, hb, ha, join_comm j⟩
  have ht := ValidReg.refillTotal hE hI hW hW2 (F := P) .unit prec room hr
  exact (ht.subEffect (Fx.le_none _)).conseq fun _ _ ⟨a, b, ha, hb, j⟩ => ⟨b, a, hb, ha, join_comm j⟩

private theorem reset {K : LTyR I Γ k} (L D : LTyR I Γ l) (t : RTm I Γ k (.lab l))
    (prec : Precise D)
    (ht : ∀ γ x, I.M.TripleTotal (t.den γ x) ((represented L D).at γ x) (K.post γ))
    (γ : I.env Γ) (x : I.lab l) :
    let hv := I.havocT (family D γ x)
    let once := Tree.bind hv (fun _ => t.den γ x)
    I.M.TripleTotal once ((represented L D).at γ x) (K.post γ) ∧
      I.M.Agree (Tree.bind hv (fun _ => once)) once ((represented L D).at γ x) := by
  induction L with
  | arr A P φ =>
    cases D with
    | arr _ Q ψ =>
      let r := RTm.app (t.wk (A := A)) (.var .z)
      have hr γ a : r.den (γ, a) = t.den γ a := congrFun (RTm.den_lam_eta t γ) a
      have ht' : ValidReg .tot K.wk r (P.star Q) Fx.none := by
        rintro ⟨δ, a⟩
        rw [hr, LTyR.post_wk]
        exact Machine.holdsL_none_iff.mpr (ht δ a)
      have hp : ∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate := fun δ => prec δ.1 δ.2
      have once := refill hE hI hW hW2 hp ht'
      have twice := refill hE hI hW hW2 hp once
      have eq := AgreeReg.havocIdem hE hI hW hW2 hp twice.forget (γ, x)
      have ty := (once (γ, x)).1
      simp only [RTm.den_havoc, hr, LTyR.post_wk] at eq ty
      exact ⟨ty, eq⟩
  | prod L M ih ik =>
    cases D with
    | prod D E =>
      cases x with
      | inl x => exact ih D (.fst t) (fun δ a => prec δ (.inl a)) (fun δ a => ht δ (.inl a)) x
      | inr x => exact ik E (.snd t) (fun δ a => prec δ (.inr a)) (fun δ a => ht δ (.inr a)) x
  | top => exact x.elim

theorem eta_total (L D : LTyR I Γ l) (prec : Precise D) :
    ValidLab .tot (represented L D) (eta D) ((represented L D).set Fx.none) := by
  intro γ x
  rw [LTyR.at_set, LTyR.fx_set_apply, eta_den]
  apply Machine.holdsL_none_iff.mpr
  exact (reset hE hI hW hW2 L D .stoup prec
    (fun δ y => (ValidLab.stoup .tot (represented L D) δ y).1) γ x).1

theorem eta_idem (L D : LTyR I Γ l) (prec : Precise D) :
    EqLab (represented L D) ((eta D).ssubst (eta D)) (eta D) (represented L D) := by
  have hh := (eta_total hE hI hW hW2 L D prec).forget
  have ag : AgreeLab ((eta D).ssubst (eta D)) (eta D) (represented L D) := by
    intro γ x
    rw [RTm.den_ssubst]
    change I.M.Agree (Tree.bind ((eta D).den γ x) ((eta D).den γ)) ((eta D).den γ x) _
    rw [eta_den, Tree.bind_assoc, Tree.ret_bind, eta_den]
    exact (reset hE hI hW hW2 L D .stoup prec
      (fun δ y => (ValidLab.stoup .tot (represented L D) δ y).1) γ x).2
  have ht := validLab_none_iff.mp hh
  exact ⟨validLab_none_iff.mpr (fun γ x => (ht γ x).of_agree (ag γ x).symm), hh, ag⟩

end SSA.Ref.RepresentationHavoc.Proofs
