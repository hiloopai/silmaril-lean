module

public import Silmaril.SSA.TypedCompleteness.Existing.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Outcomes
public import Silmaril.SSA.Krishnaswami.Std.Assn.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Existing.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
variable {A : sig.Ty} {r : Reg sig Γ (.arr A)} {C : Assn (model N) Γ}
  {U : Assn (model N) (A :: Γ)} {Q : Assn (model N) (A :: .base .loc :: Γ)}

-- Instantiate the ghost typing with the empty remainder.
private theorem typed_statement (hc : Exact C) (hu : ∀ γ y a u, u ∈ Q.sat ((γ, y), a) → u ∈ U.sat (γ, a)) :
    Der (specs N) (effects N) (.reg .part (.arr A U .one) (RTm.specTm C Q) (C.star .emp)
      (Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.one)))) := by
  refine .exhale (𝓔 := effects N) (P := C.wk) (F := .emp)
    (ε := Fx.detNb.both (Fx.none.both Fx.one)) .unit ?_ ?_
  · intro γ w w₁ p₁ w₂ p₂ a₁ a₂ hj hj' h₁ h₂
    obtain rfl := hc γ h₁ h₂
    exact ⟨rfl, join_cancel hj hj'⟩
  refine .new (𝓔 := effects N) (ε := Fx.none.both Fx.one) ?_
  refine .inhale (𝓔 := effects N) (ε := Fx.one) ?_
  refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
  rintro ⟨⟨⟨γ, t⟩, y⟩, a⟩ w ⟨h, g, hh, hg, hj⟩
  obtain rfl : g = emp := hg.1.1
  have e := join_func hj (join_emp h)
  subst w
  change h ∈ Q.sat ((model N).renEnv Ren.wk.lift.lift (((γ, t), y), a)) at hh
  rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk] at hh
  change h ∈ U.sat (γ, (model N).val (Γ := A :: .base .loc :: .unit :: Γ) (.var .z) (((γ, t), y), a))
  simpa only [Model.val, Model.var] using hu γ y a h hh

-- No syntax or allocation restriction. A total typing at a functional
-- one-name post suffices for the original one-name replacement.
theorem replace_real (hc : Exact C) (hq : NoChoice Q)
    (hu : ∀ γ y a u, u ∈ Q.sat ((γ, y), a) → u ∈ U.sat (γ, a)) {ε : Fx} (hnb : ε.nb)
    (d : Der (specs N) (effects N) (.reg .tot
      (.arr A ((Q.ren Ren.swap).and Assn.fresh₂).ex .one) (realize (model N) r) C ε)) :
    Der (specs N) (effects N) (.eqReg (.arr A U .one) (realize (model N) r) (RTm.specTm C Q) C) := by
  let L : LTyR (model N) Γ (.arr A) := .arr A U .one
  have hs : SubD L (.arr A ((Q.ren Ren.swap).and Assn.fresh₂).ex .one) := by
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨γ, a⟩ u ⟨y, hh, _⟩
    change u ∈ Q.sat ((model N).renEnv Ren.swap ((γ, a), y)) at hh
    rw [Model.renEnv_swap] at hh
    exact hu γ y a u hh
  have ht := d.forgetReg.narrowReg hs
  have he : Der (specs N) (effects N) (.lab .part L (.lam (RTm.exit (.var .z))) L) :=
    typed_pack L
  have id : (realize (model N) r).ssubst .stoup = realize (model N) r := by
    change (realize (model N) r).ssubst (realize (model N) .stoup) = _
    rw [SSA.TypedCompleteness.Proofs.realize_ssubst, LTm.ssubst_stoup]
  have hb := Der.stoupBetaReg (Der.sletReg .stoup ht) (id.symm ▸ ht)
  rw [id] at hb
  have eta := Der.congSletReg (Der.arrEta (t := .stoup) he .stoup) ht.reflReg
  refine .transReg (.symmReg (.transReg eta hb)) ?_
  have h := Der.replace (Q := Q) (F := Assn.emp) (RTm.exit (.var .z)) d hnb hc hq
    (fun y => ⟨y, rfl⟩) ((SSA.Std.star_emp C).symm ▸ Der.sletReg he ht) (typed_statement hc hu)
  rwa [SSA.Std.star_emp] at h

end SSA.TypedCompleteness.Existing.Proofs
