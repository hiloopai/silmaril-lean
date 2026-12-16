module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Value
import Silmaril.Proofs.SSA.BaseStructure.Term

/-!
# Scope of weakening

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-- Omitting the two equality-based effect changes suffices in a typing. -/
theorem typing_noReplace {R : Rule → Prop} (hr : ¬ R .eqEffectReg) (hl : ¬ R .eqEffectLab)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : IsTyping j → On Sg 𝓔 NoReplace j := by
  induction h with
  | eqEffectReg hc => exact (hr hc).elim
  | eqEffectLab hc => exact (hl hc).elim
  | _ =>
    intro ht
    first
    | exact False.elim ht
    | rule_by_tag SSA.BaseStructure.On <;> first
      | assumption
      | exact (show True → _ from by assumption) trivial
      | unfold NoReplace; decide

/-- Weakening by a sort carrying no names allows even `replace`. -/
theorem weaken_nameFree (g : EffectSubst 𝓔) {j : Judg I 𝓔} (h : Der Sg 𝓔 j)
    (A : S.Ty) (hA : ∀ a : I.ty A, supp (𝔸 := 𝔸) a = ∅) : Der Sg 𝓔 (wk A j) := by
  have ih := der_subst g h (Subst.ofRen (Ren.wk (A := A))) (by
    intro δ
    rw [I.substEnv_ofRen, show I.renEnv Ren.wk δ = δ.1 from I.renEnv_wk δ.1 δ.2,
      show supp (𝔸 := 𝔸) δ = supp δ.1 ∪ supp δ.2 from supp_cons δ.1 δ.2, hA, Finset.union_empty])
  cases j <;> simpa only [wk, subst, ctx, LTyR.substS_ofRen, ← LTyR.wk_eq_ren,
    Assn.substS_ofRen, ← Assn.wk_eq_ren, ← wk_eq_subst, g.of_wk] using ih

/-- An old exit's freshness need not imply freshness for an extended environment.
Use the same supported value as the new variable and the promised witness. -/
theorem fresh₂_not_preserved {A B : S.Ty} (γ : I.env Γ) (a : I.ty A) (y : I.ty B) (w : W)
    (hy : (supp (𝔸 := 𝔸) y).Nonempty) (hf : Disjoint (supp (𝔸 := 𝔸) y) (supp γ)) :
    ¬ ((Assn.fresh₂ : Assn I (B :: A :: Γ)).substS
      (Subst.ofRen (Ren.wk (A := B))).lift.lift).Entails Assn.fresh₂ := by
  intro h
  let δ : I.env (B :: A :: B :: Γ) := (((γ, y), a), y)
  have hw : w ∈ ((Assn.fresh₂ : Assn I (B :: A :: Γ)).substS
      (Subst.ofRen (Ren.wk (A := B))).lift.lift).sat δ := by
    change w ∈ Assn.fresh₂.sat (I.substEnv (Subst.ofRen Ren.wk).lift.lift (((γ, y), a), y))
    rw [I.substEnv_lift, I.substEnv_lift, I.substEnv_ofRen, I.renEnv_wk]
    exact hf
  have hd : Disjoint (supp (𝔸 := 𝔸) y) (supp ((γ, y) : I.env (B :: Γ))) := h δ hw
  rw [supp_cons] at hd
  obtain ⟨z, hz⟩ := hy
  exact Finset.disjoint_left.mp hd hz (Finset.mem_union_right _ hz)

end SSA.BaseStructure.Proofs
