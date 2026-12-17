module

public import Silmaril.SSA.HavocResponse.Defs
public import Silmaril.Proofs.SSA.HavocResponse.Guard
public import Silmaril.Proofs.SSA.HavocResponse.Peak
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms

/-! # Interpreting the two ghost laws affected by selection

New applications of Neel Krishnaswami’s along-frame comparison,
following `lean/SSA/Conc/LawAgree.lean` at the [original pin](../../../../NOTICES/KrishnaswamiSSA).
-/

public section

namespace SSA.HavocResponse.Proofs

open Nom Ref SepAlg SSA.Std
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {k : sig.LTy} {R : CAssn (thr 𝔸) Γ}

private noncomputable def removal (P : Assn I Γ) (γ : (I).env Γ) : (I).T Unit :=
  (I).exhale .unit ((P.wk (A := .unit)).fam γ)

private noncomputable def addition (P : Assn I Γ) (γ : (I).env Γ) : (I).T Unit :=
  (I).inhale .unit (((selected P).wk (A := .unit)).fam γ)

theorem den_reset (P : Assn I Γ) (r : CTm T Γ k .reg) (γ : (I).env Γ) :
    (reset P r).den γ =
      Tree.bind (Tree.thrF ((I).exhale .unit ((P.wk (A := .unit)).fam γ))) fun _ =>
        Tree.bind (Tree.thrF ((I).inhale .unit (((selected P).wk (A := .unit)).fam γ)))
          fun _ => r.den γ := by
  rw [reset, den_exhale]
  congr 1
  funext a
  rw [den_lam_apply, den_inhale]
  congr 1
  funext b
  rw [den_lam_apply, CTm.den_wk, CTm.den_wk]

theorem agree_reset (P Q : Assn I Γ) (sub : P.Entails Q)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) (r : CTm T Γ k .reg) :
    AgreeAt (reset P (reset Q r)) (reset Q r) R := by
  intro γ q _ D hg hq
  have rem (A : Assn I Γ) : Supports (↑D : Set 𝔸) (removal A γ) :=
    Machine.supports_exhaleT (((A.wk (A := .unit)).supp_fam γ).trans hg)
  have add (A : Assn I Γ) : Supports (↑D : Set 𝔸) (addition A γ) :=
    Machine.supports_inhaleT ((((selected A).wk (A := .unit)).supp_fam γ).trans hg)
  let endReset := (removal Q γ).bind fun _ => addition Q γ
  have se : Supports (↑D : Set 𝔸) endReset := seq_support (rem Q) (add Q)
  refine ⟨Unit, inferInstance, (removal P γ).bind fun _ => (addition P γ).bind fun _ => endReset,
    endReset, fun _ => r.den γ, ?_, ?_, seq_support (rem P) (seq_support (add P) se), se,
    fun π hπ _ => ((r.supports_den γ).mono (Finset.coe_subset.mpr hg)) π hπ, ?_⟩
  · simp only [den_reset, endReset, removal, addition, Tree.thrF_bind, Tree.bind_assoc]
  · simp only [den_reset, endReset, removal, addition, Tree.thrF_bind, Tree.bind_assoc]
  · intro safe _
    have dp := safeRet_exhale_det safe
    obtain ⟨_, p, w, hp, hj, _⟩ := safeRet_exhale_inv Heap.w1 dp safe
    exact reset_absorb (sub γ) (fun _ hy => hy.1) (hd γ) dp ⟨p, w, hp, trivial, join_comm hj⟩
      (alternative P Q γ sub (hd γ))
      ((((selected Q).wk (A := .unit)).supp_fam γ).trans hg)
      (((Q.wk (A := .unit)).supp_fam γ).trans hg)
      (((P.wk (A := .unit)).supp_fam γ).trans hg) (supp_state_sub hq)

-- Availability after new is only required on fresh arguments. At old
-- arguments the inhale may change, but must still entail the exhale.
theorem agree_fresh {A : sig.Ty} (P : Assn I (A :: .base .loc :: Γ))
    (hav : P.AvailNu) (hd : ∀ δ, ((P.wk (A := .unit)).fam δ).Determinate)
    (r : CTm T Γ k .reg) :
    AgreeAt (.new (.inhale A (refill A P) (.exhale .unit P.wk r.wk.wk.wk))) r R := by
  cases A <;> try exact agreeAt_newInhaleExhale Heap.w1 w2 r hav hd
  intro γ q _ D hg hq
  let fromName := fun (x : 𝔸) => ((γ, x) : (I).env (.base .loc :: Γ))
  let take := fun x => (selected P).fam (fromName x)
  let give := fun x => P.fam (fromName x)
  have fs (S : Assn I (.unit :: .base .loc :: Γ)) :
      FunSupports (↑D : Set 𝔸) (fun x => S.fam (fromName x)) := by
    intro π hπ x
    have eq : π • γ = γ := (supp_supports γ).mono (Finset.coe_subset.mpr hg) π hπ
    rw [Assn.fam_smul]
    change S.fam (π • γ, π • x) = S.fam (γ, π • x)
    rw [eq]
  let peak := fun x => ((I).inhale .unit (take x)).bind fun _ =>
    ((I).exhale .unit (give x)).bind fun _ => Tree.ret ()
  have support : FunSupports (↑D : Set 𝔸) peak := by
    intro π hπ x
    simp only [peak, Tree.smul_bind, Tree.smul_ret]
    rw [(I).smul_inhale π .unit, (I).smul_exhale π .unit]
    rw [show π • take x = take (π • x) from fs (selected P) π hπ x,
      show π • give x = give (π • x) from fs P π hπ x]
  have unitS : supp (𝔸 := 𝔸) () ⊆ D := supp_subset fun _ _ => rfl
  refine ⟨Unit, inferInstance, (I).new.bind peak, Tree.ret (), fun _ => r.den γ, ?_, ?_,
    supports_bind' (supports_new D) support, Machine.supports_ret_of_supp unitS,
    fun π hπ _ => (r.supports_den γ).mono (Finset.coe_subset.mpr hg) π hπ, ?_⟩
  · rw [den_new, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    unfold peak
    rw [den_inhale, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext u
    rw [den_lam_apply, den_exhale, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext v
    rw [den_lam_apply, CTm.den_wk, CTm.den_wk, CTm.den_wk, Tree.thrF_ret, Tree.ret_bind]
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · intro _ _
    exact Machine.agreeNom_new_inhale_exhale Heap.w1 w2
      (𝓟 := take) (𝓠 := fun x _ => give x) (fun _ _ _ hp => ⟨(), hp.1⟩)
      (fun x u => hd (fromName x, u)) (fs (selected P)) (fun π hπ p => fs P π hπ p.1)
      (supp_state_sub hq) unitS (fun x hx _ w _ hw => availableNu hav γ w x (fun h => hx (hg h)) hw)

end SSA.HavocResponse.Proofs
