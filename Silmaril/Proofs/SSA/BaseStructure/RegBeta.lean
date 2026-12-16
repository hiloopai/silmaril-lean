module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Rules
import Silmaril.Proofs.SSA.BaseStructure.Generation
import Silmaril.Proofs.SSA.BaseStructure.Inv
import Silmaril.Proofs.SSA.BaseStructure.Cut
import Silmaril.Proofs.SSA.BaseStructure.Term
import Silmaril.Proofs.SSA.BaseStructure.Model
import Silmaril.Proofs.SSA.BaseStructure.Scope
import Silmaril.Proofs.SSA.BaseStructure.Value
import Silmaril.Proofs.SSA.BaseStructure.Weak

/-!
# Region β contractions

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-- All the structural hypotheses are simultaneously realized on heap effects. -/
theorem heap_structural (N : Type) [DecidableEq N] [Infinite N] :
    Nonempty (Structural (HeapTypicality.effects N)) :=
  ⟨⟨heapSubst N, heap_order N, heap_frame N, heap_then N, heap_represents N,
    fun _ a b => Fx.both_le_left a b, fun _ a b => Fx.both_le_right a b⟩⟩

theorem heap_arrowBounds (N : Type) [DecidableEq N] [Infinite N] :
    ArrowBounds (HeapTypicality.effects N) :=
  ⟨fun _ _ => rfl, fun _ a => ⟨a, Fx.le_refl a, Fx.le_refl a⟩⟩

theorem regular_gen (s : Structural 𝓔) {j : Judg I 𝓔} (h : On Sg 𝓔 Regular j) :
    Gen Sg Regular (On Sg 𝓔 Regular) j :=
  (regular_iff_gen s.values s.order s.frame s.sequencing s.represents).mp h

theorem regular_insert {j : Judg I 𝓔} (h : On Sg 𝓔 Regular j) (ht : IsTyping j) :
    On Sg 𝓔 NoReplace j :=
  typing_noReplace (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) h ht

theorem regular_scoped {j : Judg I 𝓔} (h : On Sg 𝓔 Regular j) :
    AtStoup Sg True j :=
  on_scoped (fun h => h.1 rfl) h

theorem map_cons (g : EffectSubst 𝓔) {Δ : Ctx S} {A : S.Ty}
    (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    g.map (σ.cons v) (𝓔.wk ε) = g.map σ ε := by
  rw [← g.of_wk, g.map_comp, Subst.wk_comp_cons]

theorem subst₁_wk {l : S.LTy} {A B : S.Ty} (r : RTm I (A :: Γ) l .reg)
    (v : Tm S .pure Γ A) :
    (r.ren (Ren.wk (A := B)).lift).subst₁ (v.ren Ren.wk) = (r.subst₁ v).wk := by
  rw [wk_eq_subst (r.subst₁ v), subst_subst₁, Subst.lift_ofRen, subst_ofRen, Tm.subst_ofRen]

theorem subst₂_wk {l : S.LTy} {A B C : S.Ty} (r : RTm I (B :: A :: Γ) l .reg)
    (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    (r.ren (Ren.wk (A := C)).lift.lift).subst₂ (v.ren Ren.wk) (w.ren Ren.wk) = (r.subst₂ v w).wk := by
  rw [wk_eq_subst (r.subst₂ v w), subst_subst₂, Subst.lift_ofRen, Subst.lift_ofRen,
    subst_ofRen, Tm.subst_ofRen, Tm.subst_ofRen]

variable {μ : Mode} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε : 𝓔.E Γ}

theorem regBeta_wk {r t : RTm I Γ l .reg} (h : RegBeta r t) (A : S.Ty) :
    RegBeta (r.wk (A := A)) t.wk := by
  cases h with
  | let_ => rw [← subst₁_wk]; exact .let_ _ _
  | prod => rw [← subst₂_wk]; exact .prod _ _ _
  | inl => rw [← subst₁_wk]; exact .inl _ _ _
  | inr => rw [← subst₁_wk]; exact .inr _ _ _
  | slet => rw [ssubst_wk]; exact .slet _ _

theorem beta_one (g : EffectSubst 𝓔) {A : S.Ty} {r : RTm I (A :: Γ) l .reg}
    {Q : Assn I (A :: Γ)} (v : Tm S .pure Γ A) (hp : P.Entails (Q.subst v))
    (h : Der Sg 𝓔 (.reg μ L.wk r (P.wk.and Q) (𝓔.wk ε))) :
    Der Sg 𝓔 (.reg μ L (r.subst₁ v) P ε) := by
  have h' := der_single g h rfl v
  simp only [subst, ctx, LTyR.substS_wk_cons, LTyR.substS_id, map_cons, g.map_id] at h'
  refine .conseq h' (fun γ w hw => ?_)
  change w ∈ P.sat (I.substEnv (Subst.id Γ) γ) ∧
    w ∈ Q.sat (I.substEnv (Subst.id Γ) γ, I.val v γ)
  rw [I.substEnv_id]
  exact ⟨hw, hp γ hw⟩

theorem beta_two (g : EffectSubst 𝓔) {A B : S.Ty} {r : RTm I (B :: A :: Γ) l .reg}
    (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (h : Der Sg 𝓔 (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop (.pair v w))) (𝓔.wk (𝓔.wk ε)))) :
    Der Sg 𝓔 (.reg μ L (r.subst₂ v w) P ε) := by
  have h' := der_subst g h (((Subst.id Γ).cons v).cons w) (by
    intro δ
    change supp (𝔸 := 𝔸) (I.substEnv (((Subst.id Γ).cons v).cons w) δ) = supp δ
    rw [I.substEnv_cons, I.substEnv_cons, I.substEnv_id,
      supp_cons (I := I) (Γ := A :: Γ) (δ, I.val v δ) (I.val w δ), supp_cons_val v δ]
    exact Finset.union_eq_left.mpr (supp_val w δ))
  simp only [subst, ctx, LTyR.substS_wk_cons, LTyR.substS_id, map_cons, g.map_id] at h'
  refine .conseq h' (fun γ x hw => ?_)
  change x ∈ P.sat (I.substEnv (Subst.id Γ) γ) ∧
    I.val (.pair v w) (I.substEnv (Subst.id Γ) γ) = (I.val v γ, I.val w γ)
  rw [I.substEnv_id]
  exact ⟨hw, by simp only [Model.val]⟩

theorem regBeta_step (s : Structural 𝓔) {r t : RTm I Γ l .reg} (b : RegBeta r t)
    {c : Rule} (hc : c.isStr = false) (h : Step Sg 𝓔 (On Sg 𝓔 Regular) c (.reg μ L r P ε)) :
    Der Sg 𝓔 (.reg μ L t P ε) := by
  cases b with
  | let_ v r => exact beta_one s.values (Q := Assn.eqTop v) v (fun _ _ _ => rfl) (toDer (let_inv hc h))
  | prod v w r => exact beta_two s.values v w (toDer (letpair_inv hc h))
  | inl v r t =>
    obtain ⟨a, d, rfl, h₁, _⟩ := case_inv hc h
    refine .subEffectReg (beta_one s.values v ?_ (toDer h₁)) (s.left _ _ _)
    intro γ _ _
    change I.val (.inl v) γ = Sum.inl (I.val v γ)
    simp only [Model.val]
  | inr v r t =>
    obtain ⟨a, d, rfl, _, h₂⟩ := case_inv hc h
    refine .subEffectReg (beta_one s.values v ?_ (toDer h₂)) (s.right _ _ _)
    intro γ _ _
    change I.val (.inr v) γ = Sum.inr (I.val v γ)
    simp only [Model.val]
  | slet t r =>
    obtain ⟨M, ht, hr⟩ := sletReg_inv hc h
    exact ssubst_reg s.values s.frame s.sequencing s.represents (regular_scoped hr)
      (Mode.Below.refl _) (regular_insert ht trivial)

/-- S7 for let, product, both injections and region stoup-let, with the original effect. -/
theorem reg_beta (s : Structural 𝓔) {r t : RTm I Γ l .reg} (b : RegBeta r t)
    (h : On Sg 𝓔 Regular (.reg μ L r P ε)) : Der Sg 𝓔 (.reg μ L t P ε) := by
  have gen : GenReg Sg Regular (On Sg 𝓔 Regular) μ L r P ε := regular_gen s h
  clear h
  induction gen with
  | rule _ _ hc hs hm hl hp he =>
    exact .subEffectReg (.conseq (.narrowReg (toMode_reg (regBeta_step s b hc hs) hm) hl) hp) he
  | or _ _ hp ih₁ ih₂ => exact .conseq (.or (ih₁ b) (ih₂ b)) hp
  | ex _ hp ih => exact .conseq (.exReg (ih (regBeta_wk b _))) hp
  | bot hp => exact .conseq (.subEffectReg .bot (s.order.one_le _ _)) hp

/-- The second typing premise in the corresponding equations is redundant. -/
theorem reg_beta_eq (s : Structural 𝓔) {r t : RTm I Γ l .reg} (b : RegBeta r t)
    (h : On Sg 𝓔 Regular (.reg .part L r P ε)) : Der Sg 𝓔 (.eqReg L r t P) := by
  have ht := reg_beta s b h
  cases b with
  | let_ => exact .letBeta (toDer h) ht
  | prod => exact .prodBeta (toDer h) ht
  | inl => exact .sumBetaL (toDer h) ht
  | inr => exact .sumBetaR (toDer h) ht
  | slet => exact .stoupBetaReg (toDer h) ht

end SSA.BaseStructure.Proofs
