module

public import Silmaril.SSA.ConcurrentSyntax.Defs
import Silmaril.Proofs.SSA.ConcurrentSyntax.Erasure

/-!
# S8 and S12. Typed paths and contextual ghost cancellation

Extends Neel Krishnaswami's *ssa-v2*, `notes/concurrent/theorems.md` §6.1.
See `docs/projects/compilers/ssa-concurrent-syntax.md` for scope and attribution.
-/

public section

namespace SSA.ConcurrentSyntax.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}

variable {μ : Mode} {Q : CAssn T Γ} {r s : CTm T Γ l .reg} {ε : 𝓔.E Γ}

private theorem fml_id (H : FmlIn T Γ) : H.subst (Subst.id Γ) = H := by
  refine FmlIn.ext' (fun γ => ?_) rfl
  show H.at (I.substEnv (Subst.id Γ) γ) = H.at γ
  rw [I.substEnv_id]

theorem subst_id (t : CTm T Γ l P) : t.subst (Subst.id Γ) = t := by
  induction t <;> simp_all [CTm.subst, Subst.lift_id, Tm.subst_id, Assn.substS_id, fml_id]

private theorem wk_subst₁ {A : S.Ty} (v : Tm S .pure Γ A) (u : CTm T Γ l .reg) :
    u.wk.subst₁ v = u := by
  rw [CTm.wk_eq_subst, CTm.subst₁, CTm.subst_subst, SubstAlg.ofRen_wk, SubstAlg.wk_comp_cons, subst_id]

private theorem cancel_one (hF : 𝓔.LeEnv) (h : Cancel Q r s)
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L r Q ε)) :
    CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L s Q ε) ∧
    CDerOn Sg 𝓔 Ax CRule.NoRoInv (.eqReg false L r s Q) := by
  have hS := CRule.noRoInv_of_isGen
  have hi := CRule.not_noRoInv
  have he : ¬ CRule.NoRoInv .eqEffectReg := fun a => a.2.1 rfl
  have he' : ¬ CRule.NoRoInv .eqEffectLab := fun a => a.2.2 rfl
  have hc : CRule.NoRoInv .law := by unfold CRule.NoRoInv; decide
  have hu : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg .part L r Q ε) :=
    hr.toMode_reg (hS _ rfl) (fun e => nomatch e)
  cases h with
  | fresh => exact ⟨hr.new_discard hS hi he he', hu.newDiscard_left hS hi he he' hc⟩
  | observe v _ hf hq =>
    have h' := hr.observe_beta hS hi he he' v hq
    have g := hu.observeLaw_left (b := false) hS hi he he' hc v hf hq
    rw [wk_subst₁] at h' g
    exact ⟨h', g⟩
  | balanced _ ha hd =>
    exact ⟨hr.inhale_exhale hF hS hi he he' ha, hu.inhaleExhale_left hF hS hi he he' hc ha hd⟩
  | freshBalanced _ ha hd =>
    exact ⟨hr.new_inhale_exhale hF hS hi he he' ha, hu.newInhaleExhale_left hF hS hi he he' hc ha hd⟩

theorem cancel_chain (hF : 𝓔.LeEnv) (h : Relation.ReflTransGen (Cancel Q) r s)
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L r Q ε)) :
    CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L s Q ε) ∧
    CDerOn Sg 𝓔 Ax CRule.NoRoInv (.eqReg false L r s Q) := by
  induction h with
  | refl =>
    refine ⟨hr, .reflReg (ε := ε) (by unfold CRule.NoRoInv; decide) ?_⟩
    exact hr.toMode_reg (CRule.noRoInv_of_isGen _ rfl) (fun e => nomatch e)
  | tail _ h ih =>
    obtain ⟨hs, he⟩ := cancel_one hF h ih.1
    exact ⟨hs, .transReg (by unfold CRule.NoRoInv; decide) ih.2 he⟩

private theorem cancel_erases (h : Cancel Q r s) {u : Reg S Γ l} (e : s.erase = some u) :
    r.erase = some u := by
  cases h <;> simp only [CTm.erase_new_eq_some_iff, CTm.erase_observe_eq_some_iff,
    CTm.erase_inhale_eq_some_iff, CTm.erase_exhale_eq_some_iff]
  all_goals repeat' apply erase_wk
  all_goals exact e

theorem cancel_erasure (h : Relation.ReflTransGen (Cancel Q) r s)
    {u : Reg S Γ l} (e : s.erase = some u) : r.erase = some u := by
  induction h with
  | refl => exact e
  | tail _ h ih => exact ih (cancel_erases h e)

theorem erase_prefix (hF : 𝓔.LeEnv) {u : Reg S Γ l}
    (h : Relation.ReflTransGen (Cancel Q) r (u.emb T))
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L r Q ε)) :
    r.erase = some u ∧ CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L (u.emb T) Q ε) ∧
      CDerOn Sg 𝓔 Ax CRule.NoRoInv (.eqReg false L r (u.emb T) Q) :=
  ⟨cancel_erasure h (CTm.erase_emb _), cancel_chain hF h hr⟩

variable {G : Goal T Γ P} {x y z : CTm T Γ l P} {b : Bool}

private theorem goal_refl (h : G.typed Sg 𝓔 Ax L x) : CEq Sg 𝓔 Ax b (G.equation L x x) := by
  cases G with
  | reg => obtain ⟨_, h⟩ := h; exact .reflReg h
  | lab => exact .reflLab h

private theorem goal_symm (h : CEq Sg 𝓔 Ax b (G.equation L x y)) :
    CEq Sg 𝓔 Ax b (G.equation L y x) := by
  cases G with
  | reg => exact .symmReg h
  | lab => exact .symmLab h

private theorem goal_trans (h : CEq Sg 𝓔 Ax b (G.equation L x y))
    (g : CEq Sg 𝓔 Ax b (G.equation L y z)) : CEq Sg 𝓔 Ax b (G.equation L x z) := by
  cases G with
  | reg => exact .transReg h g
  | lab => exact .transLab h g

private theorem real_eq {t u : LTm S Γ l P} (h : RealStep t u)
    (ht : G.typed Sg 𝓔 Ax L (t.emb T)) (hu : G.typed Sg 𝓔 Ax L (u.emb T)) :
    CEq Sg 𝓔 Ax b (G.equation L (t.emb T) (u.emb T)) := by
  cases h with
  | ax h =>
    cases G with
    | reg => exact h.cder_reg ht.choose_spec hu.choose_spec
    | lab => exact h.cder_lab ht hu
  | value r h =>
    cases G
    exact h.cder_subst₁ r ht.choose_spec hu.choose_spec

theorem typed_path {t u : Vertex Sg 𝓔 Ax L G}
    (h : Relation.EqvGen (fun x y : Vertex Sg 𝓔 Ax L G => RealStep x.val y.val) t u) :
    CEq Sg 𝓔 Ax b (G.equation L (t.val.emb T) (u.val.emb T)) := by
  induction h with
  | rel x y h => exact real_eq h x.property y.property
  | refl x => exact goal_refl x.property
  | symm _ _ _ ih => exact goal_symm ih
  | trans _ _ _ _ _ ih ig => exact goal_trans ih ig

private theorem plug_erase (C : CCtx T Δ k Γ l P) {r s : CTm T Δ k .reg}
    (h : ∀ u, s.erase = some u → r.erase = some u) {u : LTm S Γ l P}
    (e : (C.plug s).erase = some u) : (C.plug r).erase = some u := by
  induction C <;>
    simp only [CCtx.plug, CTm.erase, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      reduceCtorEq] at e ⊢
  case hole => exact h _ e
  all_goals
    rename_i ih
    obtain ⟨v, ev, rest⟩ := e
    first
    | exact ⟨v, ih ev, rest⟩
    | obtain ⟨w, ew, endEq⟩ := rest
      exact ⟨v, ev, w, ih ew, endEq⟩

private theorem ghost_one (hF : 𝓔.LeEnv) (hs : CLaw.SubstClosed 𝓔 Ax)
    (h : GhostStep Sg 𝓔 Ax L G x y) :
    (∀ u, y.erase = some u → x.erase = some u) ∧ CEq Sg 𝓔 Ax false (G.equation L x y) := by
  cases h with
  | under C hc ht path =>
    refine ⟨fun _ => plug_erase C (fun _ => cancel_erasure path), ?_⟩
    have he := hc.cong_cDer hs (cancel_chain hF path ht).2.toCDer
    cases G <;> exact he

theorem erase_contexts (hF : 𝓔.LeEnv) (hs : CLaw.SubstClosed 𝓔 Ax) {u : LTm S Γ l P}
    (hx : G.typed Sg 𝓔 Ax L x)
    (path : Relation.ReflTransGen (GhostStep Sg 𝓔 Ax L G) x (u.emb T)) :
    x.erase = some u ∧ CEq Sg 𝓔 Ax false (G.equation L x (u.emb T)) := by
  have go {y} (h : Relation.ReflTransGen (GhostStep Sg 𝓔 Ax L G) x y) :
      (∀ v, y.erase = some v → x.erase = some v) ∧ CEq Sg 𝓔 Ax false (G.equation L x y) := by
    induction h with
    | refl => exact ⟨fun _ e => e, goal_refl hx⟩
    | tail _ step ih =>
      obtain ⟨g, he⟩ := ghost_one hF hs step
      exact ⟨fun _ e => ih.1 _ (g _ e), goal_trans ih.2 he⟩
  exact ⟨(go path).1 u (CTm.erase_emb _), (go path).2⟩

end SSA.ConcurrentSyntax.Proofs
