module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Unroll
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Run.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Thms

/-! # Typed finite histories of raw LetIter runs under choice primitives -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Unroll

open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Isotope.Semantics (encodeValue BoundEnv)
open Silmaril.Elgot.ITree
open Silmaril.Semantics.NondeterministicTrace
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice ChoiceTotal choiceModel)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom RTree TObs obs choicePrimitive Agree encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {α Φ : Type} [HasTy Φ (Ty α)]

local notation "RV" => _root_.Silmaril.Isotope.Value (RAtom α Φ)
local notation "RE" => Event Φ (RAtom α Φ)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

/-- The raw trace recording a typed history. -/
def toTrace (A : Ty α) (r : Except (CCall α Φ) (CVal α Φ A)) : List (CEvent α Φ) → Trace RE RV
  | [] => match r with
    | .ok v => .result (encodeValue _ A v)
    | .error c => .request (Event.call c.generator (encodeValue _ _ c.argument))
  | ev :: l => .exchange (Event.call ev.generator (encodeValue _ _ ev.argument))
      (encodeValue _ _ ev.reply) (toTrace A r l)

theorem hasTrace_of_tobs {A : Ty α} {t : RTree α Φ} {o : Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)}
    (h : TObs A t o) : HasTrace t (toTrace A o.1 o.2.toList) := by
  induction h with
  | ret v ht =>
    subst ht
    exact out_ret _
  | pend f a k ht =>
    subst ht
    exact ⟨k, out_vis _ _⟩
  | step f a k y ht _ ih =>
    subst ht
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
    exact ⟨k, out_vis _ _, ih⟩

theorem tobs_of_hasTrace {A : Ty α} (r : Except (CCall α Φ) (CVal α Φ A)) :
    ∀ (l : List (CEvent α Φ)) (t : RTree α Φ), HasTrace t (toTrace A r l) → TObs A t (r, FreeMonoid.ofList l)
  | [], t, h => by
    cases r with
    | ok v => exact TObs.ret v (eq_ret_of_out (Part.eq_some_iff.mp h))
    | error c =>
      obtain ⟨k, hk⟩ := h
      exact TObs.pend c.generator c.argument k (eq_vis_of_out (Part.eq_some_iff.mp hk))
  | ev :: l, t, h => by
    obtain ⟨k, hk, ht⟩ := h
    have := TObs.step ev.generator ev.argument k ev.reply (eq_vis_of_out (Part.eq_some_iff.mp hk))
      (tobs_of_hasTrace r l _ ht)
    rwa [FreeMonoid.ofList_cons]

theorem mem_obs_iff {A : Ty α} (t : RTree α Φ) (o : Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)) :
    o ∈ obs A t ↔ HasTrace t (toTrace A o.1 o.2.toList) := by
  refine ⟨hasTrace_of_tobs, fun h => ?_⟩
  have := tobs_of_hasTrace o.1 o.2.toList t h
  rwa [FreeMonoid.ofList_toList] at this

theorem unroll_mapReturn {E : Type → Type} {X Y Z : Type} (f : X → Tree E (Y ⊕ X)) (k : Y → Tree E Z) :
    ∀ n x, unroll (Silmaril.Elgot.mapReturn f k) n x = unroll f n x >>= k
  | 0, _ => (diverge_bind k).symm
  | n + 1, x => by
    change (f x >>= Sum.elim (fun b => k b >>= pure ∘ Sum.inl) (pure ∘ Sum.inr)) >>=
        Sum.elim pure (unroll (Silmaril.Elgot.mapReturn f k) n) = (f x >>= Sum.elim pure (unroll f n)) >>= k
    rw [bind_assoc, bind_assoc]
    congr 1
    funext y
    cases y with
    | inl b => simp only [Sum.elim_inl, bind_assoc, Function.comp_apply, pure_bind, bind_pure]
    | inr x' => simp only [Sum.elim_inr, Function.comp_apply, pure_bind, unroll_mapReturn f k n x']

theorem hasTrace_iterate_bind_iff {E : Type → Type} {X Y Z : Type} (f : X → Tree E (Y ⊕ X))
    (k : Y → Tree E Z) (x : X) (p : Trace E Z) :
    HasTrace (iterate f x >>= k) p ↔ ∃ n, HasTrace (unroll f n x >>= k) p := by
  have h : iterate f x >>= k = iterate (Silmaril.Elgot.mapReturn f k) x :=
    congrFun (iterate_naturality f k) x
  rw [h, hasTrace_iterate_iff]
  simp only [unroll_mapReturn]

theorem not_tobs_diverge {A : Ty α} (o : Except (CCall α Φ) (CVal α Φ A) × FreeMonoid (CEvent α Φ)) :
    ¬ TObs A (diverge : RTree α Φ) o := by
  intro h
  have := hasTrace_of_tobs h
  cases o with
  | mk r w =>
    cases hw : w.toList with
    | nil =>
      rw [hw] at this
      cases r with
      | ok v => simp [toTrace] at this
      | error c => simp [toTrace] at this
    | cons ev l =>
      rw [hw] at this
      simp [toTrace] at this

theorem mem_iter_bind_iff {W T X B C : Type} [Monoid W] (G : X → Tagged W T (B ⊕ X)) (x : X)
    (g : B → Tagged W T C) (o : Except T C × W) :
    o ∈ (Silmaril.Elgot.iter G x >>= g).outcomes ↔ ∃ n, o ∈ (unrollT G n x >>= g).outcomes := by
  obtain ⟨r, w⟩ := o
  simp only [Tagged.mem_bind, outcomes_iter_iff]
  constructor
  · rintro (⟨t, rfl, n, hn⟩ | ⟨a, u, v, ⟨n, hn⟩, hv, rfl⟩)
    · exact ⟨n, Or.inl ⟨t, rfl, hn⟩⟩
    · exact ⟨n, Or.inr ⟨a, u, v, hn, hv, rfl⟩⟩
  · rintro ⟨n, ⟨t, rfl, hn⟩ | ⟨a, u, v, hn, hv, rfl⟩⟩
    · exact Or.inl ⟨t, rfl, n, hn⟩
    · exact Or.inr ⟨a, u, v, ⟨n, hn⟩, hv, rfl⟩

/-- Typed body agreement, in continuation-passing form. -/
def BodyAgree {A B : Ty α} (F : RV → Tree RE (RV ⊕ RV))
    (G : CVal α Φ A → CObs α Φ (CVal α Φ B ⊕ CVal α Φ A)) : Prop :=
  ∀ (x : CVal α Φ A) (C : Ty α) (k : RV ⊕ RV → RT)
    (g : CVal α Φ B ⊕ CVal α Φ A → CObs α Φ (CVal α Φ C)),
    (∀ y, obs C (k (Sum.map (encodeValue _ B) (encodeValue _ A) y)) = (g y).outcomes) →
    obs C ((F (encodeValue _ A x) >>= k : RT)) = (G x >>= g).outcomes

theorem obs_unroll_cps {A B C : Ty α} {F : RV → Tree RE (RV ⊕ RV)}
    {G : CVal α Φ A → CObs α Φ (CVal α Φ B ⊕ CVal α Φ A)} (hF : BodyAgree F G) :
    ∀ (n : Nat) (x : CVal α Φ A) (k : RV → RT) (g : CVal α Φ B → CObs α Φ (CVal α Φ C)),
      (∀ v, obs C (k (encodeValue _ B v)) = (g v).outcomes) →
      obs C ((unroll F n (encodeValue _ A x) >>= k : RT)) = (unrollT G n x >>= g).outcomes
  | 0, x, k, g, _ => by
    ext ⟨r, w⟩
    constructor
    · intro h
      have h' : TObs C (diverge : RT) (r, w) := by
        have e : (unroll F 0 (encodeValue _ A x) >>= k) = (diverge : RT) := diverge_bind k
        rw [← e]
        exact h
      exact (not_tobs_diverge _ h').elim
    · intro h
      rw [Tagged.mem_bind] at h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h, _⟩ <;> exact h.elim
  | n + 1, x, k, g, hk => by
    change obs C (((F (encodeValue _ A x) >>= Sum.elim pure (unroll F n)) >>= k : RT)) =
      ((G x >>= Sum.elim pure (unrollT G n)) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    refine hF x C _ _ (fun y => ?_)
    cases y with
    | inl b =>
      simp only [Sum.map_inl, Sum.elim_inl, pure_bind]
      exact hk b
    | inr a =>
      simp only [Sum.map_inr, Sum.elim_inr]
      exact obs_unroll_cps hF n a k g hk

/-- **Loops.** Raw weak iteration of an agreeing body, bound to an agreeing
continuation, has the histories of the typed Elgot iteration. -/
theorem obs_iterate_cps {A B C : Ty α} {F : RV → Tree RE (RV ⊕ RV)}
    {G : CVal α Φ A → CObs α Φ (CVal α Φ B ⊕ CVal α Φ A)} (hF : BodyAgree F G)
    (x : CVal α Φ A) (k : RV → RT) (g : CVal α Φ B → CObs α Φ (CVal α Φ C))
    (hk : ∀ v, obs C (k (encodeValue _ B v)) = (g v).outcomes) :
    obs C ((iterate F (encodeValue _ A x) >>= k : RT)) = (Silmaril.Elgot.iter G x >>= g).outcomes := by
  ext o
  rw [mem_obs_iff, hasTrace_iterate_bind_iff, mem_iter_bind_iff]
  refine exists_congr fun n => ?_
  rw [← mem_obs_iff, obs_unroll_cps hF n x k g hk]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Unroll

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Isotope.Semantics (encodeValue BoundEnv)
open Silmaril.Elgot.ITree (Tree iterate)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs Choice ChoiceTotal choiceModel)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom RTree obs choicePrimitive Agree encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {ch : Choice α Φ}

set_option backward.isDefEq.respectTransparency false

local notation "RV" => _root_.Silmaril.Isotope.Value (RAtom α Φ)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

omit [HasTy Φ (Ty α)] in
theorem agree_snoc_iter {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {env : Env (RAtom α Φ)}
    {ρ : BoundEnv (CVal α Φ) β} (h : Agree env ρ) (v : CVal α Φ A) :
    Agree (β := β.snoc A) (extend env (encodeValue _ A v)) (ρ.snoc v) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact h i

omit [HasTy Φ (Ty α)] in
theorem agree_encEnv_iter {n : Nat} {β : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Φ) β) :
    Agree (encEnv ρ) ρ :=
  fun i => by simp [encEnv, i.isLt]

/-- **Whole LetIter runs, in continuation-passing form.** -/
theorem irun_cps_proof (htot : ChoiceTotal pe ch) : {n : Nat} → {β : BoundCtx (Ty α) n} → {t : ITm Empty Φ n} →
    {A : Ty α} → (d : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β t A) → (env : Env (RAtom α Φ)) →
    (ρ : BoundEnv (CVal α Φ) β) → Agree env ρ → {B : Ty α} → (k : RV → RT) →
    (g : CVal α Φ A → CObs α Φ (CVal α Φ B)) → (∀ v, obs B (k (encodeValue _ A v)) = (g v).outcomes) →
    obs B ((runTm (choicePrimitive pe ch) env t >>= k : RT)) =
      (irun (choiceModel pe ch) d ρ >>= g).outcomes
  | _, _, _, _, .fv (x := x) _, _, _, _, _, _, _, _ => nomatch x
  | _, _, _, _, .bv (ι := i), env, ρ, h, _, k, g, hk => by
    change obs _ (((pure (env i.val) : RT) >>= k : RT)) = (pure (ρ i) >>= g).outcomes
    rw [pure_bind, pure_bind, h i]
    exact hk _
  | _, _, _, _, .op (f := f) ha, env, ρ, h, _, k, g, hk => by
    change obs _ (((runTm (choicePrimitive pe ch) env _ >>= choicePrimitive pe ch f : RT) >>= k : RT)) =
      ((irun (choiceModel pe ch) ha ρ >>= (choiceModel pe ch).eval f) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    refine irun_cps_proof htot ha env ρ h _ _ (fun a => ?_)
    by_cases hf : IsPure pe f
    · exact LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs_prim_pure_bind htot hf a k g hk
    · exact LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs_prim_effectful_bind hf a k g hk
  | _, _, _, _, .let₁ ha hb, env, ρ, h, _, k, g, hk => by
    change obs _ (((runTm (choicePrimitive pe ch) env _ >>= fun v =>
        runTm (choicePrimitive pe ch) (extend env v) _ : RT) >>= k : RT)) =
      ((irun (choiceModel pe ch) ha ρ >>= fun a => irun (choiceModel pe ch) hb (ρ.snoc a)) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    exact irun_cps_proof htot ha env ρ h _ _ (fun a =>
      irun_cps_proof htot hb _ _ (agree_snoc_iter h a) k g hk)
  | _, _, _, _, .unit, env, ρ, h, _, k, g, hk => by
    change obs _ (((pure .unit : RT) >>= k : RT)) = (pure PUnit.unit >>= g).outcomes
    rw [pure_bind, pure_bind]
    exact hk _
  | _, _, _, _, .pair ha hb, env, ρ, h, _, k, g, hk => by
    change obs _ (((runTm (choicePrimitive pe ch) env _ >>= fun x =>
        runTm (choicePrimitive pe ch) env _ >>= fun y => pure (.pair x y) : RT) >>= k : RT)) =
      ((irun (choiceModel pe ch) ha ρ >>= fun a => irun (choiceModel pe ch) hb ρ >>= fun b =>
        pure (a, b)) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    refine irun_cps_proof htot ha env ρ h _ _ (fun a => ?_)
    simp only [bind_assoc, pure_bind]
    exact irun_cps_proof htot hb env ρ h _ _ (fun b => hk (a, b))
  | _, _, _, _, .let₂ ha hc, env, ρ, h, _, k, g, hk => by
    simp only [runTm, irun, LetIter.LocallyNameless.Derivation.denote, bind_assoc]
    exact irun_cps_proof htot ha env ρ h _ _ (fun ab =>
      irun_cps_proof htot hc _ _ (agree_snoc_iter (agree_snoc_iter h ab.1) ab.2) k g hk)
  | _, _, _, _, .inl ha, env, ρ, h, _, k, g, hk => by
    change obs _ (((runTm (choicePrimitive pe ch) env _ >>= fun v => pure (.inl v) : RT) >>= k : RT)) =
      ((irun (choiceModel pe ch) ha ρ >>= fun a => pure (Sum.inl a)) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    refine irun_cps_proof htot ha env ρ h _ _ (fun a => ?_)
    simp only [pure_bind]
    exact hk (Sum.inl a)
  | _, _, _, _, .inr hb, env, ρ, h, _, k, g, hk => by
    change obs _ (((runTm (choicePrimitive pe ch) env _ >>= fun v => pure (.inr v) : RT) >>= k : RT)) =
      ((irun (choiceModel pe ch) hb ρ >>= fun b => pure (Sum.inr b)) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    refine irun_cps_proof htot hb env ρ h _ _ (fun b => ?_)
    simp only [pure_bind]
    exact hk (Sum.inr b)
  | _, _, _, _, .case he hl hr, env, ρ, h, _, k, g, hk => by
    simp only [runTm, irun, LetIter.LocallyNameless.Derivation.denote, bind_assoc]
    refine irun_cps_proof htot he env ρ h _ _ (fun e => ?_)
    rcases e with a | b
    · exact irun_cps_proof htot hl _ _ (agree_snoc_iter h a) k g hk
    · exact irun_cps_proof htot hr _ _ (agree_snoc_iter h b) k g hk
  | _, _, _, _, .abort ha, env, ρ, h, _, k, g, hk => by
    change obs _ (((runTm (choicePrimitive pe ch) env _ >>= fun _ =>
        Silmaril.Elgot.ITree.diverge : RT) >>= k : RT)) =
      ((irun (choiceModel pe ch) ha ρ >>= fun z => PEmpty.elim z) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    exact irun_cps_proof htot ha env ρ h _ _ (fun z => z.elim)
  | _, _, _, _, .iter (A := A') (B := B') ha hb, env, ρ, h, _, k, g, hk => by
    change obs _ (((runTm (choicePrimitive pe ch) env _ >>=
        iterate (fun s => runTm (choicePrimitive pe ch) (extend env s) _ >>= loopResult) : RT) >>= k : RT)) =
      ((irun (choiceModel pe ch) ha ρ >>= Silmaril.Elgot.iter (fun a =>
        irun (choiceModel pe ch) hb (ρ.snoc a) >>= fun s => pure s)) >>= g).outcomes
    rw [bind_assoc, bind_assoc]
    refine irun_cps_proof htot ha env ρ h _ _ (fun x => ?_)
    refine Unroll.obs_iterate_cps ?_ x k g hk
    intro x C k' g' hk'
    rw [bind_assoc, bind_assoc]
    refine irun_cps_proof htot hb _ _ (agree_snoc_iter h x) _ _ (fun v => ?_)
    rcases v with b | a
    · change obs C (((pure (Sum.inl (encodeValue _ B' b)) : Tree (Event Φ (RAtom α Φ)) (RV ⊕ RV)) >>= k' : RT)) =
        ((pure (Sum.inl b) : CObs α Φ (CVal α Φ B' ⊕ CVal α Φ A')) >>= g').outcomes
      rw [pure_bind, pure_bind]
      exact hk' (.inl b)
    · change obs C (((pure (Sum.inr (encodeValue _ A' a)) : Tree (Event Φ (RAtom α Φ)) (RV ⊕ RV)) >>= k' : RT)) =
        ((pure (Sum.inr a) : CObs α Φ (CVal α Φ B' ⊕ CVal α Φ A')) >>= g').outcomes
      rw [pure_bind, pure_bind]
      exact hk' (.inr a)

/-- **Whole LetIter runs.** The raw run's typed histories at an encoded
environment are the typed run's outcomes. -/
theorem irun_obs_proof (htot : ChoiceTotal pe ch) {n : Nat} {β : BoundCtx (Ty α) n} {t : ITm Empty Φ n}
    {A : Ty α} (d : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β t A) (ρ : BoundEnv (CVal α Φ) β) :
    obs A (runTm (choicePrimitive pe ch) (encEnv ρ) t) = (irun (choiceModel pe ch) d ρ).outcomes := by
  have h := irun_cps_proof htot d (encEnv ρ) ρ (agree_encEnv_iter ρ) pure pure (fun v => by
    ext o
    change LetCase.Structural.Finite.Stop.PureAtom.RawChoice.TObs _ _ o ↔ _
    rw [LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs_pure_iff]
    rfl)
  rwa [bind_pure, bind_pure] at h

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
