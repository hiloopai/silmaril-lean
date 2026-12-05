module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Run.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run
public import Silmaril.Raw.SSA.Isotope.Morphism.CaseSSA
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms

/-! # Proofs: the native region compiler runs as the original native region -/

public section

namespace Silmaril.Isotope.Morphism.SSAIter

open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Primitive term region splitTransfer Transfer BlockInput)
open Silmaril.Elgot.ITree (Tree diverge iterate)
open LambdaSSA.Region (packedExitValue)
open LambdaSSA.Acyclic.FlatLetCase (runTm loopResult underIter)
open LambdaSSA.Acyclic.FlatLetCase.Run (bindCongr runTm_underIter)
open LetIter.LocallyNameless renaming Tm → ITm

variable {F : Type → Type} {Φ α : Type} (instr : Primitive F Φ α)

namespace RunProofs

/-- **Range.** A scoped region's interaction tree only returns labels in
scope: post-composition only matters on in-scope transfers. -/
theorem region_bind_congr (r : LambdaSSA.Region Φ) : ∀ {labels vars : Nat}, r.Scoped labels vars →
    ∀ (env : Env α) {B : Type} (f g : Transfer α → Tree F B),
      (∀ out : Transfer α, out.1 < labels → f out = g out) →
      region instr env r >>= f = region instr env r >>= g := by
  induction r with
  | br label arg =>
    intro labels vars hs env B f g h
    simp only [region, bind_assoc, pure_bind]
    exact bindCongr fun v => h _ hs.1
  | let₁ value body ih =>
    intro labels vars hs env B f g h
    simp only [region, bind_assoc]
    exact bindCongr fun v => ih hs.2 _ f g h
  | let₂ value body ih =>
    intro labels vars hs env B f g h
    simp only [region, bind_assoc]
    exact bindCongr fun v => by
      cases v <;> first | exact ih hs.2 _ f g h | simp only [Silmaril.Elgot.ITree.diverge_bind]
  | case discr left right ihl ihr =>
    intro labels vars hs env B f g h
    simp only [region, bind_assoc]
    exact bindCongr fun v => by
      cases v
      all_goals first
        | exact ihl hs.2.1 _ f g h
        | exact ihr hs.2.2 _ f g h
        | simp only [Silmaril.Elgot.ITree.diverge_bind]
  | cfg entry count blocks ihe ihb =>
    intro labels vars hs env B f g h
    simp only [region, bind_assoc]
    let step := fun p : BlockInput α count =>
      region instr (extend env p.2) (blocks p.1) >>= fun out => pure (splitTransfer count out)
    have hstep : Silmaril.Elgot.mapReturn step f = Silmaril.Elgot.mapReturn step g := by
      funext q
      simp only [Silmaril.Elgot.mapReturn, step, bind_assoc, pure_bind]
      refine ihb q.1 (hs.2 q.1) _ _ _ fun out hout => ?_
      by_cases hc : out.1 < count
      · simp [splitTransfer, hc]
      · simp only [splitTransfer, hc, ↓reduceDIte, Sum.elim_inl]
        rw [h _ (by simp only; omega)]
    refine ihe hs.1 env _ _ fun out hout => ?_
    by_cases hc : out.1 < count
    · simp only [splitTransfer, hc, ↓reduceDIte, Sum.elim_inr]
      have hf := congrFun (Silmaril.Elgot.ITree.iterate_naturality step f) (⟨out.1, hc⟩, out.2)
      have hg := congrFun (Silmaril.Elgot.ITree.iterate_naturality step g) (⟨out.1, hc⟩, out.2)
      change iterate step _ >>= f = Silmaril.Elgot.iter _ _ at hf
      change iterate step _ >>= g = Silmaril.Elgot.iter _ _ at hg
      change iterate step _ >>= f = iterate step _ >>= g
      rw [hf, hg, hstep]
    · simp only [splitTransfer, hc, ↓reduceDIte, Sum.elim_inl, pure_bind]
      exact h _ (by simp only; omega)

theorem runTm_inject {n : Nat} (env : Env α) (a : ITm Empty Φ n) :
    ∀ {k : Nat} (i : Fin k), runTm instr env (inject i a) = runTm instr env a >>= fun v => pure (packedExitValue i.val v)
  | 0, i => i.elim0
  | k + 1, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · change runTm instr env (inject j a) >>= (fun v => pure (Silmaril.Isotope.Value.inr v)) = _
        rw [runTm_inject env a j, bind_assoc]
        simp only [pure_bind, Fin.val_succ, packedExitValue]

theorem inject_run {labels : Nat} : RunEmit instr (labels := labels) (fun i a => inject i a) packedExitValue :=
  fun env i a => runTm_inject instr env a i

theorem emitCFG_run {blocks exits : Nat} :
    RunEmit instr (emitCFG (Φ := Φ) (blocks := blocks) (exits := exits)) (cfgValue blocks) := by
  intro n env i a
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hem : emitCFG (blocks := blocks) (exits := exits) (Fin.castAdd exits j) a = .inr (inject j a) := by
      simp [emitCFG]
    beta_reduce
    rw [hem]
    change runTm instr env (inject j a) >>= (fun v => pure (Silmaril.Isotope.Value.inr v)) = _
    rw [runTm_inject, bind_assoc]
    simp [cfgValue]
  · have hem : emitCFG (blocks := blocks) (exits := exits) (Fin.natAdd blocks j) a = .inl (inject j a) := by
      simp [emitCFG]
    beta_reduce
    rw [hem]
    change runTm instr env (inject j a) >>= (fun v => pure (Silmaril.Isotope.Value.inl v)) = _
    rw [runTm_inject, bind_assoc]
    have hn : ¬ blocks + j.val < blocks := by omega
    simp [cfgValue, hn]

/-- Dispatching on the newest packed slot, `d` slots above the captured
context, runs the selected branch on its payload over the captured context. -/
theorem runTm_dispatch_bv {c : Nat} : ∀ {k : Nat} (d : Nat) (B : Fin k → ITm Empty Φ (c + 1))
    (i : Fin k) (w : Silmaril.Isotope.Value α) (env : Env α), env 0 = packedExitValue i.val w →
    runTm instr env (dispatch (.bv 0 : ITm Empty Φ (c + d + 1)) (fun i => underIter (d + 1) (B i))) =
      runTm instr (extend (fun j => env (j + d + 1)) w) (B i)
  | 0, _, _, i, _, _, _ => i.elim0
  | k + 1, d, B, i, w, env, henv => by
      revert henv
      refine Fin.cases (fun henv => ?_) (fun j henv => ?_) i
      · change pure (env 0) >>= _ = _
        rw [henv, pure_bind]
        simp only [Fin.val_zero, packedExitValue]
        change runTm instr (extend env w) (underIter (d + 1) (B 0)) = _
        rw [runTm_underIter]
        congr 1
        funext j
        cases j with
        | zero => rfl
        | succ j =>
          simp only [LambdaSSA.Semantics.extend_succ]
          rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by omega, LambdaSSA.Semantics.extend_succ]
          congr 1
          omega
      · change pure (env 0) >>= _ = _
        rw [henv, pure_bind]
        simp only [Fin.val_succ, packedExitValue]
        exact runTm_dispatch_bv (d + 1) (fun i => B i.succ) j w _ rfl

/-- The case tree of `dispatch`, after its scrutinee. -/
noncomputable def disp {c : Nat} : {k : Nat} → (Fin k → ITm Empty Φ (c + 1)) → Env α →
    Silmaril.Isotope.Value α → Tree F (Silmaril.Isotope.Value α)
  | 0, _, _, _ => diverge
  | _ + 1, bs, env, .inl v => runTm instr (extend env v) (bs 0)
  | _ + 1, bs, env, .inr v => runTm instr (extend env v) (dispatch (.bv 0) (fun i => (bs i.succ).underBinder))
  | _ + 1, _, _, _ => diverge

theorem runTm_dispatch {c : Nat} : ∀ {k : Nat} (x : ITm Empty Φ c) (bs : Fin k → ITm Empty Φ (c + 1)) (env : Env α),
    runTm instr env (dispatch x bs) = runTm instr env x >>= disp instr bs env
  | 0, x, bs, env => by
      change runTm instr env x >>= (fun _ => diverge) = _
      exact bindCongr fun v => rfl
  | k + 1, x, bs, env => by
      change runTm instr env x >>= _ = _
      exact bindCongr fun v => by cases v <;> rfl

theorem disp_packed {c : Nat} : ∀ {k : Nat} (bs : Fin k → ITm Empty Φ (c + 1)) (env : Env α) (i : Fin k)
    (w : Silmaril.Isotope.Value α), disp instr bs env (packedExitValue i.val w) = runTm instr (extend env w) (bs i)
  | 0, _, _, i, _ => i.elim0
  | k + 1, bs, env, i, w => by
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp only [Fin.val_succ, packedExitValue, disp]
        have := runTm_dispatch_bv instr (c := c) 0 (fun i => bs i.succ) j w (extend env (packedExitValue j.val w)) rfl
        refine this.trans ?_
        congr 1

theorem loopResult_cfg (blocks : Nat) (out : Transfer α) :
    (loopResult (F := F) (cfgValue blocks out.1 out.2)) =
      pure (Sum.map (fun o : Transfer α => packedExitValue o.1 o.2)
        (fun p : BlockInput α blocks => packedExitValue p.1.val p.2) (splitTransfer blocks out)) := by
  by_cases h : out.1 < blocks <;> simp [cfgValue, splitTransfer, h, loopResult]

/-- **One CFG binder.** The compiled dispatcher runs as the native CFG,
given that its entry and block code run as their native regions. -/
theorem runTm_encodeDispatch {c count : Nat} (e : ITm Empty Φ c) (B : Fin count → ITm Empty Φ (c + 1))
    (entry : LambdaSSA.Region Φ) (blocks : Fin count → LambdaSSA.Region Φ) (env : Env α)
    (he : runTm instr env e = region instr env entry >>= fun out => pure (cfgValue count out.1 out.2))
    (hb : ∀ (i : Fin count) (env' : Env α),
      runTm instr env' (B i) = region instr env' (blocks i) >>= fun out => pure (cfgValue count out.1 out.2)) :
    runTm instr env (encodeDispatch e B) =
      region instr env (.cfg entry count blocks) >>= fun out => pure (packedExitValue out.1 out.2) := by
  let X : ITm Empty Φ (c + 1) := dispatch (.bv 0) (fun i => (B i).underBinder)
  let packIn : BlockInput α count → Silmaril.Isotope.Value α := fun p => packedExitValue p.1.val p.2
  let packOut : Transfer α → Silmaril.Isotope.Value α := fun o => packedExitValue o.1 o.2
  let step := fun p : BlockInput α count =>
    region instr (extend env p.2) (blocks p.1) >>= fun out => pure (splitTransfer count out)
  have hX : ∀ s s', runTm instr (extend (extend env s) s') X.underBinder = runTm instr (extend env s') X := by
    intro s s'
    change runTm instr _ (underIter 1 X) = _
    rw [runTm_underIter]
    rfl
  have hD : ∀ p : BlockInput α count, runTm instr (extend env (packIn p)) X = runTm instr (extend env p.2) (B p.1) := by
    intro p
    exact runTm_dispatch_bv instr (c := c) 0 B p.1 p.2 (extend env (packIn p)) rfl
  have key : ∀ s p, iterate (fun s' => runTm instr (extend (extend env s) s') X.underBinder >>= loopResult)
      (packIn p) = iterate step p >>= fun b => pure (packOut b) := by
    intro s
    let G := fun s' => runTm instr (extend (extend env s) s') X.underBinder >>= loopResult
    let f := fun p => step p >>= fun b => pure (Sum.map packOut id b)
    have hG : ∀ p, G (packIn p) = step p >>= fun b => pure (Sum.map packOut packIn b) := by
      intro p
      change runTm instr _ X.underBinder >>= loopResult = _
      rw [hX, hD, hb, bind_assoc]
      change _ = (region instr (extend env p.2) (blocks p.1) >>= fun out => pure (splitTransfer count out)) >>= _
      rw [bind_assoc]
      exact bindCongr fun out => by rw [pure_bind, pure_bind, loopResult_cfg]
    have comm : (f >=> Silmaril.Elgot.liftPure (Sum.map id packIn)) = (Silmaril.Elgot.liftPure packIn >=> G) := by
      funext p
      change (f p >>= _) = pure (packIn p) >>= G
      rw [pure_bind, hG, bind_assoc]
      exact bindCongr fun b => by cases b <;> rw [pure_bind] <;> rfl
    have hu := Silmaril.Elgot.ITree.iterate_uniformity f G packIn comm
    have hn := Silmaril.Elgot.ITree.iterate_naturality step (Silmaril.Elgot.liftPure packOut)
    have hm : Silmaril.Elgot.mapReturn step (Silmaril.Elgot.liftPure packOut) = f := by
      funext p
      exact bindCongr fun b => by cases b <;> simp [Silmaril.Elgot.liftPure]
    intro p
    have e1 := congrFun hu p
    have e2 := congrFun hn p
    rw [hm] at e2
    change iterate G (packIn p) = _
    change iterate f p = pure (packIn p) >>= iterate G at e1
    change iterate step p >>= Silmaril.Elgot.liftPure packOut = iterate f p at e2
    rw [pure_bind] at e1
    rw [← e1, ← e2]
    rfl
  change runTm instr env e >>= _ = (region instr env entry >>= _) >>= _
  rw [he, bind_assoc, bind_assoc]
  refine bindCongr fun out => ?_
  rw [pure_bind]
  by_cases h : out.1 < count
  · simp only [cfgValue, h, ↓reduceIte, splitTransfer, ↓reduceDIte, Sum.elim_inr]
    change pure _ >>= _ = _
    rw [pure_bind]
    exact key _ (⟨out.1, h⟩, out.2)
  · simp [cfgValue, h, splitTransfer, runTm]

/-- **Every scoped native region.** The compiled program runs as the native
interaction semantics of the original region, with each transfer emitted. -/
theorem runTm_encodeRegionWith (r : LambdaSSA.Region Φ) : ∀ {labels n : Nat} (hs : r.Scoped labels n)
    {emit : {n : Nat} → Fin labels → ITm Empty Φ n → ITm Empty Φ n}
    {E : Nat → Silmaril.Isotope.Value α → Silmaril.Isotope.Value α}, RunEmit instr emit E →
    ∀ (env : Env α), runTm instr env (encodeRegionWith emit r hs) =
      region instr env r >>= fun out => pure (E out.1 out.2) := by
  have hx : ∀ {n : Nat} (env : Env α) (a : LambdaSSA.Tm Φ) (h : a.Scoped n),
      runTm instr env (encodeExpr a h) = term instr env a := fun env a h => by
    change runTm instr env (CaseIter.embed (CaseSSA.ofScoped a h)) = _
    rw [LambdaSSA.Acyclic.FlatLetCase.runTm_embed, CaseSSA.erase_ofScoped]
  induction r with
  | br label arg =>
    intro labels n hs emit E hemit env
    change runTm instr env (emit ⟨label, hs.1⟩ (encodeExpr arg hs.2)) = _
    rw [hemit, hx]
    simp only [region, bind_assoc, pure_bind]
  | let₁ value body ih =>
    intro labels n hs emit E hemit env
    change runTm instr env (encodeExpr value hs.1) >>= _ = _
    rw [hx]
    simp only [region, bind_assoc]
    exact bindCongr fun v => ih hs.2 hemit _
  | let₂ value body ih =>
    intro labels n hs emit E hemit env
    change runTm instr env (encodeExpr value hs.1) >>= _ = _
    rw [hx]
    simp only [region, bind_assoc]
    exact bindCongr fun v => by
      cases v <;> first | exact ih hs.2 hemit _ | exact (Silmaril.Elgot.ITree.diverge_bind _).symm
  | case discr left right ihl ihr =>
    intro labels n hs emit E hemit env
    change runTm instr env (encodeExpr discr hs.1) >>= _ = _
    rw [hx]
    simp only [region, bind_assoc]
    exact bindCongr fun v => by
      cases v
      all_goals first
        | exact ihl hs.2.1 hemit _
        | exact ihr hs.2.2 hemit _
        | exact (Silmaril.Elgot.ITree.diverge_bind _).symm
  | cfg entry count blocks ihe ihb =>
    intro labels n hs emit E hemit env
    change runTm instr env (dispatch (encodeDispatch _ _) (fun i => emit i (.bv 0))) = _
    rw [runTm_dispatch, runTm_encodeDispatch instr _ _ entry blocks env
      (ihe hs.1 (emitCFG_run instr) env) (fun i env' => ihb i (hs.2 i) (emitCFG_run instr) env'), bind_assoc]
    simp only [pure_bind]
    refine region_bind_congr instr (.cfg entry count blocks) hs env _ _ fun out h => ?_
    rw [disp_packed instr _ env ⟨out.1, h⟩, hemit]
    change pure (extend env out.2 0) >>= _ = _
    rw [pure_bind]
    rfl

section Observe

open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open SSA.FiniteSum (sumTy)

theorem region_obs_eq_of_regionValidity {α Φ ε : Type} [DecidableEq α] [HasTy Φ (Ty α)] [HasEff Φ ε]
    {pe : ε} {ch : Choice α Φ} {r r' : LambdaSSA.Region Φ} {labels n : Nat} {L : Fin labels → Ty α}
    {β : BoundCtx (Ty α) n} (htot : ChoiceTotal pe ch) (hs : r.Scoped labels n)
    (hs' : r'.Scoped labels n) (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L))
    (h : LambdaSSA.Acyclic.FlatLetCase.RepairedRegionValidity pe hr hr')
    (ρ : BoundEnv (CVal α Φ) β) :
    obs (sumTy L) ((region (choicePrimitive pe ch) (encEnv ρ) r >>= fun out =>
        pure (packedExitValue out.1 out.2) :
          Tree (LambdaSSA.Semantics.Interaction.Event Φ (RAtom α Φ)) (Silmaril.Isotope.Value (RAtom α Φ)))) =
      obs (sumTy L) ((region (choicePrimitive pe ch) (encEnv ρ) r' >>= fun out =>
        pure (packedExitValue out.1 out.2) :
          Tree (LambdaSSA.Semantics.Interaction.Event Φ (RAtom α Φ)) (Silmaril.Isotope.Value (RAtom α Φ)))) := by
  obtain ⟨da⟩ := encodeRegion_derivation hs hr
  obtain ⟨db⟩ := encodeRegion_derivation hs' hr'
  rw [← runTm_encodeRegionWith _ r hs (inject_run _), ← runTm_encodeRegionWith _ r' hs' (inject_run _)]
  exact LambdaSSA.Acyclic.FlatLetCase.obs_eq_of_valid htot
    ((encodeRegion_regionValidity_iff_valid pe hs hs' hr hr' da db).1 h) ρ

end Observe

end RunProofs

end Silmaril.Isotope.Morphism.SSAIter
