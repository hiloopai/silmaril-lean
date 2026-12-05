module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Defs
public import Silmaril.Semantics.ITree.Thms

/-! # Proofs: the compiled loop runs as the original flat graph -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Primitive term region splitTransfer)
open Silmaril.Elgot.ITree (Tree diverge iterate)
open LambdaSSA.Region (packedExitValue)
open Positional.Iter (inj)

variable {F : Type → Type} {Φ α : Type} (instr : Primitive F Φ α)

namespace Run

theorem bindCongr {A B : Type} {t : Tree F A} {f g : A → Tree F B} (h : ∀ a, f a = g a) :
    t >>= f = t >>= g := by
  rw [funext h]

theorem runTm_embed : ∀ {n : Nat} (env : Env α) (t : LetCase.LocallyNameless.Tm Empty Φ n),
    runTm instr env (Morphism.CaseIter.embed t) = term instr env (Morphism.CaseSSA.erase t)
  | _, _, .fv x => nomatch x
  | _, _, .bv _ => rfl
  | _, env, .op f a => by
      simp only [Morphism.CaseIter.embed, Morphism.CaseSSA.erase, runTm, term, runTm_embed env a]
  | _, env, .let₁ a b => by
      simp only [Morphism.CaseIter.embed, Morphism.CaseSSA.erase, runTm, term, runTm_embed env a]
      exact bindCongr fun v => runTm_embed _ b
  | _, _, .unit => rfl
  | _, env, .pair a b => by
      simp only [Morphism.CaseIter.embed, Morphism.CaseSSA.erase, runTm, term, runTm_embed env a,
        runTm_embed env b]
  | _, env, .let₂ a b => by
      simp only [Morphism.CaseIter.embed, Morphism.CaseSSA.erase, runTm, term, runTm_embed env a]
      exact bindCongr fun v => by cases v <;> first | rfl | exact runTm_embed _ b
  | _, env, .inl a => by
      simp only [Morphism.CaseIter.embed, Morphism.CaseSSA.erase, runTm, term, runTm_embed env a]
  | _, env, .inr a => by
      simp only [Morphism.CaseIter.embed, Morphism.CaseSSA.erase, runTm, term, runTm_embed env a]
  | _, env, .case e l r => by
      simp only [Morphism.CaseIter.embed, Morphism.CaseSSA.erase, runTm, term, runTm_embed env e]
      exact bindCongr fun v => by
        cases v <;> first | rfl | exact runTm_embed _ l | exact runTm_embed _ r
  | _, env, .abort a => by
      simp only [Morphism.CaseIter.embed, Morphism.CaseSSA.erase, runTm, term, runTm_embed env a]

theorem runTm_inj {n : Nat} (env : Env α) (t : LetIter.LocallyNameless.Tm Empty Φ n) :
    ∀ j : Nat, runTm instr env (inj j t) = runTm instr env t >>= fun v => pure (packedExitValue j v)
  | 0 => rfl
  | j + 1 => by
      simp only [inj, runTm, runTm_inj env t j, bind_assoc, pure_bind, packedExitValue]

/-- Route a native transfer as compiled flat code does. -/
def routeV (blocks : Nat) (out : LambdaSSA.Semantics.Interaction.Transfer α) : Silmaril.Isotope.Value α :=
  if out.1 < blocks then .inr (packedExitValue out.1 out.2) else .inl (packedExitValue (out.1 - blocks) out.2)

theorem runTm_flat {blocks exits : Nat} :
    ∀ {n : Nat} (env : Env α) (f : Flat Φ (blocks + exits) n),
      runTm instr env (flatTm f) = region instr env f.erase >>= fun out => pure (routeV blocks out)
  | _, env, .br i a => by
      by_cases hb : i.val < blocks
      · simp only [flatTm, routeTm, hb, ↓reduceIte, Flat.erase, region, runTm, runTm_inj, runTm_embed,
          bind_assoc, pure_bind, routeV]
      · simp only [flatTm, routeTm, hb, ↓reduceIte, Flat.erase, region, runTm, runTm_inj, runTm_embed,
          bind_assoc, pure_bind, routeV]
  | _, env, .let₁ a b => by
      simp only [flatTm, Flat.erase, region, runTm, runTm_embed, bind_assoc]
      exact bindCongr fun v => runTm_flat _ b
  | _, env, .let₂ a b => by
      simp only [flatTm, Flat.erase, region, runTm, runTm_embed, bind_assoc]
      exact bindCongr fun v => by
        cases v <;> first | exact (Silmaril.Elgot.ITree.diverge_bind _).symm | exact runTm_flat _ b
  | _, env, .case e l r => by
      simp only [flatTm, Flat.erase, region, runTm, runTm_embed, bind_assoc]
      exact bindCongr fun v => by
        cases v <;> first | exact (Silmaril.Elgot.ITree.diverge_bind _).symm | exact runTm_flat _ l | exact runTm_flat _ r

theorem extend_up {n m : Nat} {ρ : Fin n → Fin m} {env env' : Env α}
    (h : ∀ i : Fin n, env' i.val = env (ρ i).val) (v : Silmaril.Isotope.Value α) :
    ∀ i : Fin (n + 1), extend env' v i.val = extend env v (LetIter.LocallyNameless.Tm.up ρ i).val := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [LetIter.LocallyNameless.Tm.up, h]

theorem runTm_rename : ∀ {n m : Nat} (ρ : Fin n → Fin m) (env env' : Env α)
    (_ : ∀ i : Fin n, env' i.val = env (ρ i).val) (t : LetIter.LocallyNameless.Tm Empty Φ n),
    runTm instr env (t.rename ρ) = runTm instr env' t
  | _, _, _, _, _, _, .fv x => nomatch x
  | _, _, _, _, _, h, .bv i => by simp [LetIter.LocallyNameless.Tm.rename, runTm, h]
  | _, _, ρ, env, env', h, .op f a => by
      simp only [LetIter.LocallyNameless.Tm.rename, runTm, runTm_rename ρ env env' h a]
  | _, _, ρ, env, env', h, .let₁ a b => by
      simp only [LetIter.LocallyNameless.Tm.rename, runTm, runTm_rename ρ env env' h a]
      exact bindCongr fun v => runTm_rename _ _ _ (extend_up h v) b
  | _, _, _, _, _, _, .unit => rfl
  | _, _, ρ, env, env', h, .pair a b => by
      simp only [LetIter.LocallyNameless.Tm.rename, runTm, runTm_rename ρ env env' h a,
        runTm_rename ρ env env' h b]
  | _, _, ρ, env, env', h, .let₂ a b => by
      simp only [LetIter.LocallyNameless.Tm.rename, runTm, runTm_rename ρ env env' h a]
      exact bindCongr fun v => by
        cases v <;> first | rfl | exact runTm_rename _ _ _ (extend_up (extend_up h _) _) b
  | _, _, ρ, env, env', h, .inl a => by
      simp only [LetIter.LocallyNameless.Tm.rename, runTm, runTm_rename ρ env env' h a]
  | _, _, ρ, env, env', h, .inr a => by
      simp only [LetIter.LocallyNameless.Tm.rename, runTm, runTm_rename ρ env env' h a]
  | _, _, ρ, env, env', h, .case e l r => by
      simp only [LetIter.LocallyNameless.Tm.rename, runTm, runTm_rename ρ env env' h e]
      exact bindCongr fun v => by
        cases v <;> first | rfl | exact runTm_rename _ _ _ (extend_up h _) l | exact runTm_rename _ _ _ (extend_up h _) r
  | _, _, ρ, env, env', h, .abort a => by
      simp only [LetIter.LocallyNameless.Tm.rename, runTm, runTm_rename ρ env env' h a]
  | _, _, ρ, env, env', h, .iter a b => by
      simp only [LetIter.LocallyNameless.Tm.rename, runTm, runTm_rename ρ env env' h a]
      have hF : (fun s => runTm instr (extend env s) (b.rename (LetIter.LocallyNameless.Tm.up ρ)) >>= loopResult) =
          (fun s => runTm instr (extend env' s) b >>= loopResult) :=
        funext fun s => by rw [runTm_rename _ _ _ (extend_up h s) b]
      rw [hF]

/-- Weakening past `k` dispatch slots reads the payload and then the captured slots
above them. -/
theorem runTm_underIter {c : Nat} (t : LetIter.LocallyNameless.Tm Empty Φ (c + 1)) :
    ∀ (k : Nat) (env : Env α),
      runTm instr env (underIter k t) = runTm instr (extend (fun j => env (j + 1 + k)) (env 0)) t
  | 0, env => by
      change runTm instr env t = _
      congr 1
      funext j
      cases j <;> rfl
  | k + 1, env => by
      change runTm instr env ((underIter k t).rename _) = _
      rw [runTm_rename instr _ env (extend (fun j => env (j + 2)) (env 0))
        (by intro i; refine Fin.cases rfl (fun j => ?_) i; rfl), runTm_underIter t k]
      congr 1
      funext j
      cases j with
      | zero => rfl
      | succ j =>
        simp only [LambdaSSA.Semantics.extend_succ]
        rw [show j + 1 + k = (j + k) + 1 by omega, LambdaSSA.Semantics.extend_succ]
        congr 1
        omega

theorem runTm_dispatch {τ : Type} {c : Nat} :
    ∀ (Ls : List τ) (t : (i : Nat) → i < Ls.length → LetIter.LocallyNameless.Tm Empty Φ (c + 1))
      (k i : Nat) (h : i < Ls.length) (v : Silmaril.Isotope.Value α) (env : Env α),
      env 0 = packedExitValue i v →
      runTm instr env (dispatchG Ls (fun i h k' => underIter k' (t i h)) k) =
        runTm instr (extend (fun j => env (j + k + 1)) v) (t i h)
  | [], _, _, _, h, _, _, _ => absurd h (by simp)
  | B :: Ls, t, k, 0, h, v, env, henv => by
      simp only [dispatchG, runTm, pure_bind, Fin.val_zero]
      rw [henv]
      simp only [packedExitValue]
      rw [runTm_underIter]
      congr 1
      funext j
      cases j with
      | zero => rfl
      | succ j =>
        simp only [LambdaSSA.Semantics.extend_succ]
        rw [show j + 1 + (k + 1) = (j + 1 + k) + 1 by omega, LambdaSSA.Semantics.extend_succ]
        congr 1
        omega
  | B :: Ls, t, k, i + 1, h, v, env, henv => by
      simp only [dispatchG, runTm, pure_bind, Fin.val_zero]
      rw [henv]
      simp only [packedExitValue]
      rw [runTm_dispatch Ls (fun i h => t (i + 1) (by simpa using h)) (k + 1) i (by simpa using h) v _ rfl]
      congr 2

theorem loopResult_route (blocks : Nat) (out : LambdaSSA.Semantics.Interaction.Transfer α) :
    (loopResult (F := F) (routeV blocks out)) =
      pure (Sum.map (fun o : LambdaSSA.Semantics.Interaction.Transfer α => packedExitValue o.1 o.2)
        (fun p : LambdaSSA.Semantics.Interaction.BlockInput α blocks => packedExitValue p.1.val p.2)
        (splitTransfer blocks out)) := by
  by_cases h : out.1 < blocks <;> simp [routeV, splitTransfer, h, loopResult]

end Run

open Run in
theorem runTm_graphTm_proof {τ : Type} [TypeFormers τ] [HasTy Φ τ] {blocks exits c : Nat}
    (g : FiniteCFG Φ blocks exits c) (R : Fin blocks → τ) (env : Env α) :
    runTm instr env (graphTm g R) =
      region instr env g.erase >>= fun out => pure (packedExitValue out.1 out.2) := by
  let packIn : LambdaSSA.Semantics.Interaction.BlockInput α blocks → Silmaril.Isotope.Value α :=
    fun p => packedExitValue p.1.val p.2
  let packOut : LambdaSSA.Semantics.Interaction.Transfer α → Silmaril.Isotope.Value α :=
    fun o => packedExitValue o.1 o.2
  let step := fun p : LambdaSSA.Semantics.Interaction.BlockInput α blocks =>
    region instr (extend env p.2) (g.block p.1).erase >>= fun out => pure (splitTransfer blocks out)
  have key : ∀ s p, iterate (fun s' => runTm instr (extend (extend env s) s')
      (dispatchG (List.ofFn R) (graphCode g R) 1) >>= loopResult) (packIn p) =
      iterate step p >>= fun b => pure (packOut b) := by
    intro s
    let G := fun s' => runTm instr (extend (extend env s) s')
      (dispatchG (List.ofFn R) (graphCode g R) 1) >>= loopResult
    let f := fun p => step p >>= fun b => pure (Sum.map packOut id b)
    have hG : ∀ p, G (packIn p) = step p >>= fun b => pure (Sum.map packOut packIn b) := by
      intro p
      have hd := runTm_dispatch instr (List.ofFn R) (fun i h => flatTm (g.block ⟨i, by simpa using h⟩)) 1
        p.1.val (by simp) p.2 (extend (extend env s) (packIn p)) rfl
      change runTm instr _ (dispatchG (List.ofFn R) (fun i h k' => underIter k' _) 1) >>= loopResult = _
      rw [hd]
      change runTm instr (extend env p.2) (flatTm (g.block p.1)) >>= loopResult = _
      rw [runTm_flat, bind_assoc]
      change _ = (region instr (extend env p.2) (g.block p.1).erase >>=
        fun out => pure (splitTransfer blocks out)) >>= _
      rw [bind_assoc]
      exact bindCongr fun out => by rw [pure_bind, pure_bind, loopResult_route]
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
  change runTm instr env (flatTm g.entry) >>= _ = (region instr env g.entry.erase >>= _) >>= _
  rw [runTm_flat, bind_assoc, bind_assoc]
  refine bindCongr fun out => ?_
  rw [pure_bind]
  by_cases h : out.1 < blocks
  · simp only [routeV, h, ↓reduceIte, splitTransfer, ↓reduceDIte, Sum.elim_inr]
    change pure _ >>= _ = _
    rw [pure_bind]
    exact key _ (⟨out.1, h⟩, out.2)
  · simp [routeV, h, splitTransfer, runTm]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
