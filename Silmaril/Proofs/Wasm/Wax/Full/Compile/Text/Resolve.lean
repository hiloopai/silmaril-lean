module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs

public section

/-! # Proofs: explicit type uses survive resolution -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Resolve

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Resolve

theorem typeUse_explicit {env : Env} {i : TIdx} {s : Option TFuncType} {st st' : TypeUses}
    {n : Nat} (h : (typeUse env (some i, s)).run st = .ok (n, st')) :
    env.types.resolve "type" i = .ok n ∧ st' = st := by
  unfold typeUse at h
  cases hr : env.types.resolve "type" i with
  | error e =>
    cases s <;> simp [hr, typeUse.liftM, StateT.run, StateT.lift, bind, StateT.bind,
      Except.bind] at h
  | ok k =>
    cases s with
    | none =>
      simp only [hr, typeUse.liftM, StateT.run, StateT.lift, bind, Except.bind,
        pure, Except.pure] at h
      cases h; exact ⟨rfl, rfl⟩
    | some sig =>
      simp only [hr, typeUse.liftM, StateT.run, StateT.lift, bind, StateT.bind, Except.bind,
        pure, Except.pure] at h
      cases hf : funcType env sig with
      | error e => simp [hf] at h
      | ok f =>
        simp only [hf] at h
        cases hfind : List.find? (fun x => x.1 == k) env.funcTypes with
        | none =>
          simp [hfind, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
        | some p =>
          obtain ⟨_, g⟩ := p
          by_cases hg : (g == f) = true
          · simp only [hfind, hg, ite_true, StateT.pure, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            exact ⟨by rw [h1], h2.symm⟩
          · simp [hfind, hg, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h

theorem resolveDecls_explicit {env : Env} :
    ∀ {tus : List TTypeUse} {st st' : TypeUses} {ns : List Nat},
    (resolveDecls env tus).run st = .ok (ns, st') →
    ns.length = tus.length ∧
    ∀ (k : Nat) (i : TIdx) (s : Option TFuncType), tus[k]? = some (some i, s) →
      ∃ n, ns[k]? = some n ∧ env.types.resolve "type" i = .ok n
  | [], st, st', ns, h => by
    simp [resolveDecls, StateT.run, pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | tu :: tus, st, st', ns, h => by
    simp only [resolveDecls, List.mapM_cons, StateT.run, bind, StateT.bind, Except.bind] at h
    cases h1 : typeUse env tu st with
    | error e => simp [h1] at h
    | ok p =>
      obtain ⟨n, st1⟩ := p
      simp only [h1] at h
      cases h2 : List.mapM (typeUse env) tus st1 with
      | error e => simp [h2] at h
      | ok q =>
        obtain ⟨ns', st2⟩ := q
        simp only [h2, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih := resolveDecls_explicit (tus := tus) (st := st1) (st' := st2) (ns := ns') h2
        refine ⟨by simp [ih.1], ?_⟩
        intro k i s hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          exact ⟨n, rfl, (typeUse_explicit (st := st) (st' := st1) h1).1⟩
        | succ k => simpa using ih.2 k i s (by simpa using hk)


theorem module_functions {opts : Options} {m : Silmaril.Wasm.Wax.Full.Target.Text.Module}
    {o : Output} (h : module_ opts m = .ok o) :
    ∃ (env : Env) (st st' : TypeUses), spaces (prepared opts (Silmaril.Wasm.Wax.Full.SugarExpand.expand m)).fields = .ok env ∧
      ∃ fts : List (Nat × BFuncType),
      (resolveDecls { env with funcTypes := fts } (funcDecls (prepared opts (Silmaril.Wasm.Wax.Full.SugarExpand.expand m)).fields)).run st =
        .ok (o.payload.functions, st') := by
  unfold module_ at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  next m' hm =>
  have hm' : m' = Silmaril.Wasm.Wax.Full.SugarExpand.expand m := by
    unfold Silmaril.Wasm.Wax.Full.SugarExpand.expandChecked at hm
    simp only [bind, Except.bind] at hm
    split at hm
    · cases hm
    · simp only [pure, Except.pure, Except.ok.injEq] at hm
      exact hm.symm
  subst hm'
  split at h
  · cases h
  next env hsp =>
  split at h
  · cases h
  next tri _ =>
  split at h
  · cases h
  next p1 _ =>
  split at h
  · cases h
  next p2 hp2 =>
  split at h
  · cases h
  next p3 _ =>
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨env, p1.2, p2.2, hsp, tri.2.1, hp2⟩

theorem module_explicitTypeUse {opts : Options} {m : Silmaril.Wasm.Wax.Full.Target.Text.Module}
    {o : Output} (h : module_ opts m = .ok o) :
    o.payload.functions.length = (funcDecls (prepared opts (Silmaril.Wasm.Wax.Full.SugarExpand.expand m)).fields).length ∧
    ∀ (k : Nat) (i : TIdx) (s : Option TFuncType),
      (funcDecls (prepared opts (Silmaril.Wasm.Wax.Full.SugarExpand.expand m)).fields)[k]? = some (some i, s) →
      ∃ env n, spaces (prepared opts (Silmaril.Wasm.Wax.Full.SugarExpand.expand m)).fields = .ok env ∧ o.payload.functions[k]? = some n ∧
        env.types.resolve "type" i = .ok n := by
  obtain ⟨env, st, st', hsp, fts, hd⟩ := module_functions h
  have := resolveDecls_explicit hd
  refine ⟨this.1, fun k i s hk => ?_⟩
  obtain ⟨n, hn, hres⟩ := this.2 k i s hk
  exact ⟨env, n, hsp, hn, hres⟩

theorem blockType_explicit {env : Env} {i : TIdx} {s : Option TFuncType} {st st' : TypeUses}
    {r : Option (BlockType Spelling.binary)}
    (h : (blockType env (some (.typeUse (some i, s)))).run st = .ok (r, st')) :
    ∃ n, r = some (.typeUse n) ∧ env.types.resolve "type" i = .ok n ∧ st' = st := by
  unfold blockType at h
  simp only [normBlockType] at h
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h
  cases ht : typeUse env (some i, s) st with
  | error e => simp [ht] at h
  | ok p =>
    obtain ⟨n, st1⟩ := p
    simp only [ht, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨n, rfl, typeUse_explicit (st := st) ht⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Resolve
