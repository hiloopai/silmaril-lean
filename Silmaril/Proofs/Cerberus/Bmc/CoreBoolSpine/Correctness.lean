module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Defs
public import Silmaril.Cerberus.Bmc.CoreLet.Thms
public import Silmaril.Cerberus.Bmc.CoreGuard.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine

open Silmaril.Cerberus Core Core.Dynamics Bmc.CoreBoolSpine

private theorem compile_sound {σ : Type} (ρ : Bmc.CoreGuard.Bindings Sym σ) (n : Nat)
    (e : Pexpr Codec.wireModel BaseType Sym) (g : Bmc.Preexec.Guard σ) (h : compile ρ n e = some g) :
    ∃ (e' : PE) (depth : Nat), Lowers ρ e e' g ∧
      ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), depth ≤ fuel →
      (∀ s b, ρ s = some b → env.lookup s = some (boolean (b v))) →
      evalUpdate ∅ fuel file e' env = .ok (boolean (g v)) := by
  induction n generalizing ρ e g with
  | zero =>
    obtain ⟨e', depth, hl, he⟩ := Bmc.CoreGuard.produce_sound ρ e g (by simpa only [compile] using h)
    exact ⟨e', depth, .guard hl, he⟩
  | succ n ih =>
    unfold compile at h
    split at h
    next n' ann patAnn s rhs body hn =>
      have hn' : n = n' := Nat.succ.inj hn
      subst n'
      cases hr : Bmc.CoreGuard.produce ρ rhs with
      | none => simp [hr] at h
      | some r =>
        have hb : compile (Bmc.CoreLet.extend ρ s r) n body = some g := by simpa [hr] using h
        obtain ⟨rhs', nr, hrl, er⟩ := Bmc.CoreGuard.produce_sound ρ rhs r hr
        obtain ⟨body', nb, hbl, eb⟩ := ih _ _ _ hb
        refine ⟨.mk ann () (.let_ (.mk patAnn (.base (some s, .boolean))) rhs' body'),
          max nr nb + 1, .let_ hrl hbl, ?_⟩
        intro file env v fuel hf he
        cases fuel with
        | zero => omega
        | succ fuel =>
          have hRhs := er file env v fuel (by omega) he
          have hBody := eb file (env.insert s (boolean (r v))) v fuel (by omega)
            (Bmc.CoreLet.extend_agrees he s r)
          simp [evalUpdate, hRhs]
          exact hBody
    next =>
      obtain ⟨e', depth, hl, he⟩ := Bmc.CoreGuard.produce_sound ρ _ g h
      exact ⟨e', depth, .guard hl, he⟩

private theorem bindings_agree (xs : List Sym) (env : Env) (v : Fin xs.length → Bool)
    (he : ∀ i : Fin xs.length, env.lookup (xs.get i) = some (boolean (v i))) :
    ∀ s g, bindings xs s = some g → env.lookup s = some (boolean (g v)) := by
  induction xs with
  | nil => simp [bindings]
  | cons x xs ih =>
    intro s g hg
    by_cases hk : s.key = x.key
    · have eq : (fun v : Fin (x :: xs).length → Bool => v 0) = g := by simpa [bindings, hk] using hg
      rw [← eq]
      exact (congrArg (fun key => Finmap.lookup key env) hk).trans (he 0)
    · cases ht : bindings xs s with
      | none => simp [bindings, hk, ht] at hg
      | some t =>
        have eq : (fun v : Fin (x :: xs).length → Bool => t (fun i => v i.succ)) = g := by
          simpa [bindings, hk, ht] using hg
        rw [← eq]
        exact ih (fun i => v i.succ) (fun i => he i.succ) s t ht

theorem admit_sound (allowed : List Sym) (n : Nat) (e : Pexpr Codec.wireModel BaseType Sym)
    (xs : List Sym) (g : Bmc.Preexec.Guard (Fin xs.length → Bool)) (h : admit allowed n e = some ⟨xs, g⟩) :
    ∃ (e' : PE) (depth : Nat), Lowers (bindings xs) e e' g ∧
      ∀ (file : Program) (env : Env) (v : Fin xs.length → Bool) (fuel : Nat),
      depth ≤ fuel →
      (∀ i : Fin xs.length, env.lookup (xs.get i) = some (boolean (v i))) →
      evalUpdate ∅ fuel file e' env = .ok (boolean (g v)) := by
  unfold admit at h
  cases hk : inputKeys allowed n e with
  | none => simp [hk] at h
  | some keys =>
    cases hg : compile (bindings keys) n e with
    | none => simp [hk, hg] at h
    | some c =>
      have he : (⟨keys, c⟩ : Σ xs : List Sym, Bmc.Preexec.Guard (Fin xs.length → Bool)) = ⟨xs, g⟩ :=
        by simpa [hk, hg] using h
      have sound := compile_sound (bindings keys) n e c hg
      cases he
      obtain ⟨e', depth, hl, eval⟩ := sound
      exact ⟨e', depth, hl, fun file env v fuel hf henv =>
        eval file env v fuel hf (bindings_agree xs env v henv)⟩

private theorem fold_nodup (refs acc : List Sym) (h : (acc.map Sym.key).Nodup) :
    ((refs.foldl (fun xs s => if hasKey xs s then xs else xs ++ [s]) acc).map Sym.key).Nodup := by
  induction refs generalizing acc with
  | nil => exact h
  | cons x refs ih =>
    apply ih
    by_cases hk : hasKey acc x = true
    · simpa [hk] using h
    · have hf : hasKey acc x = false := Bool.eq_false_iff.mpr hk
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨h, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      have hb' : b = x.key := List.mem_singleton.mp hb
      subst b
      intro he
      exact (List.any_eq_false.mp hf t ht) (by simp [he])

private theorem admit_keys_nodup (allowed : List Sym) (n : Nat) (e : Pexpr Codec.wireModel BaseType Sym)
    (xs : List Sym) (g : Bmc.Preexec.Guard (Fin xs.length → Bool)) (h : admit allowed n e = some ⟨xs, g⟩) :
    (xs.map Sym.key).Nodup := by
  have keys : inputKeys allowed n e = some xs := by
    have hm := congrArg (Option.map Sigma.fst) h
    cases hi : inputKeys allowed n e with
    | none => simp [admit, hi] at hm
    | some ys =>
      cases hc : compile (bindings ys) n e with
      | none => simp [admit, hi, hc] at hm
      | some c => simpa [admit, hi, hc] using hm
  unfold inputKeys at keys
  cases hr : freeRefs [] n e with
  | none => simp [hr] at keys
  | some refs =>
    simp [hr] at keys
    rw [← keys.2]
    exact fold_nodup refs [] (by simp)

private theorem realizes (xs : List Sym) (h : (xs.map Sym.key).Nodup) (v : Fin xs.length → Bool) :
    ∃ env : Env, ∀ i : Fin xs.length, env.lookup (xs.get i) = some (boolean (v i)) := by
  induction xs with
  | nil => exact ⟨∅, fun i => i.elim0⟩
  | cons x xs ih =>
    have hn := List.nodup_cons.mp h
    obtain ⟨env, he⟩ := ih hn.2 (fun i => v i.succ)
    refine ⟨env.insert x (boolean (v 0)), fun i => ?_⟩
    refine Fin.cases (Map.lookup_insert _ _ _) (fun j => ?_) i
    have hk : (xs.get j).key ≠ x.key := by
      intro eq
      apply hn.1
      exact eq ▸ List.mem_map_of_mem (List.mem_iff_get.mpr ⟨j, rfl⟩)
    exact (Map.lookup_insert_of_key_ne _ _ hk).trans (he j)

theorem admit_realizes {allowed : List Sym} {n : Nat} {e : Pexpr Codec.wireModel BaseType Sym}
    {xs : List Sym} {g : Bmc.Preexec.Guard (Fin xs.length → Bool)} (h : admit allowed n e = some ⟨xs, g⟩)
    (v : Fin xs.length → Bool) :
    ∃ (env : Env) (guard : PE) (depth : Nat), Lowers (bindings xs) e guard g ∧
      (∀ i : Fin xs.length, env.lookup (xs.get i) = some (boolean (v i))) ∧
      ∀ (file : Program) (fuel : Nat), depth ≤ fuel →
        evalUpdate ∅ fuel file guard env = .ok (boolean (g v)) := by
  obtain ⟨env, he⟩ := realizes xs (admit_keys_nodup allowed n e xs g h) v
  obtain ⟨guard, depth, hl, eval⟩ := admit_sound allowed n e xs g h
  exact ⟨env, guard, depth, hl, he, fun file fuel hf => eval file env v fuel hf he⟩

theorem admit_output_iff (allowed : List Sym) (n : Nat) (e : Pexpr Codec.wireModel BaseType Sym)
    (xs : List Sym) (g : Bmc.Preexec.Guard (Fin xs.length → Bool)) (h : admit allowed n e = some ⟨xs, g⟩) :
    ∃ (e' : PE) (depth : Nat), Lowers (bindings xs) e e' g ∧
      ∀ (file : Program) (fuel : Nat), depth ≤ fuel → ∀ b : Bool,
        (∃ env : Env, (∀ i : Fin xs.length, ∃ bit : Bool, env.lookup (xs.get i) = some (boolean bit)) ∧
          evalUpdate ∅ fuel file e' env = .ok (boolean b)) ↔ ∃ v : Fin xs.length → Bool, g v = b := by
  obtain ⟨e', depth, hl, eval⟩ := admit_sound allowed n e xs g h
  refine ⟨e', depth, hl, fun file fuel hf b => ?_⟩
  constructor
  · rintro ⟨env, typed, heval⟩
    let v := fun i => Classical.choose (typed i)
    have hv := eval file env v fuel hf (fun i => Classical.choose_spec (typed i))
    have he := Except.ok.inj (hv.symm.trans heval)
    exact ⟨v, by cases hv' : g v <;> cases b <;> simp_all [boolean]⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨env, he⟩ := realizes xs (admit_keys_nodup allowed n e xs g h) v
    exact ⟨env, fun i => ⟨v i, he i⟩, eval file env v fuel hf he⟩

end Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine
