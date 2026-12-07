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

end Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine
