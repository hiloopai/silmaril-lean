module

public import Silmaril.Proofs.SSA.RAPrograms.Runs

public section

namespace SSA.RAF.Program.Proofs

open Nom RAV
variable {l : Language} {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D : Finset A} {J : Archive A} {m : Mem A} {c : Control l A X × RAV.Views A}
  {σ : Control l A X} {U V : RAV.Views A}

private theorem rename_divergence (hd : RPoolDiverges (l.machine A) c m) (π : FinPerm A) :
    RPoolDiverges (l.machine A) (π • c) (π • m) := by
  obtain ⟨Q, start, next⟩ := hd
  refine ⟨fun f n => ∃ c m, Q c m ∧ π • c = f ∧ π • m = n, ⟨_, _, start, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨c, m, h, rfl, rfl⟩
  rcases next c m h with ⟨i, hi⟩ | ⟨_, _, _, step, rest⟩
  · refine .inl ⟨π • i, ?_⟩
    change (π • c.1).tree (π • i) = some ⊥
    rw [St.smul_tree, hi]
    exact congrArg some (Tree.smul_bot π)
  · exact .inr ⟨_, _, _, step.smul machine_equivariant π, _, _, rest, rfl, rfl⟩

theorem diverges_iff (h : Related D J m) (p : Paired J U V) :
    RPoolDiverges (l.machine A) (σ, V) m ↔ Diverges D (σ, U) J := by
  constructor
  · intro hd
    refine ⟨fun D c J => ∃ m V, Related D J m ∧ Paired J c.2 V ∧ RPoolDiverges (l.machine A) (c.1, V) m,
      ⟨_, _, h, p, hd⟩, ?_⟩
    rintro E ⟨τ, U⟩ K ⟨n, V, r, q, Q, start, next⟩
    rcases next _ _ start with bot | ⟨_, c, m', st, rest⟩
    · exact .inl bot
    · obtain ⟨π, fresh, st'⟩ := freshen st E
      obtain ⟨_, _, move, r', q'⟩ := expand_step r q fresh st'
      exact .inr ⟨_, _, _, move, _, _, r', q', rename_divergence ⟨Q, rest, next⟩ π⟩
  · rintro ⟨Q, start, next⟩
    refine ⟨fun c m => ∃ D J U, Related D J m ∧ Paired J U c.2 ∧ Q D (c.1, U) J,
      ⟨_, _, _, h, p, start⟩, ?_⟩
    rintro ⟨τ, V⟩ n ⟨E, K, U, r, q, hq⟩
    rcases next _ _ _ hq with bot | ⟨_, _, _, st, rest⟩
    · exact .inl bot
    · obtain ⟨_, _, move, r', q'⟩ := compress_step r q st
      exact .inr ⟨_, _, _, move, _, _, _, r', q', rest⟩

theorem program_agrees (t : Code l A X) : Agree t t :=
  ⟨faults_iff initial paired_init, fun _ hi => returns_iff initial paired_init hi,
    diverges_iff initial paired_init⟩

end SSA.RAF.Program.Proofs
