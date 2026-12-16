module

public import Silmaril.Proofs.SSA.RAPrograms.Divergence

public section

namespace SSA.RAF.Program.Proofs

open Nom RAV
variable {l : Language} {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D : Finset A} {J : Archive A} {m : Mem A} {σ : Control l A X} {U V : RAV.Views A}
  {O : Set (Option (Res A (X × Mem A)))}

theorem outR_observations (h : Related D J m) (p : Paired J U V)
    (ho : outR (l.machine A) (σ, V) m = some O) :
    (∀ f K, Reaches D (σ, U) J f K → ¬Fault f K) ∧
    (none ∈ O ↔ Diverges D (σ, U) J) ∧
    ∀ P, Invariant P →
      ((∃ B x n, some (Res.mk B (x, n)) ∈ O ∧ P x (RAV.erase n)) ↔ MayReturn D (σ, U) J P) := by
  have hf : ¬RPoolFaults (l.machine A) (σ, V) m := by
    intro bad
    simp [outR, bad] at ho
  simp only [outR, ite_eq_right hf, Option.some.injEq] at ho
  subst O
  refine ⟨(safe_iff h p).mp hf, ?_, fun P hi => ?_⟩
  · rw [← diverges_iff h p]
    exact ⟨fun hb => hb.elim (fun ⟨_, _, _, _, he⟩ => by cases he) And.left,
      fun hd => Or.inr ⟨hd, rfl⟩⟩
  · rw [← returns_iff h p hi]
    constructor
    · rintro ⟨B, x, n, ⟨B', x', n', ex, eq⟩ | ⟨_, eq⟩, hp⟩
      · obtain ⟨π, he, _⟩ := Res.mk_eq_mk.mp (Option.some.inj eq)
        obtain ⟨ex', en'⟩ := Prod.mk.inj he
        refine ⟨B', x', n', ex, ?_⟩
        rw [← ex', ← en', RAV.erase_smul]
        exact hi π x _ hp
      · cases eq
    · rintro ⟨B, x, n, ex, hp⟩
      exact ⟨B, x, n, .inl ⟨B, x, n, ex, rfl⟩, hp⟩

end SSA.RAF.Program.Proofs
