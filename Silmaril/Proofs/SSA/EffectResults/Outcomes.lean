module

public import Silmaril.SSA.EffectResults.Defs

public section
universe u
namespace SSA.EffectResults.Proofs
open Nom SepAlg Machine Ref
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {w w' : W} {s s' : St A S X} {B D : Finset A}

variable {c : Tree S.R X} {N : Machine A S W}

/-- Expanding the ghost machine does not change an already fault-free outcome set. -/
theorem out_sub (h : M.Sub N) (hn : ¬ M.Faults c w) : M.out c w = N.out c w := by
  have ex : ∀ B x w', M.Exits c w B x w' ↔ N.Exits c w B x w' := by
    intro B x w'
    refine ⟨?_, fun hx => h.exits_of hx hn⟩
    clear hn
    intro hx
    induction hx with
    | ret => exact .ret _ _
    | step hs _ ih => exact .step (h.step hs) ih
  have dv : M.Diverges c w ↔ N.Diverges c w := by
    refine ⟨?_, fun hd => h.diverges_of hd hn⟩
    rintro ⟨I, hi, hs⟩
    refine ⟨I, hi, fun e z hz => ?_⟩
    rcases hs e z hz with h0 | ⟨B, e', z', hst, hr⟩
    · exact .inl h0
    · exact .inr ⟨B, e', z', h.step hst, hr⟩
  simp only [Machine.out, ite_eq_right hn, ite_eq_right (h.not_faults hn), ex, dv]

theorem nonempty_out (hf : ¬ M.Faults c w) (hx : M.Diverges c w ∨ ∃ o, M.ExitsTo c w o) :
    ∃ O, M.out c w = some O ∧ O.Nonempty := by
  rw [Machine.out, ite_eq_right hf]
  refine ⟨_, rfl, ?_⟩
  rcases hx with hd | ⟨_, B, x, v, he, rfl⟩
  · exact ⟨none, .inr ⟨hd, rfl⟩⟩
  · exact ⟨_, .inl ⟨B, x, v, he, rfl⟩⟩

theorem out_div (hf : ¬ M.Faults c w) (hd : M.Diverges c w) (hx : ∀ o, ¬ M.ExitsTo c w o) :
    M.out c w = some {none} := by
  rw [Machine.out, ite_eq_right hf]
  congr 1
  ext a
  constructor
  · rintro (⟨B, x, v, he, rfl⟩ | ⟨_, rfl⟩)
    · exact (hx _ ⟨B, x, v, he, rfl⟩).elim
    · rfl
  · rintro rfl
    exact .inr ⟨hd, rfl⟩

theorem out_exit {o : Res A (X × W)} (hf : ¬ M.Faults c w) (he : M.ExitsTo c w o)
    (hd : ¬ M.Diverges c w) (hu : ∀ o', M.ExitsTo c w o' → o' = o) :
    M.out c w = some {some o} := by
  rw [Machine.out, ite_eq_right hf]
  congr 1
  ext a
  constructor
  · rintro (⟨B, x, v, hx, rfl⟩ | ⟨h, _⟩)
    · exact congrArg some (hu _ ⟨B, x, v, hx, rfl⟩)
    · exact (hd h).elim
  · rintro rfl
    obtain ⟨B, x, v, hx, rfl⟩ := he
    exact .inl ⟨B, x, v, hx, rfl⟩

theorem singleton_out (h : M.OneOut c w) : ∃ o, M.out c w = some {o} := by
  rcases h.2 with ⟨hd, hx⟩ | ⟨_, he, hd, hu⟩
  · exact ⟨_, out_div h.1 hd hx⟩
  · exact ⟨_, out_exit h.1 he hd hu⟩

theorem readonly_out (h : M.RoOut c w) :
    M.out c w = some {none} ∨ ∃ x, M.out c w = some {some (Res.mk ∅ (x, w))} := by
  rcases h.2 with ⟨hd, hx⟩ | ⟨x, he, hd, hu⟩
  · exact .inl (out_div h.1 hd hx)
  · exact .inr ⟨x, out_exit h.1 he hd hu⟩


end
end SSA.EffectResults.Proofs
