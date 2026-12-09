module

public import Silmaril.Process.Mt.X86.Ub.Defs

/-!
# Proofs: the multithreaded x86-64 process with explicit model UB

The header is `Silmaril/Process/Mt/X86/Ub/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.X86.Ub

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.X86
open Silmaril.X86.Sse9 (XState)

theorem step_none_of_undecoded {x : XState} (h : Undecoded x) :
    Silmaril.X86.Str9FsXN.step x = none := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp [Silmaril.X86.Str9FsXN.step, h1, h2, h3, h4, h5, h6, h7]

theorem undecodedB_iff {x : XState} : undecodedB x = true ↔ Undecoded x := by
  unfold undecodedB Undecoded
  constructor
  · intro h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    refine ⟨?_, h2, h3, h4, h5, h6, h7⟩
    revert h1
    split <;> simp_all
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp [h1, h2, h3, h4, h5, h6, h7]

variable {γ : Type}

theorem step_unsupported {X : Env γ} {t : Nat} {c : Core} {m : Memory} {g : γ}
    {o : UOut Core γ} (h : Unsupported X c m) : Silmaril.Process.Mt.X86.step X t c m g o ↔ o = .stop := by
  obtain ⟨⟨hp, hl, hs⟩, hu⟩ := h
  have hn := step_none_of_undecoded hu
  simp only [Silmaril.Process.Mt.X86.step, hp, hl, hs, ite_false]
  simp [hn]

theorem erase_step_iff {X : Env γ} {t : Nat} {c : Core} {m : Memory} {g : γ}
    {o : UOut Core γ} : (mtXU X).erase.step t c m g o ↔ Silmaril.Process.Mt.X86.step X t c m g o := by
  by_cases hu : Unsupported X c m
  · rw [step_unsupported hu]
    exact ⟨fun h => h.elim (fun h => absurd hu h.2) fun h => h.1,
      fun h => .inr ⟨h, .unsupported, rfl, hu⟩⟩
  · exact ⟨fun h => h.elim (fun h => h.1) fun ⟨_, _, _, h⟩ => absurd h hu, fun h => .inl ⟨h, hu⟩⟩

theorem mtXU_erase {X : Env γ} : (mtXU X).erase = mtX X := by
  simp only [UIsaU.erase, mtXU, mtX, UIsa.mk.injEq, heq_eq_eq, true_and, and_true]
  funext t c m g o
  exact propext erase_step_iff

end Silmaril.Proofs.Process.Mt.X86.Ub
