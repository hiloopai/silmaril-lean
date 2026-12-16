module

public import Silmaril.Proofs.SSA.RestrictiveExits.Outer.Forks

/-! # Exact law selections below the exchange calculus -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Outer.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open Witness Uniform
local notation "Selected" => Der (specs 𝔸) (eff 𝔸) (ax 𝔸)

theorem maximal (A : Law → Prop) :
    (∀ j : CEqJ T, Selected A (j.judg true) → Selected exchanges (j.judg true)) ↔
      ∀ c, A c → exchanges c := by
  constructor
  · intro weaken c h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      exact fork_excluded (weaken fork (fork_allowed h))
    · rintro rfl
      exact first_excluded (weaken first (first_allowed h))
    · rintro rfl
      exact lock_excluded (weaken lock (lock_allowed h))
    · rintro rfl
      exact whole_excluded (weaken whole (whole_allowed h))
  · exact fun a _ t => mono a t

theorem needs {A : Law → Prop} {P : CAssn T []} (h : (P.sat ()).Nonempty)
    (d : Selected A (.eqReg true .top (Scheduler.one.emb T) (Scheduler.two.emb T) P)) :
    A .forkJoin ∨ A .forkFirst ∨ A .newlockDestroy ∨ A .acquireRelease := by
  by_contra! e
  apply separate h (mono (B := exchanges) ?_ d)
  intro c hc
  exact ⟨fun a => e.1 (a ▸ hc), fun a => e.2.1 (a ▸ hc), fun a => e.2.2.1 (a ▸ hc),
    fun a => e.2.2.2 (a ▸ hc)⟩

end Silmaril.SSA.RestrictiveExits.Outer.Arguments
