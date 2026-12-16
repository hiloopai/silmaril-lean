module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Schedule
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Interference
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Project

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Pool
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable {σ τ : Config A} {a i j t : A} {k k' : Count A} {u v : ℕ}
  {g z : Resources A} {B N : Finset A}

variable {n : ℕ} {T : Table A} {o : Option (Std.Fml A)}
  {lab : MvLbl A (Heap A) (Std.Fml A) (Val A)} {g' : Resources A}

private theorem move_solo {c : Code A} {p : Resources A}
    (mv : Move sem (Cfg.one T t c p o) g lab τ g') :
    ∃ T', τ = Cfg.one T' t c p o ∧ Move sem (readyPool T l t o) g lab (readyPool T' l t o) g' := by
  cases mv with
  | quiet he => exact ⟨_, rfl, .quiet he⟩
  | cont he _ _ => cases he
  | node hm hn => exact ⟨_, rfl, .node hm hn⟩

/-- Every actual environment move has the same label beside the pool
with the internal work already finished. Its projection uses the new
exterior table and retains the number of internal steps. -/
theorem Stage.move (h : Stage T l t o σ n) (hf : FitsAt sem σ g z) (mv : Move sem σ g lab τ g') :
    ∃ T', Stage T' l t o τ n ∧ Move sem (readyPool T l t o) g lab (readyPool T' l t o) g' := by
  cases h with
  | start | write | read | done =>
    obtain ⟨T', rfl, hm⟩ := move_solo (l := l) mv
    exact ⟨T', by first | exact .start | exact .write | exact .read | exact .done, hm⟩
  | @active σ a k I n hl hp hc sh =>
    cases mv with
    | quiet he => exact ⟨T, .active hl hp hc sh, .quiet he⟩
    | cont ho _ _ => rw [sh.out] at ho; cases ho
    | node hm hn =>
      have ha := lock_ne hm (hp.no_share hf) (by rw [hl]; exact Option.some_ne_none _)
      have hi := fun i hi => hp.thread_ne hf hm (i := i) hi
      obtain ⟨T', hm', ext⟩ := sh.toExterior.move hm ha hi
      refine ⟨T', .active ((lock_same hm ha).trans hl)
        (hp.move rfl (fun i hj => ⟨rfl, rfl, (hm.thSet (hi i hj) none).2⟩)) hc
        ⟨ext, sh.out, sh.rest, sh.tok⟩, .node hm' (hn.mono_right ?_)⟩
      intro i hmem
      have eq : i = t := by simpa [readyPool, Cfg.one] using hmem
      exact eq.symm ▸ Finset.mem_union_left _ hp.live

end SSA.Refinement.NaturalOrder.N8.Proofs
