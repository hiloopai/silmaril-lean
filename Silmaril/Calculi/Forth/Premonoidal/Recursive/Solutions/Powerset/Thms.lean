module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Powerset.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Solutions.Least

/-! # The least stateful powerset solution of the typed dictionary equations -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Powerset
open Typed Concrete CategoryTheory CategoryTheory.Limits
open scoped Elgot.Nondet

variable {A P T W N : Type} {S : Spec A P T} {sig : Signatures N T}
  {d : Dictionary A N P} {ws : Code A N P} {i j o : Shape T}
  (t : A → Bool) (h : Prefix S (StateT W SetM)) (b : Bodies S sig d)
  {ρ τ : Model.Names (layout S W) sig}

theorem Included.refl (ρ : Model.Names (layout S W) sig) : Included ρ ρ :=
  fun _ _ _ _ _ _ hy => hy

theorem Included.trans {σ : Model.Names (layout S W) sig} (f : Included ρ τ) (g : Included τ σ) :
    Included ρ σ :=
  fun n e ok x w y hy => g n e ok x w y (f n e ok x w y hy)

theorem Included.antisymm (f : Included ρ τ) (g : Included τ ρ) : ρ = τ := by
  funext n e ok
  exact Proofs.antisymm (f n e ok) (g n e ok)

theorem code_mono (inc : Included ρ τ) (f : HasType S sig ws i o) :
    Below ((model t h).code ρ f) ((model t h).code τ f) :=
  Proofs.code_mono t h inc f

theorem expand_mono (inc : Included ρ τ) :
    Included (expand (model t h) b ρ) (expand (model t h) b τ) :=
  fun n e ok => code_mono t h inc (b.typing n e ok)

theorem prefixed (hs : Solves (model t h) b ρ) : Included (expand (model t h) b ρ) ρ := by
  rw [hs]
  exact Included.refl ρ

variable (rules : Effects.Rules A N P) (b : Bodies S sig rules.dict)

/-- Every pre-fixed assignment bounds the closed interpretation of
every typed block. The inclusion needs no raw primitive realization. -/
theorem meaning_below (hs : Included (expand (model rules.test h) b ρ) ρ)
    (f : HasType S sig ws i o) :
    Below (meaning rules b h f) ((model rules.test h).code ρ f) :=
  Proofs.meaning_below h rules b hs f

theorem names_below (hs : Included (expand (model rules.test h) b ρ) ρ) :
    Included (names rules b h) ρ :=
  Included.trans (fun n e ok => meaning_below h rules b hs (b.typing n e ok)) hs

/-- Realization supplies the fixed-point equation. Induction on finite
powerset runs gives leastness even among pre-fixed assignments. -/
theorem names_least {raw : Effects.HandlerM SetM A P W} (hm : Realizes raw h) :
    Solves (model rules.test h) b (names rules b h) ∧
      ∀ ρ, Included (expand (model rules.test h) b ρ) ρ → Included (names rules b h) ρ :=
  ⟨names_solve rules b hm, fun _ hs => names_below h rules b hs⟩

/-- Finite operational results are precisely those admitted by every
dictionary solution, even when the equations have extra solutions. -/
theorem exec_iff_all_solutions {rel : Effects.PrimSpec A P W}
    (hm : Realizes (Denotation.relational rel) h) (f : HasType S sig ws i o)
    (x : Stack S i) (w : W) (r : Effects.Reply A W) :
    Effects.Exec rules rel (.start ws x.val w) r ↔
      ∀ ρ, Solves (model rules.test h) b ρ →
        ∃ y, y ∈ₘ (((model rules.test h).code ρ f).of x : StateT W SetM (Stack S o)).run w ∧
          r = reply y :=
  Proofs.exec_iff_all_solutions h rules b hm f x w r

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Powerset
