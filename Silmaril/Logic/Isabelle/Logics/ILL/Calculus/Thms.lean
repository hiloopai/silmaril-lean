module

public import Silmaril.Logic.Isabelle.Logics.ILL.Calculus.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Calculus.Rules

public section

namespace Silmaril.Logic.Isabelle.Logics.ILL

theorem number_injective : Function.Injective Judgment.number :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.number_injective

@[expose] def code : Judgment ↪ ℕ :=
  ⟨Judgment.number, number_injective⟩

/-- `context4b` and `cut` suffice to introduce and consume an unavailable `!0`. -/
theorem arbitrary_sequent (f : Context) (b : Formula) : system.derives [] (.seq f b) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.arbitrary_sequent f b

theorem invariant_sound : system.LocallySound invariant :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.invariant_sound

theorem cannot_forget_atom : ¬ system.derives [] (.ctx [] [.atom 0]) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.cannot_forget_atom

theorem inferReleased {r ps c} (h : Step r ps c) (hp : ∀ p ∈ ps, system.derives [] p) :
    system.derives [] c := by
  obtain ⟨ts, ht, rfl⟩ := Consequence.DerivationSystem.exists_trees hp
  exact ⟨_, .infer h ht, rfl⟩

theorem Restricted.infer {r ps c} (h : Step r ps c) (hr : r ≠ .context4b)
    (hp : ∀ p ∈ ps, restricted.derives [] p) : restricted.derives [] c :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.useRule h hr hp

theorem bang_duplicates (p : Formula) : restricted.derives [] (.seq [.bang p] (.tens p p)) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.bang_duplicates p

theorem bang_promotes (p : Formula) : restricted.derives [] (.seq [.bang p] (.bang (.bang p))) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.bang_promotes p

end Silmaril.Logic.Isabelle.Logics.ILL
