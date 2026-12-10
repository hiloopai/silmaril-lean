module

public import Silmaril.Logic.Isabelle.Logics.ILL.Calculus.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ILL

open Silmaril.Logic.Isabelle.Logics.ILL

private theorem formula_injective : Function.Injective Formula.number := by
  intro a b
  induction a generalizing b <;> cases b <;>
    simp only [Formula.number, Nat.pair_eq_pair] <;> grind

private theorem context_injective : Function.Injective contextNumber :=
  Encodable.encode_injective.comp formula_injective.list_map

theorem number_injective : Function.Injective Judgment.number := by
  intro a b
  cases a <;> cases b <;> simp [Judgment.number, Nat.pair_eq_pair,
    formula_injective.eq_iff, context_injective.eq_iff]

private theorem infer {d : Silmaril.Consequence.DerivationSystem Judgment} {r ps c}
    (h : d.Instance r ps c) (hs : ∀ p ∈ ps, d.derives [] p) : d.derives [] c := by
  obtain ⟨ts, ht, rfl⟩ := Silmaril.Consequence.DerivationSystem.exists_trees hs
  exact ⟨_, .infer h ht, rfl⟩

theorem arbitrary_sequent (f : Context) (b : Formula) : system.derives [] (.seq f b) := by
  have hc : system.derives [] (.ctx (.bang .zero :: f) f) := by
    apply infer (d := system) (Step.context4b [] f f .zero)
    simpa using infer (d := system) (Step.context1 f) (by simp)
  have hz : system.derives [] (.seq [.bang .zero] .zero) := by
    apply infer (d := system) (Step.derelict [] .zero [] .zero)
    simpa using infer (d := system) (Step.identity .zero) (by simp)
  have hb := infer (d := system) (Step.zerol [] f b) (by simp)
  apply infer (d := system) (Step.cut [] [.bang .zero] [] [] f [] [] [] f .zero b)
  simpa using And.intro hc (And.intro hz hb)

private theorem useRule {r ps c} (h : Step r ps c) (hr : r ≠ .context4b)
    (hp : ∀ p ∈ ps, restricted.derives [] p) : restricted.derives [] c :=
  infer (d := restricted) (r := r) ⟨hr, h⟩ hp

theorem bang_duplicates (p : Formula) : restricted.derives [] (.seq [.bang p] (.tens p p)) := by
  have hi := useRule (Step.identity p) (by decide) (by simp)
  have hd := useRule (Step.derelict [] p [] p) (by decide) (by simpa using hi)
  have hc := useRule (Step.context1 [.bang p, .bang p]) (by decide) (by simp)
  have ht := useRule (Step.tensr [.bang p] [.bang p] [.bang p, .bang p] p p) (by decide)
    (by simpa using And.intro hc hd)
  exact useRule (Step.contract [] p [] (.tens p p)) (by decide) (by simpa using ht)

theorem bang_promotes (p : Formula) : restricted.derives [] (.seq [.bang p] (.bang (.bang p))) := by
  have hi := useRule (Step.identity (.bang p)) (by decide) (by simp)
  have h₀ := useRule (Step.promote0 [.bang p] (.bang p)) (by decide) (by simpa using hi)
  have h₁ := useRule (Step.promote1 p [] [] (.bang p)) (by decide) (by simpa using h₀)
  exact useRule (Step.promote2 [.bang p] (.bang p)) (by decide) (by simpa using h₁)

theorem invariant_sound : system.LocallySound invariant := by
  intro p r ps c hr hp
  cases hr <;> simp [invariant] at hp ⊢
  case promote1 => grind
  all_goals
    intro hn
    specialize hp hn
    try simp only [List.count_cons, beq_iff_eq] at hp ⊢
    grind

theorem cannot_forget_atom : ¬ system.derives [] (.ctx [] [.atom 0]) := by
  intro h
  have hx := Silmaril.Consequence.DerivationSystem.derives_soundFor invariant_sound _ _ h
    (.atom 0) (by simp [Silmaril.Consequence.listSat])
  simp [Silmaril.Consequence.listSat, invariant] at hx

end Silmaril.Proofs.Logic.Isabelle.Logics.ILL
