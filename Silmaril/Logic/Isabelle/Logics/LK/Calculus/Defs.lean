module

public import Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder.Thms

/-! # The two additional rules of Isabelle2026 LK -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK

open LK0.FirstOrder (Fact claim seq)

abbrev Judgment := LK0.FirstOrder.Judgment
abbrev code := LK0.FirstOrder.code
abbrev sat := LK0.FirstOrder.sat

inductive Rule where
  | base (r : LK0.FirstOrder.Rule)
  | monotonic | leftCong
  deriving DecidableEq

/-- Each nested implication in the source adds a local premise to exactly one
subgoal. The conclusion discharges it. Neither rule belongs to LK0. -/
inductive Step : Rule → List Judgment → Judgment → Prop where
  | base {r ps c} (h : LK0.FirstOrder.Step r ps c) : Step (.base r) ps c
  | monotonic {k : ℕ} (γ : List (Fact k)) (h p q) :
      Step .monotonic [seq (.seq (h, [p]) :: γ) h [q]] (seq γ (h ++ [p]) [q])
  | leftCong {k : ℕ} (γ : List (Fact k)) (p p' h f h' f') :
      Step .leftCong [claim γ (.formEq p p'),
        claim (.seq ([], [p']) :: γ) (.seqEq (h, f) (h', f'))]
        (claim γ (.seqEq (p :: h, f) (p' :: h', f')))

def system : Consequence.DerivationSystem Judgment := ⟨Rule, Step⟩

def inclusion : LK0.FirstOrder.system.Hom system :=
  ⟨id, Rule.base, fun _ _ _ h => by simpa [system] using Step.base h⟩

end Silmaril.Logic.Isabelle.Logics.LK
