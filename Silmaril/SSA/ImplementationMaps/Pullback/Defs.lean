module

public import Silmaril.SSA.ImplementationMaps.Rules.Thms
public import Silmaril.SSA.Krishnaswami.Run.IterAgree.Thms

/-! # Neel Krishnaswami's model pullback, *ssa-v2* §7.2 (H4) -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X]

/-- A tree per action instance, with the same return carrier. -/
abbrev Code (S T : ActSig) := (a : S.Act) → Tree T.R (S.R a)

def Natural (C : Code S T) : Prop :=
  ∀ (π : FinPerm 𝔸) (a : S.Act), C (π • a) = π • C a

variable (M : Machine 𝔸 T W)

/-- A mixed set of successful and blocked paths can pass this test. A single
faulting or divergent path cannot. -/
def Accepts (c : Tree T.R X) (w : W) : Prop :=
  ¬ M.Faults c w ∧ ¬ M.Diverges c w ∧ ∃ o, M.ExitsTo c w o

open Classical in
noncomputable def collapse (c : Tree T.R X) (w : W) : Option (Set (Res 𝔸 (X × W))) :=
  if Accepts M c w then some {o | M.ExitsTo c w o} else none

noncomputable def pull (C : Code S T) : Machine 𝔸 S W :=
  ⟨fun a w => collapse M (C a) w⟩

/-- Agreement in the direction in which the source does not fault, between
possibly different action signatures. -/
def Preserves (N : Machine 𝔸 S W) (c : Tree S.R X) (d : Tree T.R X) : Prop :=
  ∀ w, ¬ N.Faults c w → N.out c w = M.out d w

variable {Sg : Sig} {I : Model 𝔸 Sg W}

/-- Interpret the syntax in the target model, without a specification ghost. -/
noncomputable def Syntax.code (F : Syntax I) : Code (actSigOf Sg I.base) I.sig :=
  fun ⟨f, a⟩ => match F.body f with
    | none => I.act f a
    | some t => t.den (PUnit.unit, a)

end SSA.Ref.ImplementationMaps
