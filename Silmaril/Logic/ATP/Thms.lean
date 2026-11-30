module

public import Silmaril.Logic.ATP.Defs
public import Silmaril.Logic.Institution.Solving.Thms
import Silmaril.Proofs.Logic.ATP.Refutation

@[expose] public section

namespace Silmaril.Logic.ATP.Problem

open CategoryTheory Institution

universe u v w m₁ m₂ e i

variable {Sign : Type u} [Category.{v} Sign] {I : Sign ⥤ Room.{w, m₁, m₂}}
  {P : Presentation I} {neg : (I.obj P.sig).Sen → (I.obj P.sig).Sen}

/-- Refuting the given sentences proves the query's judgment if every
countermodel satisfies the chosen negation. -/
theorem valid_of_refutation (p : Problem P) (complete : p.NegationComplete neg)
    (refutes : (I.obj P.sig).Unsatisfiable (p.refutation neg)) : p.Valid :=
  Proofs.Logic.ATP.valid_of_refutation p complete refutes

/-- Exact negation makes theorem validity equivalent to unsatisfiability of the
refutation form. Both conditions are vacuous for a satisfiability query. -/
theorem valid_iff_refutation (p : Problem P) (sound : p.NegationSound neg)
    (complete : p.NegationComplete neg) :
    p.Valid ↔ (I.obj P.sig).Unsatisfiable (p.refutation neg) :=
  Proofs.Logic.ATP.valid_iff_refutation p sound complete

/-- Replay of evidence against the actual refutation sentences proves validity. -/
theorem valid_of_checked_refutation {Input : Type i} {source : Input → Problem P}
    {Evidence : Input → Type e}
    (checker : SoundChecker (fun j => (I.obj P.sig).Unsatisfiable ((source j).refutation neg))
      Evidence)
    {j : Input} {proof : Evidence j} (complete : (source j).NegationComplete neg)
    (accepted : checker.check j proof = true) : (source j).Valid :=
  (source j).valid_of_refutation complete (checker.sound accepted)

/-- The formula-level stage of a refutation pipeline. The backend index keeps
the finite local assertion list available for subsequent encodings. -/
def refutationReduction
    (complete : ∀ p : Problem P, p.NegationComplete neg) :
    SoundReduction (fun p : Problem P => p.Valid) (fun p : Problem P => (I.obj P.sig).Unsatisfiable (p.refutation neg)) :=
  SoundReduction.ofFunction id
    (fun p => p.valid_of_refutation (complete p))

/-- A sound calculus can derive the same theorem query over this presentation. -/
theorem valid_of_derivesOver {L : Metatheory.LogicalSystem.{u, v, w, m₁, m₂} Sign}
    (sound : L.Sound) {P : Presentation L.I} {assumptions : List (L.I.obj P.sig).Sen}
    {φ : (L.I.obj P.sig).Sen} (h : L.DerivesOver P {ψ | ψ ∈ assumptions} φ) :
    (⟨assumptions, .theoremhood φ⟩ : Problem P).Valid :=
  L.derivesOver_sound sound h

end Silmaril.Logic.ATP.Problem
