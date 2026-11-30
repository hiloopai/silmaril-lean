module

public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Background
public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Defs

/-! Reusable checked fixture for `f (0 + 0) < f 0`. -/

@[expose] public section

namespace Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.RefutationExample

open Silmaril.Logic.Institution.Examples

inductive Op : (n : Nat) → (Fin n → Uflia.SortCode Unit) → Uflia.SortCode Unit → Type
  | f : Op 1 (fun _ => .int) .int

abbrev signature : Uflia.Signature Unit := ⟨Op⟩

def assertion : Uflia.Formula signature :=
  let zero := Uflia.Term.integer (A := signature) 0
  let f (t : Uflia.Term signature .int) : Uflia.Term signature .int :=
    .app (.uf Op.f) (fun _ => t)
  let sum : Uflia.Term signature .int := .app .add (fun _ => zero)
  .app .lt (Fin.cons (f sum) (fun _ => f zero))

def ltIrreflSentence : FOL.Sentence (builtinLanguage Unit).toFOL :=
  let right := builtinLanguage Unit
  let x : EQ.Term right.toFOL.toSignature (fun _ : Fin 1 => .int) .int := .var 0
  let cmp : EQ.Term right.toFOL.toSignature (fun _ : Fin 1 => .int) .bool :=
    .app Uflia.Operation.lt (fun _ => x)
  let tt : EQ.Term right.toFOL.toSignature (fun _ : Fin 1 => .int) .bool :=
    .app (n := 0) (w := Fin.elim0) (.boolean true) (fun i => i.elim0)
  ⟨Fin.elim0, .all (funext fun i => i.elim0) (.not (.eq cmp tt))⟩

/-- The arithmetic side uses `x + 0 = x` and the irreflexivity of strict comparison. -/
def theory : Set (FOL.Sentence (builtinLanguage Unit).toFOL) :=
  {addZeroSentence Unit, ltIrreflSentence}

abbrev ProofEvidence := Evidence (A := signature)
  (fun Δ Φ => PLift (¬ SideSat ∅ Δ Φ)) (fun Δ Ψ => PLift (¬ SideSat theory Δ Ψ))

/-- Use a Lean proof as the local certificate in the fixtures. -/
def proofChecker {P : Type} {judgment : P → Prop} :
    SoundChecker judgment (fun p => PLift (judgment p)) where
  check _ _ := true
  sound {_ e} _ := e.down

end Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.RefutationExample
