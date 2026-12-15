module

public import Silmaril.SSA.SeparationInstitution.Presentation.Processes

/-! # A proof calculus for interleaving programs with a static mutex -/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.MutexLogic

open Silmaril.Logic

inductive Operation | acquire | release
inductive Composition | seq | forkJoin

abbrev vocabulary : Vocabulary := ⟨Bool, Unit, Operation, Composition⟩

/-- Models interpret program names by arbitrary processes, including unsafe
ones. The four structured constructs have fixed operational interpretations. -/
def semantics : Semantics vocabulary :=
  processSemantics vocabulary
    (fun R op => match op with
      | .acquire => Mutex.acquire R
      | .release => Mutex.release R)
    (fun _ op => match op with
      | .seq => Process.seq
      | .forkJoin => Process.forkJoin)

variable {A : Signature vocabulary}

def bank (l : Formula A) (locked : Bool) : Formula A := if locked then .emp else l

def exclusive (l : Formula A) : Sentence A :=
  .entails ⟨.sep l l, .conj .emp (.neg .emp)⟩

def judgment (i : Bool → Formula A) (p : Formula A) (t : Term A) (q : Formula A) :
    Sentence A := .triple i p t (fun _ => q)

def critical (t : Term A) : Term A :=
  .app .seq (.const .acquire) (.app .seq t (.const .release))

/-- Program contracts may be assumed in the theory. Assertion entailments
may additionally be discharged in Silmaril's base separation institution. -/
inductive Derives (H : Set (Sentence A)) : Sentence A → Prop where
  | hyp {s} : s ∈ H → Derives H s
  | base {e} : (Separation.baseInstitution.obj A.assertions).Entails
      {a | Sentence.entails a ∈ H} e → Derives H (.entails e)
  | consequence {i p q p' q' t} :
      Derives H (.entails ⟨p', p⟩) → Derives H (judgment i p t q) →
      Derives H (.entails ⟨q, q'⟩) → Derives H (judgment i p' t q')
  | frame {i p t q} (f : Formula A) :
      Derives H (judgment i p t q) → Derives H (judgment i (.sep p f) t (.sep q f))
  | seq {i p q r t u} :
      Derives H (judgment i p t q) → Derives H (judgment i q u r) →
      Derives H (judgment i p (.app .seq t u) r)
  | forkJoin {i p q p' q' t u} :
      Derives H (judgment i p t q) → Derives H (judgment i p' u q') →
      Derives H (judgment i (.sep p p') (.app .forkJoin t u) (.sep q q'))
  | acquire (l : Formula A) : Derives H (judgment (bank l) .emp (.const .acquire) l)
  | release {l} : Derives H (exclusive l) →
      Derives H (judgment (bank l) l (.const .release) .emp)

end Silmaril.SSA.SeparationInstitution.MutexLogic
