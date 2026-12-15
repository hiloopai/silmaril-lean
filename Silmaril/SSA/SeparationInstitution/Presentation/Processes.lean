module

public import Silmaril.SSA.SeparationInstitution.Thms
public import Silmaril.SSA.SeparationInstitution.Presentation.Thms

/-! # Instantiating the institution by transition systems with arbitrary exits -/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution

open Silmaril.Logic.Separation (Resource)

abbrev Vocabulary.Proc (V : Vocabulary) (R : Resource) := Process R V.Shared V.Exit

/-- Interpret the fixed operators by process constructors. No locality or
correctness of the operators is assumed. -/
def processSemantics (V : Vocabulary) (k : ∀ R, V.Constant → V.Proc R)
    (b : ∀ R, V.Binary → V.Proc R → V.Proc R → V.Proc R) : Semantics V where
  World := Resource
  resource := id
  Code := V.Proc
  const := k
  app := b
  valid _ := Process.Triple

variable {V : Vocabulary} {A : Signature V} {k : ∀ R, V.Constant → V.Proc R}
  {b : ∀ R, V.Binary → V.Proc R → V.Proc R → V.Proc R}

/-- Pointwise correspondence with the greatest safety predicate. -/
theorem satisfies_iff_safe (M : Model (processSemantics V k b) A)
    (i : V.Shared → Formula A) (p : Formula A) (t : Term A) (q : V.Exit → Formula A) :
    (Sentence.triple i p t q).Satisfies M ↔
      p.denote M.base ⊆ Process.safe (t.eval M) (fun s => (i s).denote M.base)
        (fun x => (q x).denote M.base) (t.eval M).start :=
  Process.triple_iff_safe

theorem entails_frame {H : Set (Sentence A)} {i : V.Shared → Formula A} {p : Formula A}
    {t : Term A} {q : V.Exit → Formula A} (f : Formula A)
    (h : ((institution (processSemantics V k b)).obj A).Entails H (.triple i p t q)) :
    ((institution (processSemantics V k b)).obj A).Entails H
      (.triple i (.sep p f) t (fun x => .sep (q x) f)) :=
  fun M hM => Process.Triple.frame (h M hM) (f.denote (Model.base M))

end Silmaril.SSA.SeparationInstitution
