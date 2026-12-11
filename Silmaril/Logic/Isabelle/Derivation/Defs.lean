module

public import Silmaril.Logic.Isabelle.Institution.Thms
public import Silmaril.Logic.Consequence.Translation.Thms

@[expose] public section

/-! # Proof objects for the Isabelle/Pure fragment -/

namespace Silmaril.Logic.Isabelle.Derivation

open HOLLight Institution Isabelle.Pure Consequence
open Institution.Metatheory (HolSig)

/-- A signature, additional global premises, a bound variable context and local assumptions. -/
structure Context where
  sig : HolSig
  premises : Set (Sentence sig)
  bound : List Ty
  localHyps : List Formula

def Context.global (S : HolSig) (P : Set (Sentence S)) : Context := ⟨S, P, [], []⟩

/-- The existing deduction relation on all judgments, in the pointwise inclusion lattice. -/
def judgments (A : Axioms) : System Context Formula :=
  fun x => Derives (A.obj x.sig ∪ x.premises) x.bound x.localHyps

/-- A tree indexed by its full sequent. Global leaves distinguish axioms from premises
even when they overlap. Typing and membership evidence remain proof-irrelevant. -/
inductive Proof {S : HolSig} (E P : Set (Sentence S)) : List Ty → List Formula → Formula → Type
  | extra (φ : Sentence S) (h : φ ∈ E) : Proof E P [] [] φ.val
  | premise (φ : Sentence S) (h : φ ∈ P) : Proof E P [] [] φ.val
  | reuse {Γ H p} : Proof E P [] [] p → Proof E P Γ H p
  | hyp {Γ H p} (hp : p.WellFormed S Γ) (h : p ∈ H) : Proof E P Γ H p
  | impI {Γ H p q} (hp : p.WellFormed S Γ) :
      Proof E P Γ (p :: H) q → Proof E P Γ H (.imp p q)
  | impE {Γ H p q} : Proof E P Γ H (.imp p q) → Proof E P Γ H p → Proof E P Γ H q
  | propEqI {Γ H p q} :
      Proof E P Γ H (.imp p q) → Proof E P Γ H (.imp q p) → Proof E P Γ H (.propEq p q)
  | propEqE {Γ H p q} : Proof E P Γ H (.propEq p q) → Proof E P Γ H p → Proof E P Γ H q
  | propEqSymm {Γ H p q} : Proof E P Γ H (.propEq p q) → Proof E P Γ H (.propEq q p)
  | refl {Γ H A t} (ht : HasType S.sig Γ t A) : Proof E P Γ H (.eq A t t)
  | substEq {Γ H A s t} {p : Formula} (hp : p.WellFormed S (A :: Γ)) :
      Proof E P Γ H (.eq A s t) → Proof E P Γ H (p.instantiate s) →
      Proof E P Γ H (p.instantiate t)
  | allI {Γ H A p} (hA : A.WellFormed S.sig.tyOps) (hH : ∀ q ∈ H, q.WellFormed S Γ) :
      Proof E P (A :: Γ) (H.map Formula.weaken) p → Proof E P Γ H (.all A p)
  | allE {Γ H A p t} (ht : HasType S.sig Γ t A) :
      Proof E P Γ H (.all A p) → Proof E P Γ H (p.instantiate t)

def proofs (A : Axioms) : WSystem Context Formula :=
  fun x => Proof (A.obj x.sig) x.premises x.bound x.localHyps

/-- Objects in the existing category of witness translations. -/
def system (A : Axioms) : WSys := ⟨Context, Formula, proofs A⟩

namespace Proof

variable {S T : HolSig} {E P : Set (Sentence S)} {F Q : Set (Sentence T)}

/-- Interpret both kinds of global leaf by closed deductions. Recursion preserves
discharge, substitution, and the shift of local assumptions under generalization. -/
def bind (h : S ≤ T)
    (e : ∀ φ ∈ E, Proof F Q [] [] φ.val) (b : ∀ φ ∈ P, Proof F Q [] [] φ.val) :
    {Γ : List Ty} → {H : List Formula} → {p : Formula} → Proof E P Γ H p → Proof F Q Γ H p
  | _, _, _, .extra φ hm => e φ hm
  | _, _, _, .premise φ hm => b φ hm
  | _, _, _, .reuse d => .reuse (bind h e b d)
  | _, _, _, .hyp hp hm => .hyp (hp.of_le h) hm
  | _, _, _, .impI hp d => .impI (hp.of_le h) (bind h e b d)
  | _, _, _, .impE d d' => .impE (bind h e b d) (bind h e b d')
  | _, _, _, .propEqI d d' => .propEqI (bind h e b d) (bind h e b d')
  | _, _, _, .propEqE d d' => .propEqE (bind h e b d) (bind h e b d')
  | _, _, _, .propEqSymm d => .propEqSymm (bind h e b d)
  | _, _, _, .refl ht => .refl (Metatheory.HOL.hasType_of_le h ht)
  | _, _, _, .substEq hp d d' => .substEq (hp.of_le h) (bind h e b d) (bind h e b d')
  | _, _, _, .allI hA hH d => .allI (Metatheory.HOL.Ty.wellFormed_of_prefix h.1 hA)
      (fun q hq => (hH q hq).of_le h) (bind h e b d)
  | _, _, _, .allE ht d => .allE (Metatheory.HOL.hasType_of_le h ht) (bind h e b d)

end Proof
end Silmaril.Logic.Isabelle.Derivation
