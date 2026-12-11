module

public import Silmaril.Logic.HOLLight.Semantics.Logic
public import Silmaril.Logic.HOLLight.Semantics.TypeSubstitution

/-!
# Shallow HOL and certified quotation

At a valuation, use Lean functions and the existing `Carrier` operations.
`Shallow.Term` abstracts over the model and environments. A `Shallow.Quote`
supplies *one* checked HOL term for such a family, uniformly in those
arguments. Its constructors build syntax and evaluation proofs together.
-/

@[expose] public section

namespace Silmaril.Logic.HOLLight

universe u

namespace Shallow

/-- A Lean expression with the semantic arguments of an open HOL term. -/
abbrev Term (sig : Signature) (Γ : List Ty) (A : Ty) :=
  (M : Model.{u} sig) → (ρ : TypeValuation.{u}) → FreeEnv M ρ → BoundEnv M ρ Γ → Value M ρ A

/-- A checked representative of an independently specified Lean expression. -/
structure Quote (sig : Signature) (Γ : List Ty) (A : Ty) (e : Term.{u} sig Γ A)
    extends Checked sig Γ A where
  eval : ∀ M ρ ν η, Eval M ρ ν η term A (e M ρ ν η)

/-! Scoping the macros keeps HOL Booleans separate from Lean propositions.
The binder domains are nonempty carriers. Their bodies are ordinary Lean terms. -/

scoped macro "∀ₕ " x:ident " : " A:term ", " p:term : term =>
  `(Carrier.all $A (fun $x => $p))

scoped macro "∃ₕ " x:ident " : " A:term ", " p:term : term =>
  `(Carrier.ex $A (fun $x => $p))

scoped macro "εₕ " x:ident " : " A:term ", " p:term : term =>
  `(Carrier.choose $A (fun $x => $p))

scoped notation:50 x:51 " =ₕ " y:51 => Carrier.ofProp (x = y)
scoped prefix:40 "¬ₕ " => Carrier.neg
scoped infixr:35 " ∧ₕ " => Carrier.conj
scoped infixr:30 " ∨ₕ " => Carrier.disj
scoped infixr:25 " ⟹ₕ " => Carrier.imp

end Shallow

variable {sig : Signature} {Γ : List Ty} {A B : Ty}

/-- Interpret in any bound context. Evaluation has a unique result. -/
noncomputable def Checked.denote (t : Checked sig Γ A) : Shallow.Term.{u} sig Γ A :=
  fun M ρ ν η => Classical.choose (t.typing.eval_exists M ρ ν η)

theorem Checked.eval_denote (t : Checked sig Γ A) (M : Model.{u} sig)
    (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ) (η : BoundEnv M ρ Γ) :
    Eval M ρ ν η t.term A (t.denote M ρ ν η) :=
  Classical.choose_spec (t.typing.eval_exists M ρ ν η)

namespace Shallow.Quote

/-- Embed existing deep syntax, retaining its exact representative. -/
def ofChecked (t : Checked sig Γ A) : Quote sig Γ A t.denote.{u} :=
  ⟨t, t.eval_denote⟩

def bvar (i : Nat) (hi : Γ[i]? = some A) (wf : A.WellFormed sig.tyOps) :
    Quote.{u} sig Γ A (fun _ _ _ η => η i A hi) :=
  ⟨⟨.bvar i, .bvar hi wf⟩, fun _ _ _ η => .bvar η hi wf⟩

def fvar (n : Nat) (wf : A.WellFormed sig.tyOps) :
    Quote.{u} sig Γ A (fun _ _ ν _ => ν n A) :=
  ⟨⟨.fvar n A, .fvar n wf⟩, fun _ _ _ η => .fvar η n wf⟩

def eqConst (wf : A.WellFormed sig.tyOps) :
    Quote.{u} sig Γ (.arr A (.arr A .bool)) (fun M ρ _ _ => Carrier.eq (Value M ρ A)) :=
  ⟨⟨.const (.eq A), .const (.eq wf)⟩, fun _ _ _ η => .const η (.eq wf)⟩

def selectConst (wf : A.WellFormed sig.tyOps) :
    Quote.{u} sig Γ (.arr (.arr A .bool) A) (fun M ρ _ _ => Carrier.choose (Value M ρ A)) :=
  ⟨⟨.const (.select A), .const (.select wf)⟩, fun _ _ _ η => .const η (.select wf)⟩

/-- Instantiate a declared constant scheme with well-formed HOL type arguments. -/
def user {n : Nat} {s : Scheme} (lookup : sig.consts[n]? = some s)
    (scheme : s.WellFormed sig.tyOps) (args : List Ty) (arity : args.length = s.arity)
    (wf : ∀ T ∈ args, T.WellFormed sig.tyOps) :
    Quote.{u} sig Γ (s.body.instantiate args)
      (fun M ρ _ _ => M.constantInstance ρ lookup scheme.2 args arity) :=
  ⟨⟨.const (.user n args), .const (.user lookup scheme arity wf)⟩,
    fun _ _ _ η => .const η (.user lookup scheme arity wf)⟩

variable {f : Term.{u} sig Γ (.arr A B)} {x y : Term.{u} sig Γ A}
  {body : Term.{u} sig (A :: Γ) B}

def app (F : Quote sig Γ (.arr A B) f) (X : Quote sig Γ A x) :
    Quote sig Γ B (fun M ρ ν η => f M ρ ν η (x M ρ ν η)) :=
  ⟨⟨.app F.term X.term, .app F.typing X.typing⟩,
    fun M ρ ν η => .app (F.eval M ρ ν η) (X.eval M ρ ν η)⟩

def lam (wf : A.WellFormed sig.tyOps) (t : Quote sig (A :: Γ) B body) :
    Quote sig Γ (.arr A B) (fun M ρ ν η a => body M ρ ν (η.extend a)) :=
  ⟨⟨.lam A t.term, .lam wf t.typing⟩,
    fun M ρ ν η => .lam wf (fun a => t.eval M ρ ν (η.extend a))⟩

/-- Open the innermost binder by capture-avoiding substitution. -/
def «open» (t : Quote sig (A :: Γ) B body) (X : Quote sig Γ A x) :
    Quote sig Γ B (fun M ρ ν η => body M ρ ν (η.extend (x M ρ ν η))) :=
  ⟨⟨t.term.open X.term, t.typing.open X.typing⟩,
    fun M ρ ν η => (t.eval M ρ ν _).open (X.eval M ρ ν η)⟩

def equal (X : Quote sig Γ A x) (Y : Quote sig Γ A y) :
    Quote sig Γ .bool (fun M ρ ν η => Carrier.eq (Value M ρ A) (x M ρ ν η) (y M ρ ν η)) :=
  ⟨⟨Tm.equal A X.term Y.term, .equal X.typing.wf X.typing Y.typing⟩,
    fun M ρ ν η => (X.eval M ρ ν η).equal (Y.eval M ρ ν η)⟩

variable {p q : Term.{u} sig Γ .bool} {pred : Term.{u} sig Γ (.arr A .bool)}

def truth : Quote.{u} sig Γ .bool (fun _ _ _ _ => Carrier.truth) :=
  ⟨⟨Tm.truth, .truth⟩, fun _ _ _ _ => .truth⟩

def falsity : Quote.{u} sig Γ .bool (fun _ _ _ _ => Carrier.falsity) :=
  ⟨⟨Tm.falsity, .falsity⟩, fun _ _ _ _ => .falsity⟩

def neg (P : Quote sig Γ .bool p) :
    Quote sig Γ .bool (fun M ρ ν η => Carrier.neg (p M ρ ν η)) :=
  ⟨⟨Tm.neg P.term, P.typing.neg⟩, fun M ρ ν η => (P.eval M ρ ν η).neg⟩

def conj (P : Quote sig Γ .bool p) (Q : Quote sig Γ .bool q) :
    Quote sig Γ .bool (fun M ρ ν η => Carrier.conj (p M ρ ν η) (q M ρ ν η)) :=
  ⟨⟨Tm.conj P.term Q.term, P.typing.conj Q.typing⟩,
    fun M ρ ν η => (P.eval M ρ ν η).conj (Q.eval M ρ ν η)⟩

def disj (P : Quote sig Γ .bool p) (Q : Quote sig Γ .bool q) :
    Quote sig Γ .bool (fun M ρ ν η => Carrier.disj (p M ρ ν η) (q M ρ ν η)) :=
  ⟨⟨Tm.disj P.term Q.term, P.typing.disj Q.typing⟩,
    fun M ρ ν η => (P.eval M ρ ν η).disj (Q.eval M ρ ν η)⟩

def imp (P : Quote sig Γ .bool p) (Q : Quote sig Γ .bool q) :
    Quote sig Γ .bool (fun M ρ ν η => Carrier.imp (p M ρ ν η) (q M ρ ν η)) :=
  ⟨⟨Tm.imp P.term Q.term, P.typing.imp Q.typing⟩,
    fun M ρ ν η => (P.eval M ρ ν η).imp (Q.eval M ρ ν η)⟩

def all (P : Quote sig Γ (.arr A .bool) pred) :
    Quote sig Γ .bool (fun M ρ ν η => Carrier.all (Value M ρ A) (pred M ρ ν η)) :=
  ⟨⟨Tm.all A P.term, .all P.typing.wf.1 P.typing⟩,
    fun M ρ ν η => Eval.all P.typing.wf.1 (P.eval M ρ ν η)⟩

def ex (P : Quote sig Γ (.arr A .bool) pred) :
    Quote sig Γ .bool (fun M ρ ν η => Carrier.ex (Value M ρ A) (pred M ρ ν η)) :=
  ⟨⟨Tm.ex A P.term, .ex P.typing.wf.1 P.typing⟩,
    fun M ρ ν η => Eval.ex P.typing.wf.1 (P.eval M ρ ν η)⟩

def select (P : Quote sig Γ (.arr A .bool) pred) :
    Quote sig Γ A (fun M ρ ν η => Carrier.choose (Value M ρ A) (pred M ρ ν η)) :=
  ⟨⟨Tm.select A P.term, .select P.typing.wf.1 P.typing⟩,
    fun M ρ ν η => (P.eval M ρ ν η).select⟩

/-- Instantiate a schematic quotation, pulling back both variable environments. -/
def tySubst {e : Term.{u} sig Γ A} (q : Quote sig Γ A e) (σ : Nat → Ty)
    (wf : ∀ i, (σ i).WellFormed sig.tyOps) :
    Quote sig (Γ.map (Ty.subst σ)) (A.subst σ) (fun M ρ ν η =>
      TypeSubstitution.forward (e M (TypeSubstitution.valuation M ρ σ)
        (TypeSubstitution.freeEnv σ ν) (TypeSubstitution.boundEnv σ η))) where
  term := q.term.tySubst σ
  typing := q.typing.tySubst σ wf
  eval M ρ ν η := by
    obtain ⟨v, hv, he⟩ := (q.eval M _ _ _).tySubst_pullback (ν := ν) (η := η) wf
    exact eq_of_heq (he.symm.trans (TypeSubstitution.forward_heq _)) ▸ hv

end Shallow.Quote
end Silmaril.Logic.HOLLight
