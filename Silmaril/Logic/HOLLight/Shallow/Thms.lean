module

public import Silmaril.Logic.HOLLight.Shallow.Defs
public import Silmaril.Logic.HOLLight.Soundness.Thms

/-!
# Exact denotation and soundness for shallow HOL

A quotation preserves the value at *every* environment. In particular
interpreting its checked syntax recovers the Lean function extensionally.
The converse round trip retains the chosen syntax, without asserting uniqueness
of syntax or definability of arbitrary Lean functions.
-/

@[expose] public section

namespace Silmaril.Logic.HOLLight

universe u

variable {sig : Signature} {Γ : List Ty} {A B : Ty}

@[simp] theorem Carrier.ofProp_truth (b : Carrier.bool.{u}) :
    Carrier.ofProp (Carrier.Truth b) = b :=
  Carrier.bool_ext (Carrier.truth_ofProp _)

namespace Shallow.Quote

variable {e : Term.{u} sig Γ A} {p : Term.{u} sig [] .bool}

theorem eval_iff (q : Quote sig Γ A e) (M : Model.{u} sig) (ρ : TypeValuation.{u})
    (ν : FreeEnv M ρ) (η : BoundEnv M ρ Γ) (v : Value M ρ A) :
    Eval M ρ ν η q.term A v ↔ v = e M ρ ν η :=
  ⟨fun h => h.unique (q.eval M ρ ν η), fun h => h.symm ▸ q.eval M ρ ν η⟩

@[simp] theorem denote_toChecked (q : Quote sig Γ A e) : q.toChecked.denote = e := by
  funext M ρ ν η
  exact (q.toChecked.eval_denote M ρ ν η).unique (q.eval M ρ ν η)

@[simp] theorem toChecked_ofChecked (t : Checked sig Γ A) :
    (ofChecked.{u} t).toChecked = t := rfl

theorem holds_iff (q : Quote sig [] .bool p) (M : Model.{u} sig) (ρ : TypeValuation.{u})
    (ν : FreeEnv M ρ) : Holds M ρ ν q.term ↔ Carrier.Truth (p M ρ ν BoundEnv.empty) :=
  ⟨fun ⟨_, hv, ht⟩ => hv.unique (q.eval M ρ ν _) ▸ ht, fun ht => ⟨_, q.eval M ρ ν _, ht⟩⟩

/-- Kernel soundness with a Lean conclusion at the same point as the hypotheses. -/
theorem sound (q : Quote sig [] .bool p) {Δ : Theory} {H : Hyps}
    (d : Derives sig Δ H q.term) (M : Model.{u} sig) (hM : Models M Δ)
    (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ) (hH : HypsTrue M ρ ν H) :
    Carrier.Truth (p M ρ ν BoundEnv.empty) :=
  (q.holds_iff M ρ ν).mp (d.sound M hM ρ ν hH)

end Shallow.Quote

namespace Checked

variable (M : Model.{u} sig) (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ) (η : BoundEnv M ρ Γ)

theorem eval_iff (t : Checked sig Γ A) (v : Value M ρ A) :
    Eval M ρ ν η t.term A v ↔ v = t.denote M ρ ν η :=
  (Shallow.Quote.ofChecked t).eval_iff M ρ ν η v

theorem holds_iff (t : Checked sig [] .bool) :
    Holds M ρ ν t.term ↔ Carrier.Truth (t.denote M ρ ν BoundEnv.empty) :=
  (Shallow.Quote.ofChecked t).holds_iff M ρ ν

theorem denote_bvar (i : Nat) (hi : Γ[i]? = some A) (wf : A.WellFormed sig.tyOps) :
    (mk (.bvar i) (.bvar hi wf)).denote M ρ ν η = η i A hi :=
  (eval_denote _ M ρ ν η).unique (.bvar η hi wf)

theorem denote_fvar (n : Nat) (wf : A.WellFormed sig.tyOps) :
    (mk (.fvar n A) (.fvar n wf)).denote M ρ ν η = ν n A :=
  (eval_denote _ M ρ ν η).unique (.fvar η n wf)

/-- The three `ConstEval` constructors give equality, choice and scheme instantiation. -/
theorem denote_const {c : Const} {v : Value M ρ A} (hc : ConstEval M ρ c A v) :
    (mk (.const c) (.const hc.typing)).denote M ρ ν η = v :=
  (eval_denote _ M ρ ν η).unique (.const η hc)

theorem denote_app (f : Checked sig Γ (.arr A B)) (x : Checked sig Γ A) :
    (mk (.app f.term x.term) (.app f.typing x.typing)).denote M ρ ν η =
      f.denote M ρ ν η (x.denote M ρ ν η) :=
  (eval_denote _ M ρ ν η).unique (.app (f.eval_denote M ρ ν η) (x.eval_denote M ρ ν η))

theorem denote_lam (wf : A.WellFormed sig.tyOps) (b : Checked sig (A :: Γ) B) :
    (mk (.lam A b.term) (.lam wf b.typing)).denote M ρ ν η = fun a => b.denote M ρ ν (η.extend a) :=
  (eval_denote _ M ρ ν η).unique (.lam wf (fun a => b.eval_denote M ρ ν (η.extend a)))

theorem denote_open (b : Checked sig (A :: Γ) B) (x : Checked sig Γ A) :
    (mk (b.term.open x.term) (b.typing.open x.typing)).denote M ρ ν η =
      b.denote M ρ ν (η.extend (x.denote M ρ ν η)) :=
  (eval_denote _ M ρ ν η).unique ((b.eval_denote M ρ ν _).open (x.eval_denote M ρ ν η))

/-- Interpret each replacement in the target environment. The source environment
only needs to agree on variables of well-formed types. -/
theorem denote_freeSubst (t : Checked sig Γ A) (σ : Nat → Ty → Tm)
    (hσ : ∀ n B, B.WellFormed sig.tyOps → HasType sig Γ (σ n B) B)
    (μ : FreeEnv M ρ) (hμ : ∀ n B wf, (mk _ (hσ n B wf)).denote M ρ ν η = μ n B) :
    (mk (t.term.freeSubst σ) (t.typing.freeSubst σ hσ)).denote M ρ ν η = t.denote M ρ μ η :=
  (eval_denote _ M ρ ν η).unique ((t.eval_denote M ρ μ η).freeSubst σ ν
    (fun n B wf => hμ n B wf ▸ (mk _ (hσ n B wf)).eval_denote M ρ ν η))

/-- Pullback handles collisions between formerly distinct typed names.
`forward` transports the value along the type interpretation of substitution. -/
theorem denote_tySubst (t : Checked sig Γ A) (σ : Nat → Ty)
    (hσ : ∀ i, (σ i).WellFormed sig.tyOps) (η' : BoundEnv M ρ (Γ.map (Ty.subst σ))) :
    (mk (t.term.tySubst σ) (t.typing.tySubst σ hσ)).denote M ρ ν η' =
      TypeSubstitution.forward (t.denote M (TypeSubstitution.valuation M ρ σ)
        (TypeSubstitution.freeEnv σ ν) (TypeSubstitution.boundEnv σ η')) :=
  (eval_denote _ M ρ ν η').unique (((Shallow.Quote.ofChecked t).tySubst σ hσ).eval M ρ ν η')

end Checked
end Silmaril.Logic.HOLLight
