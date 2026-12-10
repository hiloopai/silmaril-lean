module

public import Silmaril.Logic.HOL4.FromLem.Thms
public import Silmaril.Logic.Lem.Core.Institution.Thms

@[expose] public section

/-! # Universal closure of Lem assertions and fresh type parameters -/

namespace Silmaril.Logic.HOL4.FromLem

open Lem

variable {O : TypeOps} {S : Signature O} {B : Library O} {F : Core.Fragment} {n : Nat}

/-- Bind each local slot with HOL4's universal quantifier. Index zero
remains the innermost variable of the translated body. -/
def quantify {d : Nat} (Γ : Core.Ctx n d)
    (body : ∀ Δ, Slots B Γ Δ → Term S Δ .bool) : Term (n := n) S [] .bool :=
  match d with
  | 0 => body [] fun i => i.elim0
  | _ + 1 => quantify (fun i => Γ i.succ) fun Δ v =>
      Term.all (ty B (Γ 0)) (body (_ :: Δ) (Fin.cases .here fun i => .there (v i)))

/-- Close specialized terms, including terms with monomorphic generated
constants that only exist after grounding. -/
def closeGround {d : Nat} (σ : Fin n → Ty O 0) (Γ : Core.Ctx n d)
    (body : ∀ Δ, Slots B Γ Δ → Term S (Δ.map (Fam.subst σ)) .bool) : Sentence S :=
  match d with
  | 0 => body [] fun i => i.elim0
  | _ + 1 => closeGround σ (fun i => Γ i.succ) fun Δ v =>
      Term.all ((ty B (Γ 0)).subst σ) (body (_ :: Δ) (Fin.cases .here fun i => .there (v i)))

theorem quantify_subst {d : Nat} (σ : Fin n → Ty O 0) (Γ : Core.Ctx n d)
    (body : ∀ Δ, Slots B Γ Δ → Term S Δ .bool) :
    (quantify Γ body).subst σ = closeGround σ Γ (fun Δ v => (body Δ v).subst σ) := by
  induction d with
  | zero => rfl
  | succ d ih => unfold quantify; rw [ih]; rfl

def assertion (L : Link B F S) (p : Core.Sentence F) (σ : Fin p.params → Ty O 0) : Sentence S :=
  (quantify p.ctx fun _ v => translate L p.body v).subst σ

def instances (L : Link B F S) (E : Set (Core.Sentence F)) : Set (Sentence S) :=
  {t | ∃ p ∈ E, ∃ σ, assertion L p σ = t}

/-- Distinct uninterpreted nullary operators let one ground translation
range over all pointed type assignments as its target model varies. -/
structure Parameters (B : Library O) (n : Nat) where
  key : Fin n → QName
  visible : ∀ i, O (key i) = some 0
  external : ∀ i, (key i).thy ≠ "min"
  notNum : ∀ i, key i ≠ ⟨"num", "num"⟩
  notNamed : ∀ i x, key i ≠ B.name x
  injective : Function.Injective key

def Parameters.args (P : Parameters B n) (i : Fin n) : Ty O 0 :=
  .op (P.key i) 0 (P.visible i) (P.external i)

end Silmaril.Logic.HOL4.FromLem
