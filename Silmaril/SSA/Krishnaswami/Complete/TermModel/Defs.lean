module

public import Silmaril.SSA.Krishnaswami.Cat.IndexedFreyd.Thms
public import Silmaril.SSA.Krishnaswami.Complete.SynCat.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/TermModel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The term model of λ_iter (completeness of λ_iter, stage 2)

`Syn.K S` is an indexed Elgot Freyd category over the syntactic category `Syn S`
(`SSA/Complete/SynCat.lean`).  A computation of type `A` in context `Δ` is a term in one
variable, `p : Δ ⊢ a : A`, up to provable equality `Eqv` — the equational theory of
`SSA/Iter/Eqv.lean`, unchanged.  Writing `[a]` for the class of `a`:

* `reidx [u] [f] = [f⟨u⟩]`                                       (`Syn.reidx_mk`)
* `pure [v] = [v.up]`                                             (`Syn.pureK_mk`)
* `bind [f] [g] = [let x = f; g⟨(p, x)⟩]`                          (`Syn.bind_mk`, `Tm.bindT`)
* `case [g₁] [g₂] = [case π₂ p {ιl a. g₁⟨(π₁ p, a)⟩; ιr b. g₂⟨(π₁ p, b)⟩}]`
                                                                  (`Syn.caseK_mk`, `Tm.caseT`)
* `abort = [abort (π₂ p)]`                                        (`Syn.abortK`, `Tm.abortT`)
* `iter [g] = [iter (π₂ p) {x. g⟨(π₁ p, x)⟩}]`                     (`Syn.iterK_mk`, `Tm.iterT`)

Every law of `IndexedElgotFreyd` is the corresponding provable equality of
`SSA/Complete/Ops.lean`, whose docstrings name the rules of λ_iter used: (R) holds by identities
of terms, (F1) by let-β and let-η, (F2) by let-assoc, (F3) and (F5) by pair-β alone (to contract
the projections of the pairs that whiskering introduces), (F4) by case-β and the strong η-rules
for sums and the empty type, (E1) by iter-β, (E2) by let-iter, (E3) by codiag, (E4) by unif.
-/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

open Tm

namespace Syn

/-- Computations of the term model: terms in one variable up to provable equality. -/
def KHom (S : Sig) (Δ A : Syn S) : Type := Quotient (Eqv.setoid S [Δ] A)

/-- The computation of the term model denoted by a term in one variable. -/
def kmk {Δ A : Syn S} (a : Tm S .imp [Δ] A) : KHom S Δ A := Quotient.mk _ a

theorem kmk_eq_kmk {Δ A : Syn S} {a a' : Tm S .imp [Δ] A} : kmk a = kmk a' ↔ Eqv a a' :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- Every computation of the term model is the class of a term. -/
theorem kind {Δ A : Syn S} {P : KHom S Δ A → Prop} (h : ∀ a, P (kmk a)) (f : KHom S Δ A) :
    P f :=
  Quotient.inductionOn f h

/-! ## The operations -/

/-- Reindexing: substitution. -/
def reidx {Δ' Δ A : Syn S} (u : Δ' ⟶ Δ) (f : KHom S Δ A) : KHom S Δ' A :=
  Quotient.map₂ (fun (u : Tm S .pure [Δ'] Δ) (f : Tm S .imp [Δ] A) => f.inst u)
    (fun _ _ hu _ _ hf => Eqv.inst_congr hf hu) u f

/-- Pure computations: subsumption. -/
def pureK {Δ A : Syn S} (v : Δ ⟶ A) : KHom S Δ A :=
  Quotient.map (fun (v : Tm S .pure [Δ] A) => (v.up : Tm S .imp [Δ] A)) (fun _ _ h => h) v

/-- Sequencing: `let`. -/
def bind {Δ A B : Syn S} (f : KHom S Δ A) (g : KHom S (Δ ⊗ A) B) : KHom S Δ B :=
  Quotient.map₂ (fun (f : Tm S .imp [Δ] A) (g : Tm S .imp [.prod Δ A] B) => bindT f g)
    (fun _ _ hf _ _ hg => Eqv.bindT_congr hf hg) f g

/-- Copairing: `case`. -/
def caseK {Δ A B C : Syn S} (g₁ : KHom S (Δ ⊗ A) C) (g₂ : KHom S (Δ ⊗ B) C) :
    KHom S (Δ ⊗ (A ⊕ₒ B)) C :=
  Quotient.map₂
    (fun (g₁ : Tm S .imp [.prod Δ A] C) (g₂ : Tm S .imp [.prod Δ B] C) => caseT g₁ g₂)
    (fun _ _ h₁ _ _ h₂ => Eqv.caseT_congr h₁ h₂) g₁ g₂

/-- The computation out of `Δ × 0`: `abort`. -/
def abortK {Δ C : Syn S} : KHom S (Δ ⊗ (Distributive.zero : Syn S)) C :=
  kmk (abortT : Tm S .imp [.prod Δ .zero] C)

/-- Iteration: `iter`. -/
def iterK {Δ A B : Syn S} (g : KHom S (Δ ⊗ A) (B ⊕ₒ A)) : KHom S (Δ ⊗ A) B :=
  Quotient.map (fun (g : Tm S .imp [.prod Δ A] (.sum B A)) => iterT g)
    (fun _ _ h => Eqv.iterT_congr h) g

@[synmk] theorem reidx_mk {Δ' Δ A : Syn S} (u : Tm S .pure [Δ'] Δ) (f : Tm S .imp [Δ] A) :
    reidx (mk u) (kmk f) = kmk (f.inst u) := rfl

@[synmk] theorem pureK_mk {Δ A : Syn S} (v : Tm S .pure [Δ] A) :
    pureK (mk v) = kmk (v.up : Tm S .imp [Δ] A) := rfl

@[synmk] theorem bind_mk {Δ A B : Syn S} (f : Tm S .imp [Δ] A) (g : Tm S .imp [.prod Δ A] B) :
    bind (kmk f) (kmk g : KHom S (Δ ⊗ A) B) = kmk (bindT f g) := rfl

@[synmk] theorem caseK_mk {Δ A B C : Syn S} (g₁ : Tm S .imp [.prod Δ A] C)
    (g₂ : Tm S .imp [.prod Δ B] C) :
    caseK (kmk g₁ : KHom S (Δ ⊗ A) C) (kmk g₂ : KHom S (Δ ⊗ B) C) = kmk (caseT g₁ g₂) := rfl

@[synmk] theorem iterK_mk {Δ A B : Syn S} (g : Tm S .imp [.prod Δ A] (.sum B A)) :
    iterK (kmk g : KHom S (Δ ⊗ A) (B ⊕ₒ A)) = kmk (iterT g) := rfl

end Syn

end SSA
