module

public import Silmaril.Semantics.Evaluator.Category.Defs
import Silmaril.Proofs.Semantics.Evaluator.Category.Composition
import Silmaril.Proofs.Semantics.Evaluator.Category.Embedding
import Silmaril.Proofs.Semantics.Evaluator.Category.Laws

/-!
# Laws for evaluator category morphisms

## Arrow category laws

### Total arrows (`TotalArrow`)

* `TotalArrow.id_comp`: left identity.
* `TotalArrow.comp_id`: right identity.
* `TotalArrow.comp_assoc`: associativity.

All hold by definitional equality (function composition is associative with
`id` as unit).

### Partial arrows (`PartialArrow`)

* `PartialArrow.id_comp`: left identity.
* `PartialArrow.comp_id`: right identity, using `f.flatReason` as the
  identity's reason.
* `PartialArrow.comp_assoc`: associativity.

Left identity is definitional (`(some s).bind f` reduces).  Right identity
and associativity use case analysis on `Option` components.

### Lax arrows (`LaxArrow`)

* `LaxArrow.id_comp`: left identity.
* `LaxArrow.comp_id`: right identity.
* `LaxArrow.comp_assoc`: associativity.

Same function-composition structure as `TotalArrow`; all definitional.

## Hom predicate laws

### Total morphisms

* `TotalHom.id`: the identity functions form a morphism.
* `TotalHom.comp`: composition of total morphisms is a total morphism.

### UB-partial morphisms (Kleisli over Option)

* `PartialHom.id`: `some` on State/Error/Result, `id` on Reason, is the
  identity.
* `PartialHom.comp`: composition uses Kleisli bind on each partial component.

### Embeddings

* `TotalHom.toPartial`: `f ↦ some ∘ f` embeds total into partial.
* `TotalHom.toCombined`: a fixed-Stmt total hom embeds as a combined hom
  with `fStmt = id`.
* `StmtTotalHom.toPartial`: total Stmt maps embed into partial.
* `CombinedTotalHom.toPartial`: combined total embeds into combined partial.

### Lax refinement

* `LaxSquare.of_totalHom`: every `TotalHom` is a `LaxSquare`.
* `LaxSquare.ub_top`: an evaluator that always returns `.ub` laxly refines
  anything.

### Stmt-varying

* `StmtTotalHom.id`, `StmtTotalHom.comp`: category laws.
* `StmtPartialHom.id`: identity with `some`.
-/

@[expose] public section

namespace Silmaril.Semantics.Evaluator.Category

variable {Stmt Stmt' Stmt'' : Type*} {S S' S'' S''' : Type*} {E E' E'' E''' : Type*}
  {Q Q' Q'' Q''' : Type*} {R R' R'' R''' : Type*}

/-! ## TotalArrow category laws -/

theorem TotalArrow.id_comp {a b : StmtEval Stmt S E Q R}
    {c : StmtEval Stmt S' E' Q' R'} (f : TotalArrow a c) :
    (TotalArrow.id a).comp f = f := rfl

theorem TotalArrow.comp_id {a : StmtEval Stmt S E Q R}
    {b : StmtEval Stmt S' E' Q' R'} (f : TotalArrow a b) :
    f.comp (TotalArrow.id b) = f := rfl

theorem TotalArrow.comp_assoc {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {c : StmtEval Stmt S'' E'' Q'' R''} {d : StmtEval Stmt S''' E''' Q''' R'''}
    (f : TotalArrow a b) (g : TotalArrow b c) (h : TotalArrow c d) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

/-! ## PartialArrow category laws -/

theorem PartialArrow.id_comp {a : StmtEval Stmt S E Q R}
    {b : StmtEval Stmt S' E' Q' R'} (f : PartialArrow a b) (q : Q) :
    (PartialArrow.id a q).comp f = f := rfl

theorem PartialArrow.comp_id {a : StmtEval Stmt S E Q R}
    {b : StmtEval Stmt S' E' Q' R'} (f : PartialArrow a b) :
    f.comp (PartialArrow.id b f.flatReason) = f :=
  Proofs.partialArrow_comp_id f

theorem PartialArrow.comp_assoc {a : StmtEval Stmt S E Q R}
    {b : StmtEval Stmt S' E' Q' R'}
    {c : StmtEval Stmt S'' E'' Q'' R''} {d : StmtEval Stmt S''' E''' Q''' R'''}
    (f : PartialArrow a b) (g : PartialArrow b c) (h : PartialArrow c d) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Proofs.partialArrow_comp_assoc f g h

/-! ## LaxArrow category laws -/

theorem LaxArrow.id_comp {a b : StmtEval Stmt S E Q R}
    {c : StmtEval Stmt S' E' Q' R'} (f : LaxArrow a c) :
    (LaxArrow.id a).comp f = f := rfl

theorem LaxArrow.comp_id {a : StmtEval Stmt S E Q R}
    {b : StmtEval Stmt S' E' Q' R'} (f : LaxArrow a b) :
    f.comp (LaxArrow.id b) = f := rfl

theorem LaxArrow.comp_assoc {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {c : StmtEval Stmt S'' E'' Q'' R''} {d : StmtEval Stmt S''' E''' Q''' R'''}
    (f : LaxArrow a b) (g : LaxArrow b c) (h : LaxArrow c d) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

/-! ## TotalHom predicate laws -/

theorem TotalHom.id (e : StmtEval Stmt S E Q R) : TotalHom e e id id id id :=
  ⟨fun _ _ => by simp [EvalOutcome.mapTotal_id]⟩

theorem TotalHom.comp {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {c : StmtEval Stmt S'' E'' Q'' R''}
    {fS : S → S'} {fE : E → E'} {fQ : Q → Q'} {fR : R → R'}
    {gS : S' → S''} {gE : E' → E''} {gQ : Q' → Q''} {gR : R' → R''}
    (h₁ : TotalHom a b fS fE fQ fR) (h₂ : TotalHom b c gS gE gQ gR) :
    TotalHom a c (gS ∘ fS) (gE ∘ fE) (gQ ∘ fQ) (gR ∘ fR) :=
  Proofs.totalHom_comp h₁ h₂

/-! ## PartialHom predicate laws -/

theorem PartialHom.id (e : StmtEval Stmt S E Q R) (flatReason : Q) :
    PartialHom e e some some id some flatReason :=
  ⟨fun stmt s s' hs => by
    have := Option.some.inj hs; subst this
    exact EvalOutcome.mapPartial_some id (fun _ => rfl) _ flatReason⟩

theorem PartialHom.comp {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {c : StmtEval Stmt S'' E'' Q'' R''}
    {fS : S → Option S'} {fE : E → Option E'} {fQ : Q → Q'} {fR : R → Option R'}
    {gS : S' → Option S''} {gE : E' → Option E''} {gQ : Q' → Q''} {gR : R' → Option R''}
    {flatReason : Q'} {flatReason' : Q''}
    (h₁ : PartialHom a b fS fE fQ fR flatReason)
    (h₂ : PartialHom b c gS gE gQ gR flatReason') :
    PartialHom a c (fun s => (fS s).bind gS) (fun e => (fE e).bind gE)
      (gQ ∘ fQ) (fun r => (fR r).bind gR) flatReason' :=
  Proofs.partialHom_comp h₁ h₂

/-! ## Embeddings -/

theorem TotalHom.toPartial {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {fS : S → S'} {fE : E → E'} {fQ : Q → Q'} {fR : R → R'}
    (h : TotalHom a b fS fE fQ fR) (flatReason : Q') :
    PartialHom a b (some ∘ fS) (some ∘ fE) fQ (some ∘ fR) flatReason :=
  Proofs.totalHom_toPartial h flatReason

theorem TotalHom.toCombined {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {fS : S → S'} {fE : E → E'} {fQ : Q → Q'} {fR : R → R'}
    (h : TotalHom a b fS fE fQ fR) :
    CombinedTotalHom a b id fS fE fQ fR :=
  ⟨fun stmt s => h.comm stmt s⟩

theorem StmtTotalHom.toPartial
    {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt' S E Q R}
    {fStmt : Stmt → Stmt'}
    (h : StmtTotalHom a b fStmt) :
    StmtPartialHom a b (some ∘ fStmt) :=
  ⟨fun stmt stmt' hs s => by
    have := Option.some.inj hs; subst this
    exact h.comm stmt s⟩

theorem CombinedTotalHom.toPartial
    {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt' S' E' Q' R'}
    {fStmt : Stmt → Stmt'} {fS : S → S'} {fE : E → E'} {fQ : Q → Q'}
    {fR : R → R'}
    (h : CombinedTotalHom a b fStmt fS fE fQ fR) (flatReason : Q') :
    CombinedPartialHom a b (some ∘ fStmt) (some ∘ fS) (some ∘ fE) fQ
      (some ∘ fR) flatReason :=
  Proofs.combinedTotalHom_toPartial h flatReason

/-! ## Lax refinement predicate laws -/

theorem LaxSquare.of_totalHom {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {fS : S → S'} {fE : E → E'} {fQ : Q → Q'} {fR : R → R'}
    (h : TotalHom a b fS fE fQ fR) : LaxSquare a b fS fE fQ fR :=
  ⟨fun stmt s => Or.inr (h.comm stmt s)⟩

theorem LaxSquare.ub_top (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt S' E' Q' R')
    (hub : ∀ stmt s, ∃ q, src.eval stmt s = .ub q)
    (fS : S → S') (fE : E → E') (fQ : Q → Q') (fR : R → R') :
    LaxSquare src tgt fS fE fQ fR :=
  ⟨fun stmt s => by
    obtain ⟨q, hq⟩ := hub stmt s
    exact Or.inl ⟨fQ q, by simp [hq, EvalOutcome.mapTotal]⟩⟩

/-! ## Stmt-varying laws -/

theorem StmtTotalHom.id (e : StmtEval Stmt S E Q R) : StmtTotalHom e e id :=
  ⟨fun _ _ => rfl⟩

theorem StmtTotalHom.comp
    {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt' S E Q R}
    {c : StmtEval Stmt'' S E Q R}
    {f : Stmt → Stmt'} {g : Stmt' → Stmt''}
    (h₁ : StmtTotalHom a b f) (h₂ : StmtTotalHom b c g) :
    StmtTotalHom a c (g ∘ f) :=
  ⟨fun stmt s => (h₁.comm stmt s).trans (h₂.comm (f stmt) s)⟩

theorem StmtPartialHom.id (e : StmtEval Stmt S E Q R) : StmtPartialHom e e some :=
  ⟨fun stmt stmt' hs s => by have := Option.some.inj hs; subst this; rfl⟩

end Silmaril.Semantics.Evaluator.Category
