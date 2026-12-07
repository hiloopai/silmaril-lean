module

public import Silmaril.Formats.Parser.Relation.Defs
import Silmaril.Proofs.Formats.Parser.Relation

public section

/-!
# Laws of relational parsers over an arbitrary carrier

Statements for `Silmaril.Formats.Parser.Relation.Defs`; long proofs are in
`Silmaril.Proofs.Formats.Parser.Relation`.
-/

namespace Silmaril.Formats.Parser

open Silmaril.Formats.Tokenization

universe u u' u'' u''' v v' v''

/-! ## The byte specialization is the existing interface -/

theorem parseRel_eq_bytesParse (A : Type u) : ParseRel A = BytesParse A := rfl

namespace ParseAST

variable {S : Type u} {S' : Type u'} {S'' : Type u''} {S''' : Type u'''}
  {A : Type v} {B : Type v'} {C : Type v''}

section Existing

variable {A B : Type u}

theorem parses_bytes (R : ParseRel A) : Parser.parses R = ParseAST.parses R := rfl
theorem accepts_bytes (R : ParseRel A) : Parser.accepts R = ParseAST.accepts R := rfl
theorem functional_bytes (R : ParseRel A) : Parser.Functional R ↔ ParseAST.Functional R := Iff.rfl
theorem total_bytes (f : Bytes → A) : Parser.total f = graph f := rfl
theorem partialParser_bytes (f : Bytes → Option A) : partialParser f = ofPartial f := rfl
theorem identity_bytes : Parser.identity = (ident : ParseAST Bytes Bytes) := rfl
theorem map_bytes (f : A → B) (R : ParseRel A) : Parser.map f R = ParseAST.map f R := rfl
theorem sound_bytes (R : ParseRel A) (T : ParseRel B) (f : A → B) :
    Parser.Sound R T f ↔ ParseAST.Sound R T f := Iff.rfl
theorem complete_bytes (R : ParseRel A) (T : ParseRel B) (f : A → B) :
    Parser.Complete R T f ↔ ParseAST.Complete R T f := Iff.rfl
theorem exact_bytes (R : ParseRel A) (T : ParseRel B) (f : A → B) :
    Parser.Exact R T f ↔ ParseAST.Exact R T f := Iff.rfl
theorem add_bytes (R T : ParseRel A) : Parser.add R T = R ⊔ T := rfl
/-- The existing relational AST image is right composition with the AST relation. -/
theorem relMap_bytes (m : AstRel A B) (R : ParseRel A) : relMap m R = comp R m := rfl
theorem relComp_eq_comp {C : Type u} (m : AstRel A B) (n : AstRel B C) :
    relComp m n = comp m n := rfl
theorem relId_eq_ident : (relId : AstRel A A) = ident := rfl

end Existing

/-! ## The pointwise complete lattice -/

theorem le_iff (R T : ParseAST S A) : R ≤ T ↔ ∀ s a, R s a → T s a := Iff.rfl
theorem sup_apply (R T : ParseAST S A) (s : S) (a : A) :
    (R ⊔ T) s a ↔ R s a ∨ T s a := Iff.rfl
theorem inf_apply (R T : ParseAST S A) (s : S) (a : A) :
    (R ⊓ T) s a ↔ R s a ∧ T s a := Iff.rfl
theorem top_apply (s : S) (a : A) : (⊤ : ParseAST S A) s a := trivial
theorem bot_apply (s : S) (a : A) : ¬ (⊥ : ParseAST S A) s a := id

theorem sSup_apply (𝒮 : Set (ParseAST S A)) (s : S) (a : A) :
    sSup 𝒮 s a ↔ ∃ R ∈ 𝒮, R s a :=
  Proofs.Formats.Parser.Relation.sSup_apply 𝒮 s a

theorem sInf_apply (𝒮 : Set (ParseAST S A)) (s : S) (a : A) :
    sInf 𝒮 s a ↔ ∀ R ∈ 𝒮, R s a :=
  Proofs.Formats.Parser.Relation.sInf_apply 𝒮 s a

theorem iSup_apply {ι : Sort*} (R : ι → ParseAST S A) (s : S) (a : A) :
    (⨆ i, R i) s a ↔ ∃ i, R i s a :=
  Proofs.Formats.Parser.Relation.iSup_apply R s a

theorem iInf_apply {ι : Sort*} (R : ι → ParseAST S A) (s : S) (a : A) :
    (⨅ i, R i) s a ↔ ∀ i, R i s a :=
  Proofs.Formats.Parser.Relation.iInf_apply R s a

/-- The fixed level is a complete Boolean algebra (Mathlib's pointwise instance). -/
example : CompleteBooleanAlgebra (ParseAST S A) := inferInstance

/-! ## Relational composition: carriers with relational arrows form a category -/

theorem comp_ident (P : ParseAST S' S) : comp P ident = P :=
  Proofs.Formats.Parser.Relation.comp_ident P

theorem ident_comp (P : ParseAST S' S) : comp ident P = P :=
  Proofs.Formats.Parser.Relation.ident_comp P

theorem comp_assoc (P : ParseAST S''' S'') (Q : ParseAST S'' S') (T : ParseAST S' S) :
    comp (comp P Q) T = comp P (comp Q T) :=
  Proofs.Formats.Parser.Relation.comp_assoc P Q T

theorem ident_eq_graph : (ident : ParseAST S S) = graph id := rfl

theorem graph_comp_graph (f : S'' → S') (g : S' → S) :
    comp (graph f) (graph g) = graph (g ∘ f) :=
  Proofs.Formats.Parser.Relation.graph_comp_graph f g

theorem graph_functional (g : S → A) : Functional (graph g) :=
  Proofs.Formats.Parser.Relation.graph_functional g

theorem graph_total (g : S → A) : Total (graph g) := fun s => ⟨g s, rfl⟩

theorem ofPartial_functional (d : S → Option A) : Functional (ofPartial d) :=
  Proofs.Formats.Parser.Relation.ofPartial_functional d

/-! ## AST reindexing -/

theorem map_id (R : ParseAST S A) : map id R = R :=
  Proofs.Formats.Parser.Relation.map_id R

theorem map_comp (f : A → B) (g : B → C) (R : ParseAST S A) :
    map (g ∘ f) R = map g (map f R) :=
  Proofs.Formats.Parser.Relation.map_comp f g R

theorem comap_id (T : ParseAST S A) : comap id T = T := rfl

theorem comap_comp (f : A → B) (g : B → C) (T : ParseAST S C) :
    comap (g ∘ f) T = comap f (comap g T) := rfl

theorem forallMap_id (R : ParseAST S A) : forallMap id R = R :=
  Proofs.Formats.Parser.Relation.forallMap_id R

theorem forallMap_comp (f : A → B) (g : B → C) (R : ParseAST S A) :
    forallMap (g ∘ f) R = forallMap g (forallMap f R) :=
  Proofs.Formats.Parser.Relation.forallMap_comp f g R

/-- The direct image along an AST map is right composition with its graph. -/
theorem map_eq_comp_graph (f : A → B) (R : ParseAST S A) : map f R = comp R (graph f) := rfl

/-- `map f ⊣ comap f`. -/
theorem gc_map_comap (f : A → B) : GaloisConnection (map (S := S) f) (comap f) :=
  Proofs.Formats.Parser.Relation.gc_map_comap f

/-- `comap f ⊣ forallMap f`. -/
theorem gc_comap_forallMap (f : A → B) : GaloisConnection (comap (S := S) f) (forallMap f) :=
  Proofs.Formats.Parser.Relation.gc_comap_forallMap f

theorem sound_iff_le_comap (R : ParseAST S A) (T : ParseAST S B) (f : A → B) :
    Sound R T f ↔ R ≤ comap f T := Iff.rfl

theorem sound_iff_map_le (R : ParseAST S A) (T : ParseAST S B) (f : A → B) :
    Sound R T f ↔ map f R ≤ T := (gc_map_comap f R T).symm

theorem exact_iff (R : ParseAST S A) (T : ParseAST S B) (f : A → B) :
    Exact R T f ↔ T = map f R :=
  Proofs.Formats.Parser.Relation.exact_iff R T f

theorem sound_id (R : ParseAST S A) : Sound R R id := fun _ _ h => h

theorem sound_comp {R : ParseAST S A} {T : ParseAST S B} {U : ParseAST S C}
    {f : A → B} {g : B → C} (hf : Sound R T f) (hg : Sound T U g) : Sound R U (g ∘ f) :=
  fun _ _ h => hg (hf h)

theorem map_sSup (f : A → B) (𝒮 : Set (ParseAST S A)) :
    map f (sSup 𝒮) = ⨆ R ∈ 𝒮, map f R := (gc_map_comap f).l_sSup

theorem comap_sInf (f : A → B) (𝒮 : Set (ParseAST S B)) :
    comap f (sInf 𝒮) = ⨅ T ∈ 𝒮, comap f T := (gc_map_comap f).u_sInf

theorem comap_sSup (f : A → B) (𝒮 : Set (ParseAST S B)) :
    comap f (sSup 𝒮) = ⨆ T ∈ 𝒮, comap f T := (gc_comap_forallMap f).l_sSup

/-! ## Carrier reindexing -/

theorem pull_eq_comp (P : ParseAST S' S) (R : ParseAST S A) : pull P R = comp P R := rfl

theorem pull_ident (R : ParseAST S A) : pull ident R = R :=
  Proofs.Formats.Parser.Relation.pull_ident R

/-- Contravariant functoriality: pulling along `comp P Q` pulls along `Q`, then `P`. -/
theorem pull_comp (P : ParseAST S'' S') (Q : ParseAST S' S) (R : ParseAST S A) :
    pull (comp P Q) R = pull P (pull Q R) :=
  Proofs.Formats.Parser.Relation.pull_comp P Q R

theorem pull_ofPartial (d : S' → Option S) (R : ParseAST S A) :
    pull (ofPartial d) R = fun s' a => ∃ s, d s' = some s ∧ R s a := rfl

/-- The functional case of `pull` is precomposition. -/
theorem pull_graph (g : S' → S) (R : ParseAST S A) : pull (graph g) R = precomp g R :=
  Proofs.Formats.Parser.Relation.pull_graph g R

theorem precomp_id (R : ParseAST S A) : precomp id R = R := rfl

theorem precomp_comp (g : S'' → S') (h : S' → S) (R : ParseAST S A) :
    precomp (h ∘ g) R = precomp g (precomp h R) := rfl

theorem pull_mono (P : ParseAST S' S) : Monotone (pull (A := A) P) :=
  fun _ _ h _ a ⟨s, hp, hr⟩ => ⟨s, hp, h s a hr⟩

/-- `pull P ⊣ pullForall P`. -/
theorem gc_pull_pullForall (P : ParseAST S' S) :
    GaloisConnection (pull (A := A) P) (pullForall P) :=
  Proofs.Formats.Parser.Relation.gc_pull_pullForall P

theorem pull_sSup (P : ParseAST S' S) (𝒮 : Set (ParseAST S A)) :
    pull P (sSup 𝒮) = ⨆ R ∈ 𝒮, pull P R := (gc_pull_pullForall P).l_sSup

theorem pull_iSup {ι : Sort*} (P : ParseAST S' S) (R : ι → ParseAST S A) :
    pull P (⨆ i, R i) = ⨆ i, pull P (R i) := (gc_pull_pullForall P).l_iSup

theorem pull_sup (P : ParseAST S' S) (R T : ParseAST S A) :
    pull P (R ⊔ T) = pull P R ⊔ pull P T := (gc_pull_pullForall P).l_sup

theorem pull_bot (P : ParseAST S' S) : pull P (⊥ : ParseAST S A) = ⊥ :=
  (gc_pull_pullForall P).l_bot

theorem pull_inf_le (P : ParseAST S' S) (R T : ParseAST S A) :
    pull P (R ⊓ T) ≤ pull P R ⊓ pull P T :=
  Proofs.Formats.Parser.Relation.pull_inf_le P R T

/-- `⊤` pulls back to the domain of the carrier parser. -/
theorem pull_top (P : ParseAST S' S) : pull P (⊤ : ParseAST S A) = fun s' _ => accepts P s' :=
  Proofs.Formats.Parser.Relation.pull_top P

theorem pull_top_eq_top_iff [Nonempty A] (P : ParseAST S' S) :
    pull P (⊤ : ParseAST S A) = ⊤ ↔ Total P :=
  Proofs.Formats.Parser.Relation.pull_top_eq_top_iff P

/-- Meets are not preserved by `pull` in general. -/
theorem pull_inf_counterexample :
    ∃ (P : ParseAST Unit Bool) (R T : ParseAST Bool Unit),
      pull P (R ⊓ T) ≠ pull P R ⊓ pull P T :=
  Proofs.Formats.Parser.Relation.pull_inf_counterexample

/-- A functional carrier parser preserves binary meets. -/
theorem pull_inf_of_functional {P : ParseAST S' S} (hP : Functional P) (R T : ParseAST S A) :
    pull P (R ⊓ T) = pull P R ⊓ pull P T :=
  Proofs.Formats.Parser.Relation.pull_inf_of_functional hP R T

/-- A functional carrier parser preserves nonempty meets. -/
theorem pull_iInf_of_functional {ι : Sort*} [Nonempty ι] {P : ParseAST S' S}
    (hP : Functional P) (R : ι → ParseAST S A) :
    pull P (⨅ i, R i) = ⨅ i, pull P (R i) :=
  Proofs.Formats.Parser.Relation.pull_iInf_of_functional hP R

theorem precomp_sInf (g : S' → S) (𝒮 : Set (ParseAST S A)) :
    precomp g (sInf 𝒮) = sInf (precomp g '' 𝒮) :=
  Proofs.Formats.Parser.Relation.precomp_sInf g 𝒮

theorem precomp_sSup (g : S' → S) (𝒮 : Set (ParseAST S A)) :
    precomp g (sSup 𝒮) = sSup (precomp g '' 𝒮) :=
  Proofs.Formats.Parser.Relation.precomp_sSup g 𝒮

/-- Precomposition with a carrier function preserves all joins and meets. -/
@[expose] def precompHom (g : S' → S) : CompleteLatticeHom (ParseAST S A) (ParseAST S' A) where
  toFun := precomp g
  map_sInf' := precomp_sInf g
  map_sSup' := precomp_sSup g

theorem precompHom_apply (g : S' → S) (R : ParseAST S A) :
    precompHom g R = precomp g R := rfl

/-! ## The two reindexings commute -/

theorem map_pull (f : A → B) (P : ParseAST S' S) (R : ParseAST S A) :
    map f (pull P R) = pull P (map f R) :=
  Proofs.Formats.Parser.Relation.map_pull f P R

theorem comap_pull (f : A → B) (P : ParseAST S' S) (T : ParseAST S B) :
    comap f (pull P T) = pull P (comap f T) := rfl

/-- A relational AST map applied after a pull is the pull of the relational image. -/
theorem pull_comp_right (P : ParseAST S' S) (R : ParseAST S A) (m : ParseAST A B) :
    comp (pull P R) m = pull P (comp R m) := comp_assoc P R m

/-- Soundness of a functional square `(σ, f)` is a fixed-level inequality over the
source carrier, against the target pulled back along `graph σ`. -/
theorem square_iff_map_le (σ : S → S') (f : A → B) (R : ParseAST S A) (T : ParseAST S' B) :
    (∀ ⦃s a⦄, R s a → T (σ s) (f a)) ↔ map f R ≤ pull (graph σ) T :=
  Proofs.Formats.Parser.Relation.square_iff_map_le σ f R T

theorem square_iff_le_comap (σ : S → S') (f : A → B) (R : ParseAST S A) (T : ParseAST S' B) :
    (∀ ⦃s a⦄, R s a → T (σ s) (f a)) ↔ R ≤ comap f (precomp σ T) := Iff.rfl

end ParseAST

end Silmaril.Formats.Parser
