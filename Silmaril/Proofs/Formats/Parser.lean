module

public import Silmaril.Formats.Parser.Defs

public section

namespace Silmaril.Proofs.Formats.Parser

open Silmaril.Formats.Parser
open CategoryTheory

open Silmaril.Formats.Tokenization

universe u v

variable {AST AST' AST'' : Type u}

theorem total_functional (parse : Bytes → AST) : Functional (total parse) := by
  intro bytes ast ast' h h'
  exact h.symm.trans h'

theorem total_total (parse : Bytes → AST) : Total (total parse) := by
  intro bytes
  exact ⟨parse bytes, rfl⟩

theorem partial_functional (parse : Bytes → Option AST) : Functional (partialParser parse) := by
  intro bytes ast ast' h h'
  exact Option.some.inj (h.symm.trans h')

theorem identity_functional : Functional identity := by
  intro bytes ast ast' h h'
  exact h.symm.trans h'

theorem identity_total : Total identity := by
  intro bytes
  exact ⟨bytes, rfl⟩

theorem total_exact (parse : Bytes → AST) : Exact (total parse) (total parse) id := by
  intro bytes ast
  constructor
  · intro h
    exact ⟨ast, h, rfl⟩
  · rintro ⟨ast', h, rfl⟩
    exact h

theorem partial_exact (parse : Bytes → Option AST) : Exact (partialParser parse) (partialParser parse) id := by
  intro bytes ast
  constructor
  · intro h
    exact ⟨ast, h, rfl⟩
  · rintro ⟨ast', h, rfl⟩
    exact h

theorem identity_exact : Exact identity identity id := by
  exact total_exact id

theorem map_sound (f : AST → AST') (R : ParseRel AST) : Sound R (map f R) f := by
  intro bytes ast h
  exact ⟨ast, h, rfl⟩

theorem map_complete (f : AST → AST') (R : ParseRel AST) : Complete R (map f R) f := by
  intro bytes ast' h
  exact h

theorem map_exact (f : AST → AST') (R : ParseRel AST) : Exact R (map f R) f := by
  intro bytes ast'
  constructor
  · exact id
  · rintro ⟨ast, h, rfl⟩
    exact ⟨ast, h, rfl⟩

theorem sound_comp {R : ParseRel AST} {S : ParseRel AST'} {T : ParseRel AST''}
    {f : AST → AST'} {g : AST' → AST''}
    (hf : Sound R S f) (hg : Sound S T g) : Sound R T (g ∘ f) := by
  intro bytes ast h
  exact hg (hf h)

theorem complete_comp {R : ParseRel AST} {S : ParseRel AST'} {T : ParseRel AST''}
    {f : AST → AST'} {g : AST' → AST''}
    (hf : Complete R S f) (hg : Complete S T g) : Complete R T (g ∘ f) := by
  intro bytes ast'' h
  obtain ⟨ast', hs, rfl⟩ := hg h
  obtain ⟨ast, hr, rfl⟩ := hf hs
  exact ⟨ast, hr, rfl⟩

theorem exact_comp {R : ParseRel AST} {S : ParseRel AST'} {T : ParseRel AST''}
    {f : AST → AST'} {g : AST' → AST''}
    (hf : Exact R S f) (hg : Exact S T g) : Exact R T (g ∘ f) := by
  intro bytes ast''
  constructor
  · intro h
    obtain ⟨ast', hs, rfl⟩ := (hg bytes ast'').mp h
    obtain ⟨ast, hr, rfl⟩ := (hf bytes ast').mp hs
    exact ⟨ast, hr, rfl⟩
  · rintro ⟨ast, hr, rfl⟩
    apply (hg bytes (g (f ast))).mpr
    exact ⟨f ast, (hf bytes (f ast)).mpr ⟨ast, hr, rfl⟩, rfl⟩

theorem parses_map (f : AST → AST') (R : ParseRel AST) (bytes : Bytes) :
    parses (map f R) bytes = f '' parses R bytes := by
  ext ast'
  constructor
  · rintro ⟨ast, h, rfl⟩
    exact ⟨ast, h, rfl⟩
  · rintro ⟨ast, h, rfl⟩
    exact ⟨ast, h, rfl⟩

theorem accepts_map_iff (f : AST → AST') (R : ParseRel AST) (bytes : Bytes) :
    accepts (map f R) bytes ↔ accepts R bytes := by
  constructor
  · rintro ⟨ast', ast, h, rfl⟩
    exact ⟨ast, h⟩
  · rintro ⟨ast, h⟩
    exact ⟨f ast, ast, h, rfl⟩

theorem parses_add (R S : ParseRel AST) (bytes : Bytes) :
    parses (add R S) bytes = parses R bytes ∪ parses S bytes := by
  ext ast
  rfl

theorem accepts_add_left (R S : ParseRel AST) (bytes : Bytes) (h : accepts R bytes) :
    accepts (add R S) bytes := by
  rcases h with ⟨ast, h⟩
  exact ⟨ast, Or.inl h⟩

theorem fallback_eq_of_accepts (R S : ParseRel AST) (bytes : Bytes) (h : accepts R bytes) :
    parses (fallback R S) bytes = parses R bytes := by
  ext ast
  constructor
  · intro hs
    rcases hs with hr | ⟨hn, _⟩
    · exact hr
    · exact False.elim (hn h)
  · intro hr
    exact Or.inl hr

theorem fallback_accepts_of_failure (R S : ParseRel AST) (bytes : Bytes)
    (h : ¬ accepts R bytes) : accepts (fallback R S) bytes ↔ accepts S bytes := by
  constructor
  · rintro ⟨ast, hr | ⟨_, hs⟩⟩
    · exact False.elim (h ⟨ast, hr⟩)
    · exact ⟨ast, hs⟩
  · rintro ⟨ast, hs⟩
    exact ⟨ast, Or.inr ⟨h, hs⟩⟩

theorem fallback_nonempty_preserved (R S : ParseRel AST) (bytes : Bytes)
    (h : accepts R bytes) : accepts (fallback R S) bytes := by
  rcases h with ⟨ast, h⟩
  exact ⟨ast, Or.inl h⟩

def fallbackHom (R S : ParseRel AST) :
    ParserObj.Hom ⟨AST, R⟩ ⟨AST, fallback R S⟩ :=
  ⟨id, fun {_bytes _ast} h => Or.inl h⟩

theorem fallbackHom_exactOnAccepted (R S : ParseRel AST) :
    ExactOnAccepted (fallbackHom R S) := by
  intro bytes h
  simpa [fallbackHom] using fallback_eq_of_accepts R S bytes h

theorem map_id (R : ParseRel AST) : map id R = R := by
  ext bytes ast
  constructor
  · rintro ⟨a, h, rfl⟩
    exact h
  · intro h
    exact ⟨ast, h, rfl⟩

theorem map_comp (f : AST → AST') (g : AST' → AST'') (R : ParseRel AST) :
    map (g ∘ f) R = map g (map f R) := by
  ext bytes ast
  constructor
  · rintro ⟨a, h, rfl⟩
    exact ⟨f a, ⟨a, h, rfl⟩, rfl⟩
  · rintro ⟨a', ⟨a, h, rfl⟩, rfl⟩
    exact ⟨a, h, rfl⟩

theorem map_add (f : AST → AST') (R S : ParseRel AST) :
    map f (add R S) = add (map f R) (map f S) := by
  ext bytes ast
  constructor
  · rintro ⟨a, (h | h), rfl⟩
    · exact Or.inl ⟨a, h, rfl⟩
    · exact Or.inr ⟨a, h, rfl⟩
  · rintro (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩)
    · exact ⟨a, Or.inl h, rfl⟩
    · exact ⟨a, Or.inr h, rfl⟩

theorem exactOnAccepted_id (X : ParserObj) : ExactOnAccepted (𝟙 X) := by
  intro bytes _
  ext ast
  constructor
  · intro h
    exact ⟨ast, h, rfl⟩
  · rintro ⟨ast', h, rfl⟩
    exact h

theorem nonemptyPreserving_id (X : ParserObj) : NonemptyPreserving (𝟙 X) := by
  intro bytes h
  exact h

theorem hom_nonemptyPreserving {X Y : ParserObj} (f : X ⟶ Y) :
    NonemptyPreserving f := by
  intro bytes hx
  rcases hx with ⟨ast, hAst⟩
  exact ⟨f.ast ast, f.preserves hAst⟩

theorem exact_implies_exactOnAccepted {X Y : ParserObj} (f : X ⟶ Y)
    (h : Exact X.parse Y.parse f.ast) : ExactOnAccepted f := by
  intro bytes _
  ext ast
  exact h bytes ast

theorem exactOnAccepted_nonempty {X Y : ParserObj} (f : X ⟶ Y)
    (h : ExactOnAccepted f) : NonemptyPreserving f := by
  intro bytes hx
  change (parses Y.parse bytes).Nonempty
  rw [h bytes hx]
  rcases hx with ⟨ast, hAst⟩
  exact ⟨f.ast ast, ⟨ast, hAst, rfl⟩⟩

theorem exactOnAccepted_comp {X Y Z : ParserObj} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ExactOnAccepted f) (hg : ExactOnAccepted g) :
    ExactOnAccepted (f ≫ g) := by
  intro bytes hx
  have hy : accepts Y.parse bytes := exactOnAccepted_nonempty f hf bytes hx
  rw [ParserObj.comp_ast, hg bytes hy, hf bytes hx]
  ext ast
  constructor
  · rintro ⟨ay, ⟨ax, hax, rfl⟩, rfl⟩
    exact ⟨ax, hax, rfl⟩
  · rintro ⟨ax, hax, rfl⟩
    exact ⟨f.ast ax, ⟨ax, hax, rfl⟩, rfl⟩

theorem nonemptyPreserving_comp {X Y Z : ParserObj} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : NonemptyPreserving f) (hg : NonemptyPreserving g) :
    NonemptyPreserving (f ≫ g) := by
  intro bytes hx
  exact hg bytes (hf bytes hx)

instance exactOnAccepted_multiplicative :
    exactOnAcceptedProperty.IsMultiplicative where
  id_mem X := exactOnAccepted_id X
  comp_mem f g hf hg := exactOnAccepted_comp f g hf hg

instance nonemptyPreserving_multiplicative :
    nonemptyPreservingProperty.IsMultiplicative where
  id_mem X := nonemptyPreserving_id X
  comp_mem f g hf hg := nonemptyPreserving_comp f g hf hg

abbrev ExactOnAcceptedCat := WideSubcategory exactOnAcceptedProperty

abbrev NonemptyPreservingCat := WideSubcategory nonemptyPreservingProperty

instance fixedInclusion_faithful (AST : Type u) :
    (fixedInclusion AST).Faithful where
  map_injective h := by
    apply FixedHom.ext
    exact Subsingleton.elim _ _

theorem fallback_le_add (R S : ParseRel AST) : fallback R S ≤ add R S := by
  intro bytes ast h
  exact h.elim Or.inl (fun h => Or.inr h.2)

theorem le_fallback (R S : ParseRel AST) : R ≤ fallback R S := by
  intro bytes ast h
  exact Or.inl h

theorem fallback_eq_of_all_failures (R S : ParseRel AST)
    (h : ∀ bytes, ¬ accepts R bytes) : fallback R S = S := by
  ext bytes ast
  constructor
  · rintro (hr | ⟨_, hs⟩)
    · exact False.elim (h bytes ⟨ast, hr⟩)
    · exact hs
  · intro hs
    exact Or.inr ⟨h bytes, hs⟩

theorem relMap_relComp (m : AstRel AST AST') (n : AstRel AST' AST'')
    (R : ParseRel AST) : relMap (relComp m n) R = relMap n (relMap m R) := by
  ext bytes ast
  constructor
  · rintro ⟨a, hR, b, hm, hn⟩
    exact ⟨b, ⟨a, hR, hm⟩, hn⟩
  · rintro ⟨b, ⟨a, hR, hm⟩, hn⟩
    exact ⟨a, hR, b, hm, hn⟩

theorem relComp_relId_left (m : AstRel AST AST') : relComp relId m = m := by
  ext ast ast'
  constructor
  · rintro ⟨a, rfl, h⟩
    exact h
  · intro h
    exact ⟨ast, rfl, h⟩

theorem relComp_relId_right (m : AstRel AST AST') : relComp m relId = m := by
  ext ast ast'
  constructor
  · rintro ⟨a, h, rfl⟩
    exact h
  · intro h
    exact ⟨ast', h, rfl⟩

theorem astTotal_relComp {m : AstRel AST AST'} {n : AstRel AST' AST''}
    (hm : AstTotal m) (hn : AstTotal n) : AstTotal (relComp m n) := by
  intro ast
  obtain ⟨ast', hm'⟩ := hm ast
  obtain ⟨ast'', hn'⟩ := hn ast'
  exact ⟨ast'', ast', hm', hn'⟩

theorem relNonemptyPreserving_of_astTotal {m : AstRel AST AST'}
    {R : ParseRel AST} (hm : AstTotal m) : RelNonemptyPreserving m R := by
  intro bytes h
  rcases h with ⟨ast, hAst⟩
  obtain ⟨ast', hm'⟩ := hm ast
  exact ⟨ast', ast, hAst, hm'⟩

theorem relEmpty_not_nonemptyPreserving :
    ¬ RelNonemptyPreserving (relEmpty : AstRel Bool Unit) (total (fun _ : Bytes => true)) := by
  intro h
  have hs : accepts (total (fun _ : Bytes => true)) [] := ⟨true, rfl⟩
  rcases h [] hs with ⟨u, ast, hAst, hempty⟩
  exact hempty

def fixed_hom_of_le {R S : FixedObj AST}
    (h : ∀ ⦃bytes ast⦄, R bytes ast → S bytes ast) : R ⟶ S :=
  ⟨h, ⟨⟩⟩

theorem fixed_hom_le {R S : FixedObj AST} (f : R ⟶ S) :
    ∀ ⦃bytes ast⦄, R bytes ast → S bytes ast :=
  f.preserves

def fixed_hom_map (R : FixedObj AST) (S : FixedObj AST') (f : AST → AST')
    (h : Sound R S f) : ParserObj.Hom ⟨AST, R⟩ ⟨AST', S⟩ :=
  ⟨f, h⟩

end Silmaril.Proofs.Formats.Parser
