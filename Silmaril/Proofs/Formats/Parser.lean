module

public import Silmaril.Formats.Parser.Defs

public section

namespace Silmaril.Proofs.Formats.Parser

open Silmaril.Formats.Parser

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
