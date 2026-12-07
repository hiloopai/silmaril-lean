module

public import Silmaril.Formats.Parser.Defs
import Silmaril.Proofs.Formats.Parser

public section

namespace Silmaril.Formats.Parser

open Silmaril.Formats.Tokenization

universe u

variable {AST AST' AST'' : Type u}

theorem total_functional (parse : Bytes → AST) : Functional (total parse) :=
  Proofs.Formats.Parser.total_functional parse

theorem total_total (parse : Bytes → AST) : Total (total parse) :=
  Proofs.Formats.Parser.total_total parse

theorem partial_functional (parse : Bytes → Option AST) : Functional (partialParser parse) :=
  Proofs.Formats.Parser.partial_functional parse

theorem identity_functional : Functional identity :=
  Proofs.Formats.Parser.identity_functional

theorem identity_total : Total identity :=
  Proofs.Formats.Parser.identity_total

theorem total_exact (parse : Bytes → AST) : Exact (total parse) (total parse) id :=
  Proofs.Formats.Parser.total_exact parse

theorem partial_exact (parse : Bytes → Option AST) :
    Exact (partialParser parse) (partialParser parse) id :=
  Proofs.Formats.Parser.partial_exact parse

theorem identity_exact : Exact identity identity id :=
  Proofs.Formats.Parser.identity_exact

theorem map_sound (f : AST → AST') (R : ParseRel AST) : Sound R (map f R) f :=
  Proofs.Formats.Parser.map_sound f R

theorem map_complete (f : AST → AST') (R : ParseRel AST) : Complete R (map f R) f :=
  Proofs.Formats.Parser.map_complete f R

theorem map_exact (f : AST → AST') (R : ParseRel AST) : Exact R (map f R) f :=
  Proofs.Formats.Parser.map_exact f R

theorem sound_comp {R : ParseRel AST} {S : ParseRel AST'} {T : ParseRel AST''}
    {f : AST → AST'} {g : AST' → AST''}
    (hf : Sound R S f) (hg : Sound S T g) : Sound R T (g ∘ f) :=
  Proofs.Formats.Parser.sound_comp hf hg

theorem complete_comp {R : ParseRel AST} {S : ParseRel AST'} {T : ParseRel AST''}
    {f : AST → AST'} {g : AST' → AST''}
    (hf : Complete R S f) (hg : Complete S T g) : Complete R T (g ∘ f) :=
  Proofs.Formats.Parser.complete_comp hf hg

theorem exact_comp {R : ParseRel AST} {S : ParseRel AST'} {T : ParseRel AST''}
    {f : AST → AST'} {g : AST' → AST''}
    (hf : Exact R S f) (hg : Exact S T g) : Exact R T (g ∘ f) :=
  Proofs.Formats.Parser.exact_comp hf hg

theorem parses_map (f : AST → AST') (R : ParseRel AST) (bytes : Bytes) :
    parses (map f R) bytes = f '' parses R bytes :=
  Proofs.Formats.Parser.parses_map f R bytes

theorem accepts_map_iff (f : AST → AST') (R : ParseRel AST) (bytes : Bytes) :
    accepts (map f R) bytes ↔ accepts R bytes :=
  Proofs.Formats.Parser.accepts_map_iff f R bytes

theorem parses_add (R S : ParseRel AST) (bytes : Bytes) :
    parses (add R S) bytes = parses R bytes ∪ parses S bytes :=
  Proofs.Formats.Parser.parses_add R S bytes

theorem accepts_add_left (R S : ParseRel AST) (bytes : Bytes) (h : accepts R bytes) :
    accepts (add R S) bytes :=
  Proofs.Formats.Parser.accepts_add_left R S bytes h

theorem fallback_eq_of_accepts (R S : ParseRel AST) (bytes : Bytes) (h : accepts R bytes) :
    parses (fallback R S) bytes = parses R bytes :=
  Proofs.Formats.Parser.fallback_eq_of_accepts R S bytes h

theorem fallback_accepts_of_failure (R S : ParseRel AST) (bytes : Bytes)
    (h : ¬ accepts R bytes) : accepts (fallback R S) bytes ↔ accepts S bytes :=
  Proofs.Formats.Parser.fallback_accepts_of_failure R S bytes h

theorem fallback_nonempty_preserved (R S : ParseRel AST) (bytes : Bytes)
    (h : accepts R bytes) : accepts (fallback R S) bytes :=
  Proofs.Formats.Parser.fallback_nonempty_preserved R S bytes h

theorem map_id (R : ParseRel AST) : map id R = R :=
  Proofs.Formats.Parser.map_id R

theorem map_comp (f : AST → AST') (g : AST' → AST'') (R : ParseRel AST) :
    map (g ∘ f) R = map g (map f R) :=
  Proofs.Formats.Parser.map_comp f g R

theorem map_add (f : AST → AST') (R S : ParseRel AST) :
    map f (add R S) = add (map f R) (map f S) :=
  Proofs.Formats.Parser.map_add f R S

def fixed_hom_of_le {R S : FixedObj AST}
    (h : ∀ ⦃bytes ast⦄, R bytes ast → S bytes ast) : R ⟶ S :=
  Proofs.Formats.Parser.fixed_hom_of_le h

theorem fixed_hom_le {R S : FixedObj AST} (f : R ⟶ S) :
    ∀ ⦃bytes ast⦄, R bytes ast → S bytes ast :=
  Proofs.Formats.Parser.fixed_hom_le f

theorem fixed_hom_iff {R S : FixedObj AST} :
    (Nonempty (R ⟶ S)) ↔ ∀ ⦃bytes ast⦄, R bytes ast → S bytes ast := by
  constructor
  · rintro ⟨f⟩
    exact fixed_hom_le f
  · intro h
    exact ⟨fixed_hom_of_le h⟩

theorem fixed_add_sup (R S : FixedObj AST) : add R S = R ⊔ S := rfl

def fixed_hom_map (R : FixedObj AST) (S : FixedObj AST') (f : AST → AST')
    (h : Sound R S f) : ParserObj.Hom ⟨AST, R⟩ ⟨AST', S⟩ :=
  Proofs.Formats.Parser.fixed_hom_map R S f h

end Silmaril.Formats.Parser
