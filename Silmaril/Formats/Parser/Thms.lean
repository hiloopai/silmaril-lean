module

public import Silmaril.Formats.Parser.Defs
import Silmaril.Proofs.Formats.Parser

public section

namespace Silmaril.Formats.Parser

open Silmaril.Formats.Tokenization
open CategoryTheory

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

def fallbackHom (R S : ParseRel AST) :
    ParserObj.Hom ⟨AST, R⟩ ⟨AST, fallback R S⟩ :=
  Proofs.Formats.Parser.fallbackHom R S

theorem fallbackHom_exactOnAccepted (R S : ParseRel AST) :
    ExactOnAccepted (fallbackHom R S) :=
  Proofs.Formats.Parser.fallbackHom_exactOnAccepted R S

theorem map_id (R : ParseRel AST) : map id R = R :=
  Proofs.Formats.Parser.map_id R

theorem map_comp (f : AST → AST') (g : AST' → AST'') (R : ParseRel AST) :
    map (g ∘ f) R = map g (map f R) :=
  Proofs.Formats.Parser.map_comp f g R

theorem map_add (f : AST → AST') (R S : ParseRel AST) :
    map f (add R S) = add (map f R) (map f S) :=
  Proofs.Formats.Parser.map_add f R S

theorem exactOnAccepted_id (X : ParserObj) : ExactOnAccepted (𝟙 X) :=
  Proofs.Formats.Parser.exactOnAccepted_id X

theorem nonemptyPreserving_id (X : ParserObj) : NonemptyPreserving (𝟙 X) :=
  Proofs.Formats.Parser.nonemptyPreserving_id X

theorem hom_nonemptyPreserving {X Y : ParserObj} (f : X ⟶ Y) :
    NonemptyPreserving f :=
  Proofs.Formats.Parser.hom_nonemptyPreserving f

theorem exact_implies_exactOnAccepted {X Y : ParserObj} (f : X ⟶ Y)
    (h : Exact X.parse Y.parse f.ast) : ExactOnAccepted f :=
  Proofs.Formats.Parser.exact_implies_exactOnAccepted f h

theorem exactOnAccepted_nonempty {X Y : ParserObj} (f : X ⟶ Y)
    (h : ExactOnAccepted f) : NonemptyPreserving f :=
  Proofs.Formats.Parser.exactOnAccepted_nonempty f h

theorem exactOnAccepted_comp {X Y Z : ParserObj} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ExactOnAccepted f) (hg : ExactOnAccepted g) :
    ExactOnAccepted (f ≫ g) :=
  Proofs.Formats.Parser.exactOnAccepted_comp f g hf hg

theorem nonemptyPreserving_comp {X Y Z : ParserObj} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : NonemptyPreserving f) (hg : NonemptyPreserving g) :
    NonemptyPreserving (f ≫ g) :=
  Proofs.Formats.Parser.nonemptyPreserving_comp f g hf hg

theorem fixedInclusion_faithful (AST : Type u) :
    (fixedInclusion AST).Faithful := inferInstance

theorem fallback_le_add (R S : ParseRel AST) : fallback R S ≤ add R S :=
  Proofs.Formats.Parser.fallback_le_add R S

theorem le_fallback (R S : ParseRel AST) : R ≤ fallback R S :=
  Proofs.Formats.Parser.le_fallback R S

theorem fallback_eq_of_all_failures (R S : ParseRel AST)
    (h : ∀ bytes, ¬ accepts R bytes) : fallback R S = S :=
  Proofs.Formats.Parser.fallback_eq_of_all_failures R S h

theorem relMap_relComp (m : AstRel AST AST') (n : AstRel AST' AST'')
    (R : ParseRel AST) : relMap (relComp m n) R = relMap n (relMap m R) :=
  Proofs.Formats.Parser.relMap_relComp m n R

theorem relComp_relId_left (m : AstRel AST AST') : relComp relId m = m :=
  Proofs.Formats.Parser.relComp_relId_left m

theorem relComp_relId_right (m : AstRel AST AST') : relComp m relId = m :=
  Proofs.Formats.Parser.relComp_relId_right m

theorem astTotal_relComp {m : AstRel AST AST'} {n : AstRel AST' AST''}
    (hm : AstTotal m) (hn : AstTotal n) : AstTotal (relComp m n) :=
  Proofs.Formats.Parser.astTotal_relComp hm hn

theorem relNonemptyPreserving_of_astTotal {m : AstRel AST AST'}
    {R : ParseRel AST} (hm : AstTotal m) : RelNonemptyPreserving m R :=
  Proofs.Formats.Parser.relNonemptyPreserving_of_astTotal hm

theorem relEmpty_not_nonemptyPreserving :
    ¬ RelNonemptyPreserving (relEmpty : AstRel Bool Unit) (total (fun _ : Bytes => true)) :=
  Proofs.Formats.Parser.relEmpty_not_nonemptyPreserving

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
