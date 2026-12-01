module

public import Silmaril.Formats.SyntaxRel.Defs
import Silmaril.Proofs.Formats.SyntaxRel.Lemmas

public section

namespace Silmaril.Formats.SyntaxRel

open Silmaril.Formats.Tokenization

universe u

variable {CST AST Token : Type u}
variable {Abs : Abstract CST AST} {Y : Yield CST Token} {R S : Family Token}

/-! ## The compositions unfold definitionally -/

theorem recognize_iff_render {a : AST} {b : Bytes} :
    Recognize Abs Y R b a ↔ Render Abs Y R a b :=
  Proofs.Formats.SyntaxRel.recognize_iff_render

theorem render_iff {a : AST} {b : Bytes} :
    Render Abs Y R a b ↔ ∃ c, Abs c a ∧ Spell Y R c b :=
  Proofs.Formats.SyntaxRel.render_iff

theorem spell_iff {c : CST} {b : Bytes} :
    Spell Y R c b ↔ ∃ ts, Y c ts ∧ lift R ts b :=
  Proofs.Formats.SyntaxRel.spell_iff

/-! ## Monotonicity in the token family (reuses `Tokenization.lift_mono`) -/

theorem spell_mono (hRS : Refines R S) {c : CST} {b : Bytes} :
    Spell Y R c b → Spell Y S c b :=
  Proofs.Formats.SyntaxRel.spell_mono hRS

theorem render_mono (hRS : Refines R S) {a : AST} {b : Bytes} :
    Render Abs Y R a b → Render Abs Y S a b :=
  Proofs.Formats.SyntaxRel.render_mono hRS

theorem recognize_mono (hRS : Refines R S) {a : AST} {b : Bytes} :
    Recognize Abs Y R b a → Recognize Abs Y S b a :=
  Proofs.Formats.SyntaxRel.recognize_mono hRS

/-! ## Ambiguity transfer -/

theorem astUnambiguous_of_cstUnambiguous
    (hC : CstUnambiguous (Spell Y R)) (hF : AbstractFunctional Abs) :
    AstUnambiguous (Recognize Abs Y R) :=
  Proofs.Formats.SyntaxRel.astUnambiguous_of_cstUnambiguous hC hF

/-- An abstract ambiguity forces a concrete ambiguity when abstraction is
functional: two distinct results require two distinct concrete witnesses. -/
theorem astAmbiguous_imp_cstAmbiguous (hF : AbstractFunctional Abs) {b : Bytes}
    (h : AstAmbiguous (Recognize Abs Y R) b) : CstAmbiguous (Spell Y R) b :=
  Proofs.Formats.SyntaxRel.astAmbiguous_imp_cstAmbiguous hF h

/-! ## Lowering (erase/embed graph) -/

theorem Lowering.graph_apply (L : Lowering CST AST) {c : CST} {a : AST} :
    L.graph c a ↔ L.erase c = a :=
  Proofs.Formats.SyntaxRel.Lowering.graph_apply L

theorem Lowering.graph_functional (L : Lowering CST AST) :
    AbstractFunctional L.graph :=
  Proofs.Formats.SyntaxRel.Lowering.graph_functional L

theorem Lowering.graph_total (L : Lowering CST AST) (a : AST) :
    L.graph (L.embed a) a :=
  Proofs.Formats.SyntaxRel.Lowering.graph_total L a

/-! ## Byte equivalence is an equivalence relation -/

variable {Ren Ren' Ren'' : AST → Bytes → Prop}

theorem ByteEquiv.refl : ByteEquiv Ren Ren :=
  Proofs.Formats.SyntaxRel.ByteEquiv.refl

theorem ByteEquiv.symm (h : ByteEquiv Ren Ren') : ByteEquiv Ren' Ren :=
  Proofs.Formats.SyntaxRel.ByteEquiv.symm h

theorem ByteEquiv.trans (h : ByteEquiv Ren Ren') (h' : ByteEquiv Ren' Ren'') :
    ByteEquiv Ren Ren'' :=
  Proofs.Formats.SyntaxRel.ByteEquiv.trans h h'

theorem ByteEquiv.shareBytes (h : ByteEquiv Ren Ren') {a a' : AST} :
    ShareBytes Ren a a' ↔ ShareBytes Ren' a a' :=
  Proofs.Formats.SyntaxRel.ByteEquiv.shareBytes h

/-! ## Prettyprinter policies -/

variable {pr : AST → Bytes} {Rec : Bytes → AST → Prop} {p : Bytes → Option AST}

theorem printerValid_of_faithful (h : PrinterFaithful Rec pr) : PrinterValid Rec pr :=
  Proofs.Formats.SyntaxRel.printerValid_of_faithful h

/-- Byte preservation makes a rendering deterministic. -/
theorem renderDeterministic_of_bytePreserving (h : BytePreserving Ren pr) :
    RenderDeterministic Ren :=
  Proofs.Formats.SyntaxRel.renderDeterministic_of_bytePreserving h

/-- A byte-preserving printer is canonical on values sharing a rendering. -/
theorem canonical_of_bytePreserving (h : BytePreserving Ren pr) :
    Canonical (ShareBytes Ren) pr :=
  Proofs.Formats.SyntaxRel.canonical_of_bytePreserving h

/-- Byte preservation of a total rendering implies a faithful printer. -/
theorem faithful_of_bytePreserving
    (hbp : BytePreserving (Render Abs Y R) pr)
    (htot : RenderTotal (Render Abs Y R)) :
    PrinterFaithful (Recognize Abs Y R) pr :=
  Proofs.Formats.SyntaxRel.faithful_of_bytePreserving hbp htot

/-! ## Parser/printer compatibility -/

theorem compatible_of_faithful_complete
    (hf : PrinterFaithful Rec pr) (hc : ParserComplete Rec p) : Compatible p pr :=
  Proofs.Formats.SyntaxRel.compatible_of_faithful_complete hf hc

theorem faithful_of_compatible_sound
    (hcomp : Compatible p pr) (hs : ParserSound Rec p) : PrinterFaithful Rec pr :=
  Proofs.Formats.SyntaxRel.faithful_of_compatible_sound hcomp hs

/-- A synthetic finite witness that the ambiguity vocabulary is inhabited and
that the transfer lemma fires: some byte string is both abstractly and
concretely ambiguous. -/
theorem synthetic_ambiguous :
    ∃ (CST AST Token : Type) (Abs : Abstract CST AST) (Y : Yield CST Token)
      (R : Family Token) (b : Bytes),
      AstAmbiguous (Recognize Abs Y R) b ∧ CstAmbiguous (Spell Y R) b :=
  Proofs.Formats.SyntaxRel.synthetic_ambiguous

end Silmaril.Formats.SyntaxRel
