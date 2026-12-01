module

public import Silmaril.Formats.SyntaxRel.Defs
public import Silmaril.Formats.Tokenization.Thms

public section

namespace Silmaril.Proofs.Formats.SyntaxRel

open Silmaril.Formats.Tokenization
open Silmaril.Formats.SyntaxRel

universe u

variable {CST AST Token : Type u}
variable {Abs : Abstract CST AST} {Y : Yield CST Token} {R S : Family Token}

/-! ## Unfolding the compositions -/

theorem recognize_iff_render {a : AST} {b : Bytes} :
    Recognize Abs Y R b a ↔ Render Abs Y R a b := Iff.rfl

theorem render_iff {a : AST} {b : Bytes} :
    Render Abs Y R a b ↔ ∃ c, Abs c a ∧ Spell Y R c b := Iff.rfl

theorem spell_iff {c : CST} {b : Bytes} :
    Spell Y R c b ↔ ∃ ts, Y c ts ∧ lift R ts b := Iff.rfl

/-! ## Monotonicity in the token family -/

theorem spell_mono (hRS : Refines R S) {c : CST} {b : Bytes} :
    Spell Y R c b → Spell Y S c b :=
  fun ⟨ts, hy, hl⟩ => ⟨ts, hy, lift_mono hRS hl⟩

theorem render_mono (hRS : Refines R S) {a : AST} {b : Bytes} :
    Render Abs Y R a b → Render Abs Y S a b :=
  fun ⟨c, hc, hs⟩ => ⟨c, hc, spell_mono hRS hs⟩

theorem recognize_mono (hRS : Refines R S) {a : AST} {b : Bytes} :
    Recognize Abs Y R b a → Recognize Abs Y S b a :=
  render_mono hRS

/-! ## Ambiguity: concrete witnesses versus abstract results -/

theorem astUnambiguous_of_cstUnambiguous
    (hC : CstUnambiguous (Spell Y R)) (hF : AbstractFunctional Abs) :
    AstUnambiguous (Recognize Abs Y R) := by
  rintro b a a' ⟨c, hc, hs⟩ ⟨c', hc', hs'⟩
  cases hC hs hs'
  exact hF hc hc'

/-- An abstract ambiguity forces a concrete ambiguity whenever each concrete
tree abstracts to at most one value: two different results need two different
concrete witnesses. -/
theorem astAmbiguous_imp_cstAmbiguous (hF : AbstractFunctional Abs) {b : Bytes}
    (h : AstAmbiguous (Recognize Abs Y R) b) : CstAmbiguous (Spell Y R) b := by
  obtain ⟨a, a', hne, ⟨c, hc, hs⟩, ⟨c', hc', hs'⟩⟩ := h
  refine ⟨c, c', ?_, hs, hs'⟩
  rintro rfl
  exact hne (hF hc hc')

/-! ## Lowering: the erase/embed retraction -/

theorem Lowering.graph_apply (L : Lowering CST AST) {c : CST} {a : AST} :
    L.graph c a ↔ L.erase c = a := Iff.rfl

/-- The abstraction relation of a lowering is functional: a concrete tree erases
to exactly one abstract value. -/
theorem Lowering.graph_functional (L : Lowering CST AST) :
    AbstractFunctional L.graph :=
  fun ⦃_ _ _⦄ h h' => h ▸ h'

/-- `embed` names a concrete witness for every abstract value (the retraction
law, read as totality of the abstraction graph). -/
theorem Lowering.graph_total (L : Lowering CST AST) (a : AST) :
    L.graph (L.embed a) a :=
  L.erase_embed a

/-! ## Byte equivalence is an equivalence relation -/

variable {Ren Ren' Ren'' : AST → Bytes → Prop}

theorem ByteEquiv.refl : ByteEquiv Ren Ren := fun _ _ => Iff.rfl

theorem ByteEquiv.symm (h : ByteEquiv Ren Ren') : ByteEquiv Ren' Ren :=
  fun a b => (h a b).symm

theorem ByteEquiv.trans (h : ByteEquiv Ren Ren') (h' : ByteEquiv Ren' Ren'') :
    ByteEquiv Ren Ren'' :=
  fun a b => (h a b).trans (h' a b)

/-- Byte-equivalent renderings identify the same values up to shared bytes. -/
theorem ByteEquiv.shareBytes (h : ByteEquiv Ren Ren') {a a' : AST} :
    ShareBytes Ren a a' ↔ ShareBytes Ren' a a' :=
  ⟨fun ⟨b, hb, hb'⟩ => ⟨b, (h a b).1 hb, (h a' b).1 hb'⟩,
    fun ⟨b, hb, hb'⟩ => ⟨b, (h a b).2 hb, (h a' b).2 hb'⟩⟩

/-! ## Prettyprinter policies and their soundness relationships -/

variable {pr : AST → Bytes} {Rec : Bytes → AST → Prop} {p : Bytes → Option AST}

/-- A faithful printer emits language-valid output. -/
theorem printerValid_of_faithful (h : PrinterFaithful Rec pr) : PrinterValid Rec pr :=
  fun a => ⟨a, h a⟩

/-- Byte preservation makes the rendering relation deterministic: both admitted
byte strings equal the single printed one. -/
theorem renderDeterministic_of_bytePreserving (h : BytePreserving Ren pr) :
    RenderDeterministic Ren :=
  fun ⦃_ _ _⦄ hb hb' => (h hb).symm.trans (h hb')

/-- A byte-preserving printer is canonical for the "shares a rendering" relation:
values that render to a common byte string print identically. -/
theorem canonical_of_bytePreserving (h : BytePreserving Ren pr) :
    Canonical (ShareBytes Ren) pr :=
  fun ⦃_ _⦄ ⟨_, hb, hb'⟩ => (h hb).trans (h hb').symm

/-- If a printer preserves the bytes of a total rendering, it is faithful: the
printed bytes are exactly a rendering of the value, hence recognized as it. -/
theorem faithful_of_bytePreserving
    (hbp : BytePreserving (Render Abs Y R) pr)
    (htot : RenderTotal (Render Abs Y R)) :
    PrinterFaithful (Recognize Abs Y R) pr := by
  intro a
  obtain ⟨b, hb⟩ := htot a
  rw [recognize_iff_render, hbp hb]
  exact hb

/-! ## Parser/printer compatibility -/

/-- A faithful printer feeding a complete parser round-trips. -/
theorem compatible_of_faithful_complete
    (hf : PrinterFaithful Rec pr) (hc : ParserComplete Rec p) : Compatible p pr :=
  fun a => hc (hf a)

/-- A sound parser reading a compatible printer's output proves it faithful. -/
theorem faithful_of_compatible_sound
    (hcomp : Compatible p pr) (hs : ParserSound Rec p) : PrinterFaithful Rec pr := by
  intro a
  exact hs (hcomp a)

/-! ## A synthetic finite example

A one-byte-agnostic family of two concrete trees (`Bool`) that both yield the
empty token list, under the identity lowering `Bool → Bool`. The empty byte
string then recognizes both abstract values, witnessing abstract ambiguity, and
`astAmbiguous_imp_cstAmbiguous` turns it into a concrete ambiguity. -/
namespace Example

/-- Both concrete trees yield the empty token list. -/
def yield : Yield Bool Unit := fun _ ts => ts = []

/-- No token has any spelling; only the empty list denotes the empty bytes. -/
def family : Family Unit := fun _ _ => False

/-- Identity lowering: the concrete `Bool` is the abstract value. -/
def lowering : Lowering Bool Bool := ⟨id, id, fun _ => rfl⟩

theorem spell_nil (c : Bool) : Spell yield family c ([] : Bytes) :=
  ⟨[], rfl, rfl⟩

theorem recognize_nil (a : Bool) :
    Recognize lowering.graph yield family ([] : Bytes) a :=
  ⟨a, rfl, spell_nil a⟩

/-- The empty byte string is abstractly ambiguous. -/
theorem astAmbiguous_nil :
    AstAmbiguous (Recognize lowering.graph yield family) ([] : Bytes) :=
  ⟨true, false, by decide, recognize_nil true, recognize_nil false⟩

/-- …hence concretely ambiguous, by the transfer lemma. -/
theorem cstAmbiguous_nil :
    CstAmbiguous (Spell yield family) ([] : Bytes) :=
  astAmbiguous_imp_cstAmbiguous (Lowering.graph_functional _) astAmbiguous_nil

end Example

/-- A self-contained finite witness that the ambiguity vocabulary is inhabited
and that the transfer lemma fires: some byte string is both abstractly and
concretely ambiguous. -/
theorem synthetic_ambiguous :
    ∃ (CST AST Token : Type) (Abs : Abstract CST AST) (Y : Yield CST Token)
      (R : Family Token) (b : Bytes),
      AstAmbiguous (Recognize Abs Y R) b ∧ CstAmbiguous (Spell Y R) b :=
  ⟨Bool, Bool, Unit, Example.lowering.graph, Example.yield, Example.family, [],
    Example.astAmbiguous_nil, Example.cstAmbiguous_nil⟩

end Silmaril.Proofs.Formats.SyntaxRel
