module

public import Silmaril.Wasm.Wax.Full.Correspondence.Front.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Fields.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Correspondence.Front

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Correspondence

private theorem parse (b : ByteArray) (a : Source) :
    parseBytes b = .ok a ↔ ∃ ts, lex b = .ok ts ∧ parseTokens ts = .ok a := by
  unfold parseBytes
  cases lex b <;> simp

private theorem front (o : Options) (b : ByteArray) (a : Source) :
    frontEnd o b = .ok a ↔ ∃ raw, parseBytes b = .ok raw ∧ specialize o.defines raw = .ok a := by
  unfold frontEnd
  cases parseBytes b with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok raw => cases hs : specialize o.defines raw <;> simp [Except.mapError, bind, Except.bind, hs]

private theorem onString (s : String) (p : String → Prop) :
    (∃ t : String, s.toUTF8 = t.toUTF8 ∧ p t) ↔ p s := by
  simp [String.toUTF8, String.toByteArray_inj]

variable {g : Grammar} {s : String} {raw : Source}

/-- Determinism fixes the intermediate witness, even in a positive fragment. -/
private theorem source_iff (correct : ∀ {r}, g.raw s r → parseString s = .ok r)
    (h : g.raw s raw) (o : Options) (a : Source) :
    g.source o s a ↔ g.specializes o raw a := by
  constructor
  · rintro ⟨r,hr,ha⟩
    have eq := Except.ok.inj ((correct hr).symm.trans (correct h))
    exact eq ▸ ha
  · exact fun ha => ⟨raw,h,ha⟩

public theorem stages_iff : Front g ↔ FrontStages g := by
  constructor
  · intro h
    refine ⟨fun s ts => ?_, h.parser, ?_⟩
    · exact (h.lexical s.toUTF8 ts).trans (onString s _)
    · intro s raw hr o a
      have correct : ∀ {r}, g.raw s r → parseString s = .ok r := fun h' => (h.string s _).mpr h'
      have hp : parseBytes s.toUTF8 = .ok raw := correct hr
      have hs := (h.specialized o s.toUTF8 a).trans (onString s _)
      rw [front, hp, source_iff correct hr] at hs
      simpa using hs
  · intro h
    have hl (b : ByteArray) (ts : Array LToken) :
        lex b = .ok ts ↔ ∃ s : String, b = s.toUTF8 ∧ g.tokens s ts := by
      simp only [Parse.Fields.lex_iff, h.lexical]
    have hp (b : ByteArray) (a : Source) :
        parseBytes b = .ok a ↔ ∃ s : String, b = s.toUTF8 ∧ g.raw s a := by
      simp only [parse, hl]
      constructor
      · rintro ⟨ts,⟨s,e,ht⟩,ha⟩
        exact ⟨s,e,ts,ht,(h.parser ht a).mp ha⟩
      · rintro ⟨s,e,ts,ht,ha⟩
        exact ⟨ts,⟨s,e,ht⟩,(h.parser ht a).mpr ha⟩
    refine ⟨hl, h.parser, fun s a => (hp s.toUTF8 a).trans (onString s _), hp, ?_⟩
    intro o b a
    simp only [front, hp]
    constructor
    · rintro ⟨raw,⟨s,e,hr⟩,ha⟩
      exact ⟨s,e,raw,hr,(h.specialize hr o a).mp ha⟩
    · rintro ⟨s,e,raw,hr,ha⟩
      exact ⟨raw,⟨s,e,hr⟩,(h.specialize hr o a).mpr ha⟩

variable {selection : Options → Source → Source → Prop}

open Silmaril.Wasm.Wax.Full.Parse.Fields in
public theorem partialFieldRaw (h : (partialFieldGrammar selection).raw s raw) : parseString s = .ok raw := by
  obtain ⟨ts,⟨xs,ht,e⟩,ys,l,hb,k⟩ := h
  have hl := lex_eq (bytes s) ht
  rw [← e, Array.toArray_toList] at hl
  exact (parse _ _).mpr ⟨ts,hl,parseTokens_eq (withLiterals simple) hb k⟩

end Silmaril.Proofs.Wasm.Wax.Full.Correspondence.Front
