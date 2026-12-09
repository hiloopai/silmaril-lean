module

public import Silmaril.Wasm.Binaryen.Toolkit.WatRenderBytes.Defs
public import Silmaril.Formats.SExp.WatRender.Bytes.Thms
public import Silmaril.Formats.SExp.WatRender.Thms
public import Silmaril.Formats.SExp.EncodingWatFullLexer

public section

/-! # Proofs: the canonical WAT renderer's byte route on `WatBytePrintable` documents

* `byteChars_decode`: the string-body decoder reads `watAtomText`'s escaped body of **any**
  byte list back as exactly that list. The per-byte facts are finite and checked by `decide`
  against the production `literalByte`, `byteChars` and `hexDigit`.
* `atomOKBytes`, `printableBytes`: the byte-lexer contract for `watAtomText`.
* `renderWatDocument_bytes`: case analysis on the production `renderWatDocument?`, in its
  order. Routes 1 and 2 are certified by their own original-lexer checks; route 3 succeeds by
  `sexpWatByteExec?_printDoc`.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatRenderBytes

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Formats.SExpPrinter

/-! ## One byte -/

theorem literal_byte : ∀ b : UInt8, Wasm.Wat.Print.literalByte b = true →
    Wasm.Wat.Print.byteChars b = [Char.ofNat b.toNat] ∧ PlainStrChar (Char.ofNat b.toNat) ∧
      String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
  decide

theorem escaped_byte : ∀ b : UInt8, Wasm.Wat.Print.literalByte b = false →
    Wasm.Wat.Print.byteChars b =
        ['\\', Wasm.Wat.Print.hexDigit (b.toNat / 16), Wasm.Wat.Print.hexDigit b.toNat] ∧
      IsHexDigit (Wasm.Wat.Print.hexDigit (b.toNat / 16)) ∧
      IsHexDigit (Wasm.Wat.Print.hexDigit b.toNat) ∧
      UInt8.ofNat (16 * hexVal (Wasm.Wat.Print.hexDigit (b.toNat / 16)) +
        hexVal (Wasm.Wat.Print.hexDigit b.toNat)) = b := by
  decide

/-- **Exact decoding of escaped bodies**, for every byte list (printable or not, valid UTF-8 or
not). -/
theorem byteChars_decode (bs : List UInt8) (rest : List Char) :
    byteStrBody? (bs.flatMap Wasm.Wat.Print.byteChars ++ '"' :: rest) =
      some (bs.flatMap Wasm.Wat.Print.byteChars, bs, rest) := by
  induction bs with
  | nil => simpa using byteStrBody?_quote rest
  | cons b bs ih =>
    cases hl : Wasm.Wat.Print.literalByte b with
    | true =>
      obtain ⟨hc, hp, he⟩ := literal_byte b hl
      simp only [List.flatMap_cons, hc, List.cons_append, List.nil_append]
      rw [byteStrBody?_plain _ hp, ih, he]
      rfl
    | false =>
      obtain ⟨hc, h1, h2, hv⟩ := escaped_byte b hl
      simp only [List.flatMap_cons, hc, List.cons_append, List.nil_append]
      rw [byteStrBody?_escape _ ⟨h1, h2⟩, ih, hv]
      rfl

/-! ## Atoms and trees -/

theorem atomOKBytes {a : Atom} (h : WatByteAtomOK a) : AtomOKBytes watAtomText a := by
  cases a with
  | sym t =>
    obtain ⟨hne, hid, hd⟩ := h
    obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨hne, fun n rest hr => ?_⟩
    change lexGoBytes .core3 (n + 1) (t.toList ++ rest) = _
    rw [hcs, lexGoBytes_run n (hid c (by simp [hcs])) (fun d hd' => hid d (by simp [hcs, hd']))
      hr]
    congr 2
    have hcl : classify (c :: cs) = .sym (String.ofList (c :: cs)) := by
      cases cs with
      | nil => rfl
      | cons d ds =>
        have : c ≠ '$' := fun e => hd ⟨by simp [hcs, e], by simp [hcs]⟩
        simp [classify, this]
    rw [hcl, ← hcs]
    simp
  | id nm =>
    obtain ⟨hne, hid⟩ := h
    obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨by simp [watAtomText], fun n rest hr => ?_⟩
    have e : (watAtomText (.id nm)).toList = '$' :: (d :: ds) := by simp [watAtomText, hds]
    rw [e, lexGoBytes_run n (by decide) (fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hid _ (by simp [hds])
      · exact hid c (by simp [hds, hc])) hr]
    congr 2
    simp [classify, ← hds]
  | str bs =>
    refine ⟨by simp [watAtomText, Wasm.Wat.Print.string], fun n rest hr => ?_⟩
    have e : (watAtomText (.str bs)).toList ++ rest =
        '"' :: (bs.flatMap Wasm.Wat.Print.byteChars ++ '"' :: rest) := by
      simp [watAtomText, Wasm.Wat.Print.string]
    rw [e, lexGoBytes_str n (byteChars_decode bs rest) h hr]

theorem printableBytes {x : SExp} (h : WatBytePrintable x) : PrintableBytes watAtomText x := by
  induction h with
  | atom ha => exact .atom (atomOKBytes ha)
  | @list xs hxs hhead ih =>
    refine .list ih fun x hx => ?_
    cases xs with
    | nil => simp at hx
    | cons y ys =>
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx
      have hy := hxs y (by simp)
      cases hy with
      | @atom a ha =>
        cases a with
        | sym t =>
          have hat := hhead t rfl
          obtain ⟨hne, hid, -⟩ := ha
          obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
          have hc := hid c (by simp [hcs])
          have e : pr watAtomText (.atom (.sym t)) = t.toList := by
            simp [pr, printSExp2With, watAtomText]
          rw [e]
          rw [hcs] at hat ⊢
          refine ⟨?_, hat⟩
          intro e; simp at e; subst e; simp [IsIdChar] at hc
        | id n => simp [pr, printSExp2With, watAtomText]
        | str bs => simp [pr, printSExp2With, watAtomText, Wasm.Wat.Print.string]
      | @list zs _ _ =>
        cases zs with
        | nil => simp [pr, printSExp2With, listOf]
        | cons z zs => simp [pr, printSExp2With, listOf]

/-- Every `WatPrintable` tree is `WatBytePrintable`. -/
theorem watPrintable_bytes {x : SExp} (h : WatPrintable x) : WatBytePrintable x := by
  induction h with
  | @atom a ha =>
    refine .atom ?_
    cases a with
    | sym t => exact ha
    | id n => exact ha
    | str bs => exact ha.2
  | list _ hhead ih => exact .list ih hhead

/-! ## The renderer -/

theorem renderByte_complete {trees : List SExp} (h : ∀ x ∈ trees, WatBytePrintable x) :
    renderWatByteDocumentWith? watAtomText (listOf trees) =
      some (String.intercalate "\n" (trees.map (printSExp2With watAtomText))) := by
  unfold renderWatByteDocumentWith?
  simp [sexpWatByteExec?_printDoc watAtomText trees (fun x hx => printableBytes (h x hx))]

/-- A successful original-lexer route certifies its text with `sexpWatExec?`. -/
theorem exec_of_renderWith {g : Atom → String} {tree : SExp} {text : String}
    (h : renderWatDocumentWith? g tree = some text) : sexpWatExec? .core3 text = some tree := by
  unfold renderWatDocumentWith? at h
  cases ht : toList? tree with
  | none => simp [ht] at h
  | some trees =>
    rw [ht] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hc
      rw [← Option.some.inj h]
      exact hc
    · cases h

/-- A successful byte route certifies its text with `sexpWatByteExec?`. -/
theorem byteExec_of_renderByte {g : Atom → String} {tree : SExp} {text : String}
    (h : renderWatByteDocumentWith? g tree = some text) :
    sexpWatByteExec? .core3 text = some tree := by
  unfold renderWatByteDocumentWith? at h
  cases ht : toList? tree with
  | none => simp [ht] at h
  | some trees =>
    rw [ht] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hc
      rw [← Option.some.inj h]
      exact hc
    · cases h

/-- **The production renderer, whichever route answers, on `WatByteDocument`s.** -/
theorem renderWatDocument_bytes {tree : SExp} (h : WatByteDocument tree) :
    ∃ text, renderWatDocument? tree = some text ∧ sexpWatFullExec? .core3 text = some tree := by
  obtain ⟨trees, rfl, hp⟩ := h
  unfold renderWatDocument?
  cases h1 : renderWatDocumentWith? watAtomText (doc trees) with
  | some t =>
    exact ⟨t, rfl, sexpWatFullExec?_of_bytes (sexpWatByteExec?_of_original
      (exec_of_renderWith h1))⟩
  | none =>
    cases h2 : renderWatDocumentWith? watPlainUtf8AtomText (doc trees) with
    | some t =>
      exact ⟨t, rfl, sexpWatFullExec?_of_bytes (sexpWatByteExec?_of_original
        (exec_of_renderWith h2))⟩
    | none =>
      have h3 := renderByte_complete hp
      exact ⟨_, h3, sexpWatFullExec?_of_bytes (byteExec_of_renderByte h3)⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatRenderBytes
