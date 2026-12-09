module

public import Silmaril.Wasm.Binaryen.Toolkit.WatRenderPrintable
public import Silmaril.Formats.SExp.WatRender.Thms

public section

/-! # Proofs: the canonical WAT renderer's lexical check passes on `WatPrintable` documents -/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatRender

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Formats.SExpPrinter

theorem enc_ascii : ∀ b : UInt8, b.toNat < 0x80 → String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
  decide

theorem literal_char : ∀ b : UInt8, Wasm.Wat.Print.literalByte b = true →
    Wasm.Wat.Print.byteChars b = [Char.ofNat b.toNat] ∧ PlainStrChar (Char.ofNat b.toNat) ∧
      b.toNat < 0x80 := by
  decide

theorem atomOK {a : Atom} (h : WatAtomOK a) : AtomOK watAtomText a := by
  cases a with
  | sym t =>
    obtain ⟨hne, hid, hd⟩ := h
    obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨hne, fun n rest hr => ?_⟩
    change lexGo .core3 (n + 1) (t.toList ++ rest) = _
    rw [hcs, lexGo_run n (hid c (by simp [hcs])) (fun d hd' => hid d (by simp [hcs, hd'])) hr]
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
    rw [e, lexGo_run n (by decide) (fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hid _ (by simp [hds])
      · exact hid c (by simp [hds, hc])) hr]
    congr 2
    simp [classify, ← hds]
  | str bs =>
    obtain ⟨hlit, hlen⟩ := h
    refine ⟨by simp [watAtomText, Wasm.Wat.Print.string], fun n rest hr => ?_⟩
    have hmap : bs.flatMap Wasm.Wat.Print.byteChars = bs.map (fun b => Char.ofNat b.toNat) := by
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.flatMap_cons, List.map_cons, (literal_char b (hlit b (by simp))).1]
        rw [ih (fun b hb => hlit b (by simp [hb])) (by simp at hlen; omega)]
        rfl
    have henc : (bs.map (fun b => Char.ofNat b.toNat)).flatMap String.utf8EncodeChar = bs := by
      clear hmap
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.map_cons, List.flatMap_cons,
          enc_ascii b (literal_char b (hlit b (by simp))).2.2]
        rw [ih (fun b hb => hlit b (by simp [hb])) (by simp at hlen; omega)]
        rfl
    have e : (watAtomText (.str bs)).toList ++ rest =
        '"' :: bs.map (fun b => Char.ofNat b.toNat) ++ '"' :: rest := by
      simp [watAtomText, Wasm.Wat.Print.string, hmap]
    rw [e, lexGo_str n (fun d hd => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
        exact (literal_char b (hlit b hb)).2.1) (by rw [henc]; exact hlen) hr, henc]

theorem printable {x : SExp} (h : WatPrintable x) : Printable watAtomText x := by
  induction h with
  | atom ha => exact .atom (atomOK ha)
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

theorem render_complete {trees : List SExp} (h : ∀ x ∈ trees, WatPrintable x) :
    renderWatDocumentWith? watAtomText (listOf trees) =
      some (String.intercalate "\n" (trees.map (printSExp2With watAtomText))) := by
  unfold renderWatDocumentWith?
  simp [sexpWatExec?_printDoc watAtomText trees (fun x hx => printable (h x hx))]

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatRender
