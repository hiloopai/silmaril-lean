module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportField.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImport.Readback

@[expose] public section

/-! # Production inverse of export fields

* `export_inverse`: `exportSyntax?` and `parseExport?` on a function, memory or global export
  with a `NameOK` name, from #8383's `name_inverse` and `index_inverse`;
* `parseFields?_cons_export` and `exports_inverse_append`: one `parseFields?` step on an `export`
  field, and a generic exports-list step over any already-parsed tail.

No module composition is proved here.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem export_inverse {e : Export} (hn : NameOK e.name) (hk : ExportKindOK e.index) :
    ExportInverse e := by
  obtain ⟨name, index⟩ := e
  obtain ⟨bs, hb, hpb⟩ := name_inverse hn
  cases index with
  | func x =>
    obtain ⟨hx, hpx⟩ := index_inverse x
    refine ⟨L [K "export", .atom (.str bs), L [K "func", K (toString x.toNat)]], ?_, ?_,
      ⟨_, toList?_listOf _⟩⟩
    · simp only [exportSyntax?, hb, hx]
      rfl
    · simp only [parseExport?, toList?_listOf, hpb, hpx, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
  | memory x =>
    obtain ⟨hx, hpx⟩ := index_inverse x
    refine ⟨L [K "export", .atom (.str bs), L [K "memory", K (toString x.toNat)]], ?_, ?_,
      ⟨_, toList?_listOf _⟩⟩
    · simp only [exportSyntax?, hb, hx]
      rfl
    · simp only [parseExport?, toList?_listOf, hpb, hpx, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
  | global x =>
    obtain ⟨hx, hpx⟩ := index_inverse x
    refine ⟨L [K "export", .atom (.str bs), L [K "global", K (toString x.toNat)]], ?_, ?_,
      ⟨_, toList?_listOf _⟩⟩
    · simp only [exportSyntax?, hb, hx]
      rfl
    · simp only [parseExport?, toList?_listOf, hpb, hpx, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
  | tag _ => exact hk.elim
  | table _ => exact hk.elim

/-- One `parseFields?` step on an `export` field. -/
theorem parseFields?_cons_export {y : Text.SExp} {ys : List Text.SExp} {e : Export}
    {m : Wasm.Module} (hy : ∃ zs, toList? y = some (.atom (.sym "export") :: zs))
    (he : parseExport? y = some e) (hm : parseFields? ys = some m) :
    parseFields? (y :: ys) = some { m with exports := e :: m.exports } := by
  obtain ⟨zs, hz⟩ := hy
  simp only [parseFields?, Option.bind_eq_bind]
  rw [hm, Option.bind_some, hz]
  simp only [Option.bind_some]
  rw [he]
  rfl

/-- **Generic exports-list step.** Exports whose production inverse holds are dispatched in
order over any tail the dispatcher has already read. -/
theorem exports_inverse_append {es : List Export} (h : ∀ e ∈ es, ExportInverse e)
    {rest : List Text.SExp} {m : Wasm.Module} (hm : parseFields? rest = some m) :
    ∃ vs, es.mapM exportSyntax? = some vs ∧
      parseFields? (vs ++ rest) = some { m with exports := es ++ m.exports } := by
  induction es with
  | nil => exact ⟨[], rfl, by simpa using hm⟩
  | cons e es ih =>
    obtain ⟨y, hy, hpy, hhead⟩ := h e (by simp)
    obtain ⟨vs, hvs, hpvs⟩ := ih (fun e he => h e (by simp [he]))
    refine ⟨y :: vs, ?_, ?_⟩
    · simp [List.mapM_cons, hy, hvs]
    · rw [List.cons_append, parseFields?_cons_export hhead hpy hpvs]
      simp

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
