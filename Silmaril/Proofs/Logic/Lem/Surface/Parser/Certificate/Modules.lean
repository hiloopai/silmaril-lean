module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Source.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Types

/-! # The module fragment needs no hypothesis of a supplied derivation -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {ts : Array Token} {i j k l m : Nat} {s : Span}
set_option maxRecDepth 5000

theorem spec {x a t} (hv : SymbolAt ts i "val") (hx : NameSyntax ts (i+1) x j)
    (ha : AsciiSyntax ts j a k) (hc : SymbolAt ts k ":")
    (ht : Builds grammar ts ["typschm"] (k+1) [.scheme t] l)
    (hr : DeclRange ts i l m s) : Item ts i ⟨s,.spec x a t⟩ m := by
  obtain ⟨_,_,v⟩ := hv
  obtain ⟨_,_,c⟩ := hc
  refine ⟨_,build 329 (syms := ["val_spec"]) (vs := [.decl _]) ?_ rfl rfl,hr⟩
  cases ha with
  | none =>
    exact build 254 (.shift (sym := "Val") v rfl (cons (name hx) (.shift (sym := "Colon") c rfl ht)))
      rfl (by rw [extent_eq hr.1]; rfl)
  | some hl hb hz =>
    obtain ⟨_,_,a⟩ := hl
    obtain ⟨_,b⟩ := hb
    obtain ⟨_,_,z⟩ := hz
    exact build 255 (.shift (sym := "Val") v rfl (cons (name hx) (.shift (sym := "Lsquare") a rfl
      (.shift (sym := "BacktickString") b rfl (.shift (sym := "Rsquare") z rfl
        (.shift (sym := "Colon") c rfl ht)))))) rfl (by rw [extent_eq hr.1]; rfl)

private theorem action {v} (h : ActionSyntax ts i v j) :
    Builds grammar ts ["open_import"] i [.modules v] j := by
  cases h with
  | openOnly h =>
    obtain ⟨_,_,ht⟩ := h
    exact build 317 (.shift (sym := "Open_") ht rfl .nil) rfl rfl
  | includeOnly h =>
    obtain ⟨_,_,ht⟩ := h
    exact build 318 (.shift (sym := "Include_") ht rfl .nil) rfl rfl
  | importOnly h =>
    obtain ⟨_,_,ht⟩ := h
    exact build 319 (.shift (sym := "Import_") ht rfl .nil) rfl rfl
  | openImport h k =>
    obtain ⟨_,_,ha⟩ := h
    obtain ⟨_,_,hb⟩ := k
    exact build 320 (.shift (sym := "Open_") ha rfl (.shift (sym := "Import_") hb rfl .nil)) rfl rfl
  | includeImport h k =>
    obtain ⟨_,_,ha⟩ := h
    obtain ⟨_,_,hb⟩ := k
    exact build 321 (.shift (sym := "Include_") ha rfl (.shift (sym := "Import_") hb rfl .nil)) rfl rfl

private theorem paths {xs} (h : Series Eq (PathSyntax ts) i xs j) (hn : xs ≠ []) :
    Builds grammar ts ["ids"] i [.paths xs] j := by
  induction h with
  | nil => contradiction
  | cons eq hp hs ih =>
    cases eq
    cases hs with
    | nil => exact build 367 (path hp) rfl rfl
    | cons => exact build 368 (cons (path hp) (ih (by simp))) rfl rfl

private theorem backends {xs} (h : Series Eq (BackendSyntax ts) i xs j) (hn : xs ≠ []) :
    Builds grammar ts ["backtickstrings"] i [.strings xs] j := by
  induction h with
  | nil => contradiction
  | cons eq hp hs ih =>
    cases eq
    obtain ⟨⟨_,_,ht⟩,rfl⟩ := hp
    cases hs with
    | nil => exact build 369 (.shift (sym := "BacktickString") ht rfl .nil) rfl rfl
    | cons => exact build 370 (.shift (sym := "BacktickString") ht rfl (ih (by simp))) rfl rfl

theorem moduleItem {d} (h : ModuleItem ts i d j) : Item ts i d j := by
  induction h using ModuleItem.rec (motive_2 := fun i ds j _ => Series Eq (Item ts) i ds j) with
  | spec hv hx ha hc ht hr => exact spec hv hx ha hc (build 244 (types ht) rfl rfl) hr
  | alias hm hx hc he hp hr => exact alias hm hx hc he hp hr
  | body hm hx hc he hs hn _ hf hr ih => exact body hm hx hc he hs hn ih hf hr
  | paths ha hn ps hr =>
    exact ⟨_,build 327 (cons (action ha) (paths ps hn)) rfl (by rw [extent_eq hr.1]; rfl),hr⟩
  | @backends _ j _ _ _ _ _ ha hn bs hr =>
    have all := build (ts := ts) (i := j) (sym := "targets_opt") (v := .selector .all) 263 .nil rfl rfl
    exact ⟨_,build 326 (cons (action ha) (cons all (backends bs hn))) rfl (by rw [extent_eq hr.1]; rfl),hr⟩
  | nil => exact .nil
  | cons eq _ _ a b => exact .cons eq a b

private theorem moduleSeries {ds} (h : Series Eq (ModuleItem ts) i ds j) :
    Series Eq (Item ts) i ds j := by
  induction h with
  | nil => exact .nil
  | cons eq hd _ ih => exact .cons eq (moduleItem hd) ih

theorem fromItems {filename source f} (hl : tokenize filename source = .ok ts)
    (hp : parseFileNamed filename source = .ok f)
    (hs : Series Eq (Item ts) 0 f.decls (ts.size-1)) : ∃ w, parse filename source w = some f := by
  obtain ⟨rfl,rfl,hn,_⟩ := parseFileNamed_source_iff.mp hp
  obtain ⟨p,he,_⟩ := last_eof (tokenize_iff.mp hl).stream
  have hb := file hs hn he
  have hsz := (Array.getElem?_eq_some_iff.mp he.choose_spec).choose
  rw [show ts.size-1+1 = ts.size by omega] at hb
  obtain ⟨w,hw⟩ := check_exists.mpr ⟨ts,tokenize_iff.mp hl,hb⟩
  exact ⟨w,parse_iff.mpr ⟨hp,hw⟩⟩

theorem modules {filename source f} (hl : tokenize filename source = .ok ts)
    (hf : moduleFragment ts = true) :
    (∃ w, parse filename source w = some f) ↔ parseFileNamed filename source = .ok f := by
  refine ⟨fun ⟨_,hw⟩ => (parse_iff.mp hw).1,fun hp => fromItems hl hp ?_⟩
  exact moduleSeries (parseFileNamed_modules hl hf hp).2.2.2

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
