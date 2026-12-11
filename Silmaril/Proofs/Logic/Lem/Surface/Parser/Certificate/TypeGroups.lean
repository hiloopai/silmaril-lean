module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.TypeGroups.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Types
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Schemes

/-! # Abbreviations, variants, record fields and mutually declared types -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {ts : Array Token} {i j k : Nat}
set_option maxRecDepth 5000

private theorem typedField {f} (h : TypedField ts i f j) :
    Builds grammar ts ["xtyp"] i [.nameTy f] j := by
  cases h with
  | field x c t => exact build 336 (cons (name x) (mark "Colon" c rfl (types t))) rfl rfl

private theorem fields {fs} (h : Semis ts (TypedField ts) i fs j) (hn : fs ≠ []) :
    Builds grammar ts ["xtyps"] i [.nameTys fs] j :=
  semis (fun f => build 337 (typedField f) rfl rfl)
    (fun f s => build 338 (cons (typedField f) (mark "Semi" s rfl .nil)) rfl rfl)
    (fun f s tail => build 339 (cons (typedField f) (mark "Semi" s rfl tail)) rfl rfl) h hn

private theorem args {xs} (h : Separated ts "*" (TypeSyntax ts .app) i xs j) :
    Builds grammar ts ["star_typ_list"] i [.tys xs] j :=
  separated (fun t => build 36 (types t) rfl rfl)
    (fun t s tail => build 37 (cons (types t) (mark "Star" s rfl tail)) rfl rfl) h

private theorem ctor {c} (h : ConstructorSyntax ts i c j) :
    Builds grammar ts ["ctor_texp"] i [.ctor c] j := by
  cases h with
  | args x o ts => exact build 340 (cons (name x) (mark "Of" o rfl (args ts))) rfl rfl
  | nullary x => exact build 341 (name x) rfl rfl

private theorem ctors {cs} (h : Separated ts "|" (ConstructorSyntax ts) i cs j) :
    Builds grammar ts ["ctor_texps"] i [.ctors cs] j :=
  separated (fun c => build 343 (ctor c) rfl rfl)
    (fun c s tail => build 344 (cons (ctor c) (mark "Bar" s rfl tail)) rfl rfl) h

private theorem unmarked {cs} (h : Separated ts "|" (ConstructorSyntax ts) i cs j)
    (hn : ∀ x, cs ≠ [(x,[])]) : Builds grammar ts ["texp"] i [.body (.variant cs)] j := by
  obtain ⟨x,ys,k,rfl,hx,tail⟩ := h
  cases tail with
  | nil =>
    cases hx with
    | nullary => exact (hn _ rfl).elim
    | args x o ts =>
      refine build 349 (syms := ["ctor_single_texp"]) (vs := [.ctor _]) ?_ rfl rfl
      exact build 342 (cons (name x) (mark "Of" o rfl (args ts))) rfl rfl
  | cons sep y ys =>
    obtain ⟨s,rfl⟩ := sep
    exact build 348 (cons (ctor hx) (mark "Bar" s rfl (ctors ⟨_,_,_,rfl,y,ys⟩))) rfl rfl

private theorem typeBody {b} (h : TypeBodySyntax ts i b j) :
    (i = j ∧ b = .opaque) ∨ (SymbolAt ts i "=" ∧ Builds grammar ts ["texp"] (i+1) [.body b] j) := by
  cases h with
  | «opaque» => exact .inl ⟨rfl,rfl⟩
  | synonym eq t => exact .inr ⟨eq, build 345 (types t) rfl rfl⟩
  | record eq l hn fs r =>
    exact .inr ⟨eq,build 346 (mark "LtBar" l rfl (cons (fields fs hn) (mark "BarGt" r rfl .nil))) rfl rfl⟩
  | marked eq b cs => exact .inr ⟨eq,build 347 (mark "Bar" b rfl (ctors cs)) rfl rfl⟩
  | variant eq cs hn => exact .inr ⟨eq,unmarked cs hn⟩

private theorem sectionName {v} (h : NameSection ts i (some v) j) :
    Builds grammar ts ["name_sect"] i [.sectionName v] j := by
  cases h with
  | some l x eq t r =>
    obtain ⟨_,ht⟩ := t
    exact build 350 (mark "Lsquare" l rfl (cons (name x) (mark "Eq" eq rfl
      (.shift (sym := "String") ht rfl (mark "Rsquare" r rfl .nil))))) rfl rfl

theorem typeDef {t} (h : TypeDefSyntax ts i t j) : Builds grammar ts ["td"] i [.td t] j := by
  cases h with
  | @decl _ _ _ _ _ _ a _ x ps hs b =>
    have head := cons (name x) (params ps)
    rcases typeBody b with ⟨rfl,rfl⟩ | ⟨eq,t⟩
    · cases a with
      | none => cases hs; exact build 351 head rfl rfl
      | some => exact build 352 (append head (sectionName hs)) rfl rfl
    · cases a with
      | none => cases hs; exact build 353 (append head (mark "Eq" eq rfl t)) rfl rfl
      | some => exact build 354 (append head (cons (sectionName hs) (mark "Eq" eq rfl t))) rfl rfl

theorem typeGroup {ds} (h : Separated ts "and" (TypeDefSyntax ts) i ds j) :
    Builds grammar ts ["tds"] i [.tds ds] j :=
  separated (fun t => build 355 (typeDef t) rfl rfl)
    (fun t s tail => build 356 (cons (typeDef t) (mark "And" s rfl tail)) rfl rfl) h

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
