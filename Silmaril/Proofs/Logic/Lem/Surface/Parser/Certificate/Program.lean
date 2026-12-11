module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Source.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Leaves
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Schemes
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.TypeGroups
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Values
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Relations
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Directives
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Modules

/-! # Compose arbitrary declarations across module and file boundaries -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {ts : Array Token} {i j : Nat}
set_option maxRecDepth 5000

theorem programItem {d} (hu : ∀ i s, ¬ At ts i (.literal .unit) s) (h : ProgramItem ts i d j) :
    Item ts i d j := by
  induction h using ProgramItem.rec (motive_2 := fun i ds j _ => Series Eq (Item ts) i ds j) with
  | moduleItem h => exact moduleItem h
  | spec v x a c t r => exact spec v x a c (scheme t) r
  | body m x cap eq s hn _ e r ih => exact body m x cap eq s hn ih e r
  | types t ds r =>
    exact ⟨_,build 322 (mark "Type" t rfl (typeGroup ds)) rfl (by rw [extent_eq r.1]; rfl),r⟩
  | value v r => exact ⟨_,build 323 (value hu v) rfl (by rw [extent_eq r.1]; rfl),r⟩
  | backends a f hn bs r =>
    exact ⟨_,build 326 (cons (action a) (cons (selector f) (backends bs hn))) rfl (by rw [extent_eq r.1]; rfl),r⟩
  | relations a f ns rs r =>
    have args := mark "Indreln" a rfl (cons (selector f) (cons (relNames ns) (rules hu rs)))
    exact ⟨_,build 328 args rfl (by rw [extent_eq r.1]; rfl),r⟩
  | classItem c r => exact ⟨_,(extent_eq r.1) ▸ classBlock hu c,r⟩
  | directive a d r => exact ⟨_,(extent_eq r.1) ▸ directive hu a d,r⟩
  | claim a f x c e r => exact ⟨_,(extent_eq r.1) ▸ claim hu a f x c e,r⟩
  | nil => exact .nil
  | cons eq _ _ a b => exact .cons eq a b

theorem programSeries {ds} (hu : ∀ i s, ¬ At ts i (.literal .unit) s)
    (h : Series Eq (ProgramItem ts) i ds j) : Series Eq (Item ts) i ds j := by
  induction h with
  | nil => exact .nil
  | cons eq d _ ih => exact .cons eq (programItem hu d) ih

theorem parse_certificate {filename source f} :
    (∃ w, parse filename source w = some f) ↔ parseFileNamed filename source = .ok f := by
  refine ⟨fun ⟨_,hw⟩ => (parse_iff.mp hw).1,fun hp => ?_⟩
  obtain ⟨_,_,_,ts,hs,ds⟩ := parseFileNamed_source_iff.mp hp
  exact fromItems (tokenize_iff.mpr hs) hp (programSeries (no_unit hs) ds)

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
