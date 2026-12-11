module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Thms
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose

/-! # Scanned literals and the two-token unit -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {ts : Array Token} {i : Nat} {s : Span}
set_option maxRecDepth 5000

private theorem atom_not_unit {xs ys k} (h : Atom xs ys k) : k ≠ .literal .unit := by
  cases h with
  | ident => unfold word; split <;> simp; split <;> simp
  | symbolic => split <;> simp
  | _ => simp

private theorem scan_not_unit {p g cs r} (h : ScanSyntax p g cs r) :
    ∀ t ∈ r.toOption.getD [], t.kind ≠ .literal .unit := by
  induction h with
  | token a _ ih =>
    cases a with
    | atom _ b => have hx := atom_not_unit b; cases ‹Except _ _› <;> simp_all [Except.toOption, Except.map]
    | _ => cases ‹Except _ _› <;> simp_all [Except.toOption, Except.map]
  | eof | fault => simp [Except.toOption]
  | _ => assumption

theorem no_unit {p g cs} (h : ScanSyntax p g cs (.ok ts.toList)) :
    ∀ i s, ¬ At ts i (.literal .unit) s := by
  rintro i s ⟨gap,ht⟩
  exact scan_not_unit h ⟨.literal .unit,s,gap⟩
    (List.mem_of_getElem? (i := i) (by simpa [Except.toOption] using ht)) rfl

theorem lit {x} (h : At ts i (.literal x) s) (hu : ¬ At ts i (.literal .unit) s) :
    Builds grammar ts ["lit"] i [.lit x] (i+1) := by
  obtain ⟨g,t⟩ := h
  cases x with
  | unit => exact (hu ⟨g,t⟩).elim
  | bool b =>
    cases b
    · exact build 49 (.shift (sym := "False") t rfl .nil) rfl rfl
    · exact build 48 (.shift (sym := "True") t rfl .nil) rfl rfl
  | bit b =>
    cases b
    · exact build 57 (.shift (sym := "HashZero") t rfl .nil) rfl rfl
    · exact build 58 (.shift (sym := "HashOne") t rfl .nil) rfl rfl
  | str => exact build 54 (.shift (sym := "String") t rfl .nil) rfl rfl
  | char => exact build 55 (.shift (sym := "Char") t rfl .nil) rfl rfl
  | num raw n =>
    let k := Kind.literal (.num raw n)
    have : tag k = some "Num" ∨ tag k = some "BinNum" ∨ tag k = some "OctNum" ∨
        tag k = some "HexNum" := by
      unfold k tag
      simp only
      split <;> simp
    rcases this with e | e | e | e
    · exact build 50 (.shift t e .nil) rfl rfl
    · exact build 51 (.shift t e .nil) rfl rfl
    · exact build 52 (.shift t e .nil) rfl rfl
    · exact build 53 (.shift t e .nil) rfl rfl

theorem unit {t} (a : At ts i (.sym "(") s) (b : At ts (i+1) (.sym ")") t) :
    Builds grammar ts ["lit"] i [.lit .unit] (i+2) :=
  build 56 (mark "Lparen" ⟨_,a⟩ rfl (mark "Rparen" ⟨_,b⟩ rfl .nil)) rfl rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
