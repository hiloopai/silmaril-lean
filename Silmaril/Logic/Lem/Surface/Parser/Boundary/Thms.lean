module

public import Silmaril.Logic.Lem.Surface.Parser.Boundary.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Types.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import Silmaril.Proofs.Logic.Lem.Surface.Parser.TypeComplete

/-! # Parsing complete intervals of names, paths and types -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

variable {ts : Array Token} {i j : Nat}

theorem Delimited.bound {xs} (h : Delimited ts i xs) : i < ts.size :=
  Proofs.Logic.Lem.Surface.Parser.delimited_bound h

theorem Delimited.exclude {xs op} (h : Delimited ts i xs) (hm : op ∈ xs) : ¬ SymbolAt ts i op :=
  Proofs.Logic.Lem.Surface.Parser.delimited_exclude h hm

/-- Determinism identifies both the located AST and the exclusive end. -/
theorem Reads.unique {α} {p : P α} {x y k} (h : Reads p ts i x j) (g : Reads p ts i y k) :
    x = y ∧ j = k := by
  have he := Except.ok.inj (h.symm.trans g)
  exact ⟨congrArg Prod.fst he, congrArg (fun v => v.2.index) he⟩

/-- The test may consume a separator. Progress is required of the combined step.
One token remains for the final negative test. -/
theorem many_complete {α sep r} {test : P Bool} {p : P α} {xs}
    (ht : ∀ a b x c, sep a b → r b x c →
      a < c ∧ Reads test ts a true b ∧ Reads p ts b x c)
    (hs : Series sep r i xs j) (hj : j < ts.size) (hf : Reads test ts j false j) :
    Reads (many test p) ts i xs j :=
  Proofs.Logic.Lem.Surface.Parser.many_complete ht hs hj hf

theorem name_complete {x} (h : NameSyntax ts i x j) : Reads name ts i x j :=
  Proofs.Logic.Lem.Surface.Parser.name_complete h

theorem path_complete {x} (h : PathSyntax ts i x j) (hj : j < ts.size) (hf : ¬ SymbolAt ts j ".") :
    Reads path ts i x j :=
  Proofs.Logic.Lem.Surface.Parser.path_complete h hj hf

/-- The token width bounds the necessary nesting fuel, independently of the suffix. -/
theorem typeP_complete {x n} (h : TypeSyntax ts .ty i x j) (hn : j-i ≤ n) (hf : TypeEnd ts j) :
    Reads (typeP n) ts i x j :=
  Proofs.Logic.Lem.Surface.Parser.typeP_complete h hn hf

theorem ty_complete {x} (h : TypeSyntax ts .ty i x j) (hf : TypeEnd ts j) : Reads ty ts i x j :=
  Proofs.Logic.Lem.Surface.Parser.ty_complete h hf

theorem ty_iff {x} (hf : TypeEnd ts j) : Reads ty ts i x j ↔ TypeSyntax ts .ty i x j :=
  ⟨fun h => (ty_sound h).2.1, fun h => ty_complete h hf⟩

theorem ty_whole_iff {filename source x} (hl : tokenize filename source = .ok ts) :
    Reads ty ts 0 x (ts.size-1) ↔ TypeSyntax ts .ty 0 x (ts.size-1) := by
  obtain ⟨_,ht,_⟩ := last_eof (tokenize_stream hl)
  exact ty_iff (.inl ⟨_,ht⟩)

end Silmaril.Logic.Lem.Surface.Parser
