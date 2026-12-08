module

public import Silmaril.Formats.Parser.Bounded.Span.Defs
public import Silmaril.Formats.Parser.Lattice.Thms

@[expose] public section

/-!
# Witness spans of bounded parser families: theorems

Colimits of support diagrams are unions of supports, contained in the bound.
Equality with the intended relation needs the explicit exhaustion hypothesis.
-/

namespace Silmaril.Formats.Parser.Bounded

open CategoryTheory
open Silmaril.Formats.Parser

universe u v

variable {S A : Type u} {I : Type v}

@[simp] theorem Family.levelSpan_support (F : Family S I A) (i : I) :
    ParseCST.support (F.levelSpan i).span = (F.support i).rel :=
  ParseCST.support_ofRel _

namespace OrderedFamily

variable [Preorder I] (F : OrderedFamily S I A)

theorem colimit_support :
    Limits.colimit F.supportFunctor = ⨆ i, F.toFamily.support i :=
  FixedAST.colimit_eq_iSup F.supportFunctor

theorem limit_support :
    Limits.limit F.supportFunctor = ⨅ i, F.toFamily.support i :=
  FixedAST.limit_eq_iInf F.supportFunctor

theorem colimit_support_le_intended :
    Limits.colimit F.supportFunctor ≤ FixedAST.of F.intended :=
  F.colimit_support ▸ F.toFamily.iSup_support_le_intended

/-- The colimit of supports is the intended relation exactly under exhaustion. -/
theorem colimit_support_eq_intended_iff :
    Limits.colimit F.supportFunctor = FixedAST.of F.intended ↔ F.toFamily.Exhaustive :=
  F.colimit_support ▸ F.toFamily.iSup_support_eq_intended_iff

end OrderedFamily

namespace CSTFamily

variable [Preorder I] {R : S → A → Prop} (X : CSTFamily R I)

theorem colimit_support :
    Limits.colimit X.supportFunctor = ⨆ i, FixedAST.of (ParseCST.support (X.obj i).span) :=
  FixedAST.colimit_eq_iSup X.supportFunctor

theorem limit_support :
    Limits.limit X.supportFunctor = ⨅ i, FixedAST.of (ParseCST.support (X.obj i).span) :=
  FixedAST.limit_eq_iInf X.supportFunctor

theorem colimit_support_le :
    Limits.colimit X.supportFunctor ≤ FixedAST.of R :=
  X.colimit_support ▸ iSup_le fun i => (X.obj i).bounded

end CSTFamily

end Silmaril.Formats.Parser.Bounded
