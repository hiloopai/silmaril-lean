module

public import Silmaril.SSA.LexicalReflection.Thms
public import Silmaril.SSA.LexicalComparison.Semantics.Thms

/-! Consequences of reflection using Neel Krishnaswami's inherited laws and completeness. -/

public section

namespace SSA.LexicalReflection

open LexEquations LexicalComparison CategoryTheory

variable {S : Sig} {Γ L N : Ctx S} {r s : Rgn S Γ L}

/-- Collapse two levels of feedback for any number of labels. The generator
in the independent system takes only one label. -/
theorem group_codiag (t : Rgn S Γ (N ++ L))
    (w : ∀ ⦃B : S.Ty⦄, Var N B → Rgn S (B :: Γ) (N ++ (N ++ L)))
    (ht : IsPaper t) (hw : ∀ ⦃B : S.Ty⦄ (x : Var N B), IsPaper (w x)) :
    RegionEq (.wh N t fun _ x => .wh N (.br x.appL (.var .z)) fun _ y => (w y).ren Ren.wk.lift)
      (.wh N t fun _ y => (w y).lren (Ren.contr N)) :=
  reflect ⟨ht, fun _ _ => ⟨trivial, fun _ y => (hw y).ren _⟩⟩
    ⟨ht, fun _ y => (hw y).lren _⟩ (Rgn.codiag t w)

/-- A proof about the structured code with one loop per group suffices. -/
theorem region_iff_lower (hr : IsPaper r) (hs : IsPaper s) :
    RegionEq r s ↔ Eqv (lower r) (lower s) :=
  (region_iff_inherited hr hs).trans inherited_iff_lower

/-- The lexical region rules are complete for small indexed Elgot Freyd models. -/
theorem region_iff_interp (hr : IsPaper r) (hs : IsPaper s) :
    RegionEq r s ↔ ∀ (V : Type) [Category.{0} V] [CartesianMonoidalCategory V] [Distributive V]
      (K : IndexedElgotFreyd.{0} V) (I : Interp S K), I.interpL r.tr = I.interpL s.tr :=
  (region_iff_inherited hr hs).trans Rgn.Eqv.iff_interp

/-- Small unindexed models also suffice. -/
theorem region_iff_freyd (hr : IsPaper r) (hs : IsPaper s) :
    RegionEq r s ↔ ∀ (V : Type) [Category.{0} V] [CartesianMonoidalCategory V] [Distributive V]
      (F : ElgotFreyd.{0} V) (I : Interp S F.toIndexed), I.interpL r.tr = I.interpL s.tr :=
  (region_iff_inherited hr hs).trans inherited_iff_freyd

end SSA.LexicalReflection
