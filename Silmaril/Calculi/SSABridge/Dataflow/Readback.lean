module

public import Silmaril.Calculi.SSABridge.Dataflow.Labels

/-!
# Unique inverse on the images modulo the named equations

The native term or derivation can be arbitrary, provided it belongs
to the equation class of a program. Readback of that class is its
unique normal representative. The witness computes by normalization.
-/

public section

namespace Silmaril.Calculi.SSABridge.Dataflow.Program

open Isotope LetIter.LocallyNameless

variable {P E : Type} {Δ : SSA.Ctx (sig P E)} (x : Program P E Δ)

theorem iter_readback {t : Tm Empty (Op (sig P E)) Δ.length}
    (ht : AbortEquiv false .nil (context Δ) t (toIter x.source) B) :
    ∃! y : Program P E Δ, y.normal = y ∧ AbortEquiv false .nil (context Δ) t (toIter y.source) B := by
  refine ⟨x.normal, ⟨x.normal_normal, ht.trans (.equiv x.iter_normal)⟩, ?_⟩
  exact fun y ⟨hy, he⟩ => hy.symm.trans ((y.iterAbort_iff x).mp (he.symm.trans ht))

theorem par_readback {t : LetParIter.Tm Empty (Op (sig P E)) Δ.length}
    {d : Parallel.Derivation (Op (sig P E)) .nil (context Δ) t B}
    (hx : x.admitted) (ht : LetParIter.Equiv false .nil d x.typing) :
    ∃! y : Program P E Δ, y.normal = y ∧ LetParIter.Equiv false .nil d y.typing := by
  refine ⟨x.normal, ⟨x.normal_normal, ht.trans (x.par_normal hx)⟩, ?_⟩
  exact fun y ⟨hy, he⟩ => hy.symm.trans (y.normal_of_par x (he.symm.trans ht))

theorem region_readback {r : SSA.Reg (sig P E) Δ (.arr A)} (hr : SSA.LEqv r x.region) :
    ∃! y : Program P E Δ, y.normal = y ∧ SSA.LEqv r y.region := by
  refine ⟨x.normal, ⟨x.normal_normal, hr.trans ((x.region_iff _).mpr x.normal_normal.symm)⟩, ?_⟩
  exact fun y ⟨hy, he⟩ => hy.symm.trans ((y.region_iff x).mp (he.symm.trans hr))

/-- Both directions of the inverse for an arbitrary native endpoint and
an arbitrary region in the admitted images. D lands back in the native
class precisely when the region is equivalent to C of its representative. -/
theorem iter_inverse {t : Tm Empty (Op (sig P E)) Δ.length}
    (ht : AbortEquiv false .nil (context Δ) t (toIter x.source) B)
    {r : SSA.Reg (sig P E) Δ (.arr A)} (y : Program P E Δ) (hr : SSA.LEqv r y.region) :
    AbortEquiv false .nil (context Δ) (toIter r.D) t B ↔ SSA.LEqv r x.region := by
  have eq := (y.iter_image_iff x ((y.region_image_iff r).mp hr) (.refl _)).trans (x.region_image_iff r).symm
  exact ⟨fun h => eq.mp (h.trans ht), fun h => (eq.mpr h).trans ht.symm⟩

/-- D has representative `y.source`. Compile that representative back
to the selected parallel derivation. The test is independent of its choice. -/
theorem par_inverse {t : LetParIter.Tm Empty (Op (sig P E)) Δ.length}
    {d : Parallel.Derivation (Op (sig P E)) .nil (context Δ) t B}
    (hx : x.admitted) (ht : LetParIter.Equiv false .nil d x.typing)
    {r : SSA.Reg (sig P E) Δ (.arr A)} (y : Program P E Δ)
    (hy : y.admitted) (hr : SSA.Eqv r.D y.source) :
    LetParIter.Equiv false .nil y.typing d ↔ SSA.LEqv r x.region := by
  have e := (y.region_image_iff r).mpr hr
  exact ⟨fun h => e.trans ((y.par_region_iff x hy hx).mp (h.trans ht)),
    fun h => ((y.par_region_iff x hy hx).mpr (e.symm.trans h)).trans ht.symm⟩

variable (a : Program P E (A :: Δ))

theorem case_readback {t : LetCase.LocallyNameless.Tm Empty (Op (sig P E)) (A :: Δ).length}
    (ht : LetCase.LocallyNameless.AbortEquiv false .nil (context (A :: Δ)) t a.caseCode B) :
    ∃! b : Program P E (A :: Δ), b.normal = b ∧
      LetCase.LocallyNameless.AbortEquiv false .nil (context (A :: Δ)) t b.caseCode B := by
  refine ⟨a.normal, ⟨a.normal_normal, ht.trans (.equiv a.case_normal)⟩, ?_⟩
  exact fun b ⟨hb, he⟩ => hb.symm.trans ((b.caseAbort_iff a).mp (he.symm.trans ht))

theorem case_inverse {t : LetCase.LocallyNameless.Tm Empty (Op (sig P E)) (A :: Δ).length}
    (ht : LetCase.LocallyNameless.AbortEquiv false .nil (context (A :: Δ)) t a.caseCode B)
    {r : SSA.Reg (sig P E) (A :: Δ) (.arr A)} (b : Program P E (A :: Δ)) (hr : SSA.Eqv r.D b.source) :
    LetCase.LocallyNameless.AbortEquiv false .nil (context (A :: Δ)) b.caseCode t B ↔
      SSA.LEqv r a.region := by
  have e := (b.region_image_iff r).mpr hr
  exact ⟨fun h => e.trans ((b.case_region_iff a).mp (h.trans ht)),
    fun h => ((b.case_region_iff a).mpr (e.symm.trans h)).trans ht.symm⟩

theorem label_readback {t : SSA.Lbl (sig P E) Δ (.arr A) (.arr A)} (ht : SSA.LEqv t a.label) :
    ∃! b : Program P E (A :: Δ), b.normal = b ∧ SSA.LEqv t b.label := by
  refine ⟨a.normal, ⟨a.normal_normal, ht.trans ((a.label_iff _).mpr a.normal_normal.symm)⟩, ?_⟩
  exact fun b ⟨hb, he⟩ => hb.symm.trans ((b.label_iff a).mp (he.symm.trans ht))

end Silmaril.Calculi.SSABridge.Dataflow.Program
