module

public import Silmaril.Calculi.SSABridge.Dataflow.Equations
public import Silmaril.SSA.NativeEquations.Exits

/-!
# Native equations through Neel Krishnaswami's C and D

The admitted λ_lab image is closed under the original λ_lab equations.
The new reflection theorems use the full extended native LetIter relation.
-/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Dataflow.Program

open Isotope LetIter.LocallyNameless

variable {P E : Type} {Δ : SSA.Ctx (sig P E)} (x y : Program P E Δ)

/-- Forward the result to the distinguished single stoup. -/
def region : SSA.Reg (sig P E) Δ (.arr A) :=
  x.source.C (.app .stoup (.var .z))

theorem region_iff : SSA.LEqv x.region y.region ↔ x.normal = y.normal :=
  SSA.Eqv.iff_C.symm.trans (x.source_iff y)

/-- The lexical presentation may forward to any fixed exit. -/
theorem send_iff {L : SSA.Ctx (sig P E)} (i : SSA.Var L A) :
    SSA.Rgn.Eqv (SSA.NativeEquations.send i x.source) (SSA.NativeEquations.send i y.source) ↔
      x.normal = y.normal :=
  (SSA.NativeEquations.send_iff i).trans (x.source_iff y)

theorem iter_region_iff :
    AbortEquiv false .nil (context Δ) (toIter x.source) (toIter y.source) B ↔
      SSA.LEqv x.region y.region :=
  (x.iterAbort_iff y).trans (x.region_iff y).symm

theorem par_region_iff (hx : x.admitted) (hy : y.admitted) :
    LetParIter.Equiv false .nil x.typing y.typing ↔ SSA.LEqv x.region y.region :=
  (x.par_iff y hx hy).trans (x.region_iff y).symm

/-- Read the translated region back into the extended native theory. -/
theorem iter_roundtrip :
    AbortEquiv false .nil (context Δ) (toIter x.region.D) (toIter x.source) B :=
  toIter_eqv (SSA.Eqv.D_C_app x.source)

/-- An independent λ_lab region belongs to the equation class of this
image exactly when its D-translation belongs to the source class. -/
theorem region_image_iff (r : SSA.Reg (sig P E) Δ (.arr A)) :
    SSA.LEqv r x.region ↔ SSA.Eqv r.D x.source :=
  ⟨fun h => (SSA.LEqv.iff_D_reg.mp h).trans (SSA.Eqv.D_C_app _),
    fun h => SSA.LEqv.iff_D_reg.mpr (h.trans (SSA.Eqv.D_C_app _).symm)⟩

variable (a b : Program P E (A :: Δ))

/-- Abstract the newest variable. This covers the two open interfaces. -/
def label : SSA.Lbl (sig P E) Δ (.arr A) (.arr A) := .lam a.region

theorem label_image_iff (t : SSA.Lbl (sig P E) Δ (.arr A) (.arr A)) :
    SSA.LEqv t a.label ↔ SSA.Eqv t.D a.source :=
  ⟨fun h => (SSA.LEqv.iff_D_lbl.mp h).trans (SSA.Eqv.D_C_app _),
    fun h => SSA.LEqv.iff_D_lbl.mpr (h.trans (SSA.Eqv.D_C_app _).symm)⟩

theorem label_iff : SSA.LEqv a.label b.label ↔ a.normal = b.normal :=
  SSA.LEqv.iff_D_lbl.trans (SSA.LEqv.iff_D_reg.symm.trans (a.region_iff b))

theorem case_region_iff :
    LetCase.LocallyNameless.AbortEquiv false .nil (context (A :: Δ)) a.caseCode b.caseCode B ↔
      SSA.LEqv a.region b.region :=
  (a.caseAbort_iff b).trans (a.region_iff b).symm

/-- Allow arbitrary source representatives equivalent to these endpoints.
The translation of the representatives can leave the dataflow grammar. -/
theorem iter_image_iff {u v : SSA.Tm (sig P E) .imp Δ A}
    (hu : SSA.Eqv u x.source) (hv : SSA.Eqv v y.source) :
    AbortEquiv false .nil (context Δ) (toIter u) (toIter v) B ↔ SSA.Eqv u v :=
  ⟨fun h => hu.trans (((x.source_iff y).mpr ((x.iterAbort_iff y).mp
    ((toIter_eqv hu).symm.trans (h.trans (toIter_eqv hv))))).trans hv.symm), toIter_eqv⟩

/-- Reflection after D for both λ_lab judgments. A label contributes
its own extra input to the context. -/
theorem iterD_iff {J : (sig P E).CTy} {r s : SSA.LTm (sig P E) Δ (.arr A) J}
    (u v : Program P E (J.ext Δ)) (hr : SSA.Eqv r.D u.source) (hs : SSA.Eqv s.D v.source) :
    AbortEquiv false .nil (context (J.ext Δ)) (toIter r.D) (toIter s.D) B ↔ SSA.LEqv r s :=
  (u.iter_image_iff v hr hs).trans SSA.LEqv.iff_D.symm

/-- The inverse comparison uses the same normal forms even for
representatives reached by arbitrary λ_lab derivations. -/
theorem D_normal_iff {J : (sig P E).CTy} {r s : SSA.LTm (sig P E) Δ (.arr A) J}
    (u v : Program P E (J.ext Δ)) (hr : SSA.Eqv r.D u.source) (hs : SSA.Eqv s.D v.source) :
    SSA.LEqv r s ↔ u.normal = v.normal :=
  ⟨fun h => (u.source_iff v).mp (hr.symm.trans ((SSA.LEqv.iff_D.mp h).trans hs)),
    fun h => SSA.LEqv.iff_D.mpr (hr.trans (((u.source_iff v).mpr h).trans hs.symm))⟩

end Silmaril.Calculi.SSABridge.Dataflow.Program
