module

public import Silmaril.SSA.BasePreservation.ProtectedNames.PointerFlow.Thms

/-! # Returning the known component of an unbounded ghost pair

Independent example for **Neel Krishnaswami**'s base *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section
namespace SSA.BasePreservation.PointerFlow.Example
open Ref SSA.Std BaseStructure.Standard Escape

variable (N : Type) [DecidableEq N] [Infinite N]

abbrev Pair : sig.Ty := .prod Addr Addr

/-- Pure projection. The second coordinate may contain an address outside the parameters. -/
def first (Γ : Ctx sig) : Tm sig .pure (Pair :: Γ) Addr :=
  .letpair (.var .z) (.var (.s .z))

/-- Retain the existing parameters and only the first coordinate of the new pair. -/
def project (Γ : Ctx sig) : Subst (Addr :: Γ) (Pair :: Γ) := (Subst.ofRen Ren.wk).cons (first Γ)

/-- The first component repeats the newest existing address. -/
def offer (Γ : Ctx sig) : Assn (model N) (Pair :: Addr :: Γ) :=
  (returnedName N Γ).substS (project (Addr :: Γ))

/-- Release the same empty footprint and return the projected component. -/
def echo (Γ : Ctx sig) : RTm (model N) (Addr :: Γ) (.arr Addr) .reg :=
  .inhale Pair (offer N Γ) (.exhale .unit (offer N Γ).wk (.app .stoup (first (Addr :: Γ)).wk))

/-- Generate a fresh location and pass it to the label. -/
def program (Γ : Ctx sig) : RTm (model N) Γ (.arr Addr) .reg :=
  .slet (.lam (echo N Γ)) (.new (.app .stoup (.var .z)))

def code : Parameters.Code N [] := { Generation.Test.code N with c := program N [] }

end SSA.BasePreservation.PointerFlow.Example
