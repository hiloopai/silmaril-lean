module

public import Silmaril.SSA.BasePreservation.Generation.Thms
public import Silmaril.SSA.BaseStructure.Weakening.Thms

/-!
# Observations with an imprecise footprint

New results on Neel Krishnaswami's *ssa-v2*, base S2 and S7.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BasePreservation.Coarse

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- The written resource premise of the observation equation. -/
noncomputable def enabled (Q : Assn (model N) (A :: Γ)) (v : Tm sig .pure Γ A) :
    Assn (model N) Γ := (Q.subst v).star .top

abbrev Data : sig.Ty := .base .val

variable (N)
noncomputable section

/-- A singleton at the given address containing some pointer. -/
def points (x : Var Γ Addr) : Assn (model N) Γ :=
  (pt (.var (.s x)) (Weakening.ptr .z)).ex

/-- Observe unit with the coarse cell footprint, then return the contents and free the cell. -/
def inspect (x : Var Γ Addr) : RTm (model N) Γ (.arr Data) .reg :=
  .observe .unit (points N x).wk (Weakening.load (.s x))

/-- The extra observation is the only change to the earlier store/load program. -/
def issue (Γ : Ctx sig) : RTm (model N) Γ (.arr Data) .reg :=
  .new (.op .alloc (Weakening.ptr .z) (inspect N .z))

/-- The fresh result escapes as a pointer. The temporary storage cell does not. -/
def code : Parameters.Code N [] where
  A := Data
  P := .emp
  Q := Weakening.result N
  c := issue N []
  ε := .detNb
  nb := trivial
  exactPre := fun _ _ h _ k => h.trans k.symm
  uniquePost := ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm,
    fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩

/-- Forward the pointer through the caller's stoup. -/
def forward (Γ : Ctx sig) : Parameters.Call (code N) Γ where
  args := fun {_} x => nomatch x
  l := .arr Data
  L := .arr Data .top .one
  F := .emp
  r := .app .stoup (.var .z)

end
end SSA.BasePreservation.Coarse
