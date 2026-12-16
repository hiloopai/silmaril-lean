module

public import Silmaril.SSA.HoareTransport.Frontends
public import Silmaril.SSA.HoareTransport.Scheduling

/-!
# Fair scheduling of typed concurrent SSA

Keep the lowered region, input environment, owned resource and postcondition
of Neel Krishnaswami's calculus. Only the admissible schedules change.
-/

@[expose] public section

noncomputable section

namespace Silmaril.SSA.HoareTransport.FairFrontend

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref
open Logic.Hoare.Typed Logic.Hoare.Transport TypedHoare

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} {T : ThrModel I} (F : Frontend (Concurrent.Region T))
  (m : FairPools.Mode)

/-- The very same pool used by `TypedHoare.Concurrent.scheduled`. -/
abbrev start {i o} (r : F.program.Code i o) (γ : I.env (F.context i)) :
    St A I.sig (I.lab (F.exits o)) :=
  St.init (Tree.forget ((F.lower r).den γ))

abbrev model : Pointwise F.program where
  State := (Concurrent.model F).State
  Post := (Concurrent.model F).Post
  valid r q s :=
    (HoareTransport.model (DeadlockOutcomes.fair I.Mt m)).valid (i := ()) (o := ())
      (start F r s.1) (q s.1) s.2
  ends r s :=
    (HoareTransport.model (DeadlockOutcomes.fair I.Mt m)).ends (i := ()) (o := ())
      (start F r s.1) s.2

abbrev logic := (model F m).logic

variable {i : F.program.Input} {o : F.program.Output}
  {p : Set (I.env (F.context i) × W)} {r : F.program.Code i o}
  {q : I.env (F.context i) → Set (I.lab (F.exits o) × W)}

theorem partial_iff :
    PartialCorrectness (logic F m) p r q ↔ ∀ γ,
      Plain.PartialCorrectness (scheduled I.Mt _ m) (slice p γ) (start F r γ) (q γ) :=
  ⟨fun h γ a ha => h (γ, a) ha, fun h s hs => h s.1 s.2 hs⟩

theorem total_iff :
    TotalCorrectness (logic F m) p r q ↔ ∀ γ,
      Plain.TotalCorrectness (scheduled I.Mt _ m) (slice p γ) (start F r γ) (q γ) :=
  ⟨fun h γ => ⟨(partial_iff F m).mp h.1 γ, fun a ha => h.2 (γ, a) ha⟩,
    fun h => ⟨(partial_iff F m).mpr (fun γ => (h γ).1), fun s hs => (h s.1).2 s.2 hs⟩⟩

variable (he : I.mach.Equivariant)

/-- For each input environment, apply scheduler refinement at exactly
the initial pool of the lowered code. -/
def restrict : Refinement (Concurrent.logic F) (logic F m) where
  input := id
  output := id
  code := id
  pre := id
  post := id
  pre_mono := fun h => h
  post_mono := fun h => h
  mapPartial h := (partial_iff F m).mpr fun γ =>
    (toFair (I.mt_equivariant he) m).mapPartial
      ((unrestricted_partial (I.mt_equivariant he)).mpr ((Concurrent.partial_iff F).mp h γ))
  mapTotal h := (total_iff F m).mpr fun γ =>
    (toFair (I.mt_equivariant he) m).mapTotal
      ((unrestricted_total (I.mt_equivariant he)).mpr ((Concurrent.total_iff F).mp h γ))

def strengthen : Refinement (logic F .weak) (logic F .strong) where
  input := id
  output := id
  code := id
  pre := id
  post := id
  pre_mono := fun h => h
  post_mono := fun h => h
  mapPartial h := (partial_iff F .strong).mpr fun γ =>
    (weakToStrong I.Mt).mapPartial ((partial_iff F .weak).mp h γ)
  mapTotal h := (total_iff F .strong).mpr fun γ =>
    (weakToStrong I.Mt).mapTotal ((total_iff F .weak).mp h γ)

theorem restrict_comp :
    (restrict F .weak he).comp (strengthen F) = restrict F .strong he := rfl

def lower : Refinement (logic F m) (logic (Concurrent.refined T) m) :=
  lowering F.program (logic (Concurrent.refined T) m) F.context F.exits F.lower

theorem lower_exact : Exact (lower F m) :=
  lowering_exact F.program (logic (Concurrent.refined T) m) F.context F.exits F.lower

/-- The square commutes: change scheduler before or after lowering. -/
theorem lower_restrict :
    (lowerConcurrent F).comp (restrict (Concurrent.refined T) m he) =
      (restrict F m he).comp (lower F m) := rfl

end Silmaril.SSA.HoareTransport.FairFrontend
