module

public import Silmaril.Proofs.SSA.BaseStructure.Standard.Footprints.Ghosts

/-! Preserve a whole subderivation, including changes of effect, at a bounded interface. -/

public section

namespace SSA.BaseStructure.Standard.Proofs.Mask

open Ref Nom SSA.Std SepAlg Footprints BasePreservation.Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {l k : sig.LTy}
  (g : Mask N Γ Δ)

private theorem empty {δ : (model N).env Δ} (he : Safe (g.names δ) (g.old δ)) :
    emp ∈ (g.pre .emp).sat δ :=
  ⟨rfl, he, by rw [Safe, NomSepAlg.supp_emp]; exact Finset.disjoint_empty_left _⟩

private theorem mark (P : Assn (model N) Γ) :
    (g.pre P).Entails ((P.substS g.σ).star (g.pre .emp)) := by
  rintro δ w ⟨hw, he, _⟩
  exact ⟨w, emp, hw, g.empty he, join_emp w⟩

private theorem markLab (M : LTyR (model N) Γ k) :
    SubD ((M.substS g.σ).star (g.pre .emp)) (g.lab M) := by
  induction M with
  | top => exact .top
  | prod _ _ ih ih' => exact .prod ih ih'
  | arr A Q ε =>
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨δ, a⟩ w hw
    obtain ⟨hp, he, _, _⟩ := (g.pre_pair _ _ _ _).mp hw
    exact ⟨w, emp, hp, g.empty he, join_emp w⟩

private theorem unmark (L : LTyR (model N) Γ l) (h : Exits L) :
    SubD (g.lab L) ((L.substS g.σ).star (g.pre .emp)) := by
  induction L with
  | top => exact .top
  | prod _ _ ih ih' => exact .prod (ih h.1) (ih' h.2)
  | arr A Q ε =>
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨δ, a⟩ w ⟨p, q, hp, ⟨rfl, he, _⟩, j⟩
    rw [join_func j (join_emp p)]
    change p ∈ Q.sat (g.old δ, a) at hp
    obtain ⟨ha, hw⟩ := h _ _ _ hp
    exact (g.pre_pair _ _ _ _).mpr ⟨hp, he, he.mono_left ha, he.mono_left hw⟩

private theorem invariant (L : LTyR (model N) Γ l) (h : FromHeap L) :
    SubD (g.lab L) (((L.substS g.σ).and (g.pre .top)).seq .one) := by
  induction L with
  | top => exact .top
  | prod _ _ ih ih' => exact .prod (ih h.1) (ih' h.2)
  | arr A Q ε =>
    refine .arr ?_ (Fx.both_le_left ε Fx.one)
    rintro ⟨δ, a⟩ w ⟨hp, _, he, hw⟩
    change w ∈ Q.sat (g.old δ, a) at hp
    have ha := (Finset.disjoint_union_left.mpr ⟨he, hw⟩).mono_left (h _ _ _ hp)
    exact (g.pre_pair _ _ _ _).mpr ⟨hp, he, ha, hw⟩

variable {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {m : Mode}
  {P : Assn (model N) Γ} {r : RTm (model N) Δ l .reg} {t : RTm (model N) Δ l (.lab k)} {ε : Fx}

theorem boundedRegion (h : Exits L) (d : Proven (.reg m (L.substS g.σ) r (P.substS g.σ) ε)) :
    Proven (.reg m (g.lab L) r (g.pre P) ε) :=
  .conseq (.narrowReg (.frameReg d (g.pre .emp)) (g.unmark L h)) (g.mark P)

theorem boundedLabel (h : Exits L) (d : Proven (.lab m (L.substS g.σ) t (M.substS g.σ))) :
    Proven (.lab m (g.lab L) t (g.lab M)) :=
  .subLab (.narrowLab (.frameLab d (g.pre .emp)) (g.unmark L h)) (g.markLab M)

theorem restored (h : FromHeap L) (hi : ε.ro) (d : Proven (.reg m (L.substS g.σ) r (P.substS g.σ) ε)) :
    Proven (.reg m (g.lab L) r (g.pre P) ε) := by
  have z := Der.roInv d hi (g.pre .top) .emp Fx.one
  rw [LTyR.star_emp, Std.star_emp] at z
  exact .subEffectReg (.conseq (.narrowReg z (g.invariant L h)) (fun _ _ hw => ⟨hw.1, trivial, hw.2⟩))
    (Fx.le_both (Fx.le_refl ε) (Fx.one_le ε))

end SSA.BaseStructure.Standard.Proofs.Mask
