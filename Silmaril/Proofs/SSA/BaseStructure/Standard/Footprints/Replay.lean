module

public import Silmaril.Proofs.SSA.BaseStructure.Standard.Fresh
public import Silmaril.Proofs.SSA.BaseStructure.Standard.Footprints.Interfaces

/-!
# Protecting names throughout a base typing

Adapts the rule induction in `Standard.Refine`, with additional ghost,
parallel and bounded-interface cases.

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs.Footprints

open Nom Ref SepAlg SSA.BaseStructure.Standard.Footprints BasePreservation.Escape
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

private def Guarded : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) → Prop
  | .reg (Γ := Γ) m L r P ε => ∀ {Δ} (g : Mask 𝔸 Γ Δ),
      Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg m (g.lab L) (r.subst g.σ) (g.pre P) ε)
  | .lab (Γ := Γ) m L t M => ∀ {Δ} (g : Mask 𝔸 Γ Δ),
      Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.lab m (g.lab L) (t.subst g.σ) (g.lab M))
  | .eqReg .. | .eqLab .. => True

private theorem lift_subst {Δ : Ctx Std.sig} (g : Mask 𝔸 Γ Δ) (A : Std.sig.Ty) :
    (g.lift (A := A)).σ = g.σ.lift := rfl

private theorem replay {j : Site.J 𝔸} {b : Rule}
    (hs : Step (Std.specs 𝔸) (HeapTypicality.effects 𝔸) Guarded b j) (scope : Local b j) : Guarded j := by
  cases hs with
  | stoup | top => intro Δ g; rule_by_tag SSA.Ref.Der
  | fst ih => exact fun g => .fst (ih g)
  | snd ih => exact fun g => .snd (ih g)
  | pair ih ih' => exact fun g => .pair (ih g) (ih' g)
  | fix ih ih' => exact fun g => .fix (ih g) (ih' g)
  | sletLab ih ih' => exact fun g => .sletLab (ih g) (ih' g)
  | sletReg ih ih' => exact fun g => .sletReg (ih g) (ih' g)
  | forgetLab ih => exact fun g => .forgetLab (ih g)
  | forgetReg ih => exact fun g => .forgetReg (ih g)
  | subLab ih he => exact fun g => .subLab (ih g) (g.mono he)
  | narrowLab ih he => exact fun g => .narrowLab (ih g) (g.mono he)
  | narrowReg ih he => exact fun g => .narrowReg (ih g) (g.mono he)
  | subEffectReg ih he => exact fun g => .subEffectReg (ih g) he
  | conseq ih he => exact fun g => .conseq (ih g) (fun _ _ hw => ⟨he _ hw.1, hw.2⟩)
  | abort v => exact fun g => .abort (v.subst g.σ)
  | bot => exact fun _ => .conseq .bot (fun _ _ h => h.1)
  | meet ih ih' =>
    intro Δ g
    rw [Mask.meet]
    exact .meet (ih g) (ih' g)
  | or ih ih' =>
    intro Δ g
    rw [Mask.pre_or]
    exact .or (ih g) (ih' g)
  | thenReg ih δ =>
    intro Δ g
    rw [Mask.seq]
    exact .thenReg (ih g) δ
  | thenLab ih δ =>
    intro Δ g
    rw [Mask.seq, Mask.seq]
    exact .thenLab (ih g) δ
  | frameReg ih F =>
    intro Δ g
    rw [Mask.star, Mask.pre_star]
    exact .frameReg (ih g) (g.pre F)
  | frameLab ih F =>
    intro Δ g
    rw [Mask.star, Mask.star]
    exact .frameLab (ih g) (g.pre F)
  | roInv ih hro F' F δ =>
    intro Δ g
    rw [Mask.seq, Mask.star, Mask.conj, Mask.pre_star, Mask.pre_and]
    exact .roInv (ih g) hro (g.pre F') (g.pre F) δ
  | lam ih => exact fun g => .lam (.narrowReg (ih g.lift) (g.under _))
  | exLab ih =>
    intro Δ g
    have h := Der.narrowLab (ih g.lift) (g.under _)
    simp only [lift_subst, subst_wk] at h
    exact .subLab (.exLab h) (g.ex _)
  | exReg ih =>
    intro Δ g
    have h := Der.narrowReg (ih g.lift) (g.under _)
    simp only [lift_subst, subst_wk] at h
    exact .conseq (.exReg h) (g.pre_ex _)
  | fixTotal ρ hρ wf ih ih' =>
    intro Δ g
    have h := Der.narrowLab (ih' g.lift) (.prod (g.under _) (g.lower _ ρ hρ))
    simp only [lift_subst, subst_wk] at h
    exact .subLab (.fixTotal ρ hρ wf (ih g) h) (g.ex _)
  | app ih v he => exact fun g => .conseq (.app (ih g) (v.subst g.σ) he) (g.jump _ v)
  | op v e ih => exact fun g => g.action v e _ (ih g.lift)
  | opFresh v e hf ih => exact fun g => g.fresh_action v e _ hf (ih g.lift)
  | let_ ih =>
    exact fun g => .let_ (.conseq (.narrowReg (ih g.lift) (g.under _)) (g.value _ _))
  | letpair ih =>
    intro Δ g
    have h := Der.narrowReg (ih g.lift.lift) (g.lift.under _)
    exact .letpair (.conseq (.narrowReg h ((g.under _).wk)) (g.pair _ _))
  | case ih ih' =>
    intro Δ g
    exact .case (.conseq (.narrowReg (ih g.lift) (g.under _)) (g.left _ _))
      (.conseq (.narrowReg (ih' g.lift) (g.under _)) (g.right _ _))
  | new ih =>
    exact fun g => .new (.conseq (.narrowReg (ih g.lift) (g.under _)) (g.newName _))
  | exhale e hd ih =>
    intro Δ g
    refine .conseq (.exhale (e.subst g.σ) ?_
      (.conseq (.narrowReg (ih g.lift) (g.under _)) (g.value _ e))) (g.consume _ _ e)
    intro δ
    rw [RTm.fam_substS]
    exact hd _
  | inhale ih =>
    exact fun g => .inhale (.conseq (.narrowReg (ih g.lift) (g.under _)) (g.receive _ _ scope))
  | inhaleTotal hav ih =>
    exact fun g => .inhaleTotal (hav.substS g.σ)
      (.conseq (.narrowReg (ih g.lift) (g.under _)) (g.receive _ _ scope))
  | observe e hf ih =>
    intro Δ g
    refine .conseq (.observe (e.subst g.σ) ?_
      (.conseq (.narrowReg (ih g.lift) (g.under _)) (g.inspect _ _ e scope))) (g.consume _ _ e)
    intro δ
    rw [RTm.fam_substS]
    exact hf _
  | refillTotal e hd ha ih =>
    intro Δ g
    have h := Der.narrowReg (ih g.lift.lift) (g.lift.under _)
    refine .conseq (.refillTotal (e.subst g.σ) ?_ (subst_room ha g.σ.lift)
      (.conseq (.narrowReg h ((g.under _).wk)) (g.receive_two _ _ scope _ _ ?_))) (g.consume _ _ e)
    · intro δ
      rw [RTm.fam_substS]
      exact hd _
    · intro δ a w he ha
      change a = (Std.model 𝔸).val (e.subst g.σ) δ at ha
      rw [Model.val_subst] at ha
      exact ⟨ha, ha.symm ▸ Mask.safe_val _ _ e he⟩
  | newInhaleTotal ha ih =>
    intro Δ g
    have h := Der.narrowReg (ih g.lift.lift) (g.lift.under _)
    refine .newInhaleTotal (ha.substS g.σ)
      (.conseq (.narrowReg h ((g.under _).wk)) (g.receive_two _ _ scope _ _ ?_))
    intro δ a w _ hf
    change Disjoint (supp (𝔸 := 𝔸) a) (supp δ) at hf
    exact ⟨hf.mono_right (supp_substEnv g.σ δ), hf.mono_right (g.sub δ)⟩
  | par hl hr ht hu ih =>
    intro Δ g
    have h := Der.narrowReg (ih g.lift.lift) (g.lift.under _)
    rw [Mask.pre_star, Mask.pre_star]
    exact .par (hl g) (hr g) (subst_thr ht g.σ) (subst_thr hu g.σ)
      (.conseq (.narrowReg h ((g.under _).wk)) (g.parallel_join _ _ _))
  | eqEffectReg | eqEffectLab => exact scope.elim
  | _ => exact trivial

private theorem guarded {j : Site.J 𝔸} (d : Checked j) : Guarded j := by
  induction d with
  | infer scope hs _ ih => exact replay (step_mono ih hs) scope
  | region h d => exact fun g => g.boundedRegion h (d g.σ)
  | label h d => exact fun g => g.boundedLabel h (d g.σ)
  | readOnly hro h d => exact fun g => g.restored h hro (d g.σ)

variable {Δ : Ctx Std.sig} {A : Std.sig.Ty} {Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)}
  {c : RTm (Std.model 𝔸) Γ (.arr A) .reg} {P : Assn (Std.model 𝔸) Γ}

/-- Preserve the marker for a fresh name relative to the *target* environment,
including through total loops. No determinism or allocation-count premise is used. -/
theorem refine_exit {m : Mode} {ε : Fx} (σ : Subst Γ Δ) (hp : Owned P)
    (h : Checked (.reg m (.arr A (freshExit Q) .one) c P ε)) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸)
      (.reg m (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) ε) := by
  let g := Mask.extra (𝔸 := 𝔸) σ
  refine .conseq (.narrowReg (guarded h g) (.arr ?_ (Fx.le_refl _))) ?_
  · rintro ⟨δ, a⟩ u hu
    obtain ⟨hu', _, ha, hu⟩ := (g.pre_pair _ _ _ _).mp hu
    apply freshExit_move σ δ a u _ hu'
    intro x hx
    obtain ⟨ho, hd⟩ := Finset.mem_inter.mp hx
    by_contra he
    exact Finset.disjoint_left.mp (Mask.safe_pair ha hu) ho (Finset.mem_sdiff.mpr ⟨hd, he⟩)
  · intro δ w hw
    have he : Mask.Safe (g.names δ) (g.old δ) :=
      Finset.disjoint_left.mpr fun _ h hd => (Finset.mem_sdiff.mp hd).2 h
    exact ⟨hw, he, he.mono_left (hp _ _ hw)⟩

end SSA.BaseStructure.Standard.Proofs.Footprints
