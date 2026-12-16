module

public import Silmaril.Proofs.SSA.BaseStructure.Standard.Fresh
import Silmaril.Proofs.SSA.BaseStructure.Standard.Actions

/-!
# Preserving a fresh exit through heap operations and loops

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

private def Guarded : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) → Prop
  | .reg (Γ := Γ) m L r P ε => ∀ {Δ} (g : Mask 𝔸 Γ Δ),
      Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg m (g.lab L) (r.subst g.σ) (g.pre P) ε)
  | .lab (Γ := Γ) m L t M => ∀ {Δ} (g : Mask 𝔸 Γ Δ),
      Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.lab m (g.lab L) (t.subst g.σ) (g.lab M))
  | .eqReg .. | .eqLab .. => True

private theorem lift_subst {Δ : Ctx Std.sig} (g : Mask 𝔸 Γ Δ) (A : Std.sig.Ty) :
    (g.lift (A := A)).σ = g.σ.lift := rfl

private theorem guarded {j : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸)}
    (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) HeapRule j) : Guarded j := by
  induction h with
  | stoup | top => intro Δ g; rule_by_tag SSA.Ref.Der
  | fst _ _ ih => exact fun g => .fst (ih g)
  | snd _ _ ih => exact fun g => .snd (ih g)
  | pair _ _ _ ih ih' => exact fun g => .pair (ih g) (ih' g)
  | fix _ _ _ ih ih' => exact fun g => .fix (ih g) (ih' g)
  | sletLab _ _ _ ih ih' => exact fun g => .sletLab (ih g) (ih' g)
  | sletReg _ _ _ ih ih' => exact fun g => .sletReg (ih g) (ih' g)
  | forgetLab _ _ ih => exact fun g => .forgetLab (ih g)
  | forgetReg _ _ ih => exact fun g => .forgetReg (ih g)
  | subLab _ _ he ih => exact fun g => .subLab (ih g) (g.mono he)
  | narrowLab _ _ he ih => exact fun g => .narrowLab (ih g) (g.mono he)
  | narrowReg _ _ he ih => exact fun g => .narrowReg (ih g) (g.mono he)
  | subEffectReg _ _ he ih => exact fun g => .subEffectReg (ih g) he
  | conseq _ _ he ih => exact fun g => .conseq (ih g) (fun _ _ hw => ⟨he _ hw.1, hw.2⟩)
  | abort _ v => exact fun g => .abort (v.subst g.σ)
  | bot => exact fun _ => .conseq .bot (fun _ _ h => h.1)
  | meet _ _ _ ih ih' =>
    intro Δ g
    rw [Mask.meet]
    exact .meet (ih g) (ih' g)
  | or _ _ _ ih ih' =>
    intro Δ g
    rw [Mask.pre_or]
    exact .or (ih g) (ih' g)
  | thenReg _ _ δ ih =>
    intro Δ g
    rw [Mask.seq]
    exact .thenReg (ih g) δ
  | thenLab _ _ δ ih =>
    intro Δ g
    rw [Mask.seq, Mask.seq]
    exact .thenLab (ih g) δ
  | frameReg _ _ F ih =>
    intro Δ g
    rw [Mask.star, Mask.pre_star]
    exact .frameReg (ih g) (g.pre F)
  | frameLab _ _ F ih =>
    intro Δ g
    rw [Mask.star, Mask.star]
    exact .frameLab (ih g) (g.pre F)
  | roInv _ _ hro F' F δ ih =>
    intro Δ g
    rw [Mask.seq, Mask.star, Mask.conj, Mask.pre_star, Mask.pre_and]
    exact .roInv (ih g) hro (g.pre F') (g.pre F) δ
  | lam _ _ ih => exact fun g => .lam (.narrowReg (ih g.lift) (g.under _))
  | exLab _ _ ih =>
    intro Δ g
    have h := Der.narrowLab (ih g.lift) (g.under _)
    simp only [lift_subst, subst_wk] at h
    exact .subLab (.exLab h) (g.ex _)
  | exReg _ _ ih =>
    intro Δ g
    have h := Der.narrowReg (ih g.lift) (g.under _)
    simp only [lift_subst, subst_wk] at h
    exact .conseq (.exReg h) (g.pre_ex _)
  | fixTotal _ ρ hρ wf _ _ ih ih' =>
    intro Δ g
    have h := Der.narrowLab (ih' g.lift) (.prod (g.under _) (g.lower _ ρ hρ))
    simp only [lift_subst, subst_wk] at h
    exact .subLab (.fixTotal ρ hρ wf (ih g) h) (g.ex _)
  | app _ _ v he ih => exact fun g => .conseq (.app (ih g) (v.subst g.σ) he) (g.jump _ v)
  | op _ v e _ ih => exact fun g => g.action v e _ (ih g.lift)
  | opFresh _ v e hf _ ih => exact fun g => g.fresh_action v e _ hf (ih g.lift)
  | let_ _ _ ih =>
    exact fun g => .let_ (.conseq (.narrowReg (ih g.lift) (g.under _)) (g.value _ _))
  | letpair _ _ ih =>
    intro Δ g
    have h := Der.narrowReg (ih g.lift.lift) (g.lift.under _)
    exact .letpair (.conseq (.narrowReg h ((g.under _).wk)) (g.pair _ _))
  | case _ _ _ ih ih' =>
    intro Δ g
    exact .case (.conseq (.narrowReg (ih g.lift) (g.under _)) (g.left _ _))
      (.conseq (.narrowReg (ih' g.lift) (g.under _)) (g.right _ _))
  | new _ _ ih =>
    exact fun g => .new (.conseq (.narrowReg (ih g.lift) (g.under _)) (g.newName _))
  | exhale _ e hd _ ih =>
    intro Δ g
    refine .conseq (.exhale (e.subst g.σ) ?_
      (.conseq (.narrowReg (ih g.lift) (g.under _)) (g.value _ e))) (g.consume _ _ e)
    intro δ
    rw [RTm.fam_substS]
    exact hd _
  | _ => first | exact trivial | contradiction

variable {Δ : Ctx Std.sig} {A : Std.sig.Ty} {Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)}
  {c : RTm (Std.model 𝔸) Γ (.arr A) .reg} {P : Assn (Std.model 𝔸) Γ}

/-- Preserve the marker for a fresh name relative to the *target* environment,
including through total loops. No determinism or allocation-count premise is used. -/
theorem heap_producer {m : Mode} {ε : Fx} (σ : Subst Γ Δ) (hp : HeapTypicality.Exact P)
    (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) HeapRule (.reg m (.arr A (freshExit Q) .one) c P ε)) :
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
    have sw : supp (𝔸 := 𝔸) w ⊆ supp (g.old δ) := by
      refine supp_subset fun π hπ => hp (g.old δ) ?_ hw
      have hh := P.smul_mem π (g.old δ) w hw
      rwa [smul_eq_of_fixes_supp hπ] at hh
    have he : Mask.Safe (g.names δ) (g.old δ) :=
      Finset.disjoint_left.mpr fun _ h hd => (Finset.mem_sdiff.mp hd).2 h
    exact ⟨hw, he, he.mono_left sw⟩

/-- Either certificate suffices for replacement after arbitrary substitution. -/
theorem producer_exit (σ : Subst Γ Δ) (hp : HeapTypicality.Exact P) (h : Producer Q c P) :
    ∃ ε : Fx, ε.nb ∧ Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸)
      (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) ε) := by
  cases h with
  | block hb hc _ => exact ⟨_, trivial, block_producer σ hb hp hc⟩
  | heap hc hn => exact ⟨_, hn, heap_producer σ hp hc⟩

end SSA.BaseStructure.Standard.Proofs
