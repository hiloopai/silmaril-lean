module

public import Silmaril.SSA.ConcurrentSyntax.Defs
import Silmaril.SSA.Krishnaswami.Std.Eff.Thms
import Silmaril.SSA.Krishnaswami.Model.Rel.Thms
import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms

/-!
# S9. Separation by the relational model

Extends Neel Krishnaswami's *ssa-v2*, `notes/concurrent/theorems.md` §6.1.
See `docs/projects/compilers/ssa-concurrent-syntax.md` for scope and attribution.
-/

public section

namespace SSA.ConcurrentSyntax.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}

open CategoryTheory

noncomputable section

private def counting : Interp Std.sig TypeModel.rel.{0} where
  base _ := Nat
  pop
    | .num n => ↾fun _ => n
    | .ptr => ↾fun n => n
  eop _ := fun _ => ∅

theorem numeral_injective {m n : Nat} (h : LEqv (numeralJump m) (numeralJump n)) : m = n := by
  have eq := congrFun (counting.sound_lab h) PUnit.unit
  have interp (i) : counting.interpL (numeralJump i) PUnit.unit = ({i} : Set Nat) := by
    simp [numeralJump, Interp.interpL, counting, TypeModel.rel, Interp.interpP, TypeModel.Rel.pure,
      Interp.ctx, Interp.lty]
    rfl
  exact Set.singleton_injective ((interp m).symm.trans (eq.trans (interp n)))

/- Adapted from Neel Krishnaswami’s Std/Eff.lean. Reindex only the fields
   whose order depends on the type of assertions. -/
private def collapsedEff : CEffAlg collapsedThreads :=
  { Std.eff Nat with
    le := fun _ x y => Fx.le x y

    pred_le _ _ _ _ h h' := h.has h'
    le_refl _ ε := Fx.le_refl ε
    le_trans h h' := h.trans h'
    le_subst := @fun _ _ _ _ _ _ h => h
    seq_assoc _ ε ε' ε'' := Fx.both_assoc_le ε ε' ε''
    seq_assoc' _ ε ε' ε'' := Fx.both_assoc_le' ε ε' ε''
    one_seq _ ε := Fx.le_both (Fx.one_le ε) (Fx.le_refl ε)
    one_seq' _ ε := Fx.both_le_right Fx.one ε
    seq_one _ ε := Fx.le_both (Fx.le_refl ε) (Fx.one_le ε)
    seq_one' _ ε := Fx.both_le_left ε Fx.one
    seq_mono h h' := Fx.both_mono h h'
    le_join_left _ ε ε' := Fx.both_le_left ε ε'
    le_join_right _ ε ε' := Fx.both_le_right ε ε'
    join_le h h' := Fx.le_both h h'
    join_seq _ ε ε' δ := Fx.both_distrib_right ε ε' δ
    seq_join _ δ ε ε' := Fx.both_distrib_left δ ε ε'
    one_le _ ε := Fx.one_le ε
    star_unfold _ ε := Fx.le_both (Fx.one_le ε) (Fx.le_both (Fx.le_refl ε) (Fx.le_refl ε))
    act_congr _ _ _ _ _ := Fx.le_refl _
    le_frame := @fun _ _ _ _ _ h => h
    le_conseq h _ := h
    par_assoc _ ε ε' ε'' := Fx.both_assoc_le ε ε' ε''
    par_assoc' _ ε ε' ε'' := Fx.both_assoc_le' ε ε' ε''
    par_comm _ ε ε' := Fx.both_comm_le ε ε'
    par_mono h h' := Fx.both_mono h h'
    seq_le_par _ ε ε' := Fx.le_refl (ε.both ε')
    acquire1_le _ _ := Fx.le_none _
    par_seq _ εc ε δ := Fx.both_assoc_le εc ε δ
    act_le_any _ f _ := Fx.le_refl (Std.actFx f)
    joinT_le_any _ _ := Fx.le_refl _
    detach_le_any _ _ := Fx.le_refl _
    acquire_le_any _ _ := Fx.le_refl _
    acquire1_le_any _ _ := Fx.le_refl _
    release_le_any _ _ := Fx.le_refl _
    destroy_le_any _ _ := Fx.le_refl _
  }

theorem numeral_rewrite (Sg : Specs collapsed) (𝓔 : CEffAlg collapsedThreads)
    (Ax : CAx collapsedThreads) (m n : Nat) :
    CDerOn Sg 𝓔 Ax jumpRule (.eqReg false (.arr _ .top Fx.one)
      ((numeralJump m).emb collapsedThreads) ((numeralJump n).emb collapsedThreads) .top) := by
  have ty (i : Nat) : CDerOn Sg 𝓔 Ax jumpRule (.reg .part (.arr _ .top Fx.one)
      ((numeralJump i).emb collapsedThreads) .top 𝓔.one) :=
    .conseq trivial _ (.app trivial _ (.stoup trivial _) _ (Fx.one_le _)) (fun _ _ _ => trivial)
  let c : CTm collapsedThreads [.base .val] (.arr (.base .val)) .reg := .app .stoup (.var .z)
  let v (i) := Tm.pop (S := Std.sig) (Γ := []) (ε := .pure) (Std.SPOp.num i) .unit
  have hv (i) : c.subst₁ (v i) = (numeralJump i).emb collapsedThreads := by
    simp [c, v, CTm.subst₁, CTm.subst, Tm.subst, numeralJump, LTm.emb, Tm.up_pure, Subst.cons]
  have hm := ty m
  have hn := ty n
  rw [← hv m] at hm
  rw [← hv n] at hn
  rw [← hv m, ← hv n]
  exact .rewrite trivial c (fun γ _ => by simp [v, Ref.Model.val, collapsed]) hm hn

private def heapSpecs : Specs collapsed where
  sp f :=
    { (Std.specs Nat).sp f with }
  fresh := (Std.specs Nat).fresh
  ax := fun _ _ _ _ => False

theorem nonconservative :
    ∃ (Sg : Specs collapsed) (𝓔 : CEffAlg collapsedThreads),
      (∀ f, (Sg.sp f).Valid (Sg.fresh f)) ∧
      CDerOn Sg 𝓔 (fun _ _ _ _ => False) jumpRule (.eqReg false (.arr _ .top Fx.one)
        ((numeralJump 0).emb collapsedThreads) ((numeralJump 1).emb collapsedThreads) .top) ∧
      ¬ LEqv (numeralJump 0) (numeralJump 1) := by
  refine ⟨heapSpecs, collapsedEff, ?_, numeral_rewrite _ _ _ _ _, fun h => ?_⟩
  · exact Std.specs_valid
  · exact Nat.zero_ne_one (numeral_injective h)

end

end SSA.ConcurrentSyntax.Proofs
