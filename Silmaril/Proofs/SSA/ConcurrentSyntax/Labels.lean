module

public import Silmaril.SSA.ConcurrentSyntax.Defs
import Silmaril.SSA.Krishnaswami.Conc.MetaEta.Thms
import Silmaril.Proofs.SSA.ConcurrentSyntax.Products

/-!
# S7. Label effects and compatible loop invariants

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

private theorem sub_dead (L : LTyR T.parts Γ l) : SubD L (dead T Γ l) := by
  induction L with
  | arr => exact .arr (fun _ _ h => h.elim) (Fx.le_none _)
  | prod _ _ h g => exact .prod h g
  | top => exact .top

private def DeadTyping (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    {P : S.CTy} → CTm T Γ l P → Prop
  | .reg, _ => True
  | .lab k, t => ∀ L, CDer Sg 𝓔 Ax (.lab .part L t (dead T Γ k))

private theorem dead_aux (t : CTm T Γ l P) : DeadTyping Sg 𝓔 Ax t := by
  induction t with
  | stoup => exact fun L => .subLab _ (.stoup _) (sub_dead L)
  | fst _ ih => exact fun L => .fst _ (ih L)
  | snd _ ih => exact fun L => .snd _ (ih L)
  | pair _ _ h g => exact fun L => .pair _ (h L) (g L)
  | top => exact fun _ => .top _
  | lam => exact fun _ => .subLab _ (.lam _ (.bot _)) (.arr (fun _ _ h => h) (Fx.le_none _))
  | fix _ _ h g => exact fun L => .fix (h L) (g _)
  | @slet Γ l k P _ _ h g =>
    cases P with
    | reg => exact trivial
    | lab => exact fun L => .sletLab _ (h L) (g _)
  | _ => exact trivial

theorem dead_label (t : CTm T Γ l (.lab k)) :
    CDer Sg 𝓔 Ax (.lab .part L t (dead T Γ k)) := dead_aux t L

/-- With unrestricted eq-effect, a dead arrow can carry arbitrary predicates. -/
theorem dead_arrow {A : S.Ty} (t : CTm T Γ l (.lab (.arr A)))
    {Q : CAssn T (A :: Γ)} (hq : Q.Entails .bot) (φ : Fx) :
    CDer Sg 𝓔 Ax (.lab .part L t (.arr A Q φ)) := by
  let u : CTm T Γ l (.lab (.arr A)) := .lam (.app t.wk (.var .z))
  have ht : CDer Sg 𝓔 Ax (.lab .part L t (.arr A Q Fx.none)) :=
    .subLab _ (dead_label t) (.arr hq (Fx.le_refl _))
  have hu : CDer Sg 𝓔 Ax (.lab .part L u (.arr A Q φ)) :=
    .subLab _ (.lam _ (.bot _)) (.arr hq ⟨fun _ => 𝓔.pred_one _, fun _ => 𝓔.pred_one _,
      fun _ => 𝓔.pred_one _⟩)
  have e : CDer Sg 𝓔 Ax (.eqLab false L u t (.arr A Q Fx.none)) :=
    .arrEta (.subLab _ hu (SubD.set_none _)) ht
  exact .eqEffectLab _ ht rfl (.symmLab (.effLab e rfl rfl)) hu

theorem arrow_eta {A : S.Ty} {t : CTm T Γ l (.lab (.arr A))} {Q : CAssn T (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.lab .part L (.lam (.app t.wk (.var .z))) (.arr A Q φ))) :
    CDer Sg 𝓔 Ax (.lab .part L t (.arr A Q φ)) ∧
    CDer Sg 𝓔 Ax (.eqLab false L (.lam (.app t.wk (.var .z))) t (.arr A Q φ)) := by
  have ht : CDer Sg 𝓔 Ax (.lab .part L t (.arr A Q φ)) := by
    rcases h.arr_eta CRule.noRoInv_of_isGen CRule.not_noRoInv (fun a => a.2.1 rfl)
        (fun a => a.2.2 rfl) with hb | ht
    · exact dead_arrow t hb φ
    · exact ht.toCDer
  exact ⟨ht, .arrEta h.toCDer ht⟩

/-- (F9) contradicts the unguarded predicate monotonicity field of the pinned algebra. -/
theorem inhale_not_le_one (𝓔 : CEffAlg T) (Q : CAssn T Γ) : ¬ 𝓔.le Q 𝓔.inhale 𝓔.one :=
  fun h => 𝓔.not_inhale .ro (𝓔.pred_le .ro Q _ _ h (𝓔.pred_one .ro))

/-- With compatible invariants on the component blocks, neither composite
    typing of fix-naturality has to be supplied. -/
theorem fix_natural {m n : S.LTy} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {N : LTyR T.parts Γ n} {s : CTm T Γ l (.lab k)} {u : CTm T Γ k (.lab m)}
    {t : CTm T Γ (.prod m n) (.lab n)} (hs : CLaw.SubstClosed 𝓔 Ax)
    (a : CDer Sg 𝓔 Ax (.lab .part L s K))
    (b : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.lab .part K u M))
    (c : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.lab .part (.prod M N) t N)) :
    CDer Sg 𝓔 Ax (.eqLab false L (.fix (u.ssubst s) t)
      (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) N) := by
  have hi : ∀ r, CRule.NoRoInv r → r ≠ .roInv := fun _ h => h.1
  have fst : CDer Sg 𝓔 Ax (.lab .part (.prod K N) (.fst .stoup) K) := .fst _ (.stoup _)
  have snd : CDer Sg 𝓔 Ax (.lab .part (.prod K N) (.snd .stoup) N) := .snd _ (.stoup _)
  have h := b.ssubst_lab_of_noRoInv hs hi (.refl _) fst
  exact .fixNat (.fix (b.ssubst_lab_of_noRoInv hs hi (.refl _) a) c.toCDer)
    (.fix a (c.ssubst_lab_of_noRoInv hs hi (.refl _) (.pair _ h snd)))

/-- The same recursive invariant suffices at both copies of the feedback exit. -/
theorem fix_diagonal {m : S.LTy} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {s : CTm T Γ l (.lab k)} {t : CTm T Γ (.prod (.prod k m) m) (.lab m)}
    (hs : CLaw.SubstClosed 𝓔 Ax) (a : CDer Sg 𝓔 Ax (.lab .part L s K))
    (b : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.lab .part (.prod (.prod K M) M) t M)) :
    CDer Sg 𝓔 Ax (.eqLab false L (.fix s (.fix .stoup t))
      (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) := by
  have h : CDer Sg 𝓔 Ax (.lab .part (.prod K M) (.pair .stoup (.snd .stoup)) (.prod (.prod K M) M)) :=
    .pair _ (.stoup _) (.snd _ (.stoup _))
  exact .fixDiag (.fix a (.fix (.stoup _) b.toCDer))
    (.fix a (b.ssubst_lab_of_noRoInv hs (fun _ g => g.1) (.refl _) h))

variable {M N : LTyR T.parts Γ k}

theorem guarded_inhale (𝓔 : CEffAlg T) (Q : CAssn T Γ) :
    guardedLE 𝓔 Q 𝓔.inhale 𝓔.one ↔ Q.Entails .bot :=
  ⟨fun h => h.resolve_right (inhale_not_le_one 𝓔 Q), Or.inl⟩

/-- Subsumption with the guarded order is admissible for regions of either mode. -/
theorem guarded_effect {r : CTm T Γ l .reg} {Q : CAssn T Γ} {e f : 𝓔.E Γ} {μ : Mode}
    (hr : CDer Sg 𝓔 Ax (.reg μ L r Q e)) (h : guardedLE 𝓔 Q e f) :
    CDer Sg 𝓔 Ax (.reg μ L r Q f) := by
  cases h with
  | inl hb => exact .subEffectReg _ (.conseq _ (.bot _) hb) (𝓔.one_le _ _)
  | inr he => exact .subEffectReg _ hr he

theorem live_forget (h : LiveSub M N) : SubD M (N.set Fx.none) := by
  induction M with
  | arr => cases N; exact .arr (fun δ => h.1 δ.1 δ.2) (Fx.le_none _)
  | top => cases N; exact .top
  | prod X Y ih ig =>
    cases N with
    | prod U V =>
      exact .prod (ih ⟨fun γ a => h.1 γ (.inl a), fun γ a => h.2 γ (.inl a)⟩)
        (ig ⟨fun γ a => h.1 γ (.inr a), fun γ a => h.2 γ (.inr a)⟩)

/-- Admissibility of the corrected semantic subtyping rule for partial labels. -/
private theorem live_part {t : CTm T Γ l (.lab k)}
    (ht : CDer Sg 𝓔 Ax (.lab .part L t M)) (h : LiveSub M N) :
    CDer Sg 𝓔 Ax (.lab .part L t N) := by
  induction M with
  | top => cases N; exact ht
  | arr A P φ =>
    cases N with
    | arr _ Q ψ =>
      by_cases hb : ∃ γ a, (Q.sat (γ, a)).Nonempty
      · obtain ⟨γ, a, w⟩ := hb
        exact .subLab _ ht (.arr (fun δ => h.1 δ.1 δ.2) (h.2 γ a w))
      · exact dead_arrow t (fun δ w hw => (hb ⟨δ.1, δ.2, w, hw⟩).elim) ψ
  | prod X Y ih ig =>
    cases N with
    | prod U V =>
      have hu := ih (.fst _ ht) (N := U) ⟨fun γ a => h.1 γ (.inl a), fun γ a => h.2 γ (.inl a)⟩
      have hv := ig (.snd _ ht) (N := V) ⟨fun γ a => h.1 γ (.inr a), fun γ a => h.2 γ (.inr a)⟩
      exact (product_eta (.pair _ hu hv)).1

/-- Subsumption using the corrected semantic subtyping relation, in either mode. -/
theorem live_label {t : CTm T Γ l (.lab k)} {μ : Mode}
    (ht : CDer Sg 𝓔 Ax (.lab μ L t M)) (h : LiveSub M N) :
    CDer Sg 𝓔 Ax (.lab μ L t N) := by
  cases μ with
  | part => exact live_part ht h
  | tot =>
    have hp := live_part (.forgetLab ht) h
    exact .eqEffectLab _ (.subLab _ ht (live_forget h)) (N.set_set _ _) (.reflLab hp) hp

/-- In the presence of eq-effect, expansion need not represent all three
    predicates by a single effect of the algebra. -/
theorem arrow_expand {A : S.Ty} {t : CTm T Γ l (.lab (.arr A))} {Q : CAssn T (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.lab .part L t (.arr A Q φ))) :
    CDer Sg 𝓔 Ax (.lab .part L (.lam (.app t.wk (.var .z))) (.arr A Q φ)) ∧
    CDer Sg 𝓔 Ax (.eqLab false L (.lam (.app t.wk (.var .z))) t (.arr A Q φ)) := by
  have he : ¬ CRule.NoRoInv .eqEffectReg := fun a => a.2.1 rfl
  have he' : ¬ CRule.NoRoInv .eqEffectLab := fun a => a.2.2 rfl
  have hw := (h.wk_typing (CRule.noRoInv_of_isGen _ rfl) he he' trivial A).toCDer
  let ε := 𝓔.inhale (Γ := A :: Γ)
  have hv : φ.le (𝓔.fx ε) :=
    ⟨fun b => (𝓔.not_inhale .ro b).elim, fun b => (𝓔.not_inhale .det b).elim,
      fun b => (𝓔.not_inhale .nb b).elim⟩
  let u : CTm T Γ l (.lab (.arr A)) := .lam (.app t.wk (.var .z))
  have hu : CDer Sg 𝓔 Ax (.lab .part L u (.arr A Q Fx.none)) := by
    refine .subLab _ (.lam _ (.conseq _ (.app _ hw (.var .z) hv) ?_))
      (.arr (fun _ _ a => a) (Fx.le_none _))
    rintro ⟨γ, a⟩ w hq
    show w ∈ Q.sat (γ, T.parts.val (.var .z) (γ, a))
    rw [Ref.Model.val_var]
    exact hq
  have e : CDer Sg 𝓔 Ax (.eqLab false L u t (.arr A Q φ)) :=
    .effLab (.arrEta hu (.subLab _ h.toCDer (SubD.set_none _))) rfl rfl
  exact ⟨.eqEffectLab _ hu rfl e h.toCDer, e⟩

end SSA.ConcurrentSyntax.Proofs
