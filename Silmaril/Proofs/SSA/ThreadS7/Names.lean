module

public import Silmaril.SSA.ThreadS7.Defs
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
import Silmaril.SSA.ConcurrentSyntax.Thms

/-! # Order of freshness and empty inhale

New S7 proofs about Neel Krishnaswami's standard heap.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

private abbrev Loc : sig.Ty := .base .loc
private abbrev PairLoc : sig.Ty := .prod Loc Loc

-- An empty inhale can always choose the other name in this jump.
private inductive Diag : {Γ : Ctx sig} → CTm (thr 𝔸) Γ (.arr PairLoc) .reg → Prop
  | inhale {Γ : Ctx sig} (i : Var Γ Loc) :
      Diag (.inhale Loc Assn.emp (.app .stoup (.pair (.var (.s i)) (.var .z))))
  | new {Γ : Ctx sig} {r : CTm (thr 𝔸) (Loc :: Γ) (.arr PairLoc) .reg} : Diag r → Diag (.new r)

private theorem renamed {r : CTm (thr 𝔸) Γ (.arr PairLoc) .reg} (h : Diag r) {Δ : Ctx sig}
    (ρ : Ren Γ Δ) : Diag (r.ren ρ) := by
  induction h generalizing Δ with
  | inhale i => exact .inhale (ρ i)
  | new _ ih => exact .new (ih _)

private theorem jump {L : LTyR (thr 𝔸).parts Γ (.arr PairLoc)} {μ : Mode} {P : CAssn (thr 𝔸) Γ}
    {ε : Fx} {i : Var Γ Loc} (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L.wk (.app .stoup (.pair (.var (.s i)) (.var .z)))
        ((liftA (thr 𝔸) (Assn.emp : Assn (model 𝔸) (Loc :: Γ))).star P.wk) ε)) :
    ∀ γ w, w ∈ P.sat γ → ∃ x : 𝔸, w ∈ L.at γ (x, x) := by
  intro γ w hw
  cases L with
  | arr _ H _ =>
    rw [liftA_emp, emp_star] at d
    let x := (model 𝔸).val (.var i) γ
    have h := ConcurrentSyntax.direct_jump d (γ, x) hw
    change w ∈ H.sat (γ, (thr 𝔸).parts.val (.pair (.var (.s i)) (.var .z)) (γ, x)) at h
    erw [(thr 𝔸).val_eq, SSA.Std.val_pair, SSA.Std.val_var_s, SSA.Std.val_var_z] at h
    exact ⟨x, h⟩

private theorem permits {j : CJudg (thr 𝔸) (eff 𝔸)} (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) :
    ∀ {Γ : Ctx sig} {μ : Mode} {L : LTyR (thr 𝔸).parts Γ (.arr PairLoc)} {r P ε},
      j = .reg μ L r P ε → Diag r → ∀ γ w, w ∈ P.sat γ → ∃ x : 𝔸, w ∈ L.at γ (x, x) := by
  induction d <;> intro Γ μ L r P ε e i <;> cases e
  case inhale d _ | inhaleTotal d _ =>
    cases i
    exact jump d
  case new ih =>
    cases i with
    | new g =>
      intro γ w hw
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) γ)
      obtain ⟨a, ha⟩ := ih rfl g (γ, (model 𝔸).ofName x) w ⟨hw,
        Finset.disjoint_of_subset_left (supp_ofName_subset (I := model 𝔸) x) (Finset.disjoint_singleton_left.mpr hx)⟩
      exact ⟨a, by simpa only [LTyR.wk, LTyR.at_map] using ha⟩
  case bot => exact fun _ _ h => h.elim
  case conseq ih => exact fun γ w h => ih rfl i γ w (‹Assn.Entails _ _› γ h)
  case or f g => exact fun γ w h => h.elim (f rfl i γ w) (g rfl i γ w)
  case narrowReg ih =>
    intro γ w h
    obtain ⟨a, ha⟩ := ih rfl i γ w h
    exact ⟨a, ‹SubD L _›.sound.1 γ _ ha⟩
  case frameReg ih =>
    rintro γ w ⟨p, f, hp, hf, hj⟩
    obtain ⟨a, ha⟩ := ih rfl i γ p hp
    refine ⟨a, ?_⟩
    erw [LTyR.at_star]
    exact ⟨p, f, ha, hf, hj⟩
  case exReg ih =>
    rintro γ w ⟨u, hu⟩
    obtain ⟨a, ha⟩ := ih rfl (renamed i Ren.wk) (γ, u) w hu
    exact ⟨a, by simpa only [LTyR.wk, LTyR.at_map] using ha⟩
  case forgetReg ih | subEffectReg ih | eqEffectReg ih _ => exact ih rfl i
  case thenReg ih =>
    intro γ w hw
    obtain ⟨a, ha⟩ := ih rfl i γ w hw
    exact ⟨a, by erw [LTyR.at_seq]; exact ha⟩
  case roInv ih =>
    rintro γ w ⟨p, f, ⟨h, h'⟩, hf, hj⟩
    obtain ⟨a, ha⟩ := ih rfl i γ p h
    refine ⟨a, ?_⟩
    erw [LTyR.at_seq, LTyR.at_star, LTyR.at_and]
    exact ⟨p, f, ⟨ha, h'⟩, hf, hj⟩
  all_goals cases i

/-- Moving a fresh binder before an independent empty inhale loses
the guarantee that the two names differ, even in a closed context. -/
theorem new_comm_inhale_back_fails (γ : (model 𝔸).env Γ) :
    let L := apartExit (𝔸 := 𝔸) Γ
    let r : CTm (thr 𝔸) (.base .loc :: .base .loc :: Γ) (.arr (.prod (.base .loc) (.base .loc))) .reg :=
      .app .stoup (.pair (.var (.s .z)) (.var .z))
    let s := CTm.new (.inhale (.base SBase.loc) Assn.emp r)
    let t := CTm.inhale (.base SBase.loc) Assn.emp (.new (r.ren Ren.swap))
    CLaw (eff 𝔸) (ax 𝔸) (CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)) false L s t .emp ∧
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg .tot L t .emp Fx.none) ∧
    ∀ μ ε, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L s .emp ε) := by
  intro L r s t
  refine ⟨.newCommInhale (P := .emp) r, ?_, ?_⟩
  · have avail : (Assn.emp : Assn (model 𝔸) (Loc :: Γ)).Avail :=
      fun _ w => ⟨Classical.arbitrary 𝔸, emp, rfl, w, join_emp _⟩
    refine .subEffectReg (by simp [CRule.NoRoInv]) .tot
      (.inhaleTotal (by simp [CRule.NoRoInv]) (ε := Fx.detNb.both Fx.one) avail
        (CDerOn.new (𝓔 := eff 𝔸) (rules := CRule.NoRoInv) (by simp [CRule.NoRoInv]) .tot (ε := Fx.one) ?_)) (Fx.le_none _)
    refine .conseq (by simp [CRule.NoRoInv]) .tot
      (.app (by simp [CRule.NoRoInv]) .tot (.stoup (by simp [CRule.NoRoInv]) .tot)
        (.pair (.var .z) (.var (.s .z))) (Fx.le_refl _)) ?_
    rintro ⟨⟨δ, a⟩, b⟩ w ⟨_, hw⟩
    change w ∈ L.at δ ((thr 𝔸).parts.val (.pair (.var .z) (.var (.s .z))) ((δ, a), b))
    erw [(thr 𝔸).val_eq, Std.val_pair, Std.val_var_z, Std.val_var_s, Std.val_var_z]
    exact hw
  · intro μ ε d
    obtain ⟨x, hx⟩ := permits d rfl (.new (.inhale .z)) γ emp rfl
    change Disjoint (supp (𝔸 := 𝔸) x) (supp (γ, x)) at hx
    rw [supp_prod, Nom.supp_name] at hx
    exact (Finset.disjoint_singleton_left.mp hx) (Finset.mem_union_right _ (Finset.mem_singleton_self x))

end SSA.ThreadS7.Arguments
