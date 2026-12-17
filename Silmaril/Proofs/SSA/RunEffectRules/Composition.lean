module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.RunEffectRules.Nonblocking.Thms
public import Silmaril.SSA.RunJudgments.ReadOnly.Thms

/-! Sufficient conditions for discharging the tree premises of §7.
The read-only case can vary from entry to entry. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {j : S.LTy} {N : LTyR T.parts Γ j}
  {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ k (.lab j)} {r : CTm T Γ ξ k .reg}
  {P : CAssn T Γ} {δ : Fx}

theorem bind_tag {X Y : Type} [Nominal A X] [Nominal A Y] {c : T.Tr X} {d : X → T.Tr Y}
    {π : Pred} (tag : δ.has π) (det : δ.det → Binds T .det c d) : Binds T π c d := by
  cases π with
  | ro => exact bind_ro he hi hw hl c d
  | nb => exact bind_nb he hi hw hl c d
  | det => exact det tag

theorem sletReg_of_guard (ok : RegionSeq (.slet t r) δ)
    (exit : Reserved.Lab .part L t K) (body : Reserved.Reg .part K r P δ) :
    Reserved.Reg .part L (.slet t r) P δ := by
  rcases ok with ro | det
  · exact Reserved.Reg.slet_ro he hi hw hl exit body ro
  · exact sletReg he hi hw hl (fun _ h γ => bind_tag he hi hw hl h fun z => det z γ) exit body

theorem sletLab_of_guard (ok : LabelSeq (.slet t s) N)
    (exit : Reserved.Lab .part L t K) (body : Reserved.Lab .part K s N) :
    Reserved.Lab .part L (.slet t s) N := by
  refine ⟨Designated.Ref.SafeRel.ValidLab.slet (scRuns_seq he hw hi hl) exit.1 body.1, ?_⟩
  intro π γ e hp q a D env known
  have hg := Finset.subset_union_left.trans env
  have v := body.1 γ e q a D env known
  have ef := body.2 π γ e hp q a D env known
  rcases ok γ e ⟨q, a⟩ with ro | det
  · have er := bind_label he hi hw hl (bind_ro he hi hw hl _ _) hg known
      v (body.2 .ro γ e ro q a D env known) exit.2
    refine ⟨exits_bind he hi hw hl ((t.funSupports_den γ).mono (Finset.coe_subset.mpr hg))
      (v.inter ef.1) ?_, Reserved.RoR.unit er.2 π⟩
    rintro U x p hK hx hq ⟨⟨O, hO⟩, tag⟩
    exact (exit.2 π γ x tag (p, q.2.set O) hO U (Finset.union_subset (hg.trans hK) hx) hq).1
  · exact bind_label he hi hw hl (bind_tag he hi hw hl hp det) hg known v ef exit.2

variable {u : CTm T Γ ξ (.prod k j) (.lab j)}

theorem fix_of_guard (ok : Feedback t u N)
    (exit : Reserved.Lab .part L t K) (body : Reserved.Lab .part (.prod K N) u N) :
    Reserved.Lab .part L (.fix t u) N := by
  refine ⟨Designated.Ref.SafeRel.ValidLab.fix (scRuns_loop he hw hi hl) (scRuns_seq he hw hi hl)
    exit.1 body.1, ?_⟩
  intro π γ e tag q a D hd hp
  rcases ok γ e ⟨q, a⟩ with ro | det
  · exact fixAt_ro he hi hw hl exit.2 body ro tag a hd hp
  cases π with
  | ro => exact fixAt_ro he hi hw hl exit.2 body tag tag a hd hp
  | nb => exact fixAt he hi hw hl (bind_nb he hi hw hl _ _) (iter_nb he hi hw hl _) exit.2 body tag a hd hp
  | det => exact fixAt he hi hw hl (det tag).2 (det tag).1 exit.2 body tag a hd hp

theorem fixRank_of_guard {O : S.Ty} {M : LTyR T.parts (O :: Γ) j}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (σ : FinPerm A) m n, ρ m n → ρ (σ • m) (σ • n))
    (ok : Feedback t u M.ex) (exit : Reserved.Lab .part L t K)
    (body : Reserved.Lab .part (.prod K.wk (M.lower ρ hρ)) u.wkG M) :
    Reserved.Lab .part L (.fix t u) M.ex := by
  have h : Reserved.Lab .part (K.prod M.ex).wk u.wkG M := by
    refine body.narrow (fun γ e => ?_) (fun _ e _ => ?_)
    · cases e with
      | inl _ => exact subset_rfl
      | inr x =>
        intro w a
        change w ∈ (M.ex.wk (A := O)).at γ x
        have a' : w ∈ (M.lower ρ hρ).at (γ.1, γ.2) x := a
        rw [LTyR.at_lower] at a'
        obtain ⟨m, _, hm⟩ := a'
        rw [LTyR.at_wk, LTyR.at_ex]
        exact ⟨m, hm⟩
    · cases e with
      | inl _ => exact Fx.le_refl _
      | inr x =>
        change ((M.ex.wk (A := O)).fx x).le ((M.lower ρ hρ).fx x)
        rw [LTyR.fx_wk, LTyR.fx_ex, LTyR.fx_lower]
        exact Fx.le_refl _
  exact fix_of_guard he hi hw hl ok exit (Reserved.Lab.ex hw he h)

end SSA.RunEffects.Judgment.Proofs
