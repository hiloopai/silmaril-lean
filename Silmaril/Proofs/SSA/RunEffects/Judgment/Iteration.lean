module

public import Silmaril.SSA.RunEffects.Judgment.Iteration.Defs
public import Silmaril.SSA.RunEffects.Judgment.Sequence.Thms

/-! Neel Krishnaswami, *ssa-v2*, §7.9, step 5. Silmaril proofs for the
two feedback rules. Rank hiding adapts SC/Conc/EffEx. -/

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

variable {j : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {N : LTyR T.parts Γ j}
  {t : CTm T Γ ξ (.prod k j) (.lab j)} {s : CTm T Γ ξ l (.lab k)}
  {π : Pred} {γ : I.env Γ} {e : I.lab j} {q : LPart A W T.Fml} {D : Finset A}

omit he hi hw hl in
private theorem round (h : Reserved.Lab .part (.prod K N) t N)
    (env : supp γ ⊆ D) (hx : supp e ⊆ D) (hp : supp q.1 ⊆ D)
    (mem : (e,q.1) ∈ Fx.restr (postD N γ q.2) N.fx π) :
    Pool.ValidRuns I.Mt T.sem (fun _ => sumPost (Fx.restr (postD K γ q.2) K.fx π)
      (Fx.restr (postD N γ q.2) N.fx π)) (fun _ => ∅) D (t.den γ e) q.1 ∧
      Reserved.UnitR I.Mt T.sem D (t.den γ e) q.1 π := by
  obtain ⟨⟨O,hO⟩, tag⟩ := mem
  have v := h.1 γ e (q.1,q.2.set O) hO D (Finset.union_subset env hx) hp
  have u := h.2 π γ e tag (q.1,q.2.set O) hO D (Finset.union_subset env hx) hp
  change Pool.ValidRuns _ _ (fun _ => postD (.prod K N) γ (q.2.set O)) _ _ _ _ at v
  rw [postD_set] at v
  refine ⟨(v.inter u.1).conseq ?_ (fun _ => subset_rfl), u.2⟩
  rintro _ ⟨x,p⟩ ⟨a,b⟩
  change ((K.prod N).fx x).has π at b
  rw [LTyR.fx_prod] at b
  cases x <;> exact ⟨a,b⟩

/-- Every finite exit of the loop satisfies the assertion and the tag.
This conclusion requires no law for iteration of tree predicates. -/
theorem exits_dagger (body : Reserved.Lab .part (.prod K N) t N)
    (env : supp γ ⊆ D) (hx : supp e ⊆ D) (hp : supp q.1 ⊆ D)
    (mem : (e,q.1) ∈ Fx.restr (postD N γ q.2) N.fx π) :
    Pool.ValidRuns I.Mt T.sem (fun _ => Fx.restr (postD K γ q.2) K.fx π) (fun _ => ∅)
      D (Tree.dagger (t.den γ) e) q.1 := by
  refine Pool.ValidRuns.dagger hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul (fun _ _ _ => subset_rfl) (t.funSupports_den γ)
    (J := Machine.namesPost (Fx.restr (postD N γ q.2) N.fx π)) ?_
    env (SSA.Ref.supports_ret_of hx) ⟨mem,hp⟩
  intro D' x p hD hval hJ
  have h := round (q := (p,q.2)) body hD (supp_subset (Tree.supports_of_ret hval)) hJ.2 hJ.1
  refine (h.1.names hw).conseq ?_ (fun _ => subset_rfl)
  rintro _ ⟨z,r⟩ ⟨hv,hr⟩
  cases z with
  | inl _ => exact hv
  | inr _ => exact ⟨hv, hr⟩

/-- Feedback at one predicate and entry. -/
theorem fixAt (seq : Binds T π (Tree.dagger (t.den γ) e) (s.den γ))
    (iter : Iterates T π (t.den γ)) (exit : Reserved.CEffLab L s K)
    (body : Reserved.Lab .part (.prod K N) t N) (tag : (N.fx e).has π)
    (a : q ∈ N.at γ e) (hd : supp γ ∪ supp e ⊆ D) (hp : supp q.1 ⊆ D) :
    Reserved.EffAtR π L D ((s.fix t).den γ e) q := by
  have env := Finset.subset_union_left.trans hd
  have hx := Finset.subset_union_right.trans hd
  obtain ⟨O,hO⟩ := Obs.exists_lockset q.2
  have mem : (e,q.1) ∈ Fx.restr (postD N γ q.2) N.fx π := ⟨⟨O, by rwa [hO]⟩, tag⟩
  have v := exits_dagger he hi hw hl body env hx hp mem
  have u : Reserved.UnitR I.Mt T.sem D (Tree.dagger (t.den γ) e) q.1 π := by
    refine iter (supp γ) _ (t.funSupports_den γ) ?_ D e q.1 env hx hp mem
    intro D' x p hD hval hpart hm
    have h := round (q := (p,q.2)) body hD hval hpart hm
    refine ⟨h.1.conseq ?_ (fun _ => subset_rfl), h.2⟩
    rintro _ ⟨z,r⟩ hz
    cases z with
    | inl a => exact Set.mem_univ (a,r)
    | inr _ => exact hz
  exact bind_label he hi hw hl seq env hp
    (v.conseq (fun _ _ h => h.1) (fun _ => subset_rfl))
    ⟨v.conseq (fun _ _ h => h.2) (fun _ => subset_rfl), u⟩ exit

theorem fix (seq : ∀ π γ e, (N.fx e).has π → Binds T π (Tree.dagger (t.den γ) e) (s.den γ))
    (iter : ∀ π γ e, (N.fx e).has π → Iterates T π (t.den γ))
    (exit : Reserved.Lab .part L s K) (body : Reserved.Lab .part (.prod K N) t N) :
    Reserved.Lab .part L (.fix s t) N := by
  refine ⟨Designated.Ref.SafeRel.ValidLab.fix (scRuns_loop he hw hi hl) (scRuns_seq he hw hi hl)
    exit.1 body.1, ?_⟩
  intro π γ e tag q a D hd hp
  exact fixAt he hi hw hl (seq π γ e tag) (iter π γ e tag) exit.2 body tag a hd hp

/-- The effect half of total feedback uses the existential invariant.
Well-foundedness is needed separately for total safety. -/
theorem fixTotal {O : S.Ty} {M : LTyR T.parts (O :: Γ) j}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (σ : FinPerm A) m n, ρ m n → ρ (σ • m) (σ • n))
    (seq : ∀ π γ e, (M.ex.fx e).has π → Binds T π (Tree.dagger (t.den γ) e) (s.den γ))
    (iter : ∀ π γ e, (M.ex.fx e).has π → Iterates T π (t.den γ))
    (exit : Reserved.Lab .part L s K) (body : Reserved.Lab .part (.prod K.wk (M.lower ρ hρ)) t.wkG M) :
    Reserved.Lab .part L (.fix s t) M.ex := by
  have h : Reserved.Lab .part (K.prod M.ex).wk t.wkG M := by
    refine body.narrow (fun γ e => ?_) (fun _ e _ => ?_)
    · cases e with
      | inl _ => exact subset_rfl
      | inr x =>
        intro w a
        change w ∈ (M.ex.wk (A := O)).at γ x
        have a' : w ∈ (M.lower ρ hρ).at (γ.1,γ.2) x := a
        rw [LTyR.at_lower] at a'
        obtain ⟨m,_,hm⟩ := a'
        rw [LTyR.at_wk, LTyR.at_ex]
        exact ⟨m, hm⟩
    · cases e with
      | inl _ => exact Fx.le_refl _
      | inr x =>
        change ((M.ex.wk (A := O)).fx x).le ((M.lower ρ hρ).fx x)
        rw [LTyR.fx_wk, LTyR.fx_ex, LTyR.fx_lower]
        exact Fx.le_refl _
  exact fix he hi hw hl seq iter exit (Reserved.Lab.ex hw he h)

end SSA.RunEffects.Judgment.Proofs
