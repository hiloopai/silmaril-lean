module

public import Silmaril.SSA.RunJudgments.Iteration.Thms
public import Silmaril.SSA.RunCong.Iter.Thms

/-! Neel Krishnaswami, *ssa-v2*, §7.3 and §7.10 at `8534662a`.
Silmaril proof for read-only loops. The comparison body only needs to
agree on reentries at the original part using the original names. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

section Trees

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}

private theorem pure_dagger {Act : Type u} {R : Act → Type u} (f : X → Tree R (Y ⊕ X))
    (pure : ∀ x, (∃ z, f x = Tree.ret z) ∨ f x = ⊥) (x : X) :
    (∃ y, Tree.dagger f x = Tree.ret y) ∨ Tree.dagger f x = ⊥ := by
  by_cases h : Tree.dagger f x = ⊥
  · exact .inr h
  obtain ⟨a, _, last, eq⟩ := Tree.dagger_ne_bot h
  rw [eq, Tree.dagger_fix]
  rcases pure a with ⟨y | b, hy⟩ | hb
  · exact .inl ⟨y, by rw [hy, Tree.ret_bind]; rfl⟩
  · exact (last b hy).elim
  · exact .inr (by rw [hb, Tree.bot_bind])

/-- A read-only loop needs bounds on the rounds at the original part and
reservation only. Reentry must stay in the invariant. -/
theorem ro_dagger [Nominal A X] [Nominal A Y]
    (hw : NomSepAlg.W1 A W) (hmach : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hi : M.NoInvent) (hs : ∀ (σ : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → σ • r ∈ sem (σ • φ))
    {D : Finset A} {p : Part A W F} {x : X} {J : Set (X × Part A W F)}
    {c : X → Tree (thrSigF A F S).R (Y ⊕ X)} (support : FunSupports (↑D : Set A) c)
    (round : ∀ z, supp z ⊆ D → (z,p) ∈ J →
      Pool.ValidRuns M sem (fun _ => sumPost Set.univ J) (fun _ => ∅) D (c z) p ∧
        Reserved.RoR M sem D (c z) p)
    (hx : supp x ⊆ D) (hm : (x,p) ∈ J) : Reserved.RoR M sem D (Tree.dagger c x) p := by
  classical
  let B : Set (X × Part A W F) := {y | y ∈ J ∧ supp y.1 ⊆ D ∧ y.2 = p}
  let Q : Set ((Y ⊕ X) × Part A W F) := sumPost Set.univ B
  have pick : ∀ z : X, ∃ u : Tree (thrSigF A F S).R (Y ⊕ X),
      ((∃ y, u = Tree.ret y) ∨ u = ⊥) ∧
      ((z,p) ∈ B → Pool.LeRet M sem D (c z) u p ∧
        Pool.ValidRuns M sem (fun _ => Q) (fun _ => ∅) D u p) ∧
      ((z,p) ∉ B → u = ⊥) := by
    intro z
    by_cases h : (z,p) ∈ B
    · obtain ⟨v, ro⟩ := round z h.2.1 h.1
      rcases Ro.matchPost hw he hs ro v with ⟨y,hy,le⟩ | le
      · have mem : (y,p) ∈ Q := by
          have known := supp_subset (Tree.supports_of_ret le.valid'.sup)
          cases y with
          | inl a => exact Set.mem_univ (a,p)
          | inr a => exact ⟨hy, by rwa [supp_inr] at known, rfl⟩
        exact ⟨Tree.ret y, .inl ⟨y,rfl⟩, fun _ => ⟨le, .ret le.valid'.sup (fun _ _ => mem)⟩,
          fun n => (n h).elim⟩
      · exact ⟨⊥, .inr rfl, fun _ => ⟨le, .bot _ _ _ _⟩, fun _ => rfl⟩
    · exact ⟨⊥, .inr rfl, fun a => (h a).elim, fun _ => rfl⟩
  choose f pure atB outside using pick
  have hf : FunSupports (↑D : Set A) f := by
    intro σ fix z
    have fixed : ∀ a, (a,p) ∈ B → σ • a = a := fun a h =>
      smul_eq_of_fixes_supp (fun n hn => fix n (h.2.1 hn))
    by_cases h : (z,p) ∈ B
    · rw [fixed z h]
      exact (atB z h).2.sup σ fix
    · have no : (σ • z,p) ∉ B := fun a => h (by
        have eq : σ • z = z := smul_left_cancel σ (fixed (σ • z) a)
        rwa [eq] at a)
      rw [outside z h, outside _ no, Tree.smul_bot]
  have bounds : ∀ K z r, D ⊆ K → (z,r) ∈ B →
      Pool.LeRet M sem K (c z) (f z) r ∧
        Pool.ValidRuns M sem (fun _ => Q) (fun _ => ∅) K (f z) r := by
    intro K z r hd a
    have eq : r = p := a.2.2
    subst r
    obtain ⟨le,v⟩ := atB z a
    exact ⟨le.mono hd, v.mono hd⟩
  have le : Pool.LeRet M sem D (Tree.dagger c x) (Tree.dagger f x) p := by
    refine Pool.LeRet.dagger_runs (J := fun _ => B) hw hmach he hi hs
      (fun _ _ _ => subset_rfl) support hf ?_ ?_ ?_
      (Finset.Subset.refl D) (Tree.supports_ret_iff.mpr (fun σ fix => smul_eq_of_fixes_supp (fun n hn => fix n (hx hn)))) ⟨hm,hx,rfl⟩
    · intro K z r hd _ h
      obtain ⟨le,v⟩ := bounds K z r hd h
      exact le.validRuns hw (fun _ _ _ _ _ _ a => a) v
    · exact fun K z r hd _ h => (bounds K z r hd h).2
    · exact fun K z r hd _ h => (bounds K z r hd h).1
  rcases pure_dagger f pure x with ⟨y,hy⟩ | hb
  · exact .inl ⟨y, hy ▸ le⟩
  · exact .inr (hb ▸ le)


end Trees

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

/-- The SC laws discharge the tree premise of feedback at read-only. -/
theorem iter_ro : IterLaw T .ro := by
  intro X Y nx ny c s J support round D x p hD hx hp hm
  exact ro_dagger hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul (support.mono (Finset.coe_subset.mpr hD))
    (fun z hz h => round D z p hD hz hp h) hx hm

variable {j : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {N : LTyR T.parts Γ j}
  {t : CTm T Γ ξ (.prod k j) (.lab j)} {s : CTm T Γ ξ l (.lab k)}

/-- At an entry promising read-only, any other promised tag propagates
through the loop without a determinacy or deadlock composition law. -/
theorem fixAt_ro (exit : Reserved.CEffLab L s K)
    (body : Reserved.Lab .part (.prod K N) t N)
    {π : Pred} {γ : I.env Γ} {e : I.lab j} {q : LPart A W T.Fml} {D : Finset A}
    (ro : (N.fx e).ro) (tag : (N.fx e).has π) (a : q ∈ N.at γ e)
    (hd : supp γ ∪ supp e ⊆ D) (hp : supp q.1 ⊆ D) :
    Reserved.EffAtR π L D ((s.fix t).den γ e) q := by
  have u := fixAt he hi hw hl (bind_ro he hi hw hl _ _) (iter_ro he hi hw hl _) exit body ro a hd hp
  refine ⟨?_, Reserved.RoR.unit u.2 π⟩
  have env := Finset.subset_union_left.trans hd
  obtain ⟨O,hO⟩ := Obs.exists_lockset q.2
  have mem : (e,q.1) ∈ Fx.restr (postD N γ q.2) N.fx π := ⟨⟨O, by rwa [hO]⟩, tag⟩
  have v := exits_dagger he hi hw hl body env (Finset.subset_union_right.trans hd) hp mem
  apply exits_bind he hi hw hl ((s.funSupports_den γ).mono (Finset.coe_subset.mpr env)) v
  rintro B x p hB hx hpart ⟨⟨O',ha⟩,hπ⟩
  exact (exit π γ x hπ (p,q.2.set O') ha B (Finset.union_subset (env.trans hB) hx) hpart).1

/-- Entries promising no predicates need no read-only hypothesis. -/
theorem fix_ro (exit : Reserved.Lab .part L s K)
    (body : Reserved.Lab .part (.prod K N) t N)
    (ro : ∀ γ e, (N.at γ e).Nonempty → ∀ π, (N.fx e).has π → (N.fx e).ro) :
    Reserved.Lab .part L (.fix s t) N := by
  refine ⟨Designated.Ref.SafeRel.ValidLab.fix (scRuns_loop he hw hi hl) (scRuns_seq he hw hi hl)
    exit.1 body.1, ?_⟩
  exact fun π γ e tag q a D hd hp =>
    fixAt_ro he hi hw hl exit.2 body (ro γ e ⟨q,a⟩ π tag) tag a hd hp

end SSA.RunEffects.Judgment.Proofs
