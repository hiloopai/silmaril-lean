module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankContext
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms

/-!
# Preservation of well-founded observer tests across a fork

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
The fork-transition argument adapts Krishnaswami’s `Thread/PoolFork.lean`.
-/

public section

universe u

namespace SSA.Sys.MarkRank.Proofs

theorem below_until {Z Z' : Type u} {U : Sys Z} {V : Sys Z'} {R Switch : Z → Z' → Prop}
    (step : U.Until V R Switch) (finish : ∀ x y, Switch x y → Below U x V y)
    {x y} (pair : R x y) : Below U x V y := by
  intro k yes
  induction k generalizing x y with
  | all _ _ ih => exact fun i => ih i pair (yes i)
  | more k ih =>
    obtain ⟨v, w, path, mark, yes⟩ := yes
    induction path using Relation.ReflTransGen.head_induction_on generalizing y with
    | refl =>
      obtain ⟨b, z, m, bit, h⟩ := step.move _ _ _ _ pair mark
      exact ⟨y, z, .refl _, bit rfl ▸ m, h.elim (fun c => ih c yes) (fun c => finish _ _ c _ yes)⟩
    | head edge path follow =>
      obtain ⟨z, go, h⟩ : ∃ z, V.Reach y z ∧ (R _ z ∨ Switch _ z) := by
        rcases edge with e | ⟨_, e⟩
        · obtain ⟨z, g, h⟩ := step.step _ _ _ pair e
          exact ⟨z, .step g, h⟩
        · obtain ⟨_, z, g, _, h⟩ := step.move _ _ _ _ pair e
          exact ⟨z, .move g, h⟩
      exact pre _ go (h.elim follow (fun c => finish _ _ c _ ⟨v, w, path, mark, yes⟩))

end SSA.Sys.MarkRank.Proofs

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {sd : Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

namespace Proofs

open Sys.MarkRank.Proofs

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {p g : Part 𝔸 W Fml}
  {a b : Tree (thrSigF 𝔸 Fml S).R Z} {d e : Z → Tree (thrSigF 𝔸 Fml S).R Y}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent) (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

variable {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}

include hW hM hE hI hsem in
theorem change_thread {x y : Tree (thrSigF 𝔸 Fml S).R Y} (m : MarkEq M sem Q Sp sd x y p)
    (sub : sd ⊆ D) (ht : σ.pool.val t = some (x, p))
    (kn : Known E D σ q) (good : GoodRev M sem D σ (E.part q)) (ok : StopOk sem Sp (σ.tok.val t)) :
    Sys.MarkRank.Below (sys M sem E) (D, σ, q) (sys M sem E) (D, σ.setThr t y p, q) := by
  intro k yes
  have ds : FunSupports (↑D : Set 𝔸) (Tree.ret : Y → Tree (thrSigF 𝔸 Fml S).R Y) :=
    fun π _ z => Tree.smul_ret π z
  have h := rank_bind_left hW hM hE hI hsem k (m.forward D sub k) ok ds (Finset.Subset.refl _) ht kn good.fits
  rw [Tree.bind_ret, Tree.bind_ret, Cfg.setThr_self ht] at h
  exact h good yes

theorem two_threads (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF 𝔸 Fml S).R Y} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : MarkEq M sem (fun _ => ∅) Sp₁ s₁ c₁ c₁' p₁) (h₂ : MarkEq M sem Q Sp₂ s₂ c₂ c₂' p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml Y} {t₁ t₂ : 𝔸} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂)) {q : E.Q}
    (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    Sys.MarkRank.Below (sys M sem E) (D, σ, q) (sys M sem E) (D, (σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂, q) := by
  intro k yes
  have h := change_thread hW hM hE hI hsem h₁ hs₁ ht₁ hK hG hSp₁ k yes
  exact change_thread hW hM hE hI hsem h₂ hs₂
      (show (σ.setThr t₁ c₁' p₁).pool.val t₂ = some (c₂, p₂) from
        (FMap.val_insert_of_ne _ hne _).trans ht₂)
      (hK.setThr ht₁ (h₁.safe'.supports.mono (Finset.coe_subset.2 hs₁)))
      (hG.setThr ht₁ (h₁.safe'.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)) hs₁ hSp₁) hSp₂ k h

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸} {P Qf : Fml}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
  {t : 𝔸} {p : Part 𝔸 W Fml}

theorem fork_until_tests (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      MarkEq M sem (fun _ => ∅) (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      MarkEq M sem Q Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    (sys M sem E).Until (sys M sem E)
      (ForkStRev M sem E Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
        (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') t p)
      (fun u v => Sys.MarkRank.Below (sys M sem E) u (sys M sem E) v) where
  step := by
    rintro u v u' hR hstep
    obtain @⟨D, T, tk, out, rest, q, hD, hK, hG, hSp⟩ := hR
    have hK' := hK.step hW hstep
    have hG' := hstep.goodRev hG
    have hR₀ := prel_one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p tk out rest
    cases hstep with
    | @mk _ _ σ₁ _ s B N z hF hs hd =>
      obtain rfl : s = t := Finset.mem_singleton.1 hs.mem_pool
      obtain ⟨pc, pp, pp', z₀, a, T', rfl, rfl, hP, hpc, hj, hap, hao, hact, hz₀, haz, rfl⟩ :=
        hs.fork_inv (FMap.val_single_self _ _)
      have hat : a ≠ s := fun e => hap (e ▸ Finset.mem_singleton_self _)
      have haD : a ∉ D₀ := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self a)
        (Finset.mem_union_left _ (hD h))
      obtain ⟨-, hjh, rfl⟩ := hact.fork_inv
      have hsub : insert a D₀ ⊆ D ∪ {a} ∪ supp z.1 := by
        intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hD hb))
      refine ⟨(D ∪ {a} ∪ supp z.1, _, q),
        EStep.mk (hR₀.fitsAt hF) (Step.fork (FMap.val_single_self _ _) hP hpc hj hap hao
          (show TAct sem T pp (.fork a Qf) (T.thIns a (Qf, .running)) pp' from hact)
          (by rw [hR₀.part_eq, hR₀.slots_eq]; exact hz₀) haz) hd,
        Or.inr ?_⟩
      have key := two_threads hW hM hE hI hsem (hchild a haD pc pp hpc hj)
        (hparent a haD pc pp pp' hpc hj hjh) hsub hsub hat.symm
        (show (Cfg.pool _).val a = some (κ (Sum.inr PUnit.unit), pc) from
          (FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _))
        (FMap.val_insert_self _ _ _) hK' hG'
        (by
          rw [show (Cfg.tok _).val a = some Qf from FMap.val_insert_self _ _ _]
          exact fun _ => subset_rfl)
        (by
          rw [show (Cfg.tok _).val s = tk.val s from FMap.val_insert_of_ne _ hat.symm _]
          exact hSp)
      convert key using 1
      refine congrArg (fun σ => (D ∪ {a} ∪ supp z.1, σ, q)) ?_
      refine congrArg (fun pl => (⟨T.thIns a (Qf, .running), pl, tk.insert a Qf, out, rest⟩ :
        Cfg 𝔸 S W Fml Y)) (FMap.ext_val (funext fun b => ?_))
      simp only [Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.val_insert, FMap.val_single]
      split_ifs <;> rfl
  move := by
    rintro u v acc u' hR hmove
    obtain @⟨D, T, tk, out, rest, q, hD, hK, hG, hSp⟩ := hR
    have hK' := hK.move hmove
    have hG' := hmove.goodRev hG
    have hR₀ := prel_one T t (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p tk out rest
    cases hmove with
    | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit hd =>
      obtain ⟨T₁, tk₁, out₁, rfl, htk, hm'⟩ := hmv.one (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ')
      have hto : t ∉ out.dom := fun hm => Finset.disjoint_left.1 hF.out
        (Finset.mem_singleton_self t) hm
      refine ⟨acc, (D ∪ N ∪ supp z.1, _, q'),
        EMove.mk (hR₀.fitsAt hF) hmE hm' ((prel_one _ _ _ _ _ _ _ _).fits_iff.2 hfit) hd,
        fun e => e, Or.inl ?_⟩
      exact ForkStRev.mk (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        hK' hG' (by rw [htk hto]; exact hSp)
  bot := by
    rintro _ _ ⟨-, -, -, -⟩ ⟨s, p₁, hs⟩
    by_cases hst : s = t
    · subst hst
      rw [show (FMap.single s _).val s = _ from FMap.val_single_self _ _] at hs
      exact (Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj hs)).1.symm).elim
    · rw [show (FMap.single t _).val s = none from FMap.val_single_of_ne hst _] at hs
      cases hs

theorem demands_fork (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      MarkEq M sem (fun _ => ∅) (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      MarkEq M sem Q Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    Demands M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p := by
  intro U sub k E act T t o q st ok fit yes
  have cmp := fork_until_tests (E := E) (t := t) hW hM hE hI hsem hchild hparent
  exact Sys.MarkRank.Proofs.below_until cmp (fun _ _ h => h)
    (ForkStRev.mk sub (st.known (hs.supports.mono (Finset.coe_subset.mpr sub)))
      (good_one_of_safeDRev hs sub ok fit) (by rw [tokOne_val_self]; exact ok)) k yes

end Proofs

end SSA.Pool.UniformSwap
