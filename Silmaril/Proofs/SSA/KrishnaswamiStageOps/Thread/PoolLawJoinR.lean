module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawJoin.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawJoinR.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {t a b : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem JJRel.proof_dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : JJRel sem E t a b r p n u v)
    (hG : Sound M sem E u) (hG' : Sound M sem E v) (hK : Known E u.1 u.2.1 u.2.2)
    (hK' : Known E v.1 v.2.1 v.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v' := by
  cases h with
  | @start D D' T tk out rest q hD haD =>
    obtain ⟨z, hF, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    cases hw with
    | act hc _ _ => cases Tree.node_act_inj hc
    | acquire hc _ => cases Tree.node_act_inj hc
    | @join a' κ' Qa hc hrun =>
      cases Tree.node_act_inj hc
      have hrun : T.th.val a = some (Qa, .running) := hrun
      obtain ⟨zv, hFv⟩ := hG'.here.fits
      have htv : (⟨T, FMap.single t (joinN b (joinN a r), p), tk, out, rest⟩ :
          Cfg 𝔸 S W Fml X).pool.val t = some (joinN b (joinN a r), p) :=
        FMap.val_single_self _ _
      rcases trichotomy (M := M) hFv htv D' with hbot | hf | hw' | ⟨B, N, σ', hst, hB⟩
      · exact (Tree.bot_ne_node _ _ hbot.symm).elim
      · exact (hG'.here.nofault ⟨t, _, p, htv, hf⟩).elim
      · -- the right waits for `b`
        cases hw' with
        | act hc' _ _ => cases Tree.node_act_inj hc'
        | acquire hc' _ => cases Tree.node_act_inj hc'
        | @join b' κ'' Qb hc' hrunb =>
          cases Tree.node_act_inj hc'
          have hrunb : T.th.val b = some (Qb, .running) := hrunb
          refine ⟨_, Relation.ReflTransGen.refl, Finset.singleton_ne_empty t,
            dead_names hW hE hsem hK' (D' := D) (dead_one_join (not_stopped_of_running hrunb) fun acc u' hm => ?_)⟩
          obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, -, -, -, -, hmv⟩ :=
            EMove.one_tbl (f := id) (Inv := fun _ => True) (c' := joinN a (joinN b r)) (p' := p)
              (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
              (fun T tk out rest g z _ hF =>
                ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
              (Finset.Subset.refl D) trivial hm
          exact hd.2 _ (Or.inr ⟨acc, hmv⟩)
      · -- the right joins `b`, and then waits for `a`
        have e1 := EStep.mk (D := D') hFv hst hB
        obtain ⟨pq, p', T', rfl, rfl, hact, rfl⟩ := hst.join_inv htv
        obtain ⟨Qb, x₀, hjb, hthb, hjb', rfl⟩ := hact.join_inv
        rw [one_setThr] at e1
        have hthb : T.th.val b = some (Qb, .stopped pq) := hthb
        have hab : a ≠ b := by
          rintro rfl
          cases (Prod.mk.inj (Option.some.inj (hthb.symm.trans hrun))).2
        have hrun' : (T.thDel b).th.val a = some (Qa, .running) :=
          (FMap.val_erase_of_ne _ hab).trans hrun
        have hbD : b ∈ D :=
          (Cfg.supports_thr hK.pool (FMap.val_single_self _ _)).2.2 (mem_supp_of_hdl hjb)
        have hdead : (sys M sem E).Dead
            (D, ⟨T.thDel b, FMap.single t (joinN a r, p'), tk, out, rest⟩, q) :=
          dead_one_join (not_stopped_of_running hrun') fun acc u' hm => by
            obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, -, -, -, -, -, -, hmv⟩ :=
              EMove.ahead_down hK.env.fresh hjb hjb' (Finset.Subset.refl D) hbD
                (Behind.stopped (hFv.good.stopped b Qb pq hthb) hthb) hG.here.fits hm
            exact hd.2 _ (Or.inr ⟨acc, hmv⟩)
        have hsr : (sys M sem E).SReach _ _ := Relation.ReflTransGen.single e1
        exact ⟨_, hsr, Finset.singleton_ne_empty t,
          dead_names hW hE hsem (Known.reach hW hsr.reach hK') hdead⟩
  | @mid D D' T tk out rest q Q pq p₀ p₁ hD haD hpD hpq hth hj hj' hFv =>
    obtain ⟨z, hF, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    cases hw with
    | act hc _ _ => cases Tree.node_act_inj hc
    | acquire hc _ => cases Tree.node_act_inj hc
    | @join b' κ' Qb hc hrun =>
      cases Tree.node_act_inj hc
      have hrun : (T.thDel a).th.val b = some (Qb, .running) := hrun
      have hba : b ≠ a := by
        rintro rfl
        rw [show (T.thDel b).th.val b = none from FMap.val_erase_self _ _] at hrun
        cases hrun
      have hrunT : T.th.val b = some (Qb, .running) :=
        (FMap.val_erase_of_ne _ hba).symm.trans hrun
      refine ⟨_, Relation.ReflTransGen.refl, Finset.singleton_ne_empty t,
        dead_names hW hE hsem hK' (D' := D) (dead_one_join (not_stopped_of_running hrunT) fun acc u' hm => ?_)⟩
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, -, -, -, -, hmv⟩ :=
        EMove.behind_up (c' := joinN b r) hj hj' (Finset.Subset.refl D)
          (Behind.stopped hpq hth) hm
      exact hd.2 _ (Or.inr ⟨acc, hmv⟩)
  | done h1 h2 =>
    obtain ⟨D, σ, q⟩ := u
    obtain ⟨D', σ', q'⟩ := v
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ', q') = (σ, q) from h2)
    exact ⟨_, Relation.ReflTransGen.refl, hne, dead_names hW hE hsem hK' hd⟩

theorem LeR.proof_join_join (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    LeR M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p := by
  obtain ⟨Qa, pa, hja, -⟩ := hs.unfold.join a _ rfl
  obtain ⟨Qb, pb, hjb, -⟩ := hs'.unfold.join b _ rfl
  exact LeR.of_leS_pools hW hSp (LeSRev.join_join hs hs')
    fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' =>
      stuck_of_isim hW (jj_isim hSt.env.fresh ⟨Qb, pb, hjb⟩) (fun _ _ _ h => h.same.1)
        (fun _ _ _ h hGu hGv hKu hKv hne hd => h.proof_dead hW hE hsem hGu hGv hKu hKv hne hd)
        (JJRel.start (sem := sem) (E := E) (t := t) (a := a) (b := b) (r := r) (p := p) (T := T)
          (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
          (hSt.part (mem_supp_of_hdl hja))) hK hK' hG hG'

end Pool

end SSA
