module

public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClInv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotClInv.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {Rk : 𝔸 → Ordinal.{u}}

theorem ClAt.proof_mono {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {α : Ordinal.{u}} (h : ClAt M sem lvl D o c p α) (hD : D ⊆ D') :
    ClAt M sem lvl D' o c p α := by
  obtain ⟨Q, Sp, D₀, m, O, hD₀, hs, hI, hP⟩ := h
  exact ⟨Q, Sp, D₀, m, O, hD₀.trans hD, hs, hI, hP⟩

theorem GoodCl.proof_mono (hG : GoodCl M sem lvl D σ Rk) (hD : D ⊆ D') : GoodCl M sem lvl D' σ Rk :=
  ⟨fun t c p ht => (hG.thr t c p ht).proof_mono hD, hG.run, hG.free, hG.stopped, hG.out, hG.rest⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem ThrPost.proof_stopOk {o : Option Fml} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {m : WithTop ℕ} (h : ThrPost sem lvl o Q Sp m) :
    StopOk sem (fun D' => {r | ∃ O', r ∈ Sp O' D'}) o := by
  cases o with
  | none =>
    intro D₁
    refine Set.eq_empty_of_forall_notMem fun r hr => ?_
    obtain ⟨O', hr⟩ := hr
    obtain ⟨-, Qf, e, -⟩ := h.stop O' D₁ r hr
    cases e
  | some Qf =>
    rintro D₁ r ⟨O', hr⟩
    obtain ⟨-, Qf', e, hm⟩ := h.stop O' D₁ r hr
    cases e
    exact hm

theorem ClAt.proof_validRuns {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {α : Ordinal.{u}} (h : ClAt M sem lvl D o c p α) :
    ∃ (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D₀ : Finset 𝔸), D₀ ⊆ D ∧ StopOk sem Sp o ∧
      ValidRuns M sem (fun _ => Set.univ) Sp D₀ c p := by
  obtain ⟨Q, Sp, D₀, m, O, hD₀, hs, -, hP⟩ := h
  exact ⟨_, D₀, hD₀, hP.proof_stopOk,
    (totClO_iff.1 hs).1.conseq (fun _ _ _ => trivial) fun _ => subset_rfl⟩

omit [Infinite 𝔸] in
private theorem val_of_erase {β : Type u} {m : FMap 𝔸 β} {a x : 𝔸} {e : β}
    (h : (m.erase a).val x = some e) : m.val x = some e ∧ x ≠ a := by
  by_cases hx : x = a
  · subst hx
    rw [FMap.val_erase_self] at h
    cases h
  · rw [FMap.val_erase_of_ne _ hx] at h
    exact ⟨h, hx⟩

theorem GoodCl.proof_goOn {t : 𝔸} {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml}
    {β : Ordinal.{u}} (hG : GoodCl M sem lvl D σ Rk) (htm : t ∈ σ.pool.dom) (hD : D ⊆ D')
    (hpool : σ'.pool = σ.pool.insert t (c', p')) (htok : σ'.tok = σ.tok) (hout : σ'.out = σ.out)
    (hrest : σ'.rest = σ.rest) (hβ : β < Rk t)
    (hc : ClAt M sem lvl D' (σ.tok.val t) c' p' β)
    (hrun : ∀ a Q, σ'.th.val a = some (Q, .running) → σ.th.val a = some (Q, .running))
    (hfree : ∀ ℓ R r, σ'.lk.val ℓ = some (R, .free r) → NoHeld r)
    (hstopped : ∀ a Q r, σ'.th.val a = some (Q, .stopped r) → NoHeld r) :
    GoodCl M sem lvl D' σ' (Function.update Rk t β) ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map (Function.update Rk t β))
        (σ.pool.dom.val.map Rk) := by
  refine ⟨⟨fun s c₁ p₁ hs => ?_, fun a Q ha => ?_, hfree, hstopped, fun s x r hs => ?_, ?_⟩, ?_⟩
  · rw [hpool] at hs
    rw [htok]
    by_cases hst : s = t
    · subst hst
      rw [FMap.val_insert_self] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      rw [Function.update_self]
      exact hc
    · rw [FMap.val_insert_of_ne _ hst] at hs
      rw [Function.update_of_ne hst]
      exact (hG.thr s c₁ p₁ hs).proof_mono hD
  · obtain ⟨h1, h2⟩ := hG.run a Q (hrun a Q ha)
    rw [hpool, htok, FMap.dom_insert]
    exact ⟨Finset.mem_insert_of_mem h1, h2⟩
  · rw [hout] at hs
    exact hG.out s x r hs
  · rw [hrest]
    exact hG.rest
  · rw [hpool, FMap.dom_insert, Finset.insert_eq_of_mem htm]
    exact cutExpand_update _ Rk _ htm hβ

theorem GoodCl.proof_leave {t : 𝔸} (hG : GoodCl M sem lvl D σ Rk) (htm : t ∈ σ.pool.dom) (hD : D ⊆ D')
    (hpool : σ'.pool = σ.pool.erase t) (htok : ∀ s, s ≠ t → σ'.tok.val s = σ.tok.val s)
    (hrun : ∀ a Q, σ'.th.val a = some (Q, .running) →
      σ.th.val a = some (Q, .running) ∧ a ≠ t)
    (hfree : ∀ ℓ R r, σ'.lk.val ℓ = some (R, .free r) → NoHeld r)
    (hstopped : ∀ a Q r, σ'.th.val a = some (Q, .stopped r) → NoHeld r)
    (hout : ∀ s x r, σ'.out.val s = some (x, r) → NoHeld r) (hrest : NoHeld σ'.rest) :
    GoodCl M sem lvl D' σ' Rk ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map Rk) (σ.pool.dom.val.map Rk) := by
  refine ⟨⟨fun s c₁ p₁ hs => ?_, fun a Q ha => ?_, hfree, hstopped, hout, hrest⟩, ?_⟩
  · rw [hpool] at hs
    obtain ⟨hs, hst⟩ := val_of_erase hs
    rw [htok s hst]
    exact (hG.thr s c₁ p₁ hs).proof_mono hD
  · obtain ⟨ha', hat⟩ := hrun a Q ha
    obtain ⟨h1, h2⟩ := hG.run a Q ha'
    rw [hpool, FMap.dom_erase, htok a hat]
    exact ⟨Finset.mem_erase.2 ⟨hat, h1⟩, h2⟩
  · rw [hpool, FMap.dom_erase]
    exact cutExpand_erase _ Rk _ htm

theorem GoodCl.proof_step {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {m : WithTop ℕ} {O : Finset ℕ} {β : Ordinal.{u}}
    (hG : GoodCl M sem lvl D σ Rk) (hfit : FitsAt sem σ g z) (h : Step M sem σ g t B N σ')
    (hd : Disjoint B D) (ht : σ.pool.val t = some (c, p)) (hD₀ : D₀ ⊆ D) (hβ : β < Rk t)
    (hF : M.SafeDTFRev True sem lvl (TotClO M sem lvl β) Q Sp D₀ c p m O)
    (hI : HeldInv lvl p O) (hP : ThrPost sem lvl (σ.tok.val t) Q Sp m) :
    ∃ Rk' : 𝔸 → Ordinal.{u}, GoodCl M sem lvl (D ∪ N) σ' Rk' ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map Rk') (σ.pool.dom.val.map Rk) := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hd₀ : Disjoint B D₀ := hd.mono_right hD₀
  have hDN : D ⊆ D ∪ N := Finset.subset_union_left
  cases h with
  | @base k v κ p₁ e z₀ B b w' h' ht' he hpe hact hj' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨-, -, hst⟩ := hF.base k v κ rfl e.1 z₀.1 hpe.1
    obtain ⟨h'', hj'', hs⟩ := hst B b w' hact hd₀
    obtain rfl : h' = h'' := join_cancel hj' hj''
    exact ⟨_, hG.proof_goOn (σ' := σ.setThr t (κ b) (h', p.2)) htm hDN rfl rfl rfl rfl hβ
      ⟨Q, Sp, _, m, O, by
        rw [Finset.union_assoc]
        exact Finset.union_subset_union_left hD₀, hs, hI.of_le (HeldLe.of_tok_eq rfl), hP⟩
      (fun _ _ ha => ha) hG.free hG.stopped⟩
  | @fork P Qf κ p₁ pc pp pp' z₀ a T' ht' hPr hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨hth, hjh, rfl⟩ := hact.fork_inv
    obtain ⟨-, pc', pp₀, hpc', hsplit', hn, hall⟩ := hF.fork P Qf κ rfl
    obtain rfl : pc = pc' :=
      hPr _ _ _ hpc hpc' (Sub.of_join_left hsplit) (Sub.of_join_left hsplit')
    obtain rfl : pp = pp₀ := join_cancel (join_comm hsplit) (join_comm hsplit')
    have haD : a ∉ D₀ := Finset.disjoint_singleton_left.1 hd₀
    have hta : t ≠ a := fun e => hap (e ▸ htm)
    have hDa : insert a D₀ ⊆ D ∪ {a} := by
      rw [Finset.union_comm, ← Finset.insert_eq]
      exact Finset.insert_subset_insert a hD₀
    refine ⟨Function.update (Function.update Rk a β) t β,
      ⟨fun s c₁ p₁ hs => ?_, fun a' Q' ha' => ?_, hG.free, fun a' Q' r ha' => ?_, hG.out,
        hG.rest⟩, ?_⟩
    · have hs' : ((σ.pool.insert a (κ (Sum.inr PUnit.unit), pc)).insert t
          (κ (Sum.inl a), pp')).val s = some (c₁, p₁) := hs
      show ClAt M sem lvl (D ∪ {a}) ((σ.tok.insert a Qf).val s) c₁ p₁ _
      by_cases hst : s = t
      · subst hst
        rw [FMap.val_insert_self] at hs'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
        rw [Function.update_self, FMap.val_insert_of_ne _ hta]
        exact ⟨Q, Sp, _, m, O, hDa, (hall a haD).2 pp' hjh,
          hI.of_le ((heldLe_of_join_noHeld hjh noHeld_hdl).trans (HeldLe.of_join_right hsplit)),
          hP⟩
      · rw [FMap.val_insert_of_ne _ hst] at hs'
        rw [Function.update_of_ne hst]
        by_cases hsa : s = a
        · subst hsa
          rw [FMap.val_insert_self] at hs'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
          rw [Function.update_self, FMap.val_insert_self]
          exact ⟨fun _ _ => ∅, stopPost True sem Qf, _, lvl Qf, ∅, hDa, (hall s haD).1,
            (hn trivial).heldInv,
            ⟨fun _ _ _ hy => (Set.notMem_empty _ hy).elim,
              fun _ _ r hr => ⟨hr.2 trivial, Qf, rfl, hr.1⟩,
              fun Q' e => by cases e; rfl⟩⟩
        · rw [FMap.val_insert_of_ne _ hsa] at hs'
          rw [Function.update_of_ne hsa, FMap.val_insert_of_ne _ hsa]
          exact (hG.thr s c₁ p₁ hs').proof_mono hDN
    · have ha'' : (σ.th.insert a (Qf, ThrE.running)).val a' = some (Q', ThrE.running) := ha'
      show a' ∈ ((σ.pool.insert a (κ (Sum.inr PUnit.unit), pc)).insert t
          (κ (Sum.inl a), pp')).dom ∧ (σ.tok.insert a Qf).val a' = some Q'
      rw [FMap.dom_insert, FMap.dom_insert]
      by_cases haa : a' = a
      · subst haa
        rw [FMap.val_insert_self] at ha''
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ha'')
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), FMap.val_insert_self _ _ _⟩
      · rw [FMap.val_insert_of_ne _ haa] at ha''
        obtain ⟨h1, h2⟩ := hG.run a' Q' ha''
        rw [FMap.val_insert_of_ne _ haa]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1), h2⟩
    · have ha'' : (σ.th.insert a (Qf, ThrE.running)).val a' = some (Q', ThrE.stopped r) := ha'
      by_cases haa : a' = a
      · subst haa
        rw [FMap.val_insert_self] at ha''
        cases ha''
      · rw [FMap.val_insert_of_ne _ haa] at ha''
        exact hG.stopped a' Q' r ha''
    · show Relation.CutExpand (· < ·)
        (((σ.pool.insert a (κ (Sum.inr PUnit.unit), pc)).insert t (κ (Sum.inl a), pp')).dom.val.map
          (Function.update (Function.update Rk a β) t β)) (σ.pool.dom.val.map Rk)
      rw [FMap.dom_insert, FMap.dom_insert,
        Finset.insert_eq_of_mem (Finset.mem_insert_of_mem htm)]
      exact cutExpand_fork _ Rk _ htm hap hβ
  | @stop κ p₁ Qs ht' htk hth hmem =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    have hO : O = ∅ := (hP.stop O D₀ p (hF.stop κ rfl)).1
    have hnp : NoHeld p := (hO ▸ hI).noHeld
    refine ⟨Rk, hG.proof_leave htm hDN rfl (fun s hst => FMap.val_erase_of_ne _ hst)
      (fun a Q' ha => ?_) hG.free (fun a Q' r ha => ?_) hG.out hG.rest⟩
    · have ha' : (σ.th.insert t (Qs, ThrE.stopped p)).val a = some (Q', ThrE.running) := ha
      by_cases hat : a = t
      · subst hat
        rw [FMap.val_insert_self] at ha'
        cases ha'
      · rw [FMap.val_insert_of_ne _ hat] at ha'
        exact ⟨ha', hat⟩
    · have ha' : (σ.th.insert t (Qs, ThrE.stopped p)).val a = some (Q', ThrE.stopped r) := ha
      by_cases hat : a = t
      · subst hat
        rw [FMap.val_insert_self] at ha'
        obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj ha')
        cases e
        exact hnp
      · rw [FMap.val_insert_of_ne _ hat] at ha'
        exact hG.stopped a Q' r ha'
  | @stopRest κ p₁ r' Qs ht' htk hmem hth hjr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    have hO : O = ∅ := (hP.stop O D₀ p (hF.stop κ rfl)).1
    have hnp : NoHeld p := (hO ▸ hI).noHeld
    refine ⟨Rk, hG.proof_leave htm hDN rfl (fun s hst => FMap.val_erase_of_ne _ hst)
      (fun a Q' ha => ⟨ha, fun hat => ?_⟩) hG.free hG.stopped hG.out
      (NoHeld.join hjr hnp hG.rest)⟩
    have ha' : σ.th.val a = some (Q', ThrE.running) := ha
    rw [hat, hth] at ha'
    cases ha'
  | @ret x p₁ ht' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨hO, hno⟩ := hP.ret O D₀ (x, p) (hF.ret x rfl)
    have hnp : NoHeld p := (hO ▸ hI).noHeld
    refine ⟨Rk, hG.proof_leave htm hDN rfl (fun s _ => rfl)
      (fun a Q' ha => ⟨ha, fun hat => ?_⟩) hG.free hG.stopped (fun s y r hs => ?_) hG.rest⟩
    · have h2 := (hG.run a Q' ha).2
      rw [hat, hno] at h2
      cases h2
    · have hs' : (σ.out.insert t (x, p)).val s = some (y, r) := hs
      by_cases hst : s = t
      · subst hst
        rw [FMap.val_insert_self] at hs'
        obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj hs')
        exact e ▸ hnp
      · rw [FMap.val_insert_of_ne _ hst] at hs'
        exact hG.out s y r hs'
  | @join a κ p₁ pq p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨Q₁, p₀, hj, ha, hj', rfl⟩ := hact.join_inv
    obtain ⟨Qf, p₀', hj₀, -, hall⟩ := hF.join a κ rfl
    obtain rfl : Q₁ = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj₀))))
    obtain rfl : p₀ = p₀' := join_cancel hj hj₀
    have hnq : NoHeld pq := hG.stopped a Q₁ pq ha
    exact ⟨_, hG.proof_goOn (σ' := (σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') htm hDN
      rfl rfl rfl rfl hβ
      ⟨Q, Sp, _, m, O, Finset.union_subset_union_left hD₀,
        hall pq (hfit.good.stopped a Q₁ pq ha) p' hj',
        hI.of_le ((heldLe_of_join_noHeld hj' hnq).trans (HeldLe.of_join_left hj)), hP⟩
      (fun a' Q' ha' => (val_of_erase (m := σ.th) ha').1) hG.free
      (fun a' Q' r ha' => hG.stopped a' Q' r (val_of_erase (m := σ.th) ha').1)⟩
  | @detach a κ p₁ p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨Q₁, e, hj, -, -, -, rfl⟩ := hact.detach_inv
    obtain ⟨Qf, p₀', hj₀, -, hs⟩ := hF.detach a κ rfl
    obtain rfl : Q₁ = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj₀))))
    obtain rfl : p' = p₀' := join_cancel hj hj₀
    exact ⟨_, hG.proof_goOn (σ' := (σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') htm hDN
      rfl rfl rfl rfl hβ
      ⟨Q, Sp, _, m, O, hD₀.trans hDN, hs, hI.of_le (HeldLe.of_join_left hj), hP⟩
      (fun a' Q' ha' => (val_of_erase (m := σ.th) ha').1) hG.free
      (fun a' Q' r ha' => hG.stopped a' Q' r (val_of_erase (m := σ.th) ha').1)⟩
  | @newlock Rf κ p₁ r p' ℓ T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨p₀, hPr, -, hr, hj, hj', rfl⟩ := hact.newlock_inv
    obtain ⟨-, pR', p₀', hr', hj₀, hn, hall⟩ := hF.newlock Rf κ rfl
    obtain rfl : r = pR' := hPr _ _ _ hr hr' (Sub.of_join_left hj) (Sub.of_join_left hj₀)
    obtain rfl : p₀ = p₀' := join_cancel (join_comm hj) (join_comm hj₀)
    have hlD : ℓ ∉ D₀ := Finset.disjoint_singleton_left.1 hd₀
    exact ⟨_, hG.proof_goOn
      (σ' := (σ.withTbl (σ.toTbl.lkIns ℓ (Rf, LockE.free r))).setThr t (κ ℓ) p') htm hDN
      rfl rfl rfl rfl hβ
      ⟨Q, Sp, _, m, O, by
        rw [Finset.union_comm, ← Finset.insert_eq]
        exact Finset.insert_subset_insert ℓ hD₀, hall ℓ hlD p' hj',
        hI.of_le ((heldLe_of_join_noHeld hj' (noHeld_cell_iff.2 rfl)).trans
          (HeldLe.of_join_right hj)), hP⟩
      (fun _ _ ha' => ha')
      (fun ℓ' R r' hl' => by
        have hl'' : (σ.lk.insert ℓ (Rf, LockE.free r)).val ℓ' = some (R, LockE.free r') := hl'
        by_cases hll : ℓ' = ℓ
        · subst hll
          rw [FMap.val_insert_self] at hl''
          obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj hl'')
          cases e
          exact hn trivial
        · rw [FMap.val_insert_of_ne _ hll] at hl''
          exact hG.free ℓ' R r' hl'')
      hG.stopped⟩
  | @acquire ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨cl, p₀, p₁, hh, hj, hl, hj₁, hj', rfl⟩ := hact.acquire_inv
    obtain ⟨cl', p₀', hh', hj₀, hb, hall⟩ := hF.acquire ℓ κ rfl
    obtain ⟨c₀, hc, -⟩ := cell_sub (Sub.of_join_right hj)
    have hch : c₀.held = false := cell_plain_of_set hj hj₁ hc hh
    obtain rfl := join_func hj₁ (cell_flip_part hj hc (hh.trans hch.symm) true)
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.of_join_right hj) hc).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hj₀) hc).1
    have hr : r ∈ sem cl'.fml := hfml ▸ hfit.good.free ℓ cl.fml r hl
    have h1 := cell_flip_part hj₀ hc (hh'.trans hch.symm) true
    have hnr : NoHeld r := hG.free ℓ cl.fml r hl
    exact ⟨_, hG.proof_goOn
      (σ' := (σ.withTbl (σ.toTbl.lkIns ℓ (cl.fml, LockE.held))).setThr t (κ PUnit.unit) p') htm
      hDN rfl rfl rfl rfl hβ
      ⟨Q, Sp, _, m, _, Finset.union_subset_union_left hD₀, hall r hr _ p' h1 hj',
        (hI.acquire hj₀ h1 (hb trivial).2).of_le (heldLe_of_join_noHeld hj' hnr), hP⟩
      (fun _ _ ha' => ha')
      (fun ℓ' R r' hl' => by
        have hl'' : (σ.lk.insert ℓ (cl.fml, LockE.held)).val ℓ' = some (R, LockE.free r') := hl'
        by_cases hll : ℓ' = ℓ
        · subst hll
          rw [FMap.val_insert_self] at hl''
          cases hl''
        · rw [FMap.val_insert_of_ne _ hll] at hl''
          exact hG.free ℓ' R r' hl'')
      hG.stopped⟩
  | @release ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨cl, p₀, p₁, hh, hj, hl, hr, hj₀, hj', rfl⟩ := hact.release_inv
    obtain ⟨cl', q₀, pR', q₁, hh', -, hjq, hr', hjq₀, hn, hall⟩ := hF.release ℓ κ rfl
    obtain ⟨c₀, hc, -⟩ := cell_sub (Sub.of_join_right hj)
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.of_join_right hj) hc).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hjq) hc).1
    have hPr : Precise sem cl.fml := hfit.good.precise ℓ _ hl
    obtain rfl : r = pR' := hPr _ _ _ hr (hfml ▸ hr')
      (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hj))
      (Sub.trans (Sub.of_join_left hjq₀) (Sub.of_join_left hjq))
    obtain ⟨x, hx, hrx⟩ := join_assoc hj₀ hj
    obtain ⟨y, hy, hry⟩ := join_assoc hjq₀ hjq
    obtain rfl : x = y := join_cancel (join_comm hrx) (join_comm hry)
    obtain ⟨cx, hcx, -⟩ := cell_sub (Sub.of_join_right hx)
    have hcxh : cx.held = true := (cell_sub_fml (Sub.of_join_right hx) hcx).2 hh
    obtain rfl := join_func hj' (cell_flip_part hx hcx (hh.trans hcxh.symm) false)
    have h2 := cell_flip_part hy hcx (hh'.trans hcxh.symm) false
    exact ⟨_, hG.proof_goOn
      (σ' := (σ.withTbl (σ.toTbl.lkIns ℓ (cl.fml, LockE.free r))).setThr t (κ PUnit.unit) _) htm
      hDN rfl rfl rfl rfl hβ
      ⟨Q, Sp, _, m, _, hD₀.trans hDN, hall _ h2,
        hI.release hjq hh' (Sub.of_join_right hjq₀) h2, hP⟩
      (fun _ _ ha' => ha')
      (fun ℓ' R r' hl' => by
        have hl'' : (σ.lk.insert ℓ (cl.fml, LockE.free r)).val ℓ' = some (R, LockE.free r') := hl'
        by_cases hll : ℓ' = ℓ
        · subst hll
          rw [FMap.val_insert_self] at hl''
          obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj hl'')
          cases e
          exact hn trivial
        · rw [FMap.val_insert_of_ne _ hll] at hl''
          exact hG.free ℓ' R r' hl'')
      hG.stopped⟩
  | @destroy ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨R₁, p₀, hj, hl, hj', rfl⟩ := hact.destroy_inv
    obtain ⟨Rf, p₀', hj₀, hall⟩ := hF.destroy ℓ κ rfl
    obtain rfl : R₁ = Rf := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (Sub.of_join_right hj)).symm.trans (cell_full_sub (Sub.of_join_right hj₀))))
    obtain rfl : p₀ = p₀' := join_cancel hj hj₀
    have hnr : NoHeld r := hG.free ℓ R₁ r hl
    exact ⟨_, hG.proof_goOn (σ' := (σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t (κ PUnit.unit) p') htm hDN
      rfl rfl rfl rfl hβ
      ⟨Q, Sp, _, m, O, Finset.union_subset_union_left hD₀,
        hall r (hfit.good.free ℓ R₁ r hl) p' hj',
        hI.of_le ((heldLe_of_join_noHeld hj' hnr).trans (HeldLe.of_join_left hj)), hP⟩
      (fun _ _ ha' => ha')
      (fun ℓ' R r' hl' => hG.free ℓ' R r' (val_of_erase (m := σ.lk) hl').1) hG.stopped⟩

theorem GoodCl.proof_one {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {o : Option Fml} {α : Ordinal.{u}} (h : ClAt M sem lvl D o c p α) :
    GoodCl M sem lvl D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t c p o) fun _ => α where
  thr s c₁ p₁ hs := by
    have hst : s = t := by
      by_contra hne
      rw [show (Cfg.one ⟨FMap.empty, FMap.empty⟩ t c p o : Cfg 𝔸 S W Fml X).pool.val s = none
        from FMap.val_single_of_ne hne _] at hs
      cases hs
    subst hst
    rw [show (Cfg.one ⟨FMap.empty, FMap.empty⟩ s c p o : Cfg 𝔸 S W Fml X).pool.val s
      = some (c, p) from FMap.val_single_self _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    rw [show (Cfg.one ⟨FMap.empty, FMap.empty⟩ s c p o : Cfg 𝔸 S W Fml X).tok.val s = o
      from tokOne_val_self s o]
    exact h
  run a Q ha := by cases ha
  free ℓ R r hl := by cases hl
  stopped a Q r ha := by cases ha
  out s x r hs := by cases hs
  rest := noHeld_emp

end SC.Pool

end SSA
