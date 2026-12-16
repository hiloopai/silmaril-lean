module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Flip.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Flip.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

theorem proof_acell_join {l : 𝔸} {c₁ c₂ c : ACell Fam} (h : Cell.cjoin c₁ c₂ c) :
    Join (acell Fml l c₁) (acell Fml l c₂) (acell Fml l c) := by
  refine ⟨⟨join_emp _, FMap.join_iff.2 fun a => ?_⟩, join_emp _⟩
  show OJoin ((FMap.single l c₁).val a) ((FMap.single l c₂).val a) ((FMap.single l c).val a)
  by_cases ha : a = l
  · subst ha
    rw [FMap.val_single_self, FMap.val_single_self, FMap.val_single_self]
    exact h
  · rw [FMap.val_single_of_ne ha, FMap.val_single_of_ne ha, FMap.val_single_of_ne ha]
    exact OJoin.none_left _

theorem proof_atTok_split {q₁ q₂ : ℚ} (h₁ : 0 < q₁) (h₂ : 0 < q₂) {l : 𝔸} {Q : Fam} {V : RA.View 𝔸} :
    atTok Fml (q₁ + q₂) l Q V ⊆ vstar (atTok Fml q₁ l Q) (atTok Fml q₂ l Q) V := by
  rintro _ ⟨c, hq, hQ, ht, rfl⟩
  have hle := c.le
  let c₁ : ACell Fam := ⟨q₁, Q, c.t0, h₁, by linarith⟩
  let c₂ : ACell Fam := ⟨q₂, Q, c.t0, h₂, by linarith⟩
  exact ⟨acell Fml l c₁, acell Fml l c₂, proof_acell_join ⟨rfl, rfl, hQ, rfl, hq⟩,
    ⟨c₁, rfl, rfl, ht, rfl⟩, ⟨c₂, rfl, rfl, ht, rfl⟩⟩

theorem proof_atTok_join {q₁ q₂ : ℚ} {l : 𝔸} {Q : Fam} {V : RA.View 𝔸} :
    vstar (atTok Fml q₁ l Q) (atTok Fml q₂ l Q) V ⊆ atTok Fml (q₁ + q₂) l Q V := by
  rintro p ⟨_, _, hj, ⟨c₁, hq₁, hQ₁, ht, rfl⟩, ⟨c₂, hq₂, -, -, rfl⟩⟩
  obtain ⟨⟨hm, hc⟩, htk⟩ := hj
  have hl := FMap.join_iff.1 hc l
  rw [show (acell Fml l c₁).1.2.val l = some c₁ from FMap.val_single_self l _,
    show (acell Fml l c₂).1.2.val l = some c₂ from FMap.val_single_self l _] at hl
  obtain ⟨c, hcj, e⟩ := OJoin.some_some_iff.1 hl
  obtain ⟨-, -, h3, h4, h5⟩ := hcj
  refine ⟨c, by rw [h5, hq₁, hq₂], h3.trans hQ₁, by rw [h4]; exact ht, ?_⟩
  have e1 : p.1.1 = FMap.empty := join_func hm (join_emp _)
  have e2 : p.1.2 = FMap.single l c := FMap.ext_val (funext fun a => by
    by_cases ha : a = l
    · rw [ha, e, FMap.val_single_self]
    · have h := FMap.join_iff.1 hc a
      rw [show (acell Fml l c₁).1.2.val a = none from FMap.val_single_of_ne ha _,
        show (acell Fml l c₂).1.2.val a = none from FMap.val_single_of_ne ha _] at h
      rw [FMap.val_single_of_ne ha]
      exact h)
  have e3 : p.2 = emp := join_func htk (join_emp _)
  exact Prod.ext (Prod.ext e1 e2) e3

theorem proof_atTok_precise {q : ℚ} {l : 𝔸} {Q : Fam} {V : RA.View 𝔸} {z p p' : APart 𝔸 Fam Fml}
    (hp : p ∈ atTok Fml q l Q V) (hp' : p' ∈ atTok Fml q l Q V) (hs : Sub p z) (hs' : Sub p' z) :
    p = p' := by
  obtain ⟨c, hq, hQ, -, rfl⟩ := hp
  obtain ⟨c', hq', hQ', -, rfl⟩ := hp'
  obtain ⟨cz, e, h⟩ := acell_sub hs
  obtain ⟨cz', e', h'⟩ := acell_sub hs'
  have ez : cz' = cz := Option.some.inj (e'.symm.trans e)
  rw [ez] at h'
  have ht : c.t0 = cz.t0 := by
    rcases h with h | ⟨c₀, hc⟩
    · rw [h]
    · exact (ACell.cjoin_fam (Cell.cjoin_comm hc)).2
  have ht' : c'.t0 = cz.t0 := by
    rcases h' with h' | ⟨c₀, hc⟩
    · rw [h']
    · exact (ACell.cjoin_fam (Cell.cjoin_comm hc)).2
  rw [ACell.ext (hq.trans hq'.symm) (hQ.trans hQ'.symm) (ht.trans ht'.symm)]

theorem proof_ptsTo_excl {c : 𝔸} {v w : Val 𝔸} {V V' : RA.View 𝔸} {a b p : APart 𝔸 Fam Fml}
    (ha : a ∈ ptsTo Fam Fml c v V) (hb : b ∈ ptsTo Fam Fml c w V') : ¬ Join a b p := by
  obtain ⟨h, -, -, -, rfl⟩ := ha
  obtain ⟨h', -, -, -, rfl⟩ := hb
  intro hj
  have hl := FMap.join_iff.1 hj.1.1 c
  rw [show (hpt Fam Fml c h).1.1.val c = some ⟨h⟩ from FMap.val_single_self c _,
    show (hpt Fam Fml c h').1.1.val c = some ⟨h'⟩ from FMap.val_single_self c _] at hl
  obtain ⟨x, hx, -⟩ := OJoin.some_some_iff.1 hl
  exact Excl.not_cjoin hx

theorem proof_ptsTo_precise {c : 𝔸} {v w : Val 𝔸} {V V' : RA.View 𝔸} {z p p' : APart 𝔸 Fam Fml}
    (hp : p ∈ ptsTo Fam Fml c v V) (hp' : p' ∈ ptsTo Fam Fml c w V') (hs : Sub p z)
    (hs' : Sub p' z) : p = p' := by
  obtain ⟨h, -, -, -, rfl⟩ := hp
  obtain ⟨h', -, -, -, rfl⟩ := hp'
  have e := Option.some.inj ((hpt_sub hs).symm.trans (hpt_sub hs'))
  rw [show h = h' from congrArg Excl.val e]

theorem proof_bitAt_excl {c : 𝔸} {V V' : RA.View 𝔸} {a b p : APart 𝔸 Fam Fml}
    (ha : a ∈ bitAt Fam Fml c V) (hb : b ∈ bitAt Fam Fml c V') : ¬ Join a b p := by
  obtain ⟨_, -, ha⟩ := ha
  obtain ⟨_, -, hb⟩ := hb
  exact proof_ptsTo_excl ha hb

theorem proof_bitAt_precise {c : 𝔸} {V : RA.View 𝔸} {z p p' : APart 𝔸 Fam Fml}
    (hp : p ∈ bitAt Fam Fml c V) (hp' : p' ∈ bitAt Fam Fml c V) (hs : Sub p z)
    (hs' : Sub p' z) : p = p' := by
  obtain ⟨_, -, hp⟩ := hp
  obtain ⟨_, -, hp'⟩ := hp'
  exact proof_ptsTo_precise hp hp' hs hs'

namespace FlipSem

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} (S : FlipSem semR app)

include S in
theorem proof_tok_precise (k c : 𝔸) : RPrecise semR (S.tok k c) := fun V z p p' hp hp' hs hs' => by
  rw [S.tok_sem] at hp hp'
  exact proof_atTok_precise hp hp' hs hs'

include S in
theorem proof_fam_precise (c : 𝔸) (u : Val 𝔸) : RPrecise semR (app (S.fam c) u) :=
  fun V z p p' hp hp' hs hs' => by
    by_cases h0 : u = Val.num 0
    · subst h0
      rw [(S.lock c).free V] at hp hp'
      exact proof_bitAt_precise hp hp' hs hs'
    · by_cases h1 : u = Val.num 1
      · subst h1
        rw [(S.lock c).held V] at hp hp'
        exact (Set.mem_singleton_iff.1 hp).trans (Set.mem_singleton_iff.1 hp').symm
      · rw [(S.lock c).other u h0 h1 V] at hp
        exact hp.elim

end FlipSem

section Smul

variable {tok : 𝔸 → 𝔸 → Fml}

omit [Infinite 𝔸] in
theorem proof_smul_lockAt (π : FinPerm 𝔸) (k : 𝔸) : π • lockAt Fml k = lockAt Fml (π k) := by
  refine Tree.smul_dagger π (c' := lockBody Fml (π k)) (fun x => ?_) PUnit.unit
  have e : π • opA Fml (.inr .xchg) (k, Val.num 1) = opA Fml (.inr .xchg) (π k, Val.num 1) :=
    smul_opA π _ _
  show π • Tree.bind (opA Fml (.inr .xchg) (k, Val.num 1)) (lockCont 𝔸 Fml) =
    Tree.bind (opA Fml (.inr .xchg) (π k, Val.num 1)) (lockCont 𝔸 Fml)
  exact (smul_bind_of π (d' := lockCont 𝔸 Fml)
    (lockCont_funSupports (∅ : Set 𝔸) π fun _ h => h.elim)).trans
    (congrArg (fun t => Tree.bind t (lockCont 𝔸 Fml)) e)

omit [Infinite 𝔸] in
theorem proof_smul_childBody (π : FinPerm 𝔸) (k c : 𝔸) (v : Val 𝔸) :
    π • childBody Fml k c v = childBody Fml (π k) (π c) (π • v) := by
  have e1 : π • opA Fml (.inl SEOpD16.write) (c, v) = opA Fml (.inl SEOpD16.write) (π c, π • v) :=
    smul_opA π _ _
  have e2 : π • unlockAt Fml k = unlockAt Fml (π k) := smul_opA π _ _
  unfold childBody
  rw [smul_seq, smul_seq, proof_smul_lockAt, e1, e2]

omit [Infinite 𝔸] in
theorem proof_smul_child (π : FinPerm 𝔸) (k c : 𝔸) (v : Val 𝔸) :
    π • child Fml k c v = child Fml (π k) (π c) (π • v) := by
  unfold child
  rw [smul_seq, proof_smul_childBody, smul_stopT]

omit [Infinite 𝔸] in
theorem proof_smul_flipEnd (π : FinPerm 𝔸) (k c : 𝔸) (r : Val 𝔸) :
    π • flipEnd Fml k c r = flipEnd Fml (π k) (π c) (π • r) := by
  have e1 : π • opA Fml (.inr .unshare) k = opA Fml (.inr .unshare) (π k) := smul_opA π _ _
  have e2 : ∀ l : 𝔸, π • opA Fml (.inl SEOpD16.free) l = opA Fml (.inl SEOpD16.free) (π l) :=
    fun _ => smul_opA π _ _
  unfold flipEnd
  rw [smul_seq, smul_seq, smul_seq, e1, e2, e2, Tree.smul_ret]

omit [Infinite 𝔸] in
theorem proof_smul_flipTail (π : FinPerm 𝔸) (k c : 𝔸) :
    π • flipTail Fml k c = flipTail Fml (π k) (π c) := by
  have e1 : π • opA Fml (.inl SEOpD16.read) c = opA Fml (.inl SEOpD16.read) (π c) := smul_opA π _ _
  have e : π • Tree.bind (opA Fml (.inl SEOpD16.read) c) (flipEnd Fml k c) =
      Tree.bind (opA Fml (.inl SEOpD16.read) (π c)) (flipEnd Fml (π k) (π c)) :=
    (smul_bind_of π (d' := flipEnd Fml (π k) (π c)) (proof_smul_flipEnd π k c)).trans
      (congrArg (fun t => Tree.bind t (flipEnd Fml (π k) (π c))) e1)
  unfold flipTail
  rw [smul_seq, proof_smul_lockAt, e]

omit [Infinite 𝔸] in
theorem proof_smul_flipJoin (π : FinPerm 𝔸) (k c a b : 𝔸) :
    π • flipJoin Fml k c a b = flipJoin Fml (π k) (π c) (π a) (π b) := by
  unfold flipJoin
  rw [smul_seq, smul_seq, smul_joinOp, smul_joinOp, proof_smul_flipTail]

omit [Infinite 𝔸] in
theorem proof_smul_flipFork2 (htok : ∀ (π : FinPerm 𝔸) (k c : 𝔸), π • tok k c = tok (π k) (π c))
    (π : FinPerm 𝔸) (k c a : 𝔸) :
    π • flipFork2 Fml tok k c a = flipFork2 Fml tok (π k) (π c) (π a) :=
  smul_node_of π (.inr .fork) (Prod.ext (htok π k c) (htok π k c)) fun r => by
    cases r with
    | inl b => exact proof_smul_flipJoin π k c a b
    | inr u => exact proof_smul_child π k c (Val.num 1)

omit [Infinite 𝔸] in
theorem proof_smul_flipFork1 (htok : ∀ (π : FinPerm 𝔸) (k c : 𝔸), π • tok k c = tok (π k) (π c))
    (π : FinPerm 𝔸) (k c : 𝔸) :
    π • flipFork1 Fml tok k c = flipFork1 Fml tok (π k) (π c) :=
  smul_node_of π (.inr .fork) (Prod.ext (htok π k c) (htok π k c)) fun r => by
    cases r with
    | inl a => exact proof_smul_flipFork2 htok π k c a
    | inr u => exact proof_smul_child π k c (Val.num 0)

omit [Infinite 𝔸] in
theorem proof_smul_flipLock (htok : ∀ (π : FinPerm 𝔸) (k c : 𝔸), π • tok k c = tok (π k) (π c))
    (π : FinPerm 𝔸) (c : 𝔸) : π • flipLock Fml tok c = flipLock Fml tok (π c) := by
  have e : π • newlockAt Fml = newlockAt (𝔸 := 𝔸) Fml := smul_opA π _ _
  exact (smul_bind_of π (d' := fun k => flipFork1 Fml tok k (π c))
    fun k => proof_smul_flipFork1 htok π k c).trans
    (congrArg (fun t => Tree.bind t fun k => flipFork1 Fml tok k (π c)) e)

omit [Infinite 𝔸] in
theorem proof_flipEnd_funSupports {k c : 𝔸} {D : Finset 𝔸} (hk : k ∈ D) (hc : c ∈ D) :
    FunSupports (↑D : Set 𝔸) (flipEnd Fml k c) := fun π hπ r => by
  rw [proof_smul_flipEnd, hπ k hk, hπ c hc]

end Smul

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {s : Finset 𝔸}

theorem proof_bitAt_write {c : 𝔸} {v : Val 𝔸} (hv : v = Val.num 0 ∨ v = Val.num 1) (hc : c ∈ s) :
    Protocols.ATriple semR app s (bitAt Fam Fml c) (opA Fml (.inl SEOpD16.write) (c, v)) fun _ =>
      bitAt Fam Fml c := by
  have hw : supp (𝔸 := 𝔸) v ⊆ s := by
    rcases hv with rfl | rfl <;> rw [Val.supp_num] <;> exact Finset.empty_subset s
  refine Protocols.ATriple.of_forall fun V p ⟨b, _, hp⟩ => ⟨ptsTo Fam Fml c b, hp, ?_⟩
  exact (Protocols.ATriple.write hc hw).conseq subset_rfl (fun _ => subset_rfl) fun _ V p hp => ⟨v, hv, hp⟩

theorem proof_bitAt_read {c : 𝔸} {F : VAssn 𝔸 Fam Fml} (hF : F.Mono) (hc : c ∈ s) :
    Protocols.ATriple semR app s (vstar F (bitAt Fam Fml c)) (opA Fml (.inl SEOpD16.read) c) fun x V =>
      {p | (x = Val.num 0 ∨ x = Val.num 1) ∧ p ∈ vstar F (ptsTo Fam Fml c x) V} := by
  refine Protocols.ATriple.of_forall fun V p ⟨f, j, hj, hf, b, hb, hjb⟩ =>
    ⟨vstar F (ptsTo Fam Fml c b), ⟨f, j, hj, hf, hjb⟩, ?_⟩
  refine ((Protocols.ATriple.read hc).frame_left hF).conseq subset_rfl (fun _ => subset_rfl) ?_
  rintro x V p ⟨f, j, hj, hf, e, g, hjg, ⟨hx, rfl⟩, hg⟩
  have e' := join_func (join_comm (join_emp g)) hjg
  subst hx
  exact ⟨hb, f, j, hj, hf, by rw [← e']; exact hg⟩

namespace FlipSem

variable (S : FlipSem semR app)

theorem proof_childBody_triple {q : ℚ} {k c : 𝔸} {v : Val 𝔸} (hv : v = Val.num 0 ∨ v = Val.num 1)
    (hk : k ∈ s) (hc : c ∈ s) :
    Protocols.ATriple semR app s (atTok Fml q k (S.fam c)) (childBody Fml k c v) fun _ =>
      atTok Fml q k (S.fam c) := by
  have hvs : supp (𝔸 := 𝔸) v ⊆ s := by
    rcases hv with rfl | rfl <;> rw [Val.supp_num] <;> exact Finset.empty_subset s
  have hcv : supp (𝔸 := 𝔸) ((c, v) : 𝔸 × Val 𝔸) ⊆ s := by
    rw [supp_prod, supp_name]
    exact Finset.union_subset (Finset.singleton_subset_iff.2 hc) hvs
  have hkz : supp (𝔸 := 𝔸) ((k, Val.num 0) : 𝔸 × Val 𝔸) ⊆ s := by
    rw [supp_prod, supp_name, Val.supp_num, Finset.union_empty]
    exact Finset.singleton_subset_iff.2 hk
  have hu : Supports (↑s : Set 𝔸) (unlockAt Fml k) := supports_opA hkz
  have hw : Supports (↑s : Set 𝔸) (Tree.bind (opA Fml (.inl SEOpD16.write) (c, v)) fun _ =>
      unlockAt Fml k) := supports_seq (supports_opA hcv) hu
  refine Protocols.ATriple.seq hw ((S.lock c).lock_protocol S.mono hk) fun _ => ?_
  refine Protocols.ATriple.seq (M := fun _ => vstar (atTok Fml q k (S.fam c)) (bitAt Fam Fml c))
    (supports_mono Finset.subset_union_left hu) ?_ fun _ => ?_
  · exact (proof_bitAt_write hv (Finset.mem_union_left _ hc)).frame_left (atTok_mono _ _ _)
  · exact (S.lock c).unlock_excl S.mono (fun _ _ _ _ ha hb => proof_bitAt_excl ha hb)
      (Finset.mem_union_left _ (Finset.mem_union_left _ hk))

theorem proof_child_thread {k c : 𝔸} {v : Val 𝔸} (hv : v = Val.num 0 ∨ v = Val.num 1) (hk : k ∈ s)
    (hc : c ∈ s) : AThread semR app s (semR (S.tok k c)) (child Fml k c v) (S.tok k c) :=
  AThread.bind (fun π _ _ => smul_stopT π _)
    ((S.proof_childBody_triple (q := 1 / 2) hv hk hc).conseq subset_rfl (fun V => by rw [S.tok_sem])
      fun _ _ => subset_rfl)
    fun _ => AThread.stop fun V => by rw [S.tok_sem]

theorem proof_flipEnd_triple {k c : 𝔸} {r : Val 𝔸} (hk : k ∈ s) (hc : c ∈ s)
    (hr : supp (𝔸 := 𝔸) r ⊆ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml 1 k (S.fam c)) (ptsTo Fam Fml c r)) (flipEnd Fml k c r)
      fun x => vpure 𝔸 Fam Fml (x = r) := by
  have hks : supp (𝔸 := 𝔸) k ⊆ s := by
    rw [supp_name]
    exact Finset.singleton_subset_iff.2 hk
  have hcs : supp (𝔸 := 𝔸) c ⊆ s := by
    rw [supp_name]
    exact Finset.singleton_subset_iff.2 hc
  have h4 : Supports (↑s : Set 𝔸) (Tree.ret r : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸)) :=
    supports_ret_of hr
  have h3 : Supports (↑s : Set 𝔸) (Tree.bind (opA Fml (.inl SEOpD16.free) c) fun _ =>
      (Tree.ret r : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸))) :=
    supports_seq (supports_opA hcs) h4
  have h2 : Supports (↑s : Set 𝔸) (Tree.bind (opA Fml (.inl SEOpD16.free) k) fun _ =>
      Tree.bind (opA Fml (.inl SEOpD16.free) c) fun _ =>
        (Tree.ret r : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸))) :=
    supports_seq (supports_opA hks) h3
  refine Protocols.ATriple.seq (M := fun x => vstar (ptsTo Fam Fml k x) (ptsTo Fam Fml c r)) h2 ?_
    fun x => ?_
  · refine (((S.lock c).destroy_protocol S.mono hk).frame (ptsTo_mono c r)).conseq subset_rfl
      (fun _ => subset_rfl) ?_
    rintro x V p ⟨kd, f, hj, ⟨a, d, hj', ha, hd⟩, hf⟩
    rcases hd with ⟨-, hd⟩ | ⟨-, rfl⟩
    · obtain ⟨df, h1, -⟩ := join_assoc hj' hj
      obtain ⟨b, -, hd⟩ := hd
      exact (proof_ptsTo_excl hd hf h1).elim
    · have e := join_func (join_emp a) hj'
      rw [← e] at hj
      exact ⟨a, f, hj, ha, hf⟩
  · refine Protocols.ATriple.seq (M := fun _ => vstar (vpure 𝔸 Fam Fml True) (ptsTo Fam Fml c r))
      (supports_mono Finset.subset_union_left h3)
      ((Protocols.ATriple.free (Finset.mem_union_left _ hk)).frame (ptsTo_mono c r)) fun _ => ?_
    refine Protocols.ATriple.seq (M := fun _ => vpure 𝔸 Fam Fml True)
      (supports_mono (Finset.subset_union_left.trans Finset.subset_union_left) h4)
      ((Protocols.ATriple.free (Finset.mem_union_left _ (Finset.mem_union_left _ hc))).conseq subset_rfl
        (fun _ => vstar_pure_left) fun _ _ => subset_rfl) fun _ => ?_
    exact (Protocols.ATriple.ret (B := fun x => vpure 𝔸 Fam Fml (x = r))
      (hr.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans
        Finset.subset_union_left)))).conseq subset_rfl (fun V p hp => ⟨rfl, hp.2⟩)
      fun _ _ => subset_rfl

theorem proof_flipTail_triple {k c : 𝔸} (hk : k ∈ s) (hc : c ∈ s) :
    Protocols.ATriple semR app s (atTok Fml 1 k (S.fam c)) (flipTail Fml k c) fun r =>
      vpure 𝔸 Fam Fml (r = Val.num 0 ∨ r = Val.num 1) := by
  have hcs : supp (𝔸 := 𝔸) c ⊆ s := by
    rw [supp_name]
    exact Finset.singleton_subset_iff.2 hc
  have hR : Supports (↑s : Set 𝔸) (Tree.bind (opA Fml (.inl SEOpD16.read) c) (flipEnd Fml k c)) :=
    (Tree.supports_bind (s := (↑s : Set 𝔸)) (t := (↑s : Set 𝔸))
      (c := opA Fml (.inl SEOpD16.read) c) (d := flipEnd Fml k c) (supports_opA hcs)
      (proof_flipEnd_funSupports hk hc)).mono (Set.union_subset subset_rfl subset_rfl)
  refine Protocols.ATriple.seq hR ((S.lock c).lock_protocol S.mono hk) fun _ => ?_
  refine Protocols.ATriple.bind
    (proof_flipEnd_funSupports (Finset.mem_union_left _ hk) (Finset.mem_union_left _ hc))
    (proof_bitAt_read (atTok_mono _ _ _) (Finset.mem_union_left _ hc)) fun x =>
      Protocols.ATriple.of_pure fun hx => ?_
  refine (S.proof_flipEnd_triple (Finset.mem_union_left _ (Finset.mem_union_left _ hk))
    (Finset.mem_union_left _ (Finset.mem_union_left _ hc)) Finset.subset_union_right).conseq
    subset_rfl (fun _ => subset_rfl) fun r V p hp => ⟨?_, hp.2⟩
  rw [hp.1]
  exact hx

theorem proof_flipJoin_triple {k c a b : 𝔸} (hk : k ∈ s) (hc : c ∈ s) (ha : a ∈ s) (hb : b ∈ s) :
    Protocols.ATriple semR app s (vstar (hdlA Fam a (S.tok k c)) (hdlA Fam b (S.tok k c)))
      (flipJoin Fml k c a b) fun r => vpure 𝔸 Fam Fml (r = Val.num 0 ∨ r = Val.num 1) := by
  have hT : Supports (↑s : Set 𝔸) (flipTail Fml k c) := fun π hπ => by
    rw [proof_smul_flipTail, hπ k hk, hπ c hc]
  refine Protocols.ATriple.seq (supports_seq (supports_joinOp hb) hT)
    ((Protocols.ATriple.join S.mono ha).frame (hdlA_mono b _)) fun _ => ?_
  refine Protocols.ATriple.seq (supports_mono Finset.subset_union_left hT)
    ((Protocols.ATriple.join S.mono (Finset.mem_union_left _ hb)).frame_left (S.mono _)) fun _ => ?_
  refine (S.proof_flipTail_triple (Finset.mem_union_left _ (Finset.mem_union_left _ hk))
    (Finset.mem_union_left _ (Finset.mem_union_left _ hc))).conseq subset_rfl
    (fun V p hp => ?_) fun _ _ => subset_rfl
  obtain ⟨x, y, hj, hx, hy⟩ := hp
  rw [S.tok_sem] at hx hy
  have h := proof_atTok_join ⟨x, y, hj, hx, hy⟩
  rw [show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num] at h
  exact h

theorem proof_flipFork2_triple {k c a : 𝔸} (hk : k ∈ s) (hc : c ∈ s) (ha : a ∈ s) :
    Protocols.ATriple semR app s (vstar (semR (S.tok k c)) (hdlA Fam a (S.tok k c)))
      (flipFork2 Fml S.tok k c a) fun r => vpure 𝔸 Fam Fml (r = Val.num 0 ∨ r = Val.num 1) := by
  have hs : Supports (↑s : Set 𝔸) (flipFork2 Fml S.tok k c a) := fun π hπ => by
    rw [proof_smul_flipFork2 S.tok_smul, hπ k hk, hπ c hc, hπ a ha]
  refine Protocols.ATriple.fork hs (S.proof_tok_precise k c) (S.proof_child_thread (Or.inr rfl) hk hc) fun b => ?_
  exact S.proof_flipJoin_triple (Finset.mem_insert_of_mem hk) (Finset.mem_insert_of_mem hc)
    (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self b s)

theorem proof_flipFork1_triple {k c : 𝔸} (hk : k ∈ s) (hc : c ∈ s) :
    Protocols.ATriple semR app s (vstar (semR (S.tok k c)) (semR (S.tok k c)))
      (flipFork1 Fml S.tok k c) fun r => vpure 𝔸 Fam Fml (r = Val.num 0 ∨ r = Val.num 1) := by
  have hs : Supports (↑s : Set 𝔸) (flipFork1 Fml S.tok k c) := fun π hπ => by
    rw [proof_smul_flipFork1 S.tok_smul, hπ k hk, hπ c hc]
  refine Protocols.ATriple.fork hs (S.proof_tok_precise k c) (S.proof_child_thread (Or.inl rfl) hk hc) fun a => ?_
  exact S.proof_flipFork2_triple (Finset.mem_insert_of_mem hk) (Finset.mem_insert_of_mem hc)
    (Finset.mem_insert_self a s)

theorem proof_flipLock_triple {c : 𝔸} (hc : c ∈ s) :
    Protocols.ATriple semR app s (bitAt Fam Fml c) (flipLock Fml S.tok c) fun r =>
      vpure 𝔸 Fam Fml (r = Val.num 0 ∨ r = Val.num 1) := by
  refine Protocols.ATriple.bind ?_ ((S.lock c).newlock_protocol S.mono (S.proof_fam_precise c)) fun k => ?_
  · intro π hπ k
    show π • flipFork1 Fml S.tok k c = flipFork1 Fml S.tok (π k) c
    rw [proof_smul_flipFork1 S.tok_smul, hπ c hc]
  · have e : supp (𝔸 := 𝔸) k = {(k : 𝔸)} := supp_name (k : 𝔸)
    have hk : (k : 𝔸) ∈ s ∪ supp (𝔸 := 𝔸) k := Finset.mem_union_right _ (by
      rw [e]
      exact Finset.mem_singleton_self _)
    refine (S.proof_flipFork1_triple hk (Finset.mem_union_left _ hc)).conseq subset_rfl
      (fun V p hp => ?_) fun _ _ => subset_rfl
    have h : p ∈ atTok Fml (1 / 2 + 1 / 2) k (S.fam c) V := by
      rw [show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]
      exact hp
    obtain ⟨x, y, hj, hx, hy⟩ := proof_atTok_split (by norm_num) (by norm_num) h
    exact ⟨x, y, hj, by rw [S.tok_sem]; exact hx, by rw [S.tok_sem]; exact hy⟩

theorem proof_flipAt_triple :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True) (flipAt Fml S.tok) fun r =>
      vpure 𝔸 Fam Fml (r = Val.num 0 ∨ r = Val.num 1) := by
  refine Protocols.ATriple.bind (M := fun c => bitAt Fam Fml c) ?_
    ((Protocols.ATriple.alloc (by rw [Val.supp_num]; exact Finset.empty_subset s)).conseq subset_rfl
      (fun _ => subset_rfl) fun c V p hp => ⟨Val.num 0, Or.inl rfl, hp⟩) fun c => ?_
  · intro π _ c
    exact proof_smul_flipLock S.tok_smul π c
  · have hc : (c : 𝔸) ∈ supp (𝔸 := 𝔸) (c : 𝔸) := by
      rw [supp_name]
      exact Finset.mem_singleton_self _
    exact S.proof_flipLock_triple (Finset.mem_union_right _ hc)

end FlipSem

end Atomic

end RAV

end SSA
