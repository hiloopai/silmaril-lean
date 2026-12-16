module

public import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.Msg.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Msg.lean
   Revision a2ebf544f396e3308a97fe978015623e04822480. See docs/ssa/ssa-v2/krishnaswami-message.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

namespace MsgSem

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} (S : MsgSem semR app)

include S in
theorem proof_fam_precise (x : 𝔸) (u : Val 𝔸) : RPrecise semR (app (S.fam x) u) :=
  fun V z p p' hp hp' hs hs' => by
    by_cases h1 : u = Val.num 1
    · subst h1
      rw [S.full x V] at hp hp'
      exact ptsTo_precise hp hp' hs hs'
    · rw [S.other x u h1 V] at hp hp'
      exact (Set.mem_singleton_iff.1 hp).trans (Set.mem_singleton_iff.1 hp').symm

include S in
theorem proof_pre_precise (x y : 𝔸) : RPrecise semR (S.pre x y) := fun V z p p' hp hp' hs hs' => by
  rw [S.pre_sem] at hp hp'
  exact vstar_precise (fun _ _ ha ha' h h' => ptsTo_precise ha ha' h h')
    (fun _ _ hb hb' h h' => atTok_precise hb hb' h h') hp hp' hs hs'

end MsgSem

section Smul

variable {pre tok : 𝔸 → 𝔸 → Fml}

omit [Infinite 𝔸] in
theorem proof_smul_recvBody (π : FinPerm 𝔸) (y : 𝔸) (u : PUnit.{1}) :
    π • recvBody Fml y u = recvBody Fml (π y) (π • u) := by
  have e : π • opA Fml (.inr .cas) (y, Val.num 1, Val.num 2) =
      opA Fml (.inr .cas) (π y, Val.num 1, Val.num 2) := smul_opA π _ _
  show π • Tree.bind (opA Fml (.inr .cas) (y, Val.num 1, Val.num 2)) (casCont 𝔸 Fml) =
    Tree.bind (opA Fml (.inr .cas) (π y, Val.num 1, Val.num 2)) (casCont 𝔸 Fml)
  exact (smul_bind_of π (d' := casCont 𝔸 Fml)
    (casCont_funSupports (∅ : Set 𝔸) π fun _ h => h.elim)).trans
    (congrArg (fun t => Tree.bind t (casCont 𝔸 Fml)) e)

omit [Infinite 𝔸] in
theorem proof_recvBody_funSupports {y : 𝔸} {D : Finset 𝔸} (hy : y ∈ D) :
    FunSupports (↑D : Set 𝔸) (recvBody Fml y) := fun π hπ u => by
  rw [proof_smul_recvBody, hπ y hy]

omit [Infinite 𝔸] in
theorem proof_smul_recv (π : FinPerm 𝔸) (y : 𝔸) : π • recv Fml y = recv Fml (π y) :=
  Tree.smul_dagger π (c' := recvBody Fml (π y)) (proof_smul_recvBody π y) PUnit.unit

omit [Infinite 𝔸] in
theorem proof_smul_msgEnd (π : FinPerm 𝔸) (y : 𝔸) (r : Val 𝔸) :
    π • msgEnd Fml y r = msgEnd Fml (π y) (π • r) := by
  have e1 : π • opA Fml (.inr .unshare) y = opA Fml (.inr .unshare) (π y) := smul_opA π _ _
  have e2 : π • opA Fml (.inl SEOpD16.free) y = opA Fml (.inl SEOpD16.free) (π y) := smul_opA π _ _
  unfold msgEnd
  rw [smul_seq, smul_seq, e1, e2, Tree.smul_ret]

omit [Infinite 𝔸] in
theorem proof_smul_msgJoin (π : FinPerm 𝔸) (y a : 𝔸) (r : Val 𝔸) :
    π • msgJoin Fml y a r = msgJoin Fml (π y) (π a) (π • r) := by
  unfold msgJoin
  rw [smul_seq, smul_joinOp, proof_smul_msgEnd]

omit [Infinite 𝔸] in
theorem proof_msgJoin_funSupports {y a : 𝔸} {D : Finset 𝔸} (hy : y ∈ D) (ha : a ∈ D) :
    FunSupports (↑D : Set 𝔸) (msgJoin Fml y a) := fun π hπ r => by
  rw [proof_smul_msgJoin, hπ y hy, hπ a ha]

omit [Infinite 𝔸] in
theorem proof_smul_msgTail (π : FinPerm 𝔸) (x y a : 𝔸) :
    π • msgTail Fml x y a = msgTail Fml (π x) (π y) (π a) := by
  have e1 : π • opA Fml (.inl SEOpD16.read) x = opA Fml (.inl SEOpD16.read) (π x) := smul_opA π _ _
  have e : π • Tree.bind (opA Fml (.inl SEOpD16.read) x) (msgJoin Fml y a) =
      Tree.bind (opA Fml (.inl SEOpD16.read) (π x)) (msgJoin Fml (π y) (π a)) :=
    (smul_bind_of π (d' := msgJoin Fml (π y) (π a)) (proof_smul_msgJoin π y a)).trans
      (congrArg (fun t => Tree.bind t (msgJoin Fml (π y) (π a))) e1)
  unfold msgTail
  rw [smul_seq, proof_smul_recv, e]

omit [Infinite 𝔸] in
theorem proof_smul_msgChild (π : FinPerm 𝔸) (x y : 𝔸) :
    π • msgChild Fml x y = msgChild Fml (π x) (π y) := by
  have e1 : π • opA Fml (.inl SEOpD16.write) (x, Val.num 37) =
      opA Fml (.inl SEOpD16.write) (π x, Val.num 37) := smul_opA π _ _
  have e2 : π • opA Fml (.inr .xchg) (y, Val.num 1) = opA Fml (.inr .xchg) (π y, Val.num 1) :=
    smul_opA π _ _
  unfold msgChild
  rw [smul_seq, smul_seq, e1, e2, smul_stopT]

omit [Infinite 𝔸] in
theorem proof_smul_msgFork (hpre : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • pre x y = pre (π x) (π y))
    (htok : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • tok x y = tok (π x) (π y))
    (π : FinPerm 𝔸) (x y : 𝔸) :
    π • msgFork Fml pre tok x y = msgFork Fml pre tok (π x) (π y) :=
  smul_node_of π (.inr .fork) (Prod.ext (hpre π x y) (htok π x y)) fun r => by
    cases r with
    | inl a => exact proof_smul_msgTail π x y a
    | inr u => exact proof_smul_msgChild π x y

omit [Infinite 𝔸] in
theorem proof_smul_msgAt (hpre : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • pre x y = pre (π x) (π y))
    (htok : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • tok x y = tok (π x) (π y))
    (π : FinPerm 𝔸) (x : 𝔸) : π • msgAt Fml pre tok x = msgAt Fml pre tok (π x) := by
  have e : π • opA Fml (.inr .allocAt) (Val.num 0) = opA (𝔸 := 𝔸) Fml (.inr .allocAt) (Val.num 0) :=
    smul_opA π _ _
  exact (smul_bind_of π (d' := fun y => msgFork Fml pre tok (π x) y)
    fun y => proof_smul_msgFork hpre htok π x y).trans
    (congrArg (fun t => Tree.bind t fun y => msgFork Fml pre tok (π x) y) e)

end Smul

namespace MsgSem

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {s : Finset 𝔸}
  (S : MsgSem semR app)

include S

theorem proof_send_triple {q : ℚ} {x y : 𝔸} (hy : y ∈ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml q y (S.fam x)) (ptsTo Fam Fml x (Val.num 37)))
      (opA Fml (.inr .xchg) (y, Val.num 1)) fun _ => atTok Fml q y (S.fam x) := by
  refine (Protocols.ATriple.xchg (R := fun _ => vpure 𝔸 Fam Fml True) S.mono (ptsTo_mono x _)
    (fun _ => vpure_mono True) (fun v V p hp => ?_) hy
    (by rw [Val.supp_num]; exact Finset.empty_subset s)).conseq subset_rfl
    (fun _ => subset_rfl) fun _ _ => vstar_pure_right
  obtain ⟨j, pq, hj, hjP, hpq⟩ := hp
  by_cases h1 : v = Val.num 1
  · subst h1
    rw [S.full x V] at hpq
    exact (ptsTo_excl hjP hpq hj).elim
  · rw [S.other x v h1 V] at hpq
    obtain rfl : pq = emp := hpq
    exact ⟨j, emp, hj, by rw [S.full x V]; exact hjP, trivial, rfl⟩

theorem proof_recv_triple {q : ℚ} {x y : 𝔸} (hy : y ∈ s) :
    Protocols.ATriple semR app s (atTok Fml q y (S.fam x)) (recv Fml y) fun _ =>
      vstar (atTok Fml q y (S.fam x)) (ptsTo Fam Fml x (Val.num 37)) := by
  have h21 : (Val.num 2 : Val 𝔸) ≠ Val.num 1 := fun h => absurd (Val.num.inj h) (by decide)
  have hbody : ∀ u : PUnit.{1}, Protocols.ATriple semR app (s ∪ supp u) (atTok Fml q y (S.fam x))
      (recvBody Fml y u)
      (Sum.elim (fun _ => vstar (atTok Fml q y (S.fam x)) (ptsTo Fam Fml x (Val.num 37)))
        fun _ => atTok Fml q y (S.fam x)) := by
    intro u
    have hy' : y ∈ s ∪ supp (𝔸 := 𝔸) u := Finset.mem_union_left _ hy
    refine Protocols.ATriple.bind (M := fun b => vstar (atTok Fml q y (S.fam x)) fun V =>
        {p | (∃ v, b = Sum.inl v ∧ v ≠ Val.num 1 ∧ True ∧ p ∈ vpure 𝔸 Fam Fml True V) ∨
          (b = Sum.inr PUnit.unit ∧ p ∈ ptsTo Fam Fml x (Val.num 37) V)})
      (casCont_funSupports _) ?_ ?_
    · refine (Protocols.ATriple.cas (P := vpure 𝔸 Fam Fml True) (R := ptsTo Fam Fml x (Val.num 37))
        (φ := fun _ => True) S.mono (vpure_mono True) (ptsTo_mono x _) (fun V p hp => ?_)
        (fun _ _ => trivial) hy'
        (by rw [Val.supp_num]; exact Finset.empty_subset _)
        (by rw [Val.supp_num]; exact Finset.empty_subset _)).conseq
        subset_rfl (fun V p hp => vstar_emp hp) fun _ _ => subset_rfl
      obtain ⟨e, pq, hj, ⟨-, rfl⟩, hpq⟩ := hp
      have hemp : (emp : APart 𝔸 Fam Fml) ∈ semR (app (S.fam x) (Val.num 2)) V := by
        rw [S.other x _ h21 V]
        rfl
      rw [S.full x V] at hpq
      exact ⟨emp, pq, hj, hemp, hpq⟩
    · intro b
      cases b with
      | inl v =>
        refine (Protocols.ATriple.ret_of_supports (B := Sum.elim
          (fun _ => vstar (atTok Fml q y (S.fam x)) (ptsTo Fam Fml x (Val.num 37)))
          fun _ => atTok Fml q y (S.fam x)) (x := Sum.inr PUnit.unit)
          fun π _ => Tree.smul_ret π _).conseq subset_rfl (fun V p hp => ?_) fun _ _ => subset_rfl
        obtain ⟨a, e, hj, ha, he⟩ := hp
        rcases he with ⟨_, -, -, -, -, rfl⟩ | ⟨h, -⟩
        · obtain rfl := join_func hj (join_emp a)
          exact ha
        · cases h
      | inr w =>
        refine (Protocols.ATriple.ret_of_supports (B := Sum.elim
          (fun _ => vstar (atTok Fml q y (S.fam x)) (ptsTo Fam Fml x (Val.num 37)))
          fun _ => atTok Fml q y (S.fam x)) (x := Sum.inl PUnit.unit)
          fun π _ => Tree.smul_ret π _).conseq subset_rfl (fun V p hp => ?_) fun _ _ => subset_rfl
        obtain ⟨a, e, hj, ha, he⟩ := hp
        rcases he with ⟨_, h, -⟩ | ⟨-, he⟩
        · cases h
        · exact ⟨a, e, hj, ha, he⟩
  exact (Protocols.ATriple.dagger (proof_recvBody_funSupports hy) hbody PUnit.unit).conseq
    (Finset.union_subset subset_rfl (supp_subset fun _ _ => rfl)) (fun _ => subset_rfl)
    fun _ _ => subset_rfl

theorem proof_msgChild_thread {x y : 𝔸} (hx : x ∈ s) (hy : y ∈ s) :
    AThread semR app s (semR (S.pre x y)) (msgChild Fml x y) (S.tok x y) := by
  have h37 : supp (𝔸 := 𝔸) (Val.num 37 : Val 𝔸) ⊆ s := by
    rw [Val.supp_num]
    exact Finset.empty_subset s
  have hy1 : supp (𝔸 := 𝔸) ((y, Val.num 1) : 𝔸 × Val 𝔸) ⊆ s := by
    rw [supp_prod, supp_name, Val.supp_num, Finset.union_empty]
    exact Finset.singleton_subset_iff.2 hy
  have hstop : Supports (↑s : Set 𝔸) (stopT 𝔸 Fml (Val 𝔸)) := fun π _ => smul_stopT π _
  refine AThread.bind
    (M := fun _ => vstar (atTok Fml (1 / 2) y (S.fam x)) (ptsTo Fam Fml x (Val.num 37)))
    (fun π hπ _ => supports_seq (supports_opA hy1) hstop π hπ) ?_ fun _ => ?_
  · exact ((Protocols.ATriple.write hx h37).frame (atTok_mono _ _ _)).conseq subset_rfl
      (fun V p hp => by rw [S.pre_sem] at hp; exact hp) fun _ _ => vstar_comm
  · exact AThread.bind (M := fun _ => atTok Fml (1 / 2) y (S.fam x))
      (fun π _ _ => smul_stopT π _) (S.proof_send_triple (Finset.mem_union_left _ hy))
      fun _ => AThread.stop fun V => by rw [S.tok_sem]

theorem proof_msgEnd_triple {x y : 𝔸} {r : Val 𝔸} (hy : y ∈ s) (hr : supp (𝔸 := 𝔸) r ⊆ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml 1 y (S.fam x)) (ptsTo Fam Fml x (Val.num 37)))
      (msgEnd Fml y r) fun r' V => {p | r' = r ∧ p ∈ ptsTo Fam Fml x (Val.num 37) V} := by
  have hys : supp (𝔸 := 𝔸) y ⊆ s := by
    rw [supp_name]
    exact Finset.singleton_subset_iff.2 hy
  have h3 : Supports (↑s : Set 𝔸) (Tree.ret r : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸)) :=
    supports_ret_of hr
  have h2 : Supports (↑s : Set 𝔸) (Tree.bind (opA Fml (.inl SEOpD16.free) y) fun _ =>
      (Tree.ret r : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸))) :=
    supports_seq (supports_opA hys) h3
  refine Protocols.ATriple.seq
    (M := fun v => vstar (ptsTo Fam Fml y v) (ptsTo Fam Fml x (Val.num 37))) h2 ?_ fun v => ?_
  · refine ((Protocols.ATriple.unshare S.mono hy).frame (ptsTo_mono x _)).conseq subset_rfl
      (fun _ => subset_rfl) ?_
    rintro v V p ⟨kd, f, hj, ⟨a, d, hj', ha, hd⟩, hf⟩
    by_cases h1 : v = Val.num 1
    · subst h1
      rw [S.full x V] at hd
      obtain ⟨df, hdf, -⟩ := join_assoc hj' hj
      exact (ptsTo_excl hd hf hdf).elim
    · rw [S.other x v h1 V] at hd
      obtain rfl : d = emp := hd
      have e := join_func (join_emp a) hj'
      rw [← e] at hj
      exact ⟨a, f, hj, ha, hf⟩
  · refine Protocols.ATriple.seq
      (M := fun _ => vstar (vpure 𝔸 Fam Fml True) (ptsTo Fam Fml x (Val.num 37)))
      (supports_mono Finset.subset_union_left h3)
      ((Protocols.ATriple.free (Finset.mem_union_left _ hy)).frame (ptsTo_mono x _)) fun _ => ?_
    exact (Protocols.ATriple.ret (B := fun r' V => {p | r' = r ∧ p ∈ ptsTo Fam Fml x (Val.num 37) V})
      (hr.trans (Finset.subset_union_left.trans Finset.subset_union_left))).conseq subset_rfl
      (fun V p hp => ⟨rfl, vstar_pure_left hp⟩) fun _ _ => subset_rfl

theorem proof_msgJoin_triple {x y a : 𝔸} {r : Val 𝔸} (hy : y ∈ s) (ha : a ∈ s)
    (hr : supp (𝔸 := 𝔸) r ⊆ s) :
    Protocols.ATriple semR app s
      (vstar (vstar (atTok Fml (1 / 2) y (S.fam x)) (hdlA Fam a (S.tok x y)))
        (ptsTo Fam Fml x (Val.num 37)))
      (msgJoin Fml y a r) fun r' V => {p | r' = r ∧ p ∈ ptsTo Fam Fml x (Val.num 37) V} := by
  have hE : Supports (↑s : Set 𝔸) (msgEnd Fml y r) := fun π hπ => by
    rw [proof_smul_msgEnd, hπ y hy, smul_eq_of_fixes_supp fun b hb => hπ b (hr hb)]
  refine Protocols.ATriple.seq
    (M := fun _ => vstar (atTok Fml 1 y (S.fam x)) (ptsTo Fam Fml x (Val.num 37))) hE ?_
    fun _ => S.proof_msgEnd_triple (Finset.mem_union_left _ hy) (hr.trans Finset.subset_union_left)
  refine (((Protocols.ATriple.join S.mono ha).frame_left (atTok_mono _ _ _)).frame
    (ptsTo_mono x _)).conseq subset_rfl (fun _ => subset_rfl) ?_
  rintro _ V p ⟨t, f, hj, ⟨b, c, hj', hb, hc⟩, hf⟩
  rw [S.tok_sem] at hc
  have h := atTok_join ⟨b, c, hj', hb, hc⟩
  rw [show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num] at h
  exact ⟨t, f, hj, h, hf⟩

theorem proof_msgTail_triple {x y a : 𝔸} (hx : x ∈ s) (hy : y ∈ s) (ha : a ∈ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml (1 / 2) y (S.fam x)) (hdlA Fam a (S.tok x y)))
      (msgTail Fml x y a) fun r V =>
        {p | r = Val.num 37 ∧ p ∈ ptsTo Fam Fml x (Val.num 37) V} := by
  have hxs : supp (𝔸 := 𝔸) x ⊆ s := by
    rw [supp_name]
    exact Finset.singleton_subset_iff.2 hx
  have hR : Supports (↑s : Set 𝔸)
      (Tree.bind (opA Fml (.inl SEOpD16.read) x) (msgJoin Fml y a)) :=
    (Tree.supports_bind (s := (↑s : Set 𝔸)) (t := (↑s : Set 𝔸))
      (c := opA Fml (.inl SEOpD16.read) x) (d := msgJoin Fml y a) (supports_opA hxs)
      (proof_msgJoin_funSupports hy ha)).mono (Set.union_subset subset_rfl subset_rfl)
  refine Protocols.ATriple.seq
    (M := fun _ => vstar (vstar (atTok Fml (1 / 2) y (S.fam x)) (hdlA Fam a (S.tok x y)))
      (ptsTo Fam Fml x (Val.num 37))) hR ?_ fun _ => ?_
  · exact ((S.proof_recv_triple hy).frame (hdlA_mono a _)).conseq subset_rfl (fun _ => subset_rfl)
      fun _ _ => vstar_right_comm
  · refine Protocols.ATriple.bind
      (proof_msgJoin_funSupports (Finset.mem_union_left _ hy) (Finset.mem_union_left _ ha))
      (ptsTo_read (vstar_mono (atTok_mono _ _ _) (hdlA_mono a _)) (Finset.mem_union_left _ hx))
      fun r => Protocols.ATriple.of_pure fun hr => ?_
    exact (S.proof_msgJoin_triple (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
      (Finset.mem_union_left _ (Finset.mem_union_left _ ha)) Finset.subset_union_right).conseq
      subset_rfl (fun _ => subset_rfl) fun r' V p hp => ⟨hp.1.trans hr, hp.2⟩

theorem proof_msgFork_triple {x y : 𝔸} (hx : x ∈ s) (hy : y ∈ s) :
    Protocols.ATriple semR app s (vstar (ptsTo Fam Fml x (Val.num 0)) (atTok Fml 1 y (S.fam x)))
      (msgFork Fml S.pre S.tok x y) fun r V =>
        {p | r = Val.num 37 ∧ p ∈ ptsTo Fam Fml x (Val.num 37) V} := by
  have hs : Supports (↑s : Set 𝔸) (msgFork Fml S.pre S.tok x y) := fun π hπ => by
    rw [proof_smul_msgFork S.pre_smul S.tok_smul, hπ x hx, hπ y hy]
  refine (Protocols.ATriple.fork (F := atTok Fml (1 / 2) y (S.fam x)) hs (S.proof_pre_precise x y)
    (S.proof_msgChild_thread hx hy) fun a => ?_).conseq subset_rfl (fun V p hp => ?_)
    fun _ _ => subset_rfl
  · exact S.proof_msgTail_triple (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)
      (Finset.mem_insert_self a s)
  · obtain ⟨a, t, hj, ha, ht⟩ := hp
    have h : t ∈ atTok Fml (1 / 2 + 1 / 2) y (S.fam x) V := by
      rw [show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]
      exact ht
    obtain ⟨t₁, t₂, hj', h₁, h₂⟩ := atTok_split (by norm_num) (by norm_num) h
    obtain ⟨at₁, h3, h4⟩ := join_assoc' hj hj'
    exact ⟨at₁, t₂, h4, by rw [S.pre_sem]; exact ⟨a, t₁, h3, ha, h₁⟩, h₂⟩

theorem proof_msgAt_triple {x : 𝔸} (hx : x ∈ s) :
    Protocols.ATriple semR app s (ptsTo Fam Fml x (Val.num 0)) (msgAt Fml S.pre S.tok x) fun r V =>
      {p | r = Val.num 37 ∧ p ∈ ptsTo Fam Fml x (Val.num 37) V} := by
  have h01 : (Val.num 0 : Val 𝔸) ≠ Val.num 1 := fun h => absurd (Val.num.inj h) (by decide)
  refine Protocols.ATriple.bind
    (M := fun y => vstar (ptsTo Fam Fml x (Val.num 0)) (atTok Fml 1 y (S.fam x))) ?_ ?_
    fun y => ?_
  · intro π hπ y
    show π • msgFork Fml S.pre S.tok x y = msgFork Fml S.pre S.tok x (π y)
    rw [proof_smul_msgFork S.pre_smul S.tok_smul, hπ x hx]
  · refine ((Protocols.ATriple.allocAt S.mono (S.proof_fam_precise x)
      (by rw [Val.supp_num]; exact Finset.empty_subset s)).frame_left (ptsTo_mono x _)).conseq
      subset_rfl (fun V p hp => ?_) fun _ _ => subset_rfl
    exact ⟨p, emp, join_emp p, hp, by rw [S.other x _ h01 V]; rfl⟩
  · have e : supp (𝔸 := 𝔸) y = {(y : 𝔸)} := supp_name (y : 𝔸)
    have hy : (y : 𝔸) ∈ s ∪ supp (𝔸 := 𝔸) y := Finset.mem_union_right _ (by
      rw [e]
      exact Finset.mem_singleton_self _)
    exact S.proof_msgFork_triple (Finset.mem_union_left _ hx) hy

theorem proof_msgPass_triple :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True) (msgPass Fml S.pre S.tok) fun r V =>
      {p | r = Val.num 37 ∧ ∃ x, p ∈ ptsTo Fam Fml x (Val.num 37) V} := by
  refine Protocols.ATriple.bind (M := fun x => ptsTo Fam Fml x (Val.num 0)) ?_
    (Protocols.ATriple.alloc (by rw [Val.supp_num]; exact Finset.empty_subset s)) fun x => ?_
  · intro π _ x
    exact proof_smul_msgAt S.pre_smul S.tok_smul π x
  · have hx : (x : 𝔸) ∈ supp (𝔸 := 𝔸) (x : 𝔸) := by
      rw [supp_name]
      exact Finset.mem_singleton_self _
    exact (S.proof_msgAt_triple (Finset.mem_union_right _ hx)).conseq subset_rfl
      (fun _ => subset_rfl) fun r V p hp => ⟨hp.1, x, hp.2⟩

end MsgSem

end Atomic

end RAV

end SSA
