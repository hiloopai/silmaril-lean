module

public import Silmaril.SSA.CASCounterPair.Defs

/-! Split the counter token, transfer one half at fork and reassemble at join. -/

public section
namespace SSA.CASCounterPair.Proofs

open Nom RAV
open Atomic hiding IFml IFam isem iapp isem_mono
open CASUse
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {s : Finset A} {l a : A}

omit [Infinite A] in
private theorem perm_collect (π : FinPerm A) (a : A) (x : Val A) :
    π • collect a x = collect (π a) (π • x) := by
  unfold collect
  rw [smul_seq, smul_joinOp, Tree.smul_ret]

omit [Infinite A] in
theorem perm_contend (π : FinPerm A) (l : A) : π • contend l = contend (π l) := by
  refine smul_node_of π (.inr .fork) rfl ?_
  rintro (a | u)
  · exact (smul_bind_of π (perm_collect π a)).trans
      (congrArg (fun p => Tree.bind p (collect (π a))) (smul_incr π l))
  · change π • Tree.bind _ (fun _ => stopT A (IFml A) (Val A)) = _
    rw [smul_seq, smul_incr, smul_stopT]
    rfl

omit [Infinite A] in
theorem closed : Supports (↑(∅ : Finset A) : Set A) (program A) := by
  apply Tree.forget_supports
  intro π _
  exact (smul_bind_of π (perm_contend π)).trans
    (congrArg (fun p => Tree.bind p contend) (smul_opA π _ _))

private theorem use_half (hl : l ∈ s) :
    Protocols.ATriple isem iapp s (isem (half l)) (incr (IFml A) l)
      (fun _ => isem (half l)) :=
  (counterFam.incr isem_mono (q := 1 / 2) hl).conseq subset_rfl
    (fun _ _ hp => vstar_emp hp) (fun _ _ _ hp => hp.2)

private theorem parent (hl : l ∈ s) (ha : a ∈ s) :
    Protocols.ATriple isem iapp s (vstar (isem (half l)) (hdlA (IFam A) a (half l)))
      (Tree.bind (incr (IFml A) l) (collect a)) (fun _ => atTok (IFml A) 1 l .counter) := by
  refine Protocols.ATriple.bind ?_ ((use_half hl).frame (hdlA_mono a _)) fun x => ?_
  · intro π fix y
    rw [perm_collect, fix a ha]
  · have joined := (Protocols.ATriple.join (app := iapp) (Qf := half l) isem_mono
        (Finset.mem_union_left (supp x) ha)).frame_left (isem_mono (half l))
    refine Protocols.ATriple.seq (supports_ret_of Finset.subset_union_right) joined fun _ => ?_
    refine (Protocols.ATriple.ret (Finset.subset_union_right.trans Finset.subset_union_left)).conseq
      subset_rfl ?_ (fun _ _ => subset_rfl)
    intro V p hp
    have parts : p ∈ atTok (IFml A) (1 / 2 + 1 / 2) l IFam.counter V := atTok_join hp
    rwa [show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num] at parts

theorem shared (hl : l ∈ s) :
    Protocols.ATriple isem iapp s (atTok (IFml A) 1 l IFam.counter) (contend l)
      (fun _ => atTok (IFml A) 1 l IFam.counter) := by
  have hs : Supports (↑s : Set A) (contend l) := fun π fix => by rw [perm_contend, fix l hl]
  have child : AThread isem iapp s (isem (half l))
      (Tree.bind (incr (IFml A) l) fun _ => stopT A (IFml A) (Val A)) (half l) :=
    AThread.bind (fun π _ _ => smul_stopT π _) (use_half hl)
      (fun _ => AThread.stop (fun _ => subset_rfl))
  have both := Protocols.ATriple.fork hs
    (show RPrecise isem (half l) from fun _ _ _ _ => atTok_precise) child
    (fun a => parent (Finset.mem_insert_of_mem hl) (Finset.mem_insert_self a s))
  refine both.conseq subset_rfl ?_ (fun _ _ => subset_rfl)
  intro V p hp
  have parts : p ∈ atTok (IFml A) (1 / 2 + 1 / 2) l IFam.counter V := by
    rwa [show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]
  exact atTok_split (by norm_num) (by norm_num) parts

theorem triple :
    Protocols.ATriple isem iapp ∅ (vpure A (IFam A) (IFml A) True) (client A)
      (fun _ V => {p | ∃ l, p ∈ atTok (IFml A) 1 l IFam.counter V}) := by
  have alloc := Protocols.ATriple.allocAt (s := ∅) (w := (Val.num 0 : Val A))
    isem_mono counter_precise (by rw [Val.supp_num])
  refine Protocols.ATriple.bind (M := fun l => atTok (IFml A) 1 l IFam.counter)
    (fun π _ l => perm_contend π l)
    (alloc.conseq subset_rfl (fun _ _ hp => hp.2) (fun _ _ => subset_rfl)) fun l => ?_
  have hl : (l : A) ∈ ∅ ∪ supp (𝔸 := A) (l : A) := by rw [supp_name]; simp
  exact (shared hl).conseq subset_rfl (fun _ => subset_rfl) (fun _ _ _ hp => ⟨l, hp⟩)

end SSA.CASCounterPair.Proofs
