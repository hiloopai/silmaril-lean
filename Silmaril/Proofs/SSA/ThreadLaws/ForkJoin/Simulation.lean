module

public import Silmaril.Proofs.SSA.ThreadLaws.ForkJoin.Ahead
public import Silmaril.Proofs.SSA.ThreadLaws.ForkJoin.Middle

/-! Neel Krishnaswami, *SSA v2*, `lean/SSA/Thread/PoolLawForkJoin.lean` at
`d313f96b7fd926454ca15d676f23000fc438d9ce`. Adapted to the pinned pool semantics.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

/-!
# `fork-join` (equations.md 4.12; theorems.md (L2))

`fork[P, Q] c (a. join a; r) ≃ c ; r`, at each part with which both are safe, for a thread that does not
stop, and for a body `c` in which no child of a `fork` returns (`Tree.ChildStops`).  The tree of a
region has that; the trees of the two sides are not the same for a tree that has not, since `;`
goes into both branches of a `fork`.

From left to right the left forks `a`, which is no step of the right.  Then the child `a` of the left
and the thread of the right take the same steps (`FJMid.step_child`), and so do the threads that
the body forks, until `a` stops; the left is then behind by the `join` of `a` (`ahead_isim_join`).  The
body does not stop the thread: the right is safe.

From right to left the right forks first, with a name that the left may know (`of_sreach_le`).
Then the thread of the left and the child of the right take the same steps (`FJMid.step_body`);
when the body has returned, the child stops, the parent joins it, and the pools are the same.

* `Step.stop_inv`: the step of a thread at `stop` that the table has running.
* `FJMid.move_down`, `FJMid.move_up`: a move beside one pool is the move beside the other.
* `FJMid.stop_join_eq`, `FJMid.finish`: after the body, the child stops and the parent joins it.
* `FJRel`, `fj_isim`, `fork_join`: **what `fork c (a. join a; r)` shows, `c ; r` shows.**
* `of_sreach_le`: a pool that comes by steps to a pool above another, knowing more, is
  above it.
* `JFRel`, `jf_isim`, `join_fork`: **what `c ; r` shows, `fork c (a. join a; r)` shows.**
-/

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

local macro "not_at " ht:ident hs:ident : tactic =>
  `(tactic| first
    | exact (Tree.ret_ne_node _ _ _
        (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1).elim
    | cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The step of a thread at `stop` that the table has running, with its run token. -/
private theorem Step.stop_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Q : Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (hth : σ.th.val s = some (Q, .running)) (htk : σ.tok.val s = some Q) :
    B = ∅ ∧ N = ∅ ∧ p ∈ sem Q ∧
      σ₁ = ((σ.withTbl (σ.toTbl.thIns s (Q, .stopped p))).dropThr s).dropTok s := by
  cases h with
  | @stop κ₁ p₁ Q₁ ht htok hth₁ hpQ =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    obtain rfl : Q₁ = Q := Option.some.inj (htok.symm.trans htk)
    exact ⟨rfl, rfl, hpQ, rfl⟩
  | stopRest ht _ _ hth₁ _ =>
    rw [hth] at hth₁
    cases hth₁
  | ret ht => not_at ht hs
  | base ht _ _ _ _ => not_at ht hs
  | fork ht _ _ _ _ _ _ _ _ => not_at ht hs
  | join ht _ => not_at ht hs
  | detach ht _ => not_at ht hs
  | newlock ht _ => not_at ht hs
  | acquire ht _ => not_at ht hs
  | release ht _ => not_at ht hs
  | destroy ht _ => not_at ht hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The names known after a move are those known before, and more. -/
private theorem sys_move_mono {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {acc : Bool}
    (h : (sys M sem E).move u acc u') : u.1 ⊆ u'.1 := by
  cases h with
  | mk hF hmE hmv hfit hd => exact Finset.subset_union_left.trans Finset.subset_union_left

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A move that does not make `a` makes no run token of `a`. -/
private theorem Move.no_run {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z₂ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {a : 𝔸} (hm : Move sem σ g l σ' g') (hF : FitsAt sem σ g z)
    (hz' : BigJoin (σ'.part g') σ'.slots z₂) (ha : a ∉ z.2.2.2.dom) (hmade : a ∉ l.made) :
    a ∉ z₂.2.2.2.dom := by
  rw [hm.whole_runs hF hz']
  cases l with
  | quiet => exact ha
  | cont t' x p o => exact ha
  | node l₀ =>
    cases l₀ with
    | fork b Q' =>
      show a ∉ (z.2.2.2.insert b ⟨Q'⟩).dom
      rw [FMap.dom_insert]
      exact fun hm' => (Finset.mem_insert.1 hm').elim
        (fun e => hmade (Finset.mem_singleton.2 e)) ha
    | stop b pq =>
      show a ∉ (z.2.2.2.erase b).dom
      rw [FMap.dom_erase]
      exact fun hm' => ha (Finset.mem_of_mem_erase hm')
    | _ => exact ha

/-! ## The pools in the middle of the body: the moves, and the end of the body -/

namespace ThreadLaws.ChildJoin

section Mid

variable {a t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {pp pp' : Part 𝔸 W Fml} {Z : Type u}
  {x : Tree (thrSigF 𝔸 Fml S).R Z} {px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pools at the `fork`. -/
theorem FJMid.start {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R Z} {cf : Tree (thrSigF 𝔸 Fml S).R X}
    {p pc : Part 𝔸 W Fml} (hat : a ≠ t) (hTa : T.th.val a = none) (htk : tk.val a = none)
    (hout : out.val a = none) (hsplit : Join pc pp p) (hd : Join pp (hdl W a Q) pp') :
    FJMid a t Q κs r pp pp' c pc p
      (⟨T, FMap.single t (Tree.bind c fun _ => r, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X)
      (((((⟨T, FMap.single t (cf, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).setThr a
        (Tree.bind c fun _ => stopN κs) pc).withTbl (T.thIns a (Q, .running))).setThr t
          (joinN a r) pp').setTok a Q) where
  fj := ⟨rfl, hTa, by
      show (FMap.single t _).val a = none
      simp [hat],
    fun s hst hsa => by
      show (((FMap.single t _).insert a _).insert t _).val s = (FMap.single t _).val s
      rw [FMap.val_insert_of_ne _ hst, FMap.val_insert_of_ne _ hsa]
      simp [hst],
    FMap.val_insert_self _ _ _, htk, fun s hsa => FMap.val_insert_of_ne _ hsa _, rfl, hout, rfl⟩
  thr_s := FMap.val_single_self _ _
  thr_t := FMap.val_insert_self _ _ _
  thr_a := (FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _)
  split := hsplit
  hd := hd
  ne := hat

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **A move beside the pool that has forked is the move beside the other pool.**  The
environment has no handle of `a` and no run token of `a`. -/
theorem FJMid.move_down (h : FJMid a t Q κs r pp pp' x px ps σ τ) {g g' z' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {τ' : Cfg 𝔸 S W Fml X} (hF : FitsAt sem τ g z')
    (hm : Move sem τ g l τ' g') :
    ∃ σ', Move sem σ g l σ' g' ∧ FJMid a t Q κs r pp pp' x px ps σ' τ' := by
  obtain ⟨x₁, hx₁⟩ := hF.join_env (join_comm (join_emp g)) h.thr_t
  obtain ⟨y, hy, -⟩ := join_xchg (join_comm h.hd) hx₁
  obtain ⟨y', hy'⟩ : ∃ y', Join (runTok W a Q) g y' := by
    have h1 := bigJoin_join (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some h.fj.tok_a))
      Cfg.env_mem_slots (by simp) hF.prod
    rw [Cfg.part_tok_of h.fj.tok_a] at h1
    exact h1
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some h.thr_s
  have htm' : t ∈ τ.pool.dom := FMap.mem_dom_of_eq_some h.thr_t
  cases hm with
  | quiet e => exact ⟨σ, .quiet e, h⟩
  | @node _ l₀ T' hact hn =>
    have hl : l₀.thrOf ≠ some a := by
      cases hact with
      | fork b Q' ha' hj =>
        intro e
        obtain rfl : b = a := Option.some.inj e
        obtain ⟨hth, -⟩ := ha'.fork_inv
        rw [h.fj.th_a] at hth
        cases hth
      | stop b Q' pq hj hth ha' =>
        intro e
        obtain rfl : b = a := Option.some.inj e
        have h1 := not_mem_of_join_runTok (join_comm hy')
        rw [runTok_sub ⟨_, hj⟩] at h1
        cases h1
      | gone b Q' pq hj hth hpq =>
        intro e
        obtain rfl : b = a := Option.some.inj e
        rw [h.fj.th_a] at hth
        cases hth
      | node hl ha' =>
        cases ha' with
        | fork b Q' hb hj => exact hl.elim
        | stop b Q' pq' hb hpq' hj => exact hl.elim
        | join b Q' pq' hj hb hj' =>
          intro e
          obtain rfl : b = a := Option.some.inj e
          exact no_two_hdl hj hy
        | detach b Q' e' hj hQ' hb he =>
          intro e
          obtain rfl : b = a := Option.some.inj e
          exact no_two_hdl hj hy
        | newlock => exact fun e => nomatch e
        | acquire => exact fun e => nomatch e
        | release => exact fun e => nomatch e
        | destroy => exact fun e => nomatch e
    obtain ⟨hact', hea⟩ := hact.thSet hl none
    have hT : τ.toTbl.thSet a none = σ.toTbl := by
      show τ.toTbl.thDel a = _
      rw [h.fj.tbl, Tbl.thDel_thIns_self, thDel_of_none h.fj.na]
    rw [hT] at hact'
    refine ⟨_, Move.node (σ := σ) hact' (hn.mono_right ?_),
      h.fj.withTbl_down (hea.trans h.fj.th_a), h.thr_s, h.thr_t, h.thr_a, h.split, h.hd, h.ne⟩
    rw [h.fj.out]
    exact Finset.union_subset_union_left fun b hb => (h.fj.mem_pool htm htm' fun e =>
      FMap.not_mem_dom_iff.2 h.fj.no_a (e ▸ hb)).2 hb
  | @cont _ t' x₀ p₀ p₁ ho hr hj =>
    have hta : t' ≠ a := fun e => Finset.disjoint_left.1 hF.out
      (FMap.mem_dom_of_eq_some h.thr_a) (e ▸ FMap.mem_dom_of_eq_some ho)
    have e := h.fj.tok t' hta
    rw [e]
    exact ⟨_, Move.cont (σ := σ) (by rw [← h.fj.out]; exact ho)
      (by
        show Join p₀ (optTok W t' (σ.tok.val t')) p₁
        rw [← e]
        exact hr) hj,
      (h.fj.dropOut t').dropTok hta, h.thr_s, h.thr_t, h.thr_a, h.split, h.hd, h.ne⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **A move beside the pool that has not forked is the move beside the pool that has**, if it
does not make `a`. -/
theorem FJMid.move_up (h : FJMid a t Q κs r pp pp' x px ps σ τ) {g g' z' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {σ' : Cfg 𝔸 S W Fml X} (hF : FitsAt sem τ g z')
    (hm : Move sem σ g l σ' g') (hmade : a ∉ l.made) :
    ∃ τ', Move sem τ g l τ' g' ∧ FJMid a t Q κs r pp pp' x px ps σ' τ' := by
  obtain ⟨z, hFσ, -, -, haz⟩ := h.fits_down hF
  obtain ⟨r₀, -, hr₀⟩ := hFσ.prod.take Cfg.env_mem_slots
  have hgz : Sub g z := Sub.of_join_left hr₀
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some h.thr_s
  have htm' : t ∈ τ.pool.dom := FMap.mem_dom_of_eq_some h.thr_t
  cases hm with
  | quiet e => exact ⟨τ, .quiet e, h⟩
  | @node _ l₀ T' hact hn =>
    have hmade' : a ∉ l₀.made := hmade
    have hl : l₀.thrOf ≠ some a := by
      cases hact with
      | fork b Q' ha' hj =>
        intro e
        obtain rfl : b = a := Option.some.inj e
        exact hmade' (Finset.mem_singleton_self _)
      | stop b Q' pq hj hth ha' =>
        intro e
        obtain rfl : b = a := Option.some.inj e
        rw [h.fj.na] at hth
        cases hth
      | gone b Q' pq hj hth hpq =>
        intro e
        obtain rfl : b = a := Option.some.inj e
        exact haz (FMap.mem_dom_of_eq_some (runTok_sub (Sub.trans ⟨_, hj⟩ hgz)))
      | node hl ha' =>
        cases ha' with
        | fork b Q' hb hj => exact hl.elim
        | stop b Q' pq' hb hpq' hj => exact hl.elim
        | join b Q' pq' hj hb hj' =>
          intro e
          obtain rfl : b = a := Option.some.inj e
          rw [h.fj.na] at hb
          cases hb
        | detach b Q' e' hj hQ' hb he =>
          intro e
          obtain rfl : b = a := Option.some.inj e
          rw [h.fj.na] at hb
          cases hb
        | newlock => exact fun e => nomatch e
        | acquire => exact fun e => nomatch e
        | release => exact fun e => nomatch e
        | destroy => exact fun e => nomatch e
    obtain ⟨hact', hea⟩ := hact.thSet hl (some (Q, .running))
    have hT : σ.toTbl.thSet a (some (Q, .running)) = τ.toTbl := h.fj.tbl.symm
    rw [hT] at hact'
    have hnm : l₀.new ⊆ l₀.made := by
      cases l₀ <;> simp [Lbl.new, Lbl.made]
    refine ⟨_, Move.node (σ := τ) hact' (Finset.disjoint_left.2 fun b hb hb' => ?_),
      h.fj.withTbl_up (hea.trans h.fj.na), h.thr_s, h.thr_t, h.thr_a, h.split, h.hd, h.ne⟩
    have hba : b ≠ a := fun e => hmade' (hnm (e ▸ hb))
    refine Finset.disjoint_left.1 hn hb ?_
    rcases Finset.mem_union.1 hb' with h1 | h1
    · exact Finset.mem_union_left _ ((h.fj.mem_pool htm htm' hba).1 h1)
    · exact Finset.mem_union_right _ (by rw [← h.fj.out]; exact h1)
  | @cont _ t' x₀ p₀ p₁ ho hr hj =>
    have hta : t' ≠ a := fun e => by
      rw [e, h.fj.no_out] at ho
      cases ho
    have e := h.fj.tok t' hta
    rw [← e]
    exact ⟨_, Move.cont (σ := τ) (by rw [h.fj.out]; exact ho)
      (by
        show Join p₀ (optTok W t' (τ.tok.val t')) p₁
        rw [e]
        exact hr) hj,
      (h.fj.dropOut t').dropTok hta, h.thr_s, h.thr_t, h.thr_a, h.split, h.hd, h.ne⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- After the body, when the child has stopped and the parent has joined it, the pool is the
other pool. -/
theorem FJMid.stop_join_eq [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {v : Z}
    (h : FJMid a t Q κs r pp pp' (Tree.ret v) px ps σ τ) {τ₁ : Cfg 𝔸 S W Fml X}
    (hτ₁ : τ₁ = ((τ.withTbl (τ.toTbl.thIns a (Q, .stopped px))).dropThr a).dropTok a) :
    (τ₁.withTbl (τ₁.toTbl.thDel a)).setThr t r ps = σ := by
  subst hτ₁
  refine cfg_ext ?_ (funext fun b => ?_) (funext fun b => ?_) h.fj.out h.fj.rest
  · show (τ.toTbl.thIns a (Q, .stopped px)).thDel a = σ.toTbl
    rw [Tbl.thDel_thIns_self, h.fj.tbl, Tbl.thDel_thIns_self, thDel_of_none h.fj.na]
  · show ((τ.pool.erase a).insert t (r, ps)).val b = σ.pool.val b
    rw [FMap.val_insert, FMap.val_erase]
    split_ifs with h1 h2
    · rw [h1, h.thr_s, Tree.ret_bind]
    · rw [h2, h.fj.no_a]
    · exact h.fj.thr b h1 h2
  · show (τ.tok.erase a).val b = σ.tok.val b
    rw [FMap.val_erase]
    split_ifs with h1
    · rw [h1, h.fj.no_tok]
    · exact h.fj.tok b h1

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **After the body the child stops and the parent joins it**: two steps to the other pool. -/
theorem FJMid.finish {v : Z} (h : FJMid a t Q κs r pp pp' (Tree.ret v) px ps σ τ) {q : E.Q}
    {z' : Part 𝔸 W Fml} (hF : FitsAt sem τ (E.part q) z') (hpx : px ∈ sem Q) (D' : Finset 𝔸) :
    ∃ (v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (D'' : Finset 𝔸),
      (sys M sem E).step (D', τ, q) v₁ ∧ (sys M sem E).step v₁ (D'', σ, q) ∧
      D'' ⊆ D' ∪ supp z'.1 ∪ supp px := by
  have hta : τ.pool.val a = some (stopN κs, px) := by rw [h.thr_a, Tree.ret_bind]
  have step1 := Step.stop (M := M) (sem := sem) (g := E.part q) hta h.fj.tok_a h.fj.th_a hpx
  have e1 := EStep.mk (D := D') hF step1 (Finset.disjoint_empty_left _)
  obtain ⟨z₁, hF₁, ez₁⟩ := step1.fitsAt_fst hF (fun k v κ p e => by
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (hta.symm.trans e))).1)
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁, τ₁ =
    ((τ.withTbl (τ.toTbl.thIns a (Q, .stopped px))).dropThr a).dropTok a := ⟨_, rfl⟩
  rw [← hτ₁] at e1 hF₁
  have ht₁ : τ₁.pool.val t = some (joinN a r, pp') := by
    rw [hτ₁]
    exact (FMap.val_erase_of_ne _ h.ne.symm).trans h.thr_t
  have ha₁ : τ₁.th.val a = some (Q, .stopped px) := by
    rw [hτ₁]
    exact FMap.val_insert_self _ _ _
  have step2 := Step.join (M := M) (sem := sem) (g := E.part q) ht₁
    (TAct.join a Q px h.hd ha₁ (join_comm h.split))
  have e2 := EStep.mk (D := D' ∪ ∅ ∪ supp z'.1) hF₁ step2 (Finset.disjoint_empty_left _)
  rw [h.stop_join_eq hτ₁] at e2
  refine ⟨_, _, e1, e2, ?_⟩
  rw [ez₁]
  intro b hb
  simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hb ⊢
  tauto

end Mid

/-! ## From left to right -/

/-- The pool of `fork c (a. join a; r)` and the pool of `c ; r`, along a run of the first: before the `fork`; in
the middle of the body; and after it, when the first is behind by the `join`. -/
inductive FJRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t : 𝔸)
    (P Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Z : Type u} (c : Tree (thrSigF 𝔸 Fml S).R Z) (r : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the `fork` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D →
      M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D' (Tree.bind c fun _ => r) p →
      FJRel M sem E t P Q κs c r p 3
        (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r), p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (Tree.bind c fun _ => r, p), tk, out, rest⟩, q)
  /-- in the middle of the body -/
  | mid {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z} : D' ⊆ D → a ∈ D →
      FJMid a t Q κs r pp pp' x px ps σ τ → Tree.ChildStops x →
      M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D' (Tree.bind x fun _ => r) ps →
      FJRel M sem E t P Q κs c r p 2 (D, τ, q) (D', σ, q)
  /-- the child has stopped -/
  | ahead {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} : Join pp (hdl W a Q) pp' → Join pp px ps →
      AheadRel sem E t a Q px (joinN a r) r pp' ps n u w → FJRel M sem E t P Q κs c r p n u w

section Sim

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- **The relation is kept.**  The `fork`, the `stop` of the child and the `join` are no steps of the
right. -/
theorem fj_isim (hc : Tree.ChildStops c) :
    (sys M sem E).ISim (sys M sem E) (FJRel M sem E t P Q κs c r p) where
  step n u w u' hR hstep := by
    cases hR with
    | @start D D' T tk out rest q hD hsafe =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨pc, pp, pp', z₀, b, T', rfl, rfl, hP, hpc, hjc, hbp, hbo, hact, hz₀, hbz, rfl⟩ :=
          hs.fork_inv (FMap.val_single_self _ _)
        obtain ⟨hbT, hjb, rfl⟩ := hact.fork_inv
        obtain rfl := hz₀.func hF.prod
        have hbt : b ≠ s := fun e => hbp (by
          rw [e]
          exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))
        have htk : tk.val b = none := by
          cases htk : tk.val b with
          | none => rfl
          | some Q' =>
            obtain ⟨r₁, -, hr₁⟩ := hF.prod.take
              (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htk))
            rw [Cfg.part_tok_of htk] at hr₁
            exact (hbz (FMap.mem_dom_of_eq_some (runTok_sub ⟨r₁, join_comm hr₁⟩))).elim
        exact Or.inr ⟨2, by decide, FJRel.mid
          (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self b)))
          (FJMid.start hbt hbT htk (FMap.not_mem_dom_iff.1 hbo) hjc hjb) hc hsafe⟩
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe =>
      cases hstep with
      | @mk _ _ τ₁ _ s B N z' hF hs hd =>
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hsub : ∀ {z : Part 𝔸 W Fml}, z.1 = z'.1 →
            D' ∪ N ∪ supp z.1 ⊆ D ∪ N ∪ supp z'.1 := fun ez => by
          rw [ez]
          exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
        have hdis : ∀ {z : Part 𝔸 W Fml}, z.1 = z'.1 → Disjoint B (D' ∪ supp z.1) := fun ez => by
          rw [ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)
        have hdB : Disjoint B D' := hd.mono_right (hD.trans Finset.subset_union_left)
        have haD' : a ∈ D ∪ N ∪ supp z'.1 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ haD)
        by_cases hsa : s = a
        · rw [hsa] at hs
          rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
          · obtain ⟨-, α, κ, -, -, -, -, hxe, -⟩ := hM.step_child hx
              (fun v => Tree.bot_ne_ret v) (fun κ => Tree.bot_ne_node _ κ) hF hs haB
            exact (Tree.bot_ne_node _ _ hxe).elim
          · have hta : τ.pool.val a = some (stopN κs, px) := by rw [hM.thr_a, Tree.ret_bind]
            obtain ⟨rfl, rfl, hpx, rfl⟩ := hs.stop_inv hta hM.fj.th_a hM.fj.tok_a
            exact Or.inr ⟨1, by decide, FJRel.ahead hM.hd (join_comm hM.split)
              (AheadRel.mid (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
                haD' ⟨(FMap.val_erase_of_ne _ hM.ne.symm).trans hM.thr_t,
                  fun hm => absurd hm (by
                    show a ∉ (τ.pool.erase a).dom
                    rw [FMap.dom_erase]
                    exact Finset.notMem_erase _ _),
                  .stopped hpx (FMap.val_insert_self _ _ _), (hM.stop_join_eq rfl).symm⟩)⟩
          · have hnr : ∀ v, Tree.node α κ ≠ Tree.ret v := fun v e =>
              Tree.ret_ne_node _ _ _ e.symm
            by_cases hns : ∀ κ', Tree.node α κ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ'
            · obtain ⟨σ', α', κ', b, px', ps', z, hxe, hFσ, ez, hstepσ, hM'⟩ :=
                hM.step_child hx hnr hns hF hs haB
              have hx' : Tree.ChildStops (κ' b) := (hxe ▸ hx).sub b
              have hsafe' := (hstepσ.safe_self hM.thr_s hFσ hsafe hdB (Tree.ThreadLaws.bind_ne_ret_of_ne hnr)
                (fun κ₀ e => by
                  obtain ⟨κ₁, e₁, -⟩ := Tree.ThreadLaws.bind_eq_node hnr e
                  exact hns κ₁ e₁) hM'.thr_s).weaken
                (Finset.subset_union_left (s₂ := supp (𝔸 := 𝔸) z.1)) (fun _ _ _ => subset_rfl)
                (fun _ _ _ => subset_rfl)
              exact Or.inl ⟨2, _, _, EStep.mk hFσ hstepσ (hdis ez), Relation.ReflTransGen.refl,
                FJRel.mid (hsub ez) haD' hM' hx' hsafe'⟩
            · obtain ⟨κ', e⟩ := not_forall_not.1 hns
              have h1 := hsafe.unfold.stop _ (by rw [e, Tree.bind_node])
              exact absurd h1 (Set.notMem_empty _)
        · by_cases hst : s = t
          · rw [hst] at hs
            obtain ⟨pq, p', T', -, -, hact, -⟩ := hs.join_inv hM.thr_t
            obtain ⟨Q', p₀, -, ha₁, -, -⟩ := hact.join_inv
            rw [hM.fj.th_a] at ha₁
            cases (Prod.mk.inj (Option.some.inj ha₁)).2
          · obtain ⟨σ', z, hFσ, ez, hstepσ, hM'⟩ := hM.step_other_down hF hs hst hsa haB
            exact Or.inl ⟨2, _, _, EStep.mk hFσ hstepσ (hdis ez), Relation.ReflTransGen.refl,
              FJRel.mid (hsub ez) haD' hM' hx (hsafe.weaken
                (Finset.subset_union_left.trans Finset.subset_union_left)
                (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))⟩
    | @ahead n u w a pp pp' px ps hj hj' hA =>
      rcases (ahead_isim_join (M := M) hj hj').step n u w u' hA hstep with
        ⟨m, w₁, w', h1, h2, h3⟩ | ⟨m, hm, h3⟩
      · exact Or.inl ⟨m, w₁, w', h1, h2, FJRel.ahead hj hj' h3⟩
      · exact Or.inr ⟨m, hm, FJRel.ahead hj hj' h3⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q hD hsafe =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True)
          (c' := Tree.bind c fun _ => r) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨3, acc, _, hmv, id, FJRel.start hsub (hsafe.weaken (sys_move_mono hmv)
        (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))⟩
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe =>
      cases hmove with
      | @mk _ _ τ₁ _ q' B N l z' hF hmE hmv hfit' hd =>
        obtain ⟨z, hFσ, ez, -, -⟩ := hM.fits_down hF
        obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hF hmv
        obtain ⟨z₂', hF₂'⟩ := hfit'
        obtain ⟨z₂, hF₂, -⟩ := hM'.fits_down hF₂'
        refine ⟨2, acc, _, EMove.mk hFσ hmE hmvσ ⟨z₂, hF₂⟩ (by
          rw [ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)), id, FJRel.mid ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx (hsafe.weaken
            (Finset.subset_union_left.trans Finset.subset_union_left)
            (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))⟩
        rw [ez]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    | @ahead n u w a pp pp' px ps hj hj' hA =>
      obtain ⟨m, b', w', h1, h2, h3⟩ :=
        (ahead_isim_join (M := M) hj hj').move n u w acc u' hA hmove
      exact ⟨m, b', w', h1, h2, FJRel.ahead hj hj' h3⟩
  bot n u w hR hb := by
    cases hR with
    | start hD hsafe => exact (one_not_atBot hb).elim
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe =>
      obtain ⟨s, p₁, hs⟩ := hb
      by_cases hsa : s = a
      · rw [hsa] at hs
        have e := (Prod.mk.inj (Option.some.inj (hM.thr_a.symm.trans hs))).1
        rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
        · exact ⟨_, Relation.ReflTransGen.refl, t, ps, by rw [hM.thr_s, Tree.bot_bind]⟩
        · rw [Tree.ret_bind] at e
          exact (Tree.bot_ne_node _ _ e.symm).elim
        · rw [Tree.bind_node] at e
          exact (Tree.bot_ne_node _ _ e.symm).elim
      · by_cases hst : s = t
        · rw [hst] at hs
          exact (Tree.bot_ne_node _ _
            (Prod.mk.inj (Option.some.inj (hM.thr_t.symm.trans hs))).1.symm).elim
        · exact ⟨_, Relation.ReflTransGen.refl, s, p₁, (hM.fj.thr s hst hsa).symm.trans hs⟩
    | @ahead n u w a pp pp' px ps hj hj' hA =>
      exact (ahead_isim_join (M := M) hj hj').bot n u w hA hb

/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem FJRel.same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FJRel M sem E t P Q κs c r p n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | start hD hsafe => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | mid hD haD hM hx hsafe =>
    exact ⟨rfl, fun he => absurd (FMap.mem_dom_of_eq_some hM.thr_t) (by rw [he]; simp)⟩
  | ahead hj hj' hA =>
    cases hA with
    | mid hD haD hA =>
      exact ⟨rfl, fun he => absurd (FMap.mem_dom_of_eq_some hA.1) (by rw [he]; simp)⟩
    | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

/-- **What `fork c (a. join a; r)` shows, `c ; r` shows**, at each part with which both are safe, for a body
in which no child of a `fork` returns. -/
theorem fork_join {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeS M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p :=
  ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o hD _ _ _ =>
    PoolLe.of_isim (fj_isim hc) (fun _ _ _ h => h.same)
      (FJRel.start (M := M) (sem := sem) (E := E) (t := t) (P := P) (Q := Q) (κs := κs) (c := c)
        (r := r) (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q)
        (Finset.Subset.refl D₁)
        (hs'.weaken hD (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)))⟩

/-! ## From right to left -/

/-- **A pool that comes by steps to a pool above another, knowing more, is above it.**  The pool
`σ'` comes by steps to `σ₂`, knowing `D₂` then, and `σ₂` shows what `σ` shows when both know `D₂`.  A run of
`σ` knowing `D` is, renamed, a run of `σ` knowing `D₂`. -/
theorem of_sreach_le [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W)
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₂ : Finset 𝔸} {σ σ' σ₂ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (hK' : Known E D σ' q) (hD : D ⊆ D₂)
    (hr : (sys M sem E).SReach (D, σ', q) (D₂, σ₂, q)) (hle : PoolLe M sem E D₂ σ σ₂ q) :
    PoolLe M sem E D σ σ' q := by
  have hR₀ : MoreRel E D D₂ (D, σ, q) (D₂, σ, q) := by
    refine ⟨Finset.Subset.refl _, hK, 1, fun _ _ => rfl, ?_⟩
    show (D₂, σ, q) = (D.map (1 : FinPerm 𝔸).toEmbedding ∪ D₂, (1 : FinPerm 𝔸) • σ,
      (1 : FinPerm 𝔸) • q)
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul, Finset.union_eq_right.2 hD]
  have hS := more_sim (M := M) hW hE hsem hK.env D₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro σf q' ⟨he, Df, hr₁⟩
    obtain ⟨v', hr', -, -, π, hπ, rfl⟩ := hS.reach hR₀ hr₁
    have he' : (π • σf).pool.dom = ∅ := by
      rw [Cfg.smul_pool, FMap.smul_dom, he, Finset.map_empty]
    obtain ⟨-, D₃, hr₃⟩ := hle.ends _ _ ⟨he', _, hr'⟩
    exact Ends.rename hE hsem hK' hπ ⟨he', _, hr.reach.trans hr₃⟩
  · rintro q' ⟨Df, σf, hr₁⟩
    obtain ⟨v', hr', -, -, π, hπ, rfl⟩ := hS.reach hR₀ hr₁
    obtain ⟨D₃, σ₃, hr₃⟩ := hle.covers _ ⟨_, _, hr'⟩
    exact Covers.rename hE hsem hK' hπ ⟨_, _, hr.reach.trans hr₃⟩
  · rintro q' ⟨Df, σf, hr₁, hd⟩
    obtain ⟨v', hr', hR'⟩ := hS.reach hR₀ hr₁
    have hd' := hS.div hR' hd
    obtain ⟨-, -, π, hπ, rfl⟩ := hR'
    obtain ⟨D₃, σ₃, hr₃, hd₃⟩ := hle.divAt _ ⟨_, _, hr', hd'⟩
    exact DivAt.rename hE hsem hK' hπ ⟨_, _, hr.reach.trans hr₃, hd₃⟩
  · exact fun hi => Sys.Inf.of_reach hr.reach (hle.infs (hS.inf hR₀ hi))

/-- The pool of `c ; r` and the pool of `fork c (a. join a; r)` after its `fork`, along a run of the first: in
the middle of the body; and after it, when the pools are the same. -/
inductive JFRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    (Z : Type u) (r : Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- in the middle of the body -/
  | mid {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z} : D' ⊆ D → a ∈ D →
      FJMid a t Q κs r pp pp' x px ps σ τ → Tree.ChildStops x →
      M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind x fun _ => r) ps →
      M.SafeD sem (fun _ => ∅) (fun _ => sem Q) D (Tree.bind x fun _ => stopN κs) px →
      Known E D σ q → Fits sem τ (E.part q) →
      JFRel M sem E t Q κs Z r 0 (D, σ, q) (D', τ, q)
  /-- after the body -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      JFRel M sem E t Q κs Z r 0 u w

/-- **The relation is kept.**  When the body has returned, the child stops and the parent joins
it, before the step of the left. -/
theorem jf_isim [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).ISim (sys M sem E) (JFRel M sem E t Q κs Z r) where
  step n u w u' hR hstep := by
    cases hR with
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe hsa hK hfit =>
      have hK' := Known.step hW (s := (D, σ, q)) hK hstep
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain ⟨z', hFτ⟩ := hfit
        obtain ⟨z₀, hF₀, ez, er, haz⟩ := hM.fits_down hFτ
        obtain rfl : z = z₀ := hF.prod.func hF₀.prod
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hdB : Disjoint B D := hd.mono_right Finset.subset_union_left
        have hdis : Disjoint B (D' ∪ supp z'.1) := by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)
        have hsub : D' ∪ N ∪ supp z'.1 ⊆ D ∪ N ∪ supp z.1 := by
          rw [← ez]
          exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
        have haD' : a ∈ D ∪ N ∪ supp z.1 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ haD)
        have hDN : D ⊆ D ∪ N ∪ supp z.1 :=
          Finset.subset_union_left.trans Finset.subset_union_left
        by_cases hst : s = t
        · rw [hst] at hs
          rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
          · obtain ⟨-, α, κ, -, -, -, hxe, -⟩ := hM.step_body hx
              (fun v => Tree.bot_ne_ret v) (fun κ => Tree.bot_ne_node _ κ) hFτ hs haB hsa hdB
            exact (Tree.bot_ne_node _ _ hxe).elim
          · have hpx : px ∈ sem Q := hsa.unfold.stop κs (Tree.ret_bind _ _)
            obtain ⟨v₁, D'', e1, e2, hD''⟩ := hM.finish (M := M) (E := E) (q := q) hFτ hpx D'
            rw [← ez] at hD''
            have hps : supp (𝔸 := 𝔸) px ⊆ D := by
              have h1 := (Cfg.supports_thr hK.pool hM.thr_s).2.2
              rw [part_W1 hW _ _ _ hM.split] at h1
              exact Finset.subset_union_left.trans h1
            have hD₃ : D'' ⊆ D ∪ supp z.1 := by
              intro b hb
              have h1 := hD'' hb
              simp only [Finset.mem_union] at h1 ⊢
              rcases h1 with (h1 | h1) | h1
              · exact Or.inl (hD h1)
              · exact Or.inr h1
              · exact Or.inl (hps h1)
            have e3 := EStep.mk (D := D'') hF hs
              (hd.mono_right (Finset.union_subset hD₃ Finset.subset_union_right))
            refine Or.inl ⟨0, v₁, _, e1, (Relation.ReflTransGen.single e2).tail e3,
              JFRel.done ?_ rfl⟩
            intro b hb
            simp only [Finset.mem_union] at hb ⊢
            rcases hb with (h1 | h1) | h1
            · rcases Finset.mem_union.1 (hD₃ h1) with h1 | h1
              · exact Or.inl (Or.inl h1)
              · exact Or.inr h1
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h1
          · have hnr : ∀ v, Tree.node α κ ≠ Tree.ret v := fun v e =>
              Tree.ret_ne_node _ _ _ e.symm
            by_cases hns : ∀ κ', Tree.node α κ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ'
            · obtain ⟨τ', α', κ', b, px', ps', hxe, hstepτ, hM', hsa'⟩ :=
                hM.step_body hx hnr hns hFτ hs haB hsa hdB
              have hx' : Tree.ChildStops (κ' b) := (hxe ▸ hx).sub b
              have hsafe' := (hs.safe_self hM.thr_s hF hsafe hdB (Tree.ThreadLaws.bind_ne_ret_of_ne hnr)
                (fun κ₀ e => by
                  obtain ⟨κ₁, e₁, -⟩ := Tree.ThreadLaws.bind_eq_node hnr e
                  exact hns κ₁ e₁) hM'.thr_s).weaken
                (Finset.subset_union_left (s₂ := supp (𝔸 := 𝔸) z.1)) (fun _ _ _ => subset_rfl)
                (fun _ _ _ => subset_rfl)
              exact Or.inl ⟨0, _, _, EStep.mk hFτ hstepτ hdis, Relation.ReflTransGen.refl,
                JFRel.mid hsub haD' hM' hx' hsafe'
                  (hsa'.weaken (Finset.subset_union_left (s₂ := supp (𝔸 := 𝔸) z.1))
                    (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
                  hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
            · obtain ⟨κ', e⟩ := not_forall_not.1 hns
              have h1 := hsafe.unfold.stop _ (by rw [e, Tree.bind_node])
              exact absurd h1 (Set.notMem_empty _)
        · obtain ⟨τ', hstepτ, hM'⟩ := hM.step_other_up hFτ hs hst haB
          exact Or.inl ⟨0, _, _, EStep.mk hFτ hstepτ hdis, Relation.ReflTransGen.refl,
            JFRel.mid hsub haD' hM' hx
              (hsafe.weaken hDN (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
              (hsa.weaken hDN (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
              hK' (hstepτ.fits ⟨z', hFτ⟩)⟩
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, JFRel.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe hsa hK hfit =>
      have hK' := Known.move (s := (D, σ, q)) hK hmove
      cases hmove with
      | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨z', hFτ⟩ := hfit
        obtain ⟨z₀, hF₀, ez, er, haz⟩ := hM.fits_down hFτ
        obtain rfl : z = z₀ := hF.prod.func hF₀.prod
        have hmade : a ∉ l.made := fun h' => Finset.disjoint_left.1 hd
          (hK.env.fresh _ _ _ _ _ _ hmE h') (Finset.mem_union_left _ haD)
        obtain ⟨τ₁, hmvτ, hM'⟩ := hM.move_up hFτ hmv hmade
        obtain ⟨z₂, hF₂⟩ := hfit'
        obtain ⟨z₂', hF₂', -⟩ := hM'.fits_up hF₂ (hmv.no_run hF hF₂.prod haz hmade)
        have hDN : D ⊆ D ∪ N ∪ supp z.1 :=
          Finset.subset_union_left.trans Finset.subset_union_left
        refine ⟨0, acc, _, EMove.mk hFτ hmE hmvτ ⟨z₂', hF₂'⟩ (by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)), id, JFRel.mid ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx
          (hsafe.weaken hDN (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
          (hsa.weaken hDN (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
          hK' ⟨z₂', hF₂'⟩⟩
        rw [← ez]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, JFRel.done hR'.1 hR'.2⟩
  bot n u w hR hb := by
    cases hR with
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe hsa hK hfit =>
      obtain ⟨s, p₁, hs⟩ := hb
      by_cases hst : s = t
      · rw [hst] at hs
        have e := (Prod.mk.inj (Option.some.inj (hM.thr_s.symm.trans hs))).1
        rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
        · exact ⟨_, Relation.ReflTransGen.refl, a, px, by rw [hM.thr_a, Tree.bot_bind]⟩
        · have hpx : px ∈ sem Q := hsa.unfold.stop κs (Tree.ret_bind _ _)
          obtain ⟨z', hFτ⟩ := hfit
          obtain ⟨v₁, D'', e1, e2, -⟩ := hM.finish (M := M) (E := E) (q := q) hFτ hpx D'
          exact ⟨_, (Relation.ReflTransGen.single e1).tail e2, t, p₁, hs⟩
        · rw [Tree.bind_node] at e
          exact (Tree.bot_ne_node _ _ e.symm).elim
      · have hsa' : s ≠ a := fun e => by
          rw [e, hM.fj.no_a] at hs
          cases hs
        exact ⟨_, Relation.ReflTransGen.refl, s, p₁, (hM.fj.thr s hst hsa').trans hs⟩
    | @done u w h1 h2 =>
      refine ⟨w, Relation.ReflTransGen.refl, ?_⟩
      show w.2.1.AtBot
      rw [h2]
      exact hb

/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem JFRel.same [MulAction (FinPerm 𝔸) E.Q] {n : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : JFRel M sem E t Q κs Z r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | mid hD haD hM hx hsafe hsa hK hfit =>
    exact ⟨rfl, fun he => absurd (FMap.mem_dom_of_eq_some hM.thr_s) (by rw [he]; simp)⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

/-- **What `c ; r` shows, `fork c (a. join a; r)` shows**, at each part with which both are safe, for a body
in which no child of a `fork` returns. -/
theorem join_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeS M sem (fun _ => ∅) D (Tree.bind c fun _ => r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p := by
  refine ⟨hs', hs, showsLeS_iff.2 fun E _ D₁ q t T o hD hSt _ hF => ?_⟩
  obtain ⟨z, hFz⟩ := (fits_one_iff (c' := Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))).1 hF
  obtain ⟨hP, pc, pp, hpc, hsplit, hch⟩ := hs.unfold.fork P Q _ rfl
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (D₁ ∪ supp z.1 ∪ T.th.dom ∪ z.2.1.dom ∪ z.2.2.2.dom ∪ {t})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
  obtain ⟨⟨⟨⟨⟨haD, haz1⟩, haT⟩, hah⟩, har⟩, hat⟩ := ha
  have hTa : T.th.val a = none := FMap.not_mem_dom_iff.1 haT
  have ht₀ : (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p o :
      Cfg 𝔸 S W Fml X).pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r), p) :=
    FMap.val_single_self _ _
  obtain ⟨e₀, -, hpe⟩ := hFz.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₀))
  rw [Cfg.part_thr_of ht₀] at hpe
  have hpa : a ∉ pp.2.1.dom := FMap.not_mem_dom_iff.2
    (hdl_none_of_sub (Sub.trans ⟨pc, hsplit⟩ (Sub.of_join_left hpe)) (FMap.not_mem_dom_iff.1 hah))
  have hpp' := join_hdl_of_not_mem Q hpa
  have step1 := Step.fork (M := M) (sem := sem) (g := E.part q) ht₀ hP hpc hsplit
    (show a ∉ (FMap.single t _).dom from FMap.not_mem_dom_iff.2 (by simp [hat]))
    (show a ∉ (FMap.empty : FMap 𝔸 (X × Part 𝔸 W Fml)).dom by simp)
    (TAct.fork a Q hTa hpp') hFz.prod har
  have e1 := EStep.mk (D := D₁) hFz step1
    (Finset.disjoint_singleton_left.2 fun h => (Finset.mem_union.1 h).elim haD haz1)
  have hD₂ : D₁ ⊆ D₁ ∪ {a} ∪ supp z.1 :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have haD₂ : a ∈ D₁ ∪ {a} ∪ supp z.1 :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self a))
  have hKU := hSt.known (c := Tree.bind c fun _ => r)
    (hs'.supports.mono (Finset.coe_subset.2 hD))
  refine of_sreach_le hW hE hsem hKU
    (hSt.known (hs.supports.mono (Finset.coe_subset.2 hD))) hD₂ (Relation.ReflTransGen.single e1)
    (PoolLe.of_isim (jf_isim hW) (fun _ _ _ h => h.same)
      (JFRel.mid (Finset.Subset.refl _) haD₂
        (FJMid.start hat hTa (tokOne_val_of_ne hat o) rfl hsplit hpp') hc
        (hs'.weaken (hD.trans hD₂) (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
        ((hch a fun h => haD (hD h)).1.weaken (Finset.insert_subset haD₂ (hD.trans hD₂))
          (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
        (hKU.mono hD₂) (step1.fits ⟨z, hFz⟩)))

end Sim

end ThreadLaws.ChildJoin

end Pool

end SSA
