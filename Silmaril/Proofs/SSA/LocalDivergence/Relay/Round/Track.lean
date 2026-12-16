module

public import Silmaril.SSA.LocalDivergence.Relay.Round.Defs
import Silmaril.SSA.LocalDivergence.Relay.Challenge.Thms
import Silmaril.SSA.LocalDivergence.Relay.Hidden.Thms
import Silmaril.SSA.LocalDivergence.Relay.Tail.Thms
import Silmaril.SSA.LocalDivergence.Relay.Program.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-!
# Annotating every transition of a projected round

These proofs use Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

namespace SSA.LocalDivergence.Relay.Proofs.Round

open Nom Pool SepAlg
open scoped ProdAlg

variable {E : Observer} [MulAction (FinPerm ℤ) E.Q] {e : Entry} {D D' B N : Finset ℤ}
  {σ σ' : Config Result} {t u x : ℤ} {q q' : E.Q} {a : Tag} {c : Credit} {w : Worker}
  {p z : PartR} {b : Bool} {m : Mark}

private theorem key_mono (hk : FreshKey e D x c) (h : D ⊆ D') : FreshKey e D' x c := by
  have hv := Finset.erase_subset_erase x h
  exact ⟨h hk.known, hk.params.trans hv, hv hk.root, hk.credit.trans hv⟩

private theorem id_mono (hk : FreshId e D w) (h : D ⊆ D') : FreshId e D' w :=
  ⟨key_mono hk.key h, Finset.erase_subset_erase _ h hk.known, hk.wire⟩

public theorem tail_keep {l : Option Tail} (ha : TailAt σ t a l)
    (h : σ'.pool.val t = σ.pool.val t) : TailAt σ' t a l := by
  cases l <;> simpa only [TailAt, h] using ha

omit [MulAction (FinPerm ℤ) E.Q] in
public theorem move_pool (hm : (sys engine sem E).move (D, σ, q) b (D', σ', q')) :
    σ'.pool = σ.pool ∧ D ⊆ D' := by
  cases hm with
  | mk _ _ hv _ _ => exact ⟨hv.pool_eq, Finset.subset_union_left.trans Finset.subset_union_left⟩

public theorem track_move (ha : Seats t e σ m) (hw : Watching E e D σ q m)
    (hk : Known E D σ q) (hm : (sys engine sem E).move (D, σ, q) b (D', σ', q')) :
    Seats t e σ' m ∧ Watching E e D' σ' q' m := by
  obtain ⟨heq, hd⟩ := move_pool hm
  constructor
  · cases m with
    | ready | chosen | minted => simpa only [Seats, Single, heq] using ha
    | pair w s k l o => cases l <;> simpa only [Seats, TailAt, heq] using ha
  · cases m with
    | ready => exact ⟨hw.1.trans hd, hw.2.trans hd⟩
    | chosen => exact ⟨key_mono hw.1 hd, hw.2.move hw.1.known hk hm⟩
    | minted => exact ⟨id_mono hw.1 hd, hw.2.move hw.1.key.known hk hm⟩
    | pair => exact ⟨id_mono hw.1 hd, hw.2.1.move hw.1.key.known hk hm, hw.2.2⟩

private theorem alone {a : Parent} (h : Single σ t a p) (hu : u ∈ σ.pool.dom) : u = t :=
  by_contra fun hn => (σ.pool.hdom u).mp hu (h.2 _ hn)

private theorem picked (hw : Watching E e D σ q .ready) (hk : Known E D σ q)
    (hx : x ∉ D) (hn : x ∈ N) (j : ℕ)
    (ht : σ.pool.val t = some (parent mapped (.pick e.1 (some e.2)), p)) :
    Watching E e (D ∪ N) (σ.setThr t (parent mapped (.mint e.1 x (select (some e.2) j))) p)
      q (.chosen x (select (some e.2) j)) := by
  have hd : D ⊆ (D ∪ N).erase x := Finset.subset_erase.mpr ⟨Finset.subset_union_left, hx⟩
  rcases e with ⟨⟨i,y⟩,v⟩
  have hr : y ∈ D := hw.2 (by simp [supp_prod, supp_name])
  have hc : supp (select (some v) j) ⊆ D := by
    cases j
    · rw [select, supp_credit_inr]
      exact Finset.singleton_subset_iff.mpr (hw.2 (by simp [supp_prod, supp_name]))
    · rw [select, supp_credit_inl]
      exact Finset.empty_subset _
  have hi : Hidden x (D ∪ N) σ := (Hidden.of_supports hk.pool hx).mono Finset.subset_union_left
  exact ⟨⟨Finset.mem_union_right _ hn, hw.1.trans hd, hd hr, hc.trans hd⟩,
    hi.setThr (hi.id ht) (hi.part ht), hk.env.mono hd, hk.state.mono (Finset.coe_subset.mpr hd)⟩

private theorem mint_root (hv : FreshKey e D x c) :
    RootSupported (D.erase x) (parent mapped (.mint e.1 x c)) := by
  have hf : supp (Formula.credential c) ⊆ D.erase x := supp_credential c ▸ hv.credit
  have hs := supports_iff_supp.mpr hf
  exact RootSupported.nodeArg hs

private theorem fork_root (hv : FreshId e D w) :
    RootSupported (D.erase w.key) (parent mapped (.fork e.1 w)) := by
  have hf : supp (Formula.send wire w.id w.credit (e.1.1 + 1), Formula.done) ⊆ D.erase w.key := by
    rw [supp_prod, supp_send, supp_done, Finset.union_empty]
    exact Finset.insert_subset (hv.key.params (by simp [params]))
      (Finset.insert_subset hv.known hv.key.credit)
  have hs := supports_iff_supp.mpr hf
  exact RootSupported.nodeArg hs

public theorem track_step (ha : Seats t e σ m) (hw : Watching E e D σ q m)
    (hk : Known E D σ q) (hg : Good engine sem D σ (E.part q))
    (hf : FitsAt sem σ (E.part q) z)
    (hs : Step engine sem σ (E.part q) u B N σ') (hd : Disjoint B D) :
    ∃ m', MarkEdge t e m σ u B N m' σ' ∧ Seats t e σ' m' ∧ Watching E e (D ∪ N) σ' q m' := by
  have hu := hs.mem_pool
  cases m with
  | ready =>
    obtain ⟨p, hp⟩ := ha
    cases alone hp hu
    obtain ⟨x, j, rfl, rfl⟩ := chooseKey_inv hs hp.1
    exact ⟨_, .pick hp.1, ⟨_, FMap.val_insert_self .., fun s hst =>
      (FMap.val_insert_of_ne _ hst _).trans (hp.2 s hst)⟩,
      picked hw hk (Finset.disjoint_singleton_left.mp hd) (hs.made_subset (by simp)) j hp.1⟩
  | chosen x c =>
    obtain ⟨p, hp⟩ := ha
    cases alone hp hu
    obtain ⟨y, r, p', T, rfl, rfl, he, rfl⟩ := hs.newlock_inv hp.1
    obtain ⟨_, _, _, _, _, hj, _⟩ := he.newlock_inv
    have hseal : Sub (sealPart y c 0) p' := by
      rw [sealPart, fraction_zero]
      exact Sub.of_join_right hj
    have hy : y ∉ D := Finset.disjoint_singleton_left.mp hd
    have hyx : y ≠ x := fun h => hy (h.symm ▸ hw.1.known)
    have hyw : y ≠ wire := fun h => hy (h.symm ▸
      Finset.mem_of_mem_erase (hw.1.params (by simp [params])))
    exact ⟨_, .mint hp.1 he, ⟨_, ⟨FMap.val_insert_self .., fun s hst =>
      (FMap.val_insert_of_ne _ hst _).trans (hp.2 s hst)⟩, hseal⟩,
      ⟨key_mono hw.1 Finset.subset_union_left, Finset.mem_erase.mpr ⟨hyx, by simp⟩, hyw⟩,
      hw.2.step hw.1.known hf hs hd hp.1 (fun _ => mint_root hw.1)⟩
  | minted w =>
    obtain ⟨p, hp, _⟩ := ha
    cases alone hp hu
    obtain ⟨pc, pp, p', _, s, T, rfl, rfl, _, hc, hj, hx, _, he, _, _, rfl⟩ := hs.fork_inv hp.1
    have hts : t ≠ s := fun h => hx (h ▸ hu)
    refine ⟨_, .fork hp.1 hc hj he, ⟨hts, ⟨pc, ?_, Owned.of_send hc⟩,
      ⟨p', FMap.val_insert_self ..⟩, ?_⟩, id_mono hw.1 Finset.subset_union_left,
      hw.2.step hw.1.key.known hf hs hd hp.1 (fun _ => fork_root hw.1), Progress.start⟩
    · exact (FMap.val_insert_of_ne _ hts.symm _).trans (FMap.val_insert_self ..)
    · intro v hvt hvs
      exact (FMap.val_insert_of_ne _ hvt _).trans ((FMap.val_insert_of_ne _ hvs _).trans (hp.2 v hvt))
  | pair w s k l o =>
    obtain ⟨hts, ⟨p, hp, ho⟩, hl, hrest⟩ := ha
    obtain ⟨hv, hi, hpr⟩ := hw
    by_cases hus : u = s
    · subst u
      obtain ⟨k', he, hh⟩ := WEdge.of_step hf hp ho hs
      obtain ⟨o', hb, hi', hpr'⟩ := hi.worker hk hf hv.key.params hv.known hv.key.known hpr he hp ho hs hd
      exact ⟨_, .worker he hb, ⟨hts, hh, tail_keep hl (he.other hts),
        fun v hvt hvs => (he.other hvs).trans (hrest v hvt hvs)⟩,
        id_mono hv Finset.subset_union_left, hi', hpr'⟩
    have hut : u = t := by_contra fun hn => (σ.pool.hdom u).mp hu (hrest _ hn hus)
    subst u
    cases l with
    | none => exact ((σ.pool.hdom t).mp hu hl).elim
    | some l =>
      obtain ⟨_, ht⟩ := hl
      obtain ⟨l', he⟩ := TailEdge.of_step hg ht hs
      have hr : (updated e.1 w.id).2 ∈ D.erase w.key := by
        simp only [updated]
        split <;> first | exact hv.known | exact hv.key.root
      exact ⟨_, .parent he, ⟨hts, ⟨p, (he.other hts.symm).trans hp, ho⟩, he.next,
        fun v hvt hvs => (he.other hvt).trans (hrest v hvt hvs)⟩,
        id_mono hv Finset.subset_union_left,
        hi.step hv.key.known hf hs hd ht (fun _ => tail_root hv.key.params hr), hpr⟩

public theorem stable {m' : Mark} {n : ℕ} (he : MarkEdge t e m σ u B N m' σ')
    (hb : m.budget = some n) : m'.budget = some n := by
  cases he with
  | pick | mint | fork => cases hb
  | parent => exact hb
  | worker _ ho =>
    simp only [Mark.budget] at hb ⊢
    rw [ho (by intro h; rw [h] at hb; cases hb)]
    exact hb

private theorem occupied {v : Code Result} (ht : σ.pool.val t = some (v, p)) :
    σ.pool.dom ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨_, FMap.mem_dom_of_eq_some ht⟩

public theorem live (h : Seats t e σ m) : σ.pool.dom ≠ ∅ := by
  cases m with
  | ready | chosen => obtain ⟨_, ht, _⟩ := h; exact occupied ht
  | minted => obtain ⟨_, ⟨ht, _⟩, _⟩ := h; exact occupied ht
  | pair => obtain ⟨_, ⟨_, hs, _⟩, _⟩ := h; exact occupied hs

private theorem single_not_bot {P : Parent} (h : Single σ t P p) : ¬ σ.AtBot := by
  rintro ⟨s, p', hs⟩
  cases alone h (FMap.mem_dom_of_eq_some hs)
  exact parent_ne_bot mapped P (fun _ _ => (Tree.bot_ne_ret _).symm)
    (congrArg Prod.fst (Option.some.inj (h.1.symm.trans hs)))

private theorem tail_not_bot (l : Tail) : tailCode a l ≠ ⊥ := by
  cases l <;> first | exact (Tree.bot_ne_node _ _).symm | exact (Tree.bot_ne_ret _).symm

public theorem not_bot (h : Seats t e σ m) : ¬ σ.AtBot := by
  cases m with
  | ready | chosen => obtain ⟨_, ht⟩ := h; exact single_not_bot ht
  | minted => obtain ⟨_, ht, _⟩ := h; exact single_not_bot ht
  | pair w s k l o =>
    obtain ⟨_, ⟨_, hs, _⟩, ht, hrest⟩ := h
    rintro ⟨v, _, hv⟩
    by_cases hvs : v = s
    · subst v
      exact work_ne_bot w k (congrArg Prod.fst (Option.some.inj (hs.symm.trans hv)))
    by_cases hvt : v = t
    · subst v
      cases l with
      | none => rw [ht] at hv; cases hv
      | some l =>
        obtain ⟨_, ht⟩ := ht
        exact tail_not_bot l (congrArg Prod.fst (Option.some.inj (ht.symm.trans hv)))
    rw [hrest v hvt hvs] at hv
    cases hv

end SSA.LocalDivergence.Relay.Proofs.Round
