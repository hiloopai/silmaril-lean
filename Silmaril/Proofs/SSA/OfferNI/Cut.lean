module

public import Silmaril.Proofs.SSA.OfferNI.Replay

/-! Extend the finite test by reads of our choice. The actual outside
environment need not offer any of them. -/

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

open RoundDisclosure

variable {w : A} {K : Set (Slot A)} {T U : Table A} {g g' r : Payload A}
  {σ τ : Cfg A S (Heap A) (Std.Fml A) X} {l : MvLbl A (Heap A) (Std.Fml A) X}
  {m : Lbl A (Heap A) (Std.Fml A)} {i : Slot A}

private theorem extend (front : Front M w K σ g) (act : Move Std.Fml.sem σ g l τ g')
    (next : Fits Std.Fml.sem τ g') (fresh : l.made = ∅)
    (label : l.names ⊆ supp g ∪ l.given) (frame : supp (𝔸 := A) g' ⊆ supp g ∪ l.given) :
    ¬ Output w K σ.toTbl l ∧ Front M w (writers false K σ.toTbl) τ g' := by
  obtain ⟨D, s, v, U, a, fr, sw, sv, gs, gd, bound, fit, chk, edit, path⟩ := front
  have all := Finset.union_subset gd (act.given_subset bound)
  have new := act.supports bound (label.trans all)
  have inc : supp g ∪ l.given ⊆ s ∪ ∅ ∪ l.given :=
    Finset.union_subset_union_left (gs.trans Finset.subset_union_left)
  obtain ⟨no, V, rel, run⟩ := bridge (N := ∅) chk path edit sw sv gs fit next bound (by simpa)
    act (Finset.disjoint_empty_left _) (by simpa) (by simp) (by simp [fresh])
    (fun h => fr (all (label h))) (label.trans inc) (frame.trans inc)
  rw [Finset.union_empty D] at run
  exact ⟨no, D, _, v, V, a, fr, by simp [sw], by simp [sv], frame.trans inc,
    frame.trans all, new, next, chk, rel, run⟩

private theorem take_info (act : TAct Std.Fml.sem T g m U g') (slot : readSlot m = some i) :
    m.made = ∅ ∧ m.names ⊆ supp g ∪ m.given ∧ supp (𝔸 := A) g' ⊆ supp g ∪ m.given := by
  have names : m.names ⊆ supp g ∪ m.given := by
    cases act with
    | join a _ r j _ _ | acquire a _ r _ j _ _ _ | destroy a _ r j _ _ =>
      change {a} ∪ supp r ⊆ supp g ∪ supp r
      apply Finset.union_subset_union_left
      rw [Finset.singleton_subset_iff, part_W1 Heap.w1 _ _ _ j]
      exact Finset.mem_union_right _ (by first | rw [supp_hdl]; simp | rw [supp_cell]; simp)
    | _ => cases slot
  exact ⟨(by cases m <;> first | rfl | cases slot), names,
    (act.supp_part Heap.w1).trans (Finset.union_subset Finset.subset_union_left names)⟩

private theorem no_output (front : Front M w K σ g) (act : Move Std.Fml.sem σ g l τ g')
    (next : Fits Std.Fml.sem τ g') : ¬ Output w K σ.toTbl l := by
  intro hit
  cases act with
  | quiet => exact hit.2
  | @cont _ t x p b out tok add =>
    apply (extend front (.cont out tok add) next rfl Finset.subset_union_right ?_).1 hit
    rw [part_W1 Heap.w1 _ _ _ add, part_W1 Heap.w1 _ _ _ tok]
    apply Finset.union_subset_union_right
    change supp p ∪ supp (optTok (Heap A) t (σ.tok.val t)) ⊆ {t} ∪ (supp x ∪ (supp p ∪ supp (σ.tok.val t)))
    cases σ.tok.val t <;> intro a ha <;> simp_all [NomSepAlg.supp_emp, supp_runTok, supp_some]; grind
  | node act dis =>
    obtain ⟨_, _, _, slot, _⟩ := hit.2
    generalize eq : σ.toTbl = T at act
    cases act with
    | fork | stop | gone => cases slot
    | node plain h =>
      obtain ⟨fresh, label, frame⟩ := take_info h slot
      exact (extend front (.node (.node plain (eq ▸ h)) dis) next fresh label frame).1 hit

private theorem toks {p q z : Payload A} (j : Join p q z) :
    supp (𝔸 := A) z.2 = supp p.2 ∪ supp q.2 :=
  prodAlg_W1 FMap.w1 (prodAlg_W1 FMap.w1 FMap.w1) _ _ _ j.2

private theorem token_support {p : Payload A} (h : p.1 = emp) : supp (𝔸 := A) p.2 = supp p := by
  rw [supp_prod p.1 p.2, h, NomSepAlg.supp_emp, Finset.empty_union]

private theorem hold (a : A) (cl : LCell (Std.Fml A)) :
    supp (𝔸 := A) (cell (Heap A) a cl).2 = insert a (supp cl.fml) :=
  (token_support rfl).trans (supp_cell (W := Heap A) a cl)

private theorem handle (a : A) (Q : Std.Fml A) :
    supp (𝔸 := A) (hdl (Heap A) a Q).2 = insert a (supp Q) :=
  (token_support rfl).trans (supp_hdl (W := Heap A) a Q)

-- Strengthen the token calculation for Takes to the formula on the
-- terminal token, even when the payload has no tokens of its own.
private theorem one {k : Port} {a : A} (good : T.Good Std.Fml.sem)
    (act : TAct Std.Fml.sem T g (k.take a r) U g') :
    (∃ Q, Holds T (site k a) Q r ∧ supp (𝔸 := A) Q ⊆ supp g.2) ∧
      supp (𝔸 := A) g'.2 ⊆ supp g.2 ∧ (∀ i R p, Holds U i R p → Holds T i R p) := by
  have named : TokNamed (Std.Fml.sem (𝔸 := A)) := Std.tokNamed A
  cases k with
  | thread =>
    obtain ⟨Q, _, key, here, add, rfl⟩ := act.join_inv
    rw [toks key, toks add, handle]
    have sub := (named.stopped good here).trans (Finset.subset_insert a _)
    refine ⟨⟨Q, here, (Finset.subset_insert _ _).trans Finset.subset_union_right⟩,
      Finset.union_subset_union_right sub, ?_⟩
    intro i R p hit
    cases i <;> dsimp only [Holds] at hit ⊢ <;>
      simp only [Tbl.thDel, FMap.erase] at hit ⊢ <;> grind
  | lock =>
    obtain ⟨cl, _, _, _, key, here, flip, add, rfl⟩ := act.acquire_inv
    rw [toks key, toks add, toks flip, hold, hold]
    have sub := (named.free good here).trans (Finset.subset_insert a _)
    refine ⟨⟨cl.fml, here, (Finset.subset_insert _ _).trans Finset.subset_union_right⟩,
      Finset.union_subset (Finset.Subset.refl _) (sub.trans Finset.subset_union_right), ?_⟩
    intro i R p hit
    cases i <;> dsimp only [Holds] at hit ⊢ <;>
      simp only [Tbl.lkIns, FMap.insert] at hit ⊢ <;> grind

private theorem take {k : Port} {a : A} (f : Front M w K σ g)
    (act : TAct Std.Fml.sem σ.toTbl g (k.take a r) U g') :
    (∃ Q, Holds σ.toTbl (site k a) Q r ∧ supp (𝔸 := A) Q ⊆ supp g.2 ∧
      (site k a ∈ K → w ∈ supp r → w ∈ supp Q)) ∧
    Front M w (writers false K σ.toTbl) (σ.withTbl U) g' ∧
    supp (𝔸 := A) g'.2 ⊆ supp g.2 ∧ (∀ i R p, Holds U i R p → Holds σ.toTbl i R p) := by
  obtain ⟨_, fit⟩ : Fits Std.Fml.sem σ g := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, fits, _⟩ := f
    exact fits
  obtain ⟨⟨Q, here, names⟩, tokens, back⟩ := one fit.good act
  have plain : (k.take a r).plain := by cases k <;> trivial
  have slot : readSlot (k.take a r) = some (site k a) := by cases k <;> rfl
  have move : Move Std.Fml.sem σ g (.node (k.take a r)) (σ.withTbl U) g' :=
    .node (.node plain act) (by cases k <;> exact Finset.disjoint_empty_left _)
  obtain ⟨fresh, label, frame⟩ := take_info act slot
  obtain ⟨no, next⟩ := extend f move (act.fitsAt_env plain fit) fresh label frame
  refine ⟨⟨Q, here, names, fun own has => ?_⟩, next, tokens, back⟩
  by_contra off
  exact no ⟨by cases k <;> exact has, _, _, _, slot, own, here, off⟩

private theorem chain (f : Front M w K σ g) (read : Takes Std.Fml.sem T g i r) (eq : σ.toTbl = T) :
    ∃ Q, Holds T i Q r ∧ supp (𝔸 := A) Q ⊆ supp g.2 ∧ (i ∈ K → w ∈ supp r → w ∈ supp Q) := by
  induction read generalizing K σ with
  | last k act =>
    subst_vars; exact (take f act).1
  | more k act _ ih =>
    subst_vars
    obtain ⟨_, next, sub, back⟩ := take f act
    obtain ⟨Q, here, names, ok⟩ := ih next rfl
    have start := back _ _ _ here
    exact ⟨Q, start, names.trans sub, fun own => ok ((written false start).mpr own)⟩

public theorem protected_cut (f : Front M w K σ g) : Protected w K σ g :=
  ⟨no_output f, fun h => chain f h rfl⟩

end SSA.Pool.OfferNI.Proofs
