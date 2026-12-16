module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Names
import Silmaril.Proofs.SSA.RAMovingFrame.Frames
import Silmaril.Proofs.SSA.RAMovingFrame.History

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V] {C : Clock A}
  {x τ : A} {U U' M M' : View A} {H K : Hist A V} {w u w' : Store A V}

variable {D : Clock A}

omit [DecidableEq A] [Infinite A] in
private theorem behindComp {T : View A} (h : Behind C U U') (k : Behind D U' T) :
    Behind (compose C D) U T := by
  intro a
  refine ⟨(k a).1.trans ((D.strict a).monotone (h a).1), fun n => ?_⟩
  rw [(k a).2 (fun p => n (.inr p)), (h a).2 (fun p => n (.inl p))]
  rfl

private theorem historyComp {L : Hist A V} (h : History C x H K) (k : History D x K L) :
    History (compose C D) x H L := by
  constructor
  · intro t b U hit
    obtain ⟨_, hit', hu⟩ := h.hit hit
    obtain ⟨_, hit'', hu'⟩ := k.hit hit'
    exact ⟨_, hit'', behindComp hu hu'⟩
  · exact fun n => k.vacant (h.vacant n)
  · intro t free
    have fq := h.vacant free
    change D.time x (C.time x (t + 1)) = _
    rw [h.succ t free] at fq ⊢
    exact k.succ _ fq
  · intro s b U hit
    obtain ⟨_, _, _, hit', sub, hu⟩ := k.cover hit
    obtain ⟨t, z, M, hit'', sub', hu'⟩ := h.cover hit'
    exact ⟨t, z, M, hit'', sub.trans (Finset.insert_subset (Finset.mem_insert_self ..) sub'),
      behindComp hu' hu⟩

/-- Reflexivity for any choice of locations where views may move. -/
theorem tracks_refl (loose : A → Prop) (w : Store A V) : Tracks (unshifted loose) w w := by
  intro x
  exact cells_same (fun _ => rfl) (fun _ _ _ _ _ => ⟨le_rfl, fun _ => rfl⟩)

/-- Composing embeddings preserves the vacant-successor and hidden-name conditions. -/
theorem tracks_trans (h : Tracks C w u) (k : Tracks D u w') : Tracks (compose C D) w w' := by
  intro x
  have a := h x
  have b := k x
  generalize w.val x = y at *
  generalize u.val x = z at *
  generalize w'.val x = t at *
  cases a with
  | absent p =>
    cases b with | absent q => exact .absent (by simp [compose, p, q])
  | view p m =>
    cases b with | view q n => exact .view (by simp [compose, p, q]) (behindComp m n)
  | hist p =>
    cases b with | hist q => exact .hist (historyComp p q)

/-- Current-heap observations are closed under forward views and message deletion. -/
theorem tracks_sc (e : Tracks C w u) (wf : WF w) {σ : A → Option V}
    (sc : SC u τ σ) : SC w τ σ := by
  obtain ⟨U', a', null, heap⟩ := sc
  obtain ⟨U, a⟩ := (cells_shape (e τ)).2.1.mpr ⟨_, a'⟩
  obtain ⟨_, a'', hu, _⟩ := tracks_view e a
  cases a'.symm.trans a''
  refine ⟨U, a, null, fun x ne => ?_⟩
  rcases heap x ne with ⟨null, empty⟩ | ⟨v, K, M', eq, k, last, msg⟩
  · exact .inl ⟨null, (cells_shape (e x)).1.mpr empty⟩
  obtain ⟨H, h⟩ := (cells_shape (e x)).2.2.mpr ⟨_, k⟩
  obtain ⟨_, k', pair⟩ := tracks_hist e h
  cases k.symm.trans k'
  have seen := wf τ _ U a rfl x H h
  obtain ⟨⟨b, M⟩, bh⟩ := Option.ne_none_iff_exists'.mp seen
  obtain ⟨_, bk, _⟩ := pair.hit bh
  have same := le_antisymm (last.2 _ (by rw [bk]; exact Option.some_ne_none _)) (hu x).1
  rw [same, msg] at bk
  obtain rfl := (Prod.mk.inj (Option.some.inj bk)).1
  refine .inr ⟨_, H, M, eq, h, ⟨seen, ?_⟩, bh⟩
  intro t m
  obtain ⟨⟨b, T⟩, hit⟩ := Option.ne_none_iff_exists'.mp m
  obtain ⟨_, mt, _⟩ := pair.hit hit
  apply (C.strict x).le_iff_le.mp
  rw [same]
  exact last.2 _ (by rw [mt]; exact Option.some_ne_none _)

end Silmaril.Proofs.SSA.RAMovingFrame
