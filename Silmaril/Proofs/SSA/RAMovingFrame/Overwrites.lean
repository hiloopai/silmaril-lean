module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Write
import Silmaril.Proofs.SSA.RAMovingFrame.Order
import Silmaril.Proofs.SSA.RAMovingFrame.Replay

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

theorem unfoldOverwrite (p : Overwrites τ x c d) :
    c = d ∨ ∃ v b c' d', supp (𝔸 := A) b ⊆ insert x (supp v) ∧ Tree.FinSupp A d' ∧
      c = storeThen τ x v c' ∧ d = storeThen τ x b (storeThen τ x v d') ∧
      Overwrites τ x c' d' := by
  obtain ⟨L, init, next⟩ := p
  rcases next c d init with same | ⟨v, b, c', d', sub, fs, e, f, tail⟩
  · exact .inl same
  exact .inr ⟨v, b, c', d', sub, fs, e, f, L, tail, next⟩

/-- Stop rewriting after one deleted write. -/
theorem overwrite_once (hc : Tree.FinSupp A c) (names : supp (𝔸 := A) b ⊆ insert x (supp v)) :
    Overwrites τ x (storeThen τ x v c) (storeThen τ x b (storeThen τ x v c)) := by
  let L := fun u w => u = w ∨ (u = storeThen τ x v c ∧ w = storeThen τ x b (storeThen τ x v c))
  refine ⟨L, .inr ⟨rfl, rfl⟩, ?_⟩
  rintro u w (eq | ⟨e, f⟩)
  · exact .inl eq
  exact .inr ⟨v, b, c, c, names, hc, e, f, .inl rfl⟩

/-- The cut of the next iteration is above the previous one. -/
theorem appends_step (cur : Appends h.val τ x) (st : (raW A V).Step (storeThen τ x v c) h B d k) :
    AtLast k.val τ x ∧ ∀ g, SeesOld x h.val g → SeesOld x k.val g := by
  obtain ⟨_, _, ne, _, _, _, _, a, hx, ⟨U, H, t, rfl, rfl, lt, free, rfl, rfl⟩, eq⟩ := write_inv st
  obtain ⟨_, _, a', hx', last⟩ := cur
  cases a.symm.trans a'
  cases hx.symm.trans hx'
  have hist : k.val.val x = some (.hist (H.add t (v, U.set x t))) := by
    rw [eq, Store.put_val_ne _ _ ne.symm, Store.put_val_self]
  constructor
  · refine ⟨U.set x t, _, by rw [eq, Store.put_val_self], hist, ?_⟩
    rw [View.set_ts_self]
    refine ⟨by simp, fun s m => ?_⟩
    by_cases same : s = t
    · exact same.le
    rw [Hist.add_msg_ne _ _ same] at m
    exact (last _ lt free _ m).le
  · intro g old
    refine ⟨old.1, fun a z M K hz hv hk => ?_⟩
    cases hist.symm.trans hk
    by_cases same : M.ts x = t
    · simp [same]
    rw [Hist.add_msg_ne _ _ same]
    exact old.2 a z M H hz hv hx

theorem last_step (cur : AtLast h.val τ x) (st : (raW A V).Step (storeThen τ x v c) h B d k) :
    AtLast k.val τ x ∧ ∀ g, SeesOld x h.val g → SeesOld x k.val g :=
  appends_step cur.appends st

omit [DecidableEq A] [Infinite A] [Nominal A V] in
theorem visible_comp {C F : Clock A} {g : Store A V} (v : Visible C g) (u : Visible F g) :
    Visible (compose C F) g := by
  refine ⟨fun a c U key vh y => ?_, fun y H key => not_or.mpr ⟨v.2 y H key, u.2 y H key⟩⟩
  change F.time y (C.time y _) = _
  rw [v.1 a c U key vh, u.1 a c U key vh]

/-- One implementation write can always be expanded even after earlier
iterations have changed the two stores. -/
theorem expand_related {C : Clock A} (e : Tracks C h.val k.val) (hd : Tree.FinSupp A d)
    (cur : Appends h.val τ x) (names : supp (𝔸 := A) b ⊆ insert x (supp v))
    (out : Out τ x (writeF x v) h.val () l.val) :
    ∃ F m m', (raW A V).Step (storeThen τ x b (storeThen τ x v d)) k ∅ (storeThen τ x v d) m ∧
      (raW A V).Step (storeThen τ x v d) m ∅ d m' ∧ Tracks F l.val m'.val ∧
      ∀ g, SeesOld x h.val g → Visible C g → Visible F g := by
  obtain ⟨_, _, n, _, _, s, t, f, vis⟩ := expand_step hd cur names (write_step hd out)
  obtain ⟨_, s', f'⟩ := tracks_step e s
  obtain ⟨_, t', f''⟩ := tracks_step f' t
  exact ⟨compose (gap x n) C, _, _, s', t', tracks_trans f f'',
    fun g old vg => visible_comp (vis g old) vg⟩

/-- Arbitrary supported code can follow a finite or infinite rewrite. -/
theorem overwrites_bind {Y : Type} [Nominal A Y] {f : X → Tree (raSig A V).R Y}
    {s : Finset A} (hf : FunSupports (↑s : Set A) f) (p : Overwrites τ x c d) :
    Overwrites τ x (Tree.bind c f) (Tree.bind d f) := by
  let L := fun a b => ∃ c d, Overwrites τ x c d ∧ a = Tree.bind c f ∧ b = Tree.bind d f
  refine ⟨L, ⟨c, d, p, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨c, d, p, rfl, rfl⟩
  rcases unfoldOverwrite p with rfl | ⟨v, b, c', d', sub, ⟨t, ht⟩, rfl, rfl, tail⟩
  · exact .inl rfl
  refine .inr ⟨v, b, Tree.bind c' f, Tree.bind d' f, sub, ⟨t ∪ s, ?_⟩,
    ?_, ?_, c', d', tail, rfl, rfl⟩
  · rw [Finset.coe_union]; exact Tree.supports_bind ht hf
  · simp only [storeThen, Tree.bind_node]
  · simp only [storeThen, Tree.bind_node]

/-- Per-run clocks compose in the very same changing environment. -/
theorem along_trans {E : Env A (WStore A V)} {f : Tree (raSig A V).R X}
    (r : AlongReplay E c h d k) (t : AlongReplay E d k f l) : AlongReplay E c h f l := by
  refine ⟨?_, fun u => t.covers (r.covers u), fun u => t.divAt (r.divAt u),
    fun u => t.infs (r.infs u)⟩
  intro D q B N z m q' run
  obtain ⟨C, _, r', p, v⟩ := r.exits run
  obtain ⟨F, _, t', p', v'⟩ := t.exits r'
  exact ⟨compose C F, _, t', tracks_trans p p', fun q => visible_comp (v q) (v' q)⟩

end Silmaril.Proofs.SSA.RAMovingFrame
