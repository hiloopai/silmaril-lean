module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Names
import Silmaril.Proofs.SSA.RAMovingFrame.History

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V] {C : Clock A}
  {x τ : A} {U U' M M' : View A} {H K : Hist A V} {w u w' : Store A V}

private theorem fromView (e : Tracks C w u) {c : Cell A V}
    (key : u.val x = some c) (view : c.HasView U') :
    ∃ d U, w.val x = some d ∧ d.HasView U ∧ Behind C U U' := by
  have k := e x
  rw [key] at k
  generalize w.val x = opt at *
  cases k with
  | view _ b => cases view; exact ⟨_, _, rfl, rfl, b⟩
  | hist h =>
    obtain ⟨_, _, msg⟩ := view
    obtain ⟨t, b, U, hm, _, le⟩ := h.cover msg
    exact ⟨_, U, rfl, ⟨t, b, hm⟩, le⟩

omit [Infinite A] [Nominal A V] in
private theorem fromUnion {g : Store A V} {c : Cell A V} (eq : (w.union g).val x = some c) :
    w.val x = some c ∨ g.val x = some c := by
  rw [Store.union_val] at eq
  cases e : w.val x with
  | none => right; simpa [e] using eq
  | some a => left; simpa [e] using eq

theorem cells_same {a : Option (Cell A V)} (plain : ∀ t, C.time x t = t)
    (same : ∀ c U, a = some c → c.HasView U → Behind C U U) : Cells C x a a := by
  cases a with
  | none => exact .absent plain
  | some c =>
    cases c with
    | view U => exact .view plain (same _ _ rfl rfl)
    | hist H =>
      apply Cells.hist
      constructor
      · intro t v U msg
        exact ⟨U, by rwa [plain], same _ _ rfl ⟨t, v, msg⟩⟩
      · intro t m; rwa [plain]
      · intro t _; rw [plain, plain]
      · intro t v U msg
        exact ⟨t, v, U, msg, Finset.subset_insert _ _, same _ _ rfl ⟨t, v, msg⟩⟩

/-- A visible frame still joins and the whole stores track each other. -/
theorem tracks_join {h k g l : WStore A V} (e : Tracks C h.val k.val)
    (vis : Visible C g.val) (j : Join h g l) :
    ∃ m, Join k g m ∧ Tracks C l.val m.val := by
  have hj : Join h.val g.val l.val := j
  have dis : ∀ x, k.val.val x = none ∨ g.val.val x = none :=
    fun x => (hj.1 x).imp_left (cells_shape (e x)).1.mp
  have wf : WF (k.val.union g.val) := by
    intro a c U ac cv x H hx
    rcases fromUnion ac with ak | ag <;> rcases fromUnion hx with xk | xg
    · exact k.property a c U ak cv x H xk
    · obtain ⟨d, U₀, hd, hv, le⟩ := fromView e ak cv
      have empty := Store.join_none (join_comm hj) (by rw [xg]; exact Option.some_ne_none _)
      rw [(le x).2 (vis.2 x H xg), tracks_absent e empty]
      exact l.property a d U₀ (Store.join_val hj hd) hv x H (Store.join_val (join_comm hj) xg)
    · obtain ⟨K, key⟩ := (cells_shape (e x)).2.2.mpr ⟨H, xk⟩
      obtain ⟨_, key', hk⟩ := tracks_hist e key
      rw [xk] at key'
      cases key'
      have m := l.property a c U (Store.join_val (join_comm hj) ag) cv x K (Store.join_val hj key)
      obtain ⟨⟨b, M⟩, msg⟩ := Option.ne_none_iff_exists'.mp m
      obtain ⟨_, matchMsg, _⟩ := hk.hit msg
      rw [vis.1 a c U ag cv x] at matchMsg
      rw [matchMsg]
      exact Option.some_ne_none _
    · exact g.property a c U ag cv x H xg
  refine ⟨⟨_, wf⟩, ⟨dis, rfl⟩, ?_⟩
  intro x
  change Cells C x (l.val.val x) ((k.val.union g.val).val x)
  rw [hj.2, Store.union_val, Store.union_val]
  rcases hj.1 x with hx | gx
  · rw [hx, (cells_shape (e x)).1.mp hx]
    apply cells_same (tracks_absent e hx)
    intro c U key v a
    rw [vis.1 x c U key v a]
    exact ⟨le_rfl, fun _ => rfl⟩
  · simpa [gx] using e x

end Silmaril.Proofs.SSA.RAMovingFrame
