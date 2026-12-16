module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Along
import Silmaril.Proofs.SSA.RAMovingFrame.Order
import Silmaril.Proofs.SSA.RAMovingFrame.Overwrites
import Silmaril.Proofs.SSA.RAMovingFrame.Interrupted
import Silmaril.Proofs.SSA.RAMovingFrame.Nominal

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X Y : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y]
  {F : WStore A V → Prop} {h k l : WStore A V} {c d : Tree (raSig A V).R X}
  {E : Env A (WStore A V)} {D B N s : Finset A} {q q' : E.Q} {C : Clock A}

theorem frame_tracks (vis : ∀ q, Visible C (E.frame q).val)
    (rel : Tracks C h.val k.val) (safe : ¬ (raW A V).Faults c h) :
    FrameReplay E D q c h c k := by
  refine ⟨?_, tracks_covers vis rel safe, tracks_divAt vis rel safe, tracks_infs vis rel safe⟩
  intro B N z l q' ex
  obtain ⟨m, e, p⟩ := tracks_along_exit vis rel safe ex
  exact ⟨C, m, e, p, vis⟩

theorem frame_trans {t : Tree (raSig A V).R X} (a : FrameReplay E D q c h d k)
    (b : FrameReplay E D q d k t l) : FrameReplay E D q c h t l := by
  refine ⟨?_, fun r => b.covers (a.covers r), fun r => b.divAt (a.divAt r),
    fun r => b.infs (a.infs r)⟩
  intro B N z m q' r
  obtain ⟨C, _, t, p, v⟩ := a.exits r
  obtain ⟨G, _, u, p', v'⟩ := b.exits t
  exact ⟨compose C G, _, u, tracks_trans p p', fun q => visible_comp (v q) (v' q)⟩

/-- Each concrete replay specializes to a replay in a named environment. -/
theorem named_of_along (a : ∀ E : Env A (WStore A V), (∀ q, F (E.frame q)) → AlongReplay E c h d h) :
    NamedReplay F s c d h := by
  intro E _ frames D q _ _ _ _ _
  have p := a E frames
  exact ⟨p.exits, p.covers, p.divAt, p.infs⟩

/-- Syntactic overwrite elimination supplies the body comparison even when
the unchanged continuation allocates or the writes repeat forever. -/
theorem named_overwrites {τ x : A} (p : Overwrites τ x c d) (cur : Appends h.val τ x)
    (safe : ¬ (raW A V).Faults c h) (old : ∀ g, F g → SeesOld x h.val g.val) :
    NamedReplay F s c d h := by
  exact named_of_along fun E frames => overwrites_along p cur safe (fun q => old _ (frames q))

omit [Infinite A] in
theorem grown (sD : s ⊆ D) : s ⊆ D ∪ B ∪ N :=
  sD.trans (Finset.subset_union_left.trans Finset.subset_union_left)

theorem bindCovers {g : X → Tree (raSig A V).R Y}
    (hg : FunSupports (↑s : Set A) g) (sD : s ⊆ D) (r : (raW A V).ACovers E D c h q q') :
    (raW A V).ACovers E D (Tree.bind c g) h q q' := by
  obtain ⟨_, _, _, _, r⟩ := aCovers_iff.mp r
  exact (r.bind_left hg sD).covers

theorem bindDivAt {g : X → Tree (raSig A V).R Y}
    (hg : FunSupports (↑s : Set A) g) (sD : s ⊆ D) (r : (raW A V).ADivAt E D c h q q') :
    (raW A V).ADivAt E D (Tree.bind c g) h q q' := by
  obtain ⟨_, _, _, _, r, dv⟩ := aDivAt_iff.mp r
  exact (r.bind_left hg sD).divAt (dv.bind_left hg (grown sD))

/-- Sequence a second rewrite, whose applicability is tested only on
ordinary exits of the implementation prefix. -/
theorem named_bind {f g : X → Tree (raSig A V).R Y}
    (hc : Supports (↑s : Set A) c) (hg : FunSupports (↑s : Set A) g)
    (safe : ¬ (raW A V).Faults c h) (ref : NamedReplay F s c d h)
    (next : ∀ B z l, (raW A V).Exits c h B z l →
      NamedReplay F (s ∪ supp z) (f z) (g z) l ∧ ¬ (raW A V).Faults (g z) l) :
    NamedReplay F s (Tree.bind c f) (Tree.bind d g) h := by
  intro E _ frames D q sD part env state fit
  have known : AKnown E D c h q := ⟨env, hc.mono (Finset.coe_subset.mpr sD), part, state⟩
  have pre := ref E frames D q sD part env state fit
  have follow {B N z l q'} (e : (raW A V).AExits E D c h q B N z l q') :
      ∃ m, (raW A V).AExits E D d h q B N z m q' ∧
        FrameReplay E (D ∪ B ∪ N) q' (f z) l (g z) m := by
    obtain ⟨C, m, ex, tr, vis⟩ := pre.exits e
    obtain ⟨a, good⟩ := next _ _ _ (project_exit e safe)
    have fin := e.known raW_noInvent WStore.w1 known
    exact ⟨m, ex, frame_trans (a E frames _ _ (Finset.union_subset (grown sD) fin.supp_ret)
      fin.part fin.env fin.state (e.fits fit)) (frame_tracks vis tr good)⟩
  constructor
  · intro B N y l q' ex
    obtain ⟨_, _, _, _, _, _, _, first, last, rfl, rfl⟩ := ex.of_bind raW_noInvent WStore.w1 rfl known
    obtain ⟨_, e, a⟩ := follow first
    obtain ⟨C, m, u, tr, v⟩ := a.exits last
    exact ⟨C, m, e.bind hg sD u, tr, v⟩
  · intro q' cov
    obtain ⟨_, _, _, _, r⟩ := aCovers_iff.mp cov
    rcases r.of_bind raW_noInvent WStore.w1 rfl known with
      ⟨_, u, _⟩ | ⟨_, _, _, _, _, _, _, e, u, _⟩
    · exact bindCovers hg sD (pre.covers u.covers)
    obtain ⟨_, d, a⟩ := follow e
    exact (d.bind_ret hg sD).covers_of (a.covers u.covers)
  · intro q' dv
    obtain ⟨_, _, _, _, r, tail⟩ := aDivAt_iff.mp dv
    rcases r.of_bind raW_noInvent WStore.w1 rfl known with
      ⟨_, u, rfl⟩ | ⟨_, _, _, _, _, _, _, e, u, rfl, rfl⟩
    · rcases tail.of_bind raW_noInvent WStore.w1 (u.known raW_noInvent WStore.w1 known) with
        dv | ⟨_, z, l, ex, dv⟩
      · exact bindDivAt hg sD (pre.divAt (u.divAt dv))
      obtain ⟨_, d, a⟩ := follow ((u.trans ex.of_still.runs).exits rfl)
      apply (d.bind_ret hg sD).divAt_of
      apply a.divAt
      apply ADiv.divAt
      simpa [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using dv
    obtain ⟨_, d, a⟩ := follow e
    apply (d.bind_ret hg sD).divAt_of
    apply a.divAt
    apply u.divAt
    simpa [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using tail
  · intro i
    rcases i.of_bind raW_noInvent WStore.w1 known with inf | ⟨_, _, _, _, _, e, inf⟩
    · exact (pre.infs inf).bind_left hg sD
    obtain ⟨_, d, a⟩ := follow e
    exact (d.bind_ret hg sD).infs (a.infs inf)

/-- Even faulting trees replay themselves. -/
theorem named_refl (c : Tree (raSig A V).R X) (h : WStore A V) : NamedReplay F s c c h := by
  intro E _ _ _ _ _ _ _ _ _
  exact ⟨fun ex => ⟨_, _, ex, tracks_refl (fun _ => False) _,
    fun _ => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => id⟩⟩, id, id, id⟩

/-- Two changes under the same frame restriction compose. -/
theorem named_trans {u : Tree (raSig A V).R X} (a : NamedReplay F s c d h)
    (b : NamedReplay F s d u h) : NamedReplay F s c u h := by
  intro E _ frames D q sD part env state fit
  exact frame_trans (a E frames D q sD part env state fit) (b E frames D q sD part env state fit)

end Silmaril.Proofs.SSA.RAMovingFrame
