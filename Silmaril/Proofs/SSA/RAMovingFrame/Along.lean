module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Names
import Silmaril.Proofs.SSA.RAMovingFrame.Frames
import Silmaril.Proofs.SSA.RAMovingFrame.Replay

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V] {C : Clock A}
  {x τ : A} {U U' M M' : View A} {H K : Hist A V} {w u w' : Store A V}

variable {X : Type} [Nominal A X] {c d : Tree (raSig A V).R X}
  {h k l g s t : WStore A V} {B D N : Finset A}

private theorem names (e : Tracks C h.val k.val) : supp (𝔸 := A) k ⊆ supp h := by
  rw [(wfInv A V).supp_val, (wfInv A V).supp_val]
  exact tracks_support e

private theorem framed (e : Tracks C h.val k.val) (safe : ¬ (raW A V).Faults c h)
    (vis : Visible C g.val) (j : Join h g s) (st : (raW A V).Step c s B d t)
    (j' : Join l g t) :
    ∃ m s' t', Join k g s' ∧ (raW A V).Step c s' B d t' ∧ Join m g t' ∧
      Tracks C l.val m.val ∧ ¬ (raW A V).Faults d l := by
  obtain ⟨l', jl, _, sl⟩ := raW_persInv.frame ⟨acts_true _, safe⟩ j st
  rw [join_cancel jl j'] at sl
  have unframed := raW_persInv.step_alone ⟨acts_true _, safe⟩ j st j'
  obtain ⟨m, step, em⟩ := tracks_step e unframed
  obtain ⟨s', js, _⟩ := tracks_join e vis j
  obtain ⟨t', jt, _⟩ := tracks_join em vis j'
  refine ⟨m, s', t', js, ?_, jt, em, sl⟩
  obtain ⟨a, κ, _, _, rfl, _, _, _, _, dis, _⟩ := st
  rw [WStore.w1 _ _ _ j] at dis
  have enabled := (tracks_enabled e a).mp (raW_persInv.safe ⟨acts_true _, safe⟩ (join_emp h) rfl)
  exact (raW_localAct a).persAct.step_move WStore.w1 enabled (join_emp k) step (join_emp m)
    js jt (dis.mono_right Finset.subset_union_right)

variable {E : Env A (WStore A V)} {q q' : E.Q}

/-- Replay a prefix beside the very same changing environment, with both sets of private names. -/
theorem tracks_runs (vis : ∀ q, Visible C (E.frame q).val) (e : Tracks C h.val k.val)
    (safe : ¬ (raW A V).Faults c h) (run : (raW A V).ARuns E D c h q B N d l q') :
    ∃ m, (raW A V).ARuns E D c k q B N d m q' ∧ Tracks C l.val m.val ∧
      ¬ (raW A V).Faults d l := by
  induction run generalizing k with
  | refl => exact ⟨k, .refl .., e, safe⟩
  | step j st j' dis _ ih =>
    obtain ⟨_, _, _, js, st', jt, em, sl⟩ := framed e safe (vis _) j st j'
    obtain ⟨_, r, f, sf⟩ := ih em sl
    exact ⟨_, .step js st' jt dis r, f, sf⟩
  | move mv j dis dh _ ih =>
    obtain ⟨_, jk, _⟩ := tracks_join e (vis _) j
    obtain ⟨_, r, f, sf⟩ := ih e safe
    exact ⟨_, .move mv jk dis (dh.mono_right (names e)) r, f, sf⟩

/-- Replay the full exit representative beside a visible environment. -/
theorem tracks_along_exit {z : X} (vis : ∀ q, Visible C (E.frame q).val)
    (e : Tracks C h.val k.val) (safe : ¬ (raW A V).Faults c h)
    (run : (raW A V).AExits E D c h q B N z l q') :
    ∃ m, (raW A V).AExits E D c k q B N z m q' ∧ Tracks C l.val m.val := by
  obtain ⟨m, r, f, _⟩ := tracks_runs vis e safe run.runs
  exact ⟨m, r.exits rfl, f⟩

/-- Every covered environment state remains reachable. -/
theorem tracks_covers (vis : ∀ q, Visible C (E.frame q).val) (e : Tracks C h.val k.val)
    (safe : ¬ (raW A V).Faults c h) (run : (raW A V).ACovers E D c h q q') :
    (raW A V).ACovers E D c k q q' := by
  obtain ⟨_, _, _, _, run⟩ := aCovers_iff.mp run
  obtain ⟨_, r, _⟩ := tracks_runs vis e safe run
  exact r.covers

private theorem alongDiv (vis : ∀ q, Visible C (E.frame q).val) (e : Tracks C h.val k.val)
    (safe : ¬ (raW A V).Faults c h) (dv : (raW A V).ADiv E D c h q) :
    (raW A V).ADiv E D c k q := by
  refine ADiv.coind (fun D c k q => ∃ h, Tracks C h.val k.val ∧
    ¬ (raW A V).Faults c h ∧ (raW A V).ADiv E D c h q) ⟨h, e, safe, dv⟩ ?_
  rintro D c k q ⟨h, e, safe, dv⟩
  rcases dv.unfold with bot | ⟨_, B, d, _, l, j, st, j', dis, dv'⟩
  · exact .inl bot
  obtain ⟨m, s, t, js, st', jt, em, sl⟩ := framed e safe (vis q) j st j'
  exact .inr ⟨s, B, d, t, m, js, st', jt, dis, l, em, sl, dv'⟩

/-- Divergence at a particular environment state is preserved. -/
theorem tracks_divAt (vis : ∀ q, Visible C (E.frame q).val) (e : Tracks C h.val k.val)
    (safe : ¬ (raW A V).Faults c h) (dv : (raW A V).ADivAt E D c h q q') :
    (raW A V).ADivAt E D c k q q' := by
  obtain ⟨_, _, _, _, run, dv'⟩ := aDivAt_iff.mp dv
  obtain ⟨_, r, f, sf⟩ := tracks_runs vis e safe run
  exact r.divAt (alongDiv vis f sf dv')

/-- Runs with infinitely many marked environment moves are preserved. -/
theorem tracks_infs (vis : ∀ q, Visible C (E.frame q).val) (e : Tracks C h.val k.val)
    (safe : ¬ (raW A V).Faults c h) (inf : (raW A V).AInfs E D c h q) :
    (raW A V).AInfs E D c k q := by
  refine AInfs.coind (fun D c k q => ∃ h, Tracks C h.val k.val ∧
    ¬ (raW A V).Faults c h ∧ (raW A V).AInfs E D c h q) ⟨h, e, safe, inf⟩ ?_
  rintro D c k q ⟨h, e, safe, inf⟩
  obtain ⟨B, N, d, l, q', N', q'', _, run, mv, j, dis, dh, tail⟩ := inf.unfold
  obtain ⟨m, r, f, sf⟩ := tracks_runs vis e safe run
  obtain ⟨u, jm, _⟩ := tracks_join f (vis _) j
  exact ⟨B, N, d, m, q', N', q'', u, r, mv, jm, dis, dh.mono_right (names f), l, f, sf, tail⟩

end Silmaril.Proofs.SSA.RAMovingFrame
