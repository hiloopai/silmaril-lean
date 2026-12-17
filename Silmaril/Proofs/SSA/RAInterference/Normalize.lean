module

public import Silmaril.Proofs.SSA.RAInterference.Suffix

/-! Normalize all releases, restoring their original views in reverse order by Tighten. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

private def Normalizes (p : Prog n V X) :=
  ∀ a w x xs, Placed w x p a xs → (Trace.mk a xs w).Valid → Core p a w x xs

private def Children : Prog n V X → Prop
  | .ret _ => True
  | .get _ k => ∀ v, Normalizes (k v)
  | .put _ _ k => Normalizes k

private theorem normalize_step (children : Children p) : Normalizes p := by
  intro a w x xs h ok
  induction h with
  | done => simpa using ok.last
  | @skip p a μ xs tail ih =>
    cases xs with
    | nil =>
      cases tail with
      | done le => exact .run ok (.stop le)
    | cons s ys =>
      obtain ⟨θ, ρ⟩ := s
      have h := ih children (tail_valid ok (by simp))
      exact h.skip (ok.mem _ (.head _)).1 (ok.first _ (.head _))
        ((List.pairwise_cons.mp ok.grows).1 _ (.head _))
  | get m hit can t _ =>
    have v := (ok.mem _ (.head _)).1
    have ha := ok.first _ (.head _)
    have u := residual ok t v (join_down ha (v.causal m hit))
    exact (children m.val _ _ _ _ t u).get ha hit can
  | put m new le t _ =>
    have v := (ok.mem _ (.head _)).1
    have ha := ok.first _ (.head _)
    obtain ⟨c, hc, low, wr⟩ := release t ok new le
    obtain ⟨d, wd, up⟩ := minimal_write v ha low hc wr
    have u := residual ok t wr.valid (wr.valid.causal m new_mem)
    obtain ⟨_, _, step, valid, rest⟩ := suffix up wd new u t
    have exactPut := (children _ _ _ _ rest valid).put v ha wd
    rw [up.loc, up.val] at exactPut
    exact .step exactPut step ok

private theorem normalize (p : Prog n V X) : Normalizes p := by
  induction p with
  | ret => exact normalize_step True.intro
  | get _ _ ih => exact normalize_step ih
  | put _ _ _ ih => exact normalize_step ih

theorem generated {t : Trace n V} (tr : p.concrete t x) :
    RARelease.Traces.Close AbstractStep (fun u y => Executes u.last y p u.first u.steps) t x := by
  obtain ⟨a, xs, w⟩ := t
  obtain ⟨v, pl⟩ := placed_of_concrete tr
  have h := normalize p a w x xs pl v
  clear tr pl v
  induction h with
  | run v r => exact .seed v r
  | step _ up v ih => exact .step ih (up.step []) v

end SSA.RAInterference.Proofs
