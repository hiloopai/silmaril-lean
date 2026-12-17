module

public import Silmaril.Proofs.SSA.RAInterference.Normalize
public import Silmaril.SSA.RAInterference.Exact.Thms

/-! Compare whole abstract denotations using exact interrupted generators. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

open RARelease.Traces

variable {t : Trace n V}

theorem generators : p.abstractDen t x ↔
    RARelease.Traces.Close AbstractStep (fun u y => Executes u.last y p u.first u.steps) t x := by
  constructor
  · intro tr
    induction tr with
    | seed _ h => exact generated h
    | step _ rule ok ih => exact .step ih rule ok
  · intro tr
    induction tr with
    | seed ok r => exact .seed ok (concrete_iff.mpr ⟨ok, executes_placed r⟩)
    | step _ rule ok ih => exact .step ih rule ok

theorem abstract_iff : Incl p.abstractDen q.abstractDen ↔
    ∀ t x, t.Valid → Executes t.last x p t.first t.steps → q.abstractDen t x := by
  constructor
  · exact fun inc t x ok r => inc t x (generators.mpr (.seed ok r))
  · intro h t x tr
    have ev := generators.mp tr
    clear tr
    induction ev with
    | seed ok r => exact h _ _ ok r
    | step _ rule ok ih => exact .step ih rule ok

theorem single [Subsingleton (Fin n)] (h : Placed w x p a xs) (ok : (Trace.mk a xs w).Valid) :
    Executes w x p a xs := by
  induction h with
  | done => simpa using ok.last
  | @skip p a μ xs t ih =>
    cases xs with
    | nil => cases t; exact .stop ok.order
    | cons _ _ => exact .skip (ih (tail_valid ok (by simp)))
  | get m hit can t ih =>
    have u := (ok.mem _ (.head _)).1
    have both := join_down (ok.first _ (.head _)) (u.causal _ hit)
    exact .get m hit can (ih (residual ok t u both))
  | @put a μ _ _ _ m new le t ih =>
    obtain ⟨_, _, low, wr⟩ := release t ok new le
    have upd : m.view = Function.update a m.loc m.time := by
      funext i; rw [Subsingleton.elim i m.loc, Function.update_self]; rfl
    exact .put m ⟨new, (low _).trans_lt wr.advance, upd, wr.valid⟩
      (ih (residual ok t wr.valid (wr.valid.causal _ new_mem)))

end SSA.RAInterference.Proofs
