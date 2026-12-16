module

public import Silmaril.Proofs.SSA.RARelease.Overwrite.Split
import Silmaril.Proofs.SSA.RARelease.Sequence.Soundness

/-! Mumble the two writes into one transition, then apply Absorb.
Compositional closure lets this seed argument cover all interruptions. -/

@[expose] public section

namespace SSA.RARelease.Overwrite.Proofs

open RADKL Traces Sequence Sequence.Proofs
variable {n : ℕ} {V X : Type} {μ : Mem n V} {a : View n} {m : Msg n V} {t : Trace n V}

theorem redundant (P : Traces.Beh n V X) :
    Traces.Close All (Traces.Close Rule P) = Traces.Close All P := by
  funext t x
  apply propext
  constructor
  · intro r
    induction r with
    | seed ok h =>
      clear ok
      induction h with
      | seed ok gen => exact .seed ok gen
      | step _ rule ok ih => exact .step ih (.inl rule) ok
    | step _ rule ok ih => exact .step ih rule ok
  · intro r
    induction r with
    | seed ok h => exact .seed ok (.seed ok h)
    | step _ rule ok ih => exact .step ih rule ok

private theorem seed (hm : ValidMem μ) (ha : Down μ a) (wr : Publishes μ a m) (v : V) :
    twice m.loc v m.val ⟨a, [(μ, extend μ m)], m.view⟩ () := by
  classical
  obtain ⟨d, e, key, value, eq, left, right, dov⟩ := split hm ha wr v
  have ek : e.loc = m.loc := by simpa using congrArg Msg.loc eq
  have ev : e.val = m.val := by simpa using congrArg Msg.val eq
  have view : e.view = m.view := by simpa using congrArg Msg.view eq
  obtain ⟨ok, one⟩ := one_put hm ha left
  obtain ⟨ok', two⟩ := one_put left.valid (left.valid.causal _ in_extend) right
  rw [key, value] at one
  rw [ek, ev] at two
  have h₁ : write m.loc v _ () := Traces.Close.seed ok one
  have h₂ : write m.loc m.val _ () := Traces.Close.seed ok' two
  obtain ⟨valid, tr⟩ := join (K := fun _ => write m.loc m.val) ok ok' h₁ h₂
  let site : Site n V := ⟨a, [], μ, μ, [], m.view⟩
  have new : e ∉ μ := fun h => right.new (subset_extend h)
  have fresh {f} (h : f ∉ μ) : site.fresh f := ⟨h, by simp [site]⟩
  have rule := AbstractStep.absorb site d e (fresh left.new) (fresh new) (fresh (eq.symm ▸ wr.new))
    left.new new dov
  have inEq : site.fill [d, e] = ⟨a, [(μ, extend (extend μ d) e)], e.view⟩ := by
    simp [site, Site.fill, extend, view, Finset.insert_comm]
  have outEq : site.fill [m] = ⟨a, [(μ, extend μ m)], m.view⟩ := by simp [site, Site.fill, extend]
  rw [eq, inEq, outEq] at rule
  exact .step (.seed valid tr) (.inr rule) (one_put hm ha wr).1

theorem absorb (i : Fin n) (v w : V) : Incl (write i w) (twice i v w) := by
  classical
  unfold write store
  rw [redundant]
  intro t x tr
  induction tr with
  | @seed t _ ok hit =>
    obtain ⟨μ, m, steps, new, rfl, rfl, eq, upd⟩ := hit
    obtain ⟨a, _, b⟩ := t
    dsimp at steps eq upd
    subst b
    subst_vars
    have h := ok.mem (μ, extend μ m) (by simp [extend])
    have adv := (ok.bound (μ, extend μ m) (by simp [extend]) m in_extend new).2.2
    exact seed h.1 (ok.first _ (List.mem_singleton_self _)) ⟨new, adv, upd, h.2.1⟩ v
  | step _ rule ok ih => exact .step ih rule ok

end SSA.RARelease.Overwrite.Proofs
