module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Reading
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Preimage

/-!
# Restart from a visible finite return regardless of the residual children

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ScriptLimit

open Nom Pool SepAlg
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

namespace Proofs

variable {v : Site E X} {w : Query v Z} {k : ℕ} {side : ℕ → Peers E}

omit [Nominal A Y] [Nominal A Z] [MulAction (FinPerm A) E.Q] in
private theorem change_resume {d₀ : Z → (thr A).Tr (Y ⊕ Z)} {s t : Peers E}
    {B N : Finset A} {l : MvLbl A (Heap A) (thr A).Fml (Y ⊕ Z)} {b : Bool}
    (r : (E.resume (model A).Mt (thr A).sem (Tree.go d₀) fun _ => False).move s B N l b t)
    (no : ∀ a z p o, l ≠ .cont a (.inr z) p o) :
    (E.resume (model A).Mt (thr A).sem (Tree.go d) fun _ => False).move s B N l b t := by
  rcases r with ⟨h, flag⟩ | outside
  · refine .inl ⟨?_, flag⟩
    cases h with
    | thr rel step => exact .thr rel step
    | @resume _ _ _ _ _ x _ _ free empty parts =>
      cases x with
      | inl y => exact .resume free empty parts
      | inr z => exact (no _ _ _ _ rfl).elim
  exact .inr outside

theorem renewal (sq : Square (poolEqRuns A) Q J J' sc c d τ) {due : ℕ → Prop}
    {F : ℕ → E.Q → Z → Owned A → Prop} (h : Renewal (E := E) J sc c τ due F) :
    Plan sc J c d τ due (Site.observed (E := E) F τ) := by
  refine ⟨h.often, fun i v phase entry => ?_⟩
  obtain ⟨w, n, k, side, z, p, o, offer, len, lt, past, no, label, mark, next⟩ :=
    h.test i v entry.base entry.input entry.member ⟨_, entry.head⟩ entry.known entry.fit phase
  have read : Reading w d (· < k) side :=
    ⟨past.initial, past.active, past.frame, fun j hj => change_resume (past.next j hj) (no j hj)⟩
  have active := fun j hj => (len j).mpr hj
  obtain ⟨_, x, image, mem⟩ := preimage sq entry offer (active k lt) label
  refine ⟨w, offer, fun a => ?_⟩
  have fixed := a.final n len
  have same := (a.play.literal w.visible active fixed lt).2.2.2.1
  let cut : Cut a := ⟨k, side, read, active k lt, z, p, o, same.trans label⟩
  have peer : cut.peers = side k :=
    supported entry sq.right read k (fun _ h => h) _ (a.play.fixes active fixed (Nat.le_of_lt lt))
  refine .inr ⟨cut, i+1, Nat.lt_succ_self _, ?_, ?_⟩
  · intro m lo hi dueNow
    have eq : m = i := by omega
    exact mark (eq ▸ dueNow)
  intro σ _
  refine ⟨_, x, subset_rfl, image, mem, ?_⟩
  change F (i+1) cut.peers.2.2 (τ x) p
  rwa [peer, image]

end Proofs
end SSA.Designated.SC.Std.ScriptLimit
