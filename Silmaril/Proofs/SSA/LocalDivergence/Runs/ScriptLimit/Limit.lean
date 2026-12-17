module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Marks
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Reading
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Landing
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Reply

/-!
# The mark limit under compatible successive replacements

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

variable {due : ℕ → Prop} {P : ℕ → Site E X → Prop} {v : Site E X} {i : ℕ}

theorem assemble (hd : FunSupports (↑sc : Set A) d)
    (often : ∀ i, ∃ j ≥ i, due j)
    (pick : ∀ i v, P i v → Entry sc J d τ v → ∃ (w : Query v Z) (a : Reply w d τ), a.advances J due P i)
    (e : Entry sc J d τ v) (start : P i v) :
    Infs (model A).Mt (thr A).sem E v.names v.pool v.state := by
  let I := fun i (s : World E) => Known E s.1 s.2.1 s.2.2 ∧
    ∃ u : Site E X, u.represents s ∧ Entry sc J d τ u ∧ P i u
  have here : I i (v.names, v.pool, v.state) := ⟨e.known, v, ⟨subset_rfl, rfl, rfl⟩, e, start⟩
  apply limit (P := I) _ often here
  rintro i s ⟨known, v, rep, entry, h⟩
  obtain ⟨w, a, step⟩ := pick i v h entry
  rcases step with ⟨side, read, many⟩ | ⟨k, j, ge, credit, check⟩
  · exact .inl (read_forever a entry hd rep read many)
  obtain ⟨t, path, marks, sub, state, fits, atCut⟩ := land entry hd rep k
  obtain ⟨U, x, names, image, mem, next⟩ := check _ atCut
  obtain ⟨prev, sx⟩ := Finset.union_subset_iff.mp names
  obtain ⟨base, core⟩ := Finset.union_subset_iff.mp prev
  have head := landing_head atCut
  rw [← image] at head
  have kt := Known.reach Heap.w1 path known
  have kU := kt.mono (sub.trans core)
  rw [state] at kU fits
  let v' : Site E X := ⟨U, t.2.1, k.peers.2.2, v.root, x, k.part⟩
  have now : Entry sc J d τ v' := ⟨entry.base.trans base, sx, mem, head, kU, fits⟩
  exact .inr ⟨j, t, ge, ⟨kt, v', ⟨sub.trans core, rfl, state⟩, now, next⟩, path,
    fun m lo hi hm => marks (credit m lo hi hm)⟩

theorem plan_infs (sq : Square (poolEqRuns A) Q J J' sc c d τ)
    (plan : Plan sc J c d τ due P) (e : Entry sc J d τ v) (start : P i v) :
    Infs (model A).Mt (thr A).sem E v.names v.pool v.state := by
  apply assemble sq.right plan.often _ e start
  intro i v h entry
  obtain ⟨w, offer, ok⟩ := plan.test i v h entry
  obtain ⟨a⟩ := reply w sq entry offer
  exact ⟨w, a, ok a⟩

end Proofs
end SSA.Designated.SC.Std.ScriptLimit
