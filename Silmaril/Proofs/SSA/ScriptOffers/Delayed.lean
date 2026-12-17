module

public import Silmaril.SSA.ScriptOffers.Batch.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Contact.Round.Thms
public import Silmaril.SSA.LocalDivergence.Runs.Uniformity.Restriction.Thms

/-! Extracting scripts whose feedback is strictly after a mark. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers.Proofs

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
variable {v : Site E X}

/-- A sound target entry and marked source loop admit delayed open
source runs at *all* sufficiently large depths. New names can be
confined to any given infinite set. -/
theorem extract_delayed (sq : Square (poolEqRuns A) Q J J' sc c d τ)
    (e : Entry sc J d τ v) (sound : Sound (model A).Mt (thr A).sem E (v.names, v.pool, v.state))
    (inf : (sys (model A).Mt (thr A).sem E).Inf (shadow c v)) :
    ∃ n, ∀ m ≥ n, ∀ U : Set A, U.Infinite →
      ∃ r : Batch v c m, r.delayed ∧ ∀ i, (↑(r.xs i).1 : Set A) ⊆ ↑v.names ∪ U := by
  obtain ⟨g, frame⟩ := split_sideD16 e.head e.fit
  let L := E.loop (model A).Mt (thr A).sem c fun _ => False
  let s : Peers E := (v.pool.sansD16 v.root, g, v.state)
  let H := Square.onStarts equivariantD16 noInventD16 Heap.w1 localActD16 sq
  have st := observer_start e sq.left frame
  have can : HasStart (model A).sig X (thr A).sem ∅ v.part :=
    (HasStart.of_start (Finset.empty_subset _) st (split_fitsD16 e.head e.fit frame (Tree.rounds c 0 v.input))).cast
  have arg := Machine.supports_ret_of_supp (S := thrSigF A (thr A).Fml (model A).sig) e.input
  obtain ⟨n, late⟩ := H.ready
    ⟨subset_rfl, e.base, e.head, e.known, sound, rfl, ⟨⟨e.member, can⟩, st.part⟩,
      ⟨⟨sq.transport _ _ e.member can.cast, can.cast⟩, st.part⟩, arg, supports_ret_image sq.map e.base arg⟩
    frame inf
  refine ⟨n, fun m hm U many => ?_⟩
  let core := v.single (Tree.rounds c m v.input)
  let init : L.Q := (s, false)
  have known : Known L v.names core.2 init :=
    ⟨st.env.gate (fun _ _ _ h => h), (st.known (batch_support sq.left e.base e.input m)).pool,
      Env.gate_supports (E₀ := observer E c) st.state false⟩
  obtain ⟨w, xs, q, first, zero, tr, bound⟩ :=
    record_within (s := core) H.hE H.hsem H.hW known many (late m hm)
  have fg : w.frame 0 = g := (tr.frame 0).trans (congrArg L.part zero)
  let r : Batch v c m :=
    ⟨w, xs, fun i => (q i).1, ⟨tr.live, tr.marks, tr.frame, tr.pass, fun i => (tr.move i).1⟩,
      first, by rw [fg, zero], by rwa [fg]⟩
  have earlier (i) : (q i).2 = true → ∃ j < i, (w.line j).outside = some true := by
    induction i with
    | zero => rw [zero]; intro impossible; cases impossible
    | succ i ih =>
      rw [(tr.move i).2.1, Bool.or_eq_true]
      rintro (old | mark)
      · obtain ⟨j, lt, marked⟩ := ih old
        exact ⟨j, Nat.lt_succ_of_lt lt, marked⟩
      refine ⟨i, Nat.lt_succ_self _, ?_⟩
      cases h : (w.line i).outside <;> simp [h] at mark ⊢
      exact mark
  refine ⟨r, ?_, bound⟩
  rintro i ⟨t, x, p, o, eq⟩
  exact earlier i (((tr.move i).2.2 t x p o eq).resolve_right id)

end SSA.Designated.SC.Std.ScriptOffers.Proofs
