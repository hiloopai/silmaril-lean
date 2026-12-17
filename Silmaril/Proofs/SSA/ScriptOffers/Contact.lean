module

public import Silmaril.SSA.ScriptOffers.Batch.Thms

/-! Tracking the real returned input and the unique id of a collection. -/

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
variable {v : Site E X} {n i : ℕ} {t : A} {x : X} {p : Owned A} {o : Option (thr A).Fml}
  (r : Batch v c n)

omit [Nominal A X] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
private theorem at_contact (h : (r.word.line i).label = .cont t (.inr x) p o) :
    ∃ u, (sys (model A).Mt (thr A).sem (observer E c)).Reach ((r.xs i).withEnv (r.side i)) u ∧
      u.2.1.out.val t = some (.inr x, p) ∧ (r.xs (i+1)).2.pool.val t = none ∧
      (r.xs (i+1)).2.out.val t = none := by
  let L := observer E c
  have step := r.run.pass i
  rw [r.run.frame, r.run.frame] at step
  obtain ⟨u, walk, mv⟩ := (PoolScripts.pass_iff L.part (fun _ _ _ l _ => l = .cont t (.inr x) p o)
    (r.word.line i).outside).mpr ⟨_, _, _, h, step⟩
  change (sys (model A).Mt (thr A).sem L).SReach _ u at walk
  refine ⟨u, walk.reach, ?_⟩
  generalize (r.xs (i+1)) = target at mv ⊢
  obtain ⟨_, _⟩ := target
  cases mv with
  | mk fit eq event _ _ =>
    cases event <;> cases eq
    have out : _ := FMap.mem_dom_of_eq_some (by assumption : _ = some (Sum.inr x, p))
    exact ⟨by assumption, FMap.val_eq_none (fun id => Finset.disjoint_left.mp fit.out id out),
      FMap.val_erase_self _ _⟩


/-- A feedback collection identifies the original root and the *actual*
source input paired with its part in the invariant. -/
theorem Batch.contact (sq : Square (poolEqRuns A) Q J J' sc c d τ) (e : Entry sc J d τ v)
    (h : (r.word.line i).label = .cont t (.inr x) p o) : t = v.root ∧ (x, p) ∈ J := by
  obtain ⟨u, path, out, _⟩ := at_contact r h
  have all := (r.run.reach (Nat.zero_le i)).trans path
  rw [r.first, r.initial] at all
  have st := observer_start e sq.left r.frame
  have rounds := ValidRuns.rounds Heap.w1
    (Ref.Model.mt_persAct (I := model A) localActD16 Heap.w1)
    (Ref.Model.mt_equivariant (I := model A) equivariantD16)
    (Ref.Model.mt_noInvent (I := model A) noInventD16 Heap.w1) (thr A).sem_smul
    (J := Machine.namesPost J) (fun _ _ sub _ h => ⟨h.1, h.2.trans sub⟩) sq.left
    (fun D a p base arg mem => (sq.valid D a p base arg mem).conseq
      (by rintro _ ⟨y | x, p⟩ h <;> first | exact trivial | exact h)
      (fun _ => subset_rfl))
    n e.base (Machine.supports_ret_of_supp e.input) ⟨e.member, (Cfg.supports_thr e.known.pool e.head).2.2⟩
  have alive := (rounds.valid Heap.w1 subset_rfl st (stopOk_empty _)
    (split_fitsD16 e.head e.fit r.frame _)).reach all
  obtain ⟨id, mem⟩ := alive.here.2.out _ _ _ out
  exact ⟨id, mem.1⟩

/-- After collection that id is reserved but absent from both maps of
the open pool. Surviving threads cannot use it for a fresh fork. -/
theorem Batch.unique (sq : Square (poolEqRuns A) Q J J' sc c d τ) (e : Entry sc J d τ v)
    {j : ℕ} (h : r.feedback i) (k : r.feedback j) : i = j := by
  have apart : ∀ i j, i < j → r.feedback i → r.feedback j → False := by
    rintro i j lt ⟨t, _, _, _, a⟩ ⟨u, _, _, _, b⟩
    obtain ⟨rfl, _⟩ := Batch.contact r sq e a
    obtain ⟨rfl, _⟩ := Batch.contact r sq e b
    obtain ⟨_, _, _, off, gone⟩ := at_contact r a
    obtain ⟨_, path, out, _⟩ := at_contact r b
    have names := reach_names (r.run.reach (Nat.zero_le (i+1)))
    rw [r.first] at names
    have vacant : Gone v.root ((r.xs (i+1)).withEnv (r.side (i+1))) :=
      ⟨names (Cfg.supports_thr e.known.pool e.head).1, off, gone⟩
    have after := vacant.reach ((r.run.reach lt).trans path)
    rw [after.2.2] at out
    cases out
  exact le_antisymm (le_of_not_gt fun g => apart _ _ g k h) (le_of_not_gt fun g => apart _ _ g h k)

end SSA.Designated.SC.Std.ScriptOffers.Proofs
