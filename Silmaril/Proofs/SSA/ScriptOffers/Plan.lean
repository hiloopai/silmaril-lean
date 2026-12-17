module

public import Silmaril.SSA.ScriptOffers.Plan.Defs
public import Silmaril.SSA.ScriptOffers.Continue.Thms
public import Silmaril.SSA.ScriptOffers.Delayed.Thms

/-! A T5 plan extracted from compatible source contacts. -/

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

variable {v : Site E X} {n : ℕ} (sq : Square (poolEqRuns A) Q J J' sc c d τ)

include sq in
/-- By D4 and delayed extraction, it suffices to check exposure at
arbitrarily large batch lengths. The infinite set can depend on the site
and the length. Only delayed traces respecting this bound are tested. -/
theorem contacts_of_late (late : ∀ v : Site E X, Entry sc J d τ v → Pending c v →
    ∀ n, ∃ m ≥ n, ∃ U : Set A, U.Infinite ∧ ∀ r : Batch v c m, r.delayed →
      (∀ i, (↑(r.xs i).1 : Set A) ⊆ ↑v.names ∪ U) → r.exposed τ) :
    Contacts E sc J c d τ := by
  intro v e h
  obtain ⟨n, run⟩ := extract_delayed sq e h.1 h.2
  obtain ⟨m, ge, U, many, test⟩ := late v e h n
  obtain ⟨r, mark, names⟩ := run m ge U many
  exact ⟨m, r, mark, test r mark names⟩

include sq in
/-- Parameters, the projected value and the returned part are
already visible at a feedback. -/
theorem Batch.exposed_of_support (r : Batch v c n) (e : Entry sc J d τ v)
    (hc : ∀ x p, (x, p) ∈ J → Supports (↑(sc ∪ supp (τ x) ∪ supp p) : Set A) (Tree.dagger c x)) :
    r.exposed τ := by
  intro i t x p o label
  let D := (r.script τ).seen v.names (i+1)
  have base : sc ⊆ D := e.base.trans ((r.script τ).seen_mono v.names (Nat.zero_le _))
  have ret : supp (Sum.inr (τ x) : Y ⊕ Z) ∪ (supp p ∪ supp o) ⊆ D := by
    unfold D PoolScripts.Script.seen
    simp only [Batch.script, project, label, mapLabel, Sum.map_inr, MvLbl.given]
    exact Finset.subset_union_right.trans Finset.subset_union_right
  have val : supp (τ x) ⊆ D := supports_iff_supp.mp (fun π fix => Sum.inr.inj
    ((supports_iff_supp.mpr (Finset.subset_union_left.trans ret)) π fix))
  have part : supp p ⊆ D := Finset.subset_union_left.trans (Finset.subset_union_right.trans ret)
  exact (hc _ _ (r.contact sq e label).2).mono
    (Finset.coe_subset.mpr (Finset.union_subset (Finset.union_subset base val) part))

include sq in
/-- A sufficient static test on the *source tree*. The returned
part also reveals names. No support bound on the input is required. -/
theorem contacts_of_support
    (hc : ∀ x p, (x, p) ∈ J → Supports (↑(sc ∪ supp (τ x) ∪ supp p) : Set A) (Tree.dagger c x)) :
    Contacts E sc J c d τ := by
  apply contacts_of_late sq
  intro v e _ n
  exact ⟨n, le_rfl, Set.univ, Set.infinite_univ, fun r _ _ => Batch.exposed_of_support sq r e hc⟩

include sq in
/-- A delayed exposed trace supplies the actual offer and discharges
the progress condition for every reply to it. -/
theorem Batch.advance (r : Batch v c n) (e : Entry sc J d τ v)
    (sound : Sound (model A).Mt (thr A).sem E (v.names, v.pool, v.state))
    (mark : r.delayed) (pub : r.exposed τ) (i : ℕ) :
    ∃ w : Query v Z, w.word = r.script τ ∧ w.rounds = n ∧ w.offered c τ ∧
      ∀ a : Reply w d τ, a.advances J (fun _ => True) (fun _ => Pending c) i := by
  have vis := r.visible e sq.left sq.right pub
  refine ⟨r.query vis, rfl, rfl, r.offered vis, fun a => ?_⟩
  by_cases h : ∃ j, r.feedback j
  · obtain ⟨j, t, x, p, o, eq⟩ := h
    obtain ⟨rfl, _⟩ := r.contact sq e eq
    obtain ⟨k, pos, _, _, _, _, next⟩ := r.cut sq e pub a eq
    have credit : k.marked := by
      obtain ⟨l, before, on⟩ := mark j ⟨_, _, _, _, eq⟩
      exact ⟨l, pos.symm ▸ before, on⟩
    refine .inr ⟨k, i+1, Nat.lt_succ_self _, fun _ _ _ _ => credit, fun σ land => ?_⟩
    obtain ⟨U, z, sub, image, member, _, _, inf⟩ := next σ land
    refine ⟨U, z, sub, image, member, ?_, inf⟩
    obtain ⟨_, path, _, bound, state, _, landed⟩ :=
      k.land (s := (v.names, v.pool, v.state)) e sq.right ⟨subset_rfl, rfl, rfl⟩
    have ext := bound.trans (Finset.subset_union_right.trans (Finset.subset_union_left.trans sub))
    have ok := (sound.reach path).mono ext
    rwa [Reply.landing_unique landed land, state] at ok
  exact .inl ⟨r.side, r.reading vis (fun j _ fb => h ⟨j, fb⟩), r.run.marks⟩

include sq in
/-- Each renewal pays for an actual outside mark; no interleaving
or finiteness assumption is made on the children. -/
theorem Contacts.plan (h : Contacts E sc J c d τ) :
    Plan (E := E) sc J c d τ (fun _ => True) (fun _ => Pending c) := by
  refine ⟨fun i => ⟨i, le_rfl, trivial⟩, fun i v pending e => ?_⟩
  obtain ⟨_, run, delayed, pub⟩ := h v e pending
  obtain ⟨w, _, _, offer, next⟩ := Batch.advance sq run e pending.1 delayed pub i
  exact ⟨w, offer, next⟩

end SSA.Designated.SC.Std.ScriptOffers.Proofs
