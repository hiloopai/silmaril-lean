module

public import Silmaril.Proofs.SSA.Refinement.StopTransfer.Probe
public import Silmaril.SSA.Refinement.RunValidity.Runs

/-! A fresh, joinable id for a principal thread in Neel Krishnaswami's pool model.
Independent proof for *ssa-v2*, invariant-safety §§1.1, 4, 6. -/

@[expose] public section

namespace SSA.Refinement.StopTransfer.Proofs

open Nom SepAlg Pool Filter
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] {S : ActSig.{u}}

variable [Infinite A] [NomSepAlg A W] [Nominal A F]
  {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {t a i : A} {φ : F} {p r g z : Part A W F}
  {c : Tree (thrSigF A F S).R X}

variable {T U : Tbl A W F} {l : Lbl A W F} {b : Part A W F}

/-- Only a stop of the right id can create a stopped entry. -/
private theorem table_before (h : TAct sem T p l U b) (no : ∀ r, l ≠ .stop a r)
    (tab : U.th.val a = some (φ, .stopped r)) : T.th.val a = some (φ, .stopped r) := by
  cases h with
  | fork i _ _ _ =>
    by_cases ha : a = i
    · simp [Tbl.thIns, ha] at tab
    · simpa [Tbl.thIns, ha] using tab
  | stop i _ pq _ _ _ =>
    have ha : a ≠ i := fun he => no pq (he ▸ rfl)
    simpa [Tbl.thIns, ha] using tab
  | join i _ _ _ _ _ | detach i _ _ _ _ _ _ =>
    by_cases ha : a = i
    · simp [Tbl.thDel, ha] at tab
    · simpa [Tbl.thDel, ha] using tab
  | newlock | acquire | release | destroy => exact tab

private theorem move_before {m : MvLbl A W F X} (h : Move sem σ g m τ b)
    (no : ∀ r, m ≠ .node (.stop a r)) (tab : τ.th.val a = some (φ, .stopped r)) :
    σ.th.val a = some (φ, .stopped r) := by
  cases h with
  | quiet | cont => exact tab
  | node h _ =>
    cases h with
    | gone => exact tab
    | fork _ _ ha _ | stop _ _ _ _ _ ha | node _ ha =>
      exact table_before ha (fun r he => no r (congrArg MvLbl.node he)) tab

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {E : Pool.Env A W F X} {u v : Finset A × Cfg A S W F X × E.Q}
  {D K : Finset A} {q : E.Q}

private theorem step_before {B N : Finset A} (h : Step M sem σ g i B N τ)
    (tab : τ.th.val a = some (φ, .stopped r)) :
    σ.th.val a = some (φ, .stopped r) ∨
      (i = a ∧ ∃ κ, σ.pool.val a = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r)) := by
  cases h with
  | base | stopRest | ret => exact .inl tab
  | fork _ _ _ _ _ _ ha _ _ | join _ ha | detach _ ha | newlock _ ha
  | acquire _ ha | release _ ha | destroy _ ha =>
    exact .inl (table_before ha (by simp) tab)
  | stop hi _ _ _ =>
    by_cases eq : a = i
    · subst i
      simp only [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, Tbl.thIns, FMap.val_insert_self,
        Option.some.injEq, Prod.mk.injEq, ThrE.stopped.injEq] at tab
      rw [tab.2] at hi
      exact .inr ⟨rfl, _, hi⟩
    · exact .inl (by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, Tbl.thIns, eq] using tab)

omit [∀ k, Nominal A (S.Ret k)] in
private theorem joined (h : Move sem σ g (.node (.join a r)) τ b) :
    ∃ φ, σ.th.val a = some (φ, .stopped r) := by
  cases h with
  | node ha _ =>
    obtain ⟨φ, _, _, ht, _⟩ := (ha.tact_of_plain trivial).join_inv
    exact ⟨φ, ht⟩

/-- In any run of the probe, a stopped entry or a completed collection
traces back to an actual stop step of the distinguished thread. -/
theorem origin {v : RunValidity.State S (probe E t a φ)}
    (init : σ.th.val a = some (φ, .running))
    (hr : (sys M sem (probe E t a φ)).Reach (D, σ, .inl q) v)
    (hit : (∃ ψ, v.2.1.th.val a = some (ψ, .stopped r)) ∨ (∃ g, v.2.2 = .inr (r, g))) :
    ∃ x y, (sys M sem (probe E t a φ)).Reach (D, σ, .inl q) x ∧
      RunValidity.StopStep M sem (probe E t a φ) a r x y := by
  induction hr with
  | refl => simp [init] at hit
  | tail pre tr ih =>
    rcases tr with st | ⟨_, mv⟩
    · cases st with
      | mk hf st fresh =>
        rcases hit with ⟨ψ, he⟩ | done
        · rcases step_before st he with old | ⟨rfl, κ, node⟩
          · exact ih (.inl ⟨ψ, old⟩)
          · exact ⟨_, _, pre, .mk node hf st fresh⟩
        · exact ih (.inr done)
    · cases mv with
      | mk _ hm mv _ _ =>
        cases hm with
        | follow _ no =>
          rcases hit with ⟨ψ, he⟩ | ⟨_, he⟩
          · exact ih (.inl ⟨ψ, move_before mv no he⟩)
          · cases he
        | collect =>
          rcases hit with ⟨ψ, he⟩ | ⟨_, he⟩
          · exact ih (.inl ⟨ψ, move_before mv (by simp) he⟩)
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (Sum.inr.inj he)
            exact ih (.inl (joined mv))

end SSA.Refinement.StopTransfer.Proofs
