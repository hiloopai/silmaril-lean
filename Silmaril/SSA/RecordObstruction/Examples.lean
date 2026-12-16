module

public import Silmaril.SSA.RecordObstruction.Thms
public import Silmaril.SSA.RuleCorrespondence.Labels
public import Silmaril.SSA.BaseStructure.Weakening.Thms

/-! Countermodel tests in Neel Krishnaswami's base calculus with a valid
weakened allocation contract. All premises can use replacement. -/

public section
open SSA SSA.Ref SSA.SepAlg SSA.BaseStructure SSA.BaseRuleRepair SSA.RecordObstruction

local notation "I" => Std.model ℕ
local notation "D" => Der (Weakening.specs ℕ) (HeapTypicality.effects ℕ)
local notation "T" => TypedEquation (Weakening.specs ℕ) (HeapTypicality.effects ℕ)
local notation "F" => Separation (Weakening.specs ℕ) (HeapTypicality.effects ℕ)

variable {Γ : Ctx Std.sig} {k l : Std.sig.LTy} {M N : LTyR I Γ k}
  {L : LTyR I Γ l} {t u : RTm I Γ l (.lab k)}

/-- Test a supposed meet failure by hiding a two-valued witness. -/
example (d : T L t u M) (e : T L t u N) (h : F L t u (M.meet N)) :
    T L.wk t.wk u.wk (tagged M N) ∧ F L t u (tagged M N).ex :=
  tag_failure (heapSubst ℕ) d e h

/-- Conversely, the witness may index an arbitrary record. -/
example (B : LTyR I (Bit :: Γ) k) (d : T L.wk t.wk u.wk B) (h : F L t u B.ex) :
    ∃ M N, T L t u M ∧ T L t u N ∧ F L t u (M.meet N) :=
  (failure_iff (heapSubst ℕ)).mpr ⟨B, d, h⟩

/-- The domains need only be comparable separately at each environment and argument. -/
example (d : T L t u M) (e : T L t u N)
    (h : ∀ γ x, M.at γ x ⊆ N.at γ x ∨ N.at γ x ⊆ M.at γ x) :
    D (.eqLab L t u (M.meet N)) := by
  apply no_crossing (heapSubst ℕ) d e
  rintro γ x ⟨p, hp, q, hq, _⟩
  exact (h γ x).elim (fun a => hp.2 (a hp.1)) (fun b => hq.2 (b hq.1))

/-- Even incomparable domains can rule out separation. The location argument
itself names a cell storing either zero or one, with arbitrary other cells. -/
example {M N : LTyR I Γ (.arr (.base .loc))} {r s : RTm I Γ l (.lab (.arr (.base .loc)))}
    (d : T L r s M) (e : T L r s N)
    (h : ∀ γ a p, p ∈ M.at γ a → p.val a = some (.num 0))
    (j : ∀ γ a p, p ∈ N.at γ a → p.val a = some (.num 1)) :
    D (.eqLab L r s (M.meet N)) :=
  no_crossing (heapSubst ℕ) d e fun γ a => different_contents (h γ a) (j γ a) (by simp)

/-- Exclusive domains can cross. The larger heap itself is the common whole. -/
example (p : Heap ℕ) (ne : p ≠ emp) : Crosses {emp} {p} :=
  ⟨emp, ⟨rfl, Ne.symm ne⟩, p, ⟨rfl, ne⟩,
    .single ⟨.inl rfl, .inr rfl, p, p, emp, join_emp p, join_comm (join_emp p)⟩⟩

/-- Even a crossing gives no separation for identical labels. -/
example : ¬ F L t t (M.meet N) :=
  fun h => h.fails (h.left.reflLab.effEqLab rfl ((M.meet N).set_set .none .none))

open Weakening RuleCorrespondence

/-- Redirecting to any existing variable and comparing nominal outcomes
cannot witness a meet separation. -/
example (x : Var Γ (.base .loc)) (d : T L t u M) (e : T L t u N) :
    EqLab L (redirect x t) (redirect x u) (M.meet N) :=
  label_meet_iff.mpr ⟨Weakening.sound (redirect_der d.equation x), Weakening.sound (redirect_der e.equation x)⟩

/-- For an arbitrary witness, the same test is already available one binder deeper. -/
example {A : Std.sig.Ty} (B : LTyR I (A :: Γ) k) (x : Var Γ (.base .loc))
    (d : T L.wk t.wk u.wk B) : EqLab L (redirect x t) (redirect x u) B.ex := by
  apply label_ex_iff.mpr
  rw [← redirect_wk, ← redirect_wk]
  exact Weakening.sound (redirect_der d.equation (.s x))
