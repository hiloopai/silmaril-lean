module

public import Silmaril.SSA.ThreadLaws.Nontermination.Defs
import Silmaril.Proofs.SSA.ThreadLaws.Nontermination.Closed

/-!
# Nontermination and local exchange in Neel Krishnaswami's *SSA v2*

New proofs and witnesses for `notes/concurrent/equations.md` §4.13 at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the [guide](../Commute/README.md).
-/

public section

namespace Silmaril.SSA.ThreadLaws.Nontermination

open _root_.SSA Nom Ref SepAlg Std
open Silmaril.SSA.ThreadLaws.Commute
open scoped ProdAlg

local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

/-- Both prefixes are local. -/
theorem locals : spin.Local ∧ free.Local := ⟨⟨trivial, trivial⟩, trivial⟩

/-- Either choice of child has a precise formula as its precondition. -/
theorem precise_inputs (γ : (model ℤ).env Γ) :
    Precise T.sem (owns.at γ) ∧ Precise T.sem (empty.at γ) :=
  ⟨Std.precise _, Std.precise _⟩

/-- The separating conjunction with the empty part in either order simplifies to `owns`. -/
theorem preconditions :
    empty.assn.star owns.assn = owns.assn ∧ owns.assn.star empty.assn = owns.assn := by
  rw [Silmaril.Proofs.SSA.ThreadLaws.Nontermination.empty_assn, emp_star, star_emp]
  exact ⟨rfl, rfl⟩

/-- The comparison uses an inhabited precondition. -/
theorem input : (full, Obs.none) ∈ owns.assn.sat arg :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.input

/-- Partial typing of the loop on the empty part. -/
theorem spin_der : CDer (specs ℤ) (eff ℤ) (ax ℤ) (.reg .part L spin empty.assn Fx.one) :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.spin_der

/-- Total typing of the region giving up the cell. -/
theorem free_der : CDer (specs ℤ) (eff ℤ) (ax ℤ)
    (.reg .tot L free owns.assn (Fx.both Fx.detNb Fx.one)) :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.free_der

/-- Type of the continuation after both prefixes. -/
theorem done_der : CDer (specs ℤ) (eff ℤ) (ax ℤ)
    (.reg .part L.wk done (empty.wk.assn.star empty.wk.assn) Fx.one) :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.done_der

/-- The loop denotes bottom in every valuation of the variable. -/
theorem spin_den (γ : (model ℤ).env Γ) : spin.den γ = ⊥ :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.spin_den γ

/-- No choice of exit type or inhabited input at the test valuation makes the loop total. -/
theorem spin_not_total {K : LTyR T.parts Γ (.arr .unit)} {P : CAssn T Γ}
    (hp : (P.sat arg).Nonempty) : ¬ CValidRegT K spin P :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.spin_not_total hp

/-- Exactly the termination hypothesis of the loop fails at the given local inputs. -/
theorem prefixes :
    CValidReg L spin empty.assn ∧ ¬ CValidRegT L spin empty.assn ∧ CValidRegT L free owns.assn :=
  ⟨Silmaril.Proofs.SSA.ThreadLaws.Nontermination.spin_partial, spin_not_total ⟨(emp, .none), rfl, rfl⟩,
    Silmaril.Proofs.SSA.ThreadLaws.Nontermination.free_total⟩

/-- Derivations of all four terms in either orientation. -/
theorem typed {r : CTm T Γ (.arr .unit) .reg}
    (h : r ∈ forms empty spin free ∨ r ∈ forms owns free spin) :
    ∃ ε, CDer (specs ℤ) (eff ℤ) (ax ℤ) (.reg .part L r owns.assn ε) :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.typed h

/-- All eight terms are valid. -/
theorem valid {r : CTm T Γ (.arr .unit) .reg}
    (h : r ∈ forms empty spin free ∨ r ∈ forms owns free spin) : CValidReg L r owns.assn :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.valid h

/-- The only closed scheduler outcome on this heap is divergence. -/
theorem closed {r : CTm T Γ (.arr .unit) .reg}
    (h : r ∈ forms empty spin free ∨ r ∈ forms owns free spin) : closedOut r = some {none} :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.closed h

/-- The environment is named, the empty table and initial part are supported, and the
id of the thread is known. -/
theorem start : Pool.Start observer known ⟨FMap.empty, FMap.empty⟩ 0 full none emp :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.start

/-- Free first. The pool can diverge after the environment claims the cell. -/
theorem reached : Pool.DivAt (model ℤ).Mt T.sem observer known
    (Pool.Cfg.closed 0 ((right spin free done).den arg) full) emp full := by
  rw [Silmaril.Proofs.SSA.ThreadLaws.Nontermination.free_right]
  exact Silmaril.Proofs.SSA.ThreadLaws.Nontermination.reached

/-- Spin first. Even finite reachability of the same state is impossible. -/
theorem unreachable : ¬ Pool.Covers (model ℤ).Mt T.sem observer known
    (Pool.Cfg.closed 0 ((left spin free done).den arg) full) emp full := by
  rw [Silmaril.Proofs.SSA.ThreadLaws.Nontermination.spin_left]
  exact Silmaril.Proofs.SSA.ThreadLaws.Nontermination.blocked

/-- Commute-local fails if only the parent prefix has to terminate. -/
theorem not_commute_child :
    ¬ PoolEqAt (left spin free done) (right spin free done) owns.assn :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.not_commute_child

/-- Commute-local fails if only the child has to terminate. -/
theorem not_commute_parent :
    ¬ PoolEqAt (left free spin done) (right free spin done) owns.assn :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.not_commute_parent

/-- With a diverging child, running it first can hide the parent's free. -/
theorem not_forkFirst :
    ¬ PoolEqAt (early empty empty spin free done) (left spin free done) owns.assn :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.not_forkFirst

/-- Moving the fork past a diverging parent prefix can hide the child's free. -/
theorem not_forkPast :
    ¬ PoolEqAt (early owns empty free spin done) (late owns empty free spin done) owns.assn :=
  Silmaril.Proofs.SSA.ThreadLaws.Nontermination.not_forkPast

/-- Each separation rules out derivations at either flag and every exit type
in the standard calculus. -/
theorem not_derivable {r s : CTm T Γ (.arr .unit) .reg} {b : Bool}
    {K : LTyR T.parts Γ (.arr .unit)} (hne : ¬ PoolEqAt r s owns.assn) :
    ¬ CDer (specs ℤ) (eff ℤ) (ax ℤ) (.eqReg b K r s owns.assn) :=
  fun h => hne (OuterSoundness.region h).2.2

end Silmaril.SSA.ThreadLaws.Nontermination
