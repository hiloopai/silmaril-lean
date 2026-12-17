module

public import Silmaril.SSA.RestrictiveExits.HavocOuter.Thms

/-! Clients on Neel Krishnaswami's standard heap. The only location
parameter is the root of a chain. Refill has no size restriction. -/

public section

namespace SSA.HavocOuter.Client

open Ref SSA.Std SepAlg HavocDerivations Silmaril.SSA.RestrictiveExits
open scoped ProdAlg

local notation "Loc" => Ty.base SBase.loc
local notation "Chains" => chains (𝔸 := ℕ)
local notation "zeroValue" => numT 0
local notation "L" => resultType Chains SEOp.alloc zeroValue Tm.unit
local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)
local notation "Selected" => Outer.Der (specs ℕ) (eff ℕ) (ax ℕ)
local notation "run" => fun p : Placement => p.region Chains SEOp.alloc zeroValue (response Loc)
local notation "test" => fun p n => CJudg.eqReg (𝓔 := eff ℕ) true L (run p) (run Placement.after)
  (liftA (thr ℕ) (upToSize Chains n))

variable {A : Outer.Law → Prop}

/-- Test all law selections on the same two-cell input. -/
theorem necessary (p : Placement) (ne : p ≠ .after) (h : Selected A (test p 2)) :
    (A .forkJoin ∨ A .forkFirst) ∧ (A .forkFork ∨ A .forkPast) := by
  obtain ⟨u, hu, size⟩ := chains_size (𝔸 := ℕ) ((), 0) 1
  apply needs_forks (c := stPart (thr ℕ) u) ne (chains_determinate ((), 0)) _ rfl hu (join_emp u) _ h
  · exact ⟨⟨hu, le_of_eq size⟩, rfl, rfl⟩
  · omega

/-- The pinned table separates from both proper selections on the same
program and exit, for either placement. -/
theorem two_cells (p : Placement) (ne : p ≠ .after) :
    D (test p 2) ∧ ¬Selected Partial.withoutForkCancellation (test p 2) ∧
      ¬Selected Partial.withoutForkMotion (test p 2) := by
  have e := alloc_cover p 2 chains_determinate (HavocAllocation.response_typed (Q := Chains) (w := zeroValue))
  rw [star_emp] at e
  exact ⟨e, fun h => (necessary p ne h).1.elim (fun a => a.1 rfl) (fun a => a.2 rfl),
    fun h => (necessary p ne h).2.elim (fun a => a.1 rfl) (fun a => a.2 rfl)⟩

/-- Even a selection allowing no extra laws admits a one-cell start. -/
theorem one_cell (p : Placement) (ne : p ≠ .after) : Selected (fun _ => False) (test p 1) :=
  (response_iff (A := fun _ => False) (.inl (fun _ h => h.elim)) ne chains_determinate (upToSize_le Chains 1)).mpr
    (fun _ _ hu => hu.2)

/-- Unbounded inputs defeat the selection with all lock and motion laws.
The two terms already have a common name binder. -/
theorem unbounded_past :
    ¬ Selected Partial.withoutForkCancellation
      (.eqReg true L (.new (HavocAllocation.body .both Chains zeroValue (response Loc)))
        (.new (HavocAllocation.body .after Chains zeroValue (response Loc))) (liftA (thr ℕ) Chains)) := by
  rw [private_iff (.inl fun _ => id) (by intro e; cases e) chains_determinate (entails_refl _)]
  intro small
  obtain ⟨u, hu, size⟩ := chains_size (𝔸 := ℕ) ((), 0) 1
  have h := small _ u hu
  omega

/-- Exchange with an arbitrary typed consumer of the address and an
arbitrary frame, in the selection admitting cancellation. -/
theorem framed_exchange {F : CAssn (thr ℕ) [Loc]} {k : sig.LTy} {K : LTyR (thr ℕ).parts [Loc] k}
    {r : CTm (thr ℕ) [Loc, Loc] k .reg} {ε : Fx}
    (h : D (.reg .part K.wk r (input (Chains).wk (pt (.var .z) zeroValue) F.wk) ε)) :
    Selected Partial.withoutForkMotion (.eqReg true K (Placement.before.region Chains SEOp.alloc zeroValue r)
      (Placement.after.region Chains SEOp.alloc zeroValue r) ((liftA (thr ℕ) (upToSize Chains 1)).star F)) := by
  refine (suffix_iff (p := .before) (.inr fun _ => id) (by intro e; cases e) chains_determinate
    (upToSize_le Chains 1)).mpr (fun _ _ hu => hu.2) F k K r ε ?_
  rwa [alloc_postAt_num]

end SSA.HavocOuter.Client
