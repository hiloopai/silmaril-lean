module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Rename.Defs

/-! # Ranked flat tables to structured code at their original exits

`FlatLetCase.compileReachable` expands the reachable ranked rows of a typed
flat table (`FiniteCFG`, checked by the reachable-only `entryCheck`; rows not
reachable from the entry, even cyclic ones, are not inspected) into
single-exit code at the packed exit type. Each local target is embedded as
its compiled LetCase operand.

`exitReachable` is the same expansion as written finite-exit code
(`FiniteExit`) at the original ordered exits `List.ofFn D`:
- an outward jump `br (blocks + e) a` stays `br e a` at position `e`;
- a local jump `br j a` evaluates `a` and continues with the expansion of row
  `j` (`join`);
- `let₁` evaluates its operand (`join`); `let₂` evaluates its pair operand
  once and binds both components (`FiniteExit.let₂`, first component then
  second, as in the flat syntax); `case` is `case`.

Rows are expanded **under a renaming**: `exitRow w j amb` places row `j`
at a context `γ` reached from the shared context `β` by `amb`, so no
renaming of compiled code is needed. Termination follows the reachable rank,
as in `compileRankedAt`.

Unreachable rows are unrestricted.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)

universe u v

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {blocks exits n : Nat} {β : BoundCtx τ n} {R : Fin blocks → τ} {D : Fin exits → τ}

/-- An outward jump keeps its exit position; a local jump runs its argument
and continues with the selected row. -/
def exitJump {m : Nat} {δ : BoundCtx τ m} (i : Fin (blocks + exits)) (a : Operand Φ δ (append R D i))
    (localBranch : ∀ j (_eq : i = j.castAdd exits), FiniteExit Φ (List.ofFn D) (δ.snoc (R j))) :
    FiniteExit Φ (List.ofFn D) δ :=
  Fin.addCases
    (motive := fun i => (a : Operand Φ δ (append R D i)) →
      (∀ j (_eq : i = j.castAdd exits), FiniteExit Φ (List.ofFn D) (δ.snoc (R j))) →
        FiniteExit Φ (List.ofFn D) δ)
    (fun j a next => .join (.br ((SSA.FiniteSum.append_left R D j) ▸ a)) (next j rfl))
    (fun j a _ => .br (SSA.FiniteSum.at_ofFn D j) ((SSA.FiniteSum.append_right R D j) ▸ a)) i a localBranch

/-- Expand a written body under a renaming `ρ` of its context, with local
targets placed by the ambient renaming `amb` of the shared context. -/
def exitBody : {m : Nat} → {δ : BoundCtx τ m} → {t : Flat Φ (blocks + exits) m} →
    (b : Body Φ (append R D) δ t) →
    {m' : Nat} → {δ' : BoundCtx τ m'} → BoundCtx.Renaming δ δ' → BoundCtx.Renaming β δ' →
    (∀ j ∈ targets t, ∀ {k : Nat} {γ : BoundCtx τ k}, BoundCtx.Renaming β γ →
      FiniteExit Φ (List.ofFn D) (γ.snoc (R j))) →
    FiniteExit Φ (List.ofFn D) δ'
  | _, _, _, .br i a, _, _, ρ, amb, next =>
      exitJump i (a.rename ρ) (fun j eq => next j (by simp [targets, eq]) amb)
  | _, _, _, .let₁ a tail, _, _, ρ, amb, next =>
      .join (.br (a.rename ρ)) (exitBody tail (ρ.up _) (amb.comp (.succ _ _)) next)
  | _, _, _, .let₂ a tail, _, _, ρ, amb, next =>
      .let₂ (a.rename ρ)
        (exitBody tail ((ρ.up _).up _) ((amb.comp (.succ _ _)).comp (.succ _ _)) next)
  | _, _, _, .case e left right, _, _, ρ, amb, next =>
      .case (e.rename ρ)
        (exitBody left (ρ.up _) (amb.comp (.succ _ _)) fun j edge => next j (List.mem_append_left _ edge))
        (exitBody right (ρ.up _) (amb.comp (.succ _ _)) fun j edge => next j (List.mem_append_right _ edge))

variable {g : FiniteCFG Φ blocks exits n}

/-- Expand a ranked row at a context reached from `β` by `amb`. -/
def exitRow (w : Witness g β R D) (j : Fin blocks)
    (ranked : ((ranks g).get j).isSome = true) {k : Nat} {γ : BoundCtx τ k} (amb : BoundCtx.Renaming β γ) :
    FiniteExit Φ (List.ofFn D) (γ.snoc (R j)) :=
  exitBody (w.block j) (amb.up (R j)) (amb.comp (.succ γ (R j)))
    (fun j' edge _ _ κ => exitRow w j' (Positional.Rank.ranked_successor (localTargets g) ranked edge).1 κ)
termination_by ((ranks g).get j).getD 0
decreasing_by exact (Positional.Rank.ranked_successor (localTargets g) ranked edge).2

/-- The reachable expansion as written finite-exit code at the original exits. -/
def exitReachable (w : Witness g β R D) (ranked : entryCheck g = true) :
    FiniteExit Φ (List.ofFn D) β :=
  exitBody w.entry (.id β) (.id β) (fun j edge _ _ κ =>
    exitRow w j (Positional.Rank.ranked_of_checkFrom (localTargets g) ranked edge) κ)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
