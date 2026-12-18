module

public import Silmaril.SSA.StageDemand.Boundary.Thms
public import Silmaril.SSA.StandardLazyBack.Heap.Defs
public import Silmaril.SSA.StageBatch.Defs

/-! An exit on Neel Krishnaswami's standard SC heap. The observer generalizes
the demand example in `tests/ssa/stage-batch/Delayed.lean`.
See `docs/ssa/ssa-v2/comparisons/stage-demand.md`. -/

@[expose] public section
namespace SSA.Pool.StageDemand.Example

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open scoped ProdAlg
noncomputable section

abbrev M := (Std.modelD16 ℕ).Mt
abbrev S := (Std.modelD16 ℕ).sig
abbrev Y := Val ℕ
abbrev R := Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance partAlg : SepAlg R := NomSepAlg.toSepAlg ℕ

/-- The observer marks collection of the specified empty-part result, then
marks quiet moves. It uses numeric zero (waiting) and one (active). -/
abbrev afterReturn (t : ℕ) (y : Y) : Env ℕ (Heap ℕ) (Std.Fml ℕ) Y where
  Q := Y
  part _ := emp
  move q B N l b q' :=
    B = ∅ ∧ N = ∅ ∧ b = true ∧ q' = .num 1 ∧
    ((q = .num 0 ∧ l = .cont t y emp none) ∨ (q = .num 1 ∧ l = .quiet))

abbrev E := afterReturn 0 (.num 0)
abbrev D : Finset ℕ := {0}
abbrev J₀ : Set (ℕ × R) := Set.univ
abbrev J := Machine.namesPost J₀
abbrev Body := ℕ → Tree (thrSigF ℕ (Std.Fml ℕ) S).R (Y ⊕ ℕ)

/-- Both sides exit immediately with numeric zero. -/
def body : Body := fun _ => Tree.ret (.inl (.num 0))

abbrev pool (c : Body) : Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Y :=
  Cfg.one Tbl.nil 0 (Tree.dagger c 0) emp none

abbrev liberal := SSA.SC.Pool.Env.liberal M Std.Fml.sem E (fun _ => False)
abbrev waiting : liberal.Q := SSA.SC.Pool.LibSt.start S Y emp (.num 0)
abbrev lazyEnv := Env.lazyOf M Std.Fml.sem E D (StageLink.Rs D J body id) (fun _ => False)

/-- Original rounds use the resuming observer. The gate starts shut. -/
abbrev Original (c : Body) (n : ℕ) : Prop :=
  (sys M Std.Fml.sem (liberal.loop M Std.Fml.sem c (fun _ => False))).Inf
    (D, Cfg.one Tbl.nil 0 (Tree.rounds c n 0) emp none,
      ((SSA.V15c66f83.SC.Pool.cfg0 S Y, liberal.part waiting, waiting), false))

/-- Use the very same rounds with the lazy observer of `BatchProgress`. -/
abbrev Public (n : ℕ) : Prop :=
  Infs M Std.Fml.sem (lazyEnv.gate fun _ => False) D
    (Cfg.one Tbl.nil 0 (Tree.rounds body n 0) emp none)
    (.inl (LzSt.start S Y (liberal.part waiting) waiting D), false)

end
end SSA.Pool.StageDemand.Example
