module

public import Silmaril.SSA.KrishnaswamiLazyBackStart.Thread.PoolLiberalJoin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiTokNamed.Std.TokNamed.Thms

/-! Neel Krishnaswami's counterexample in ssa-v2, refinement §4.15 at
6807f849. Independent Silmaril formalization on the standard SC heap.
See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/liberal-join-counterexample.md. -/

@[expose] public section

namespace SSA.LiberalJoinCounterexample

open Pool SepAlg
open SC.Pool (LibSt)
open scoped ProdAlg

noncomputable section

abbrev S := (Std.modelD16 ℕ).sig
abbrev M := (Std.modelD16 ℕ).Mt
abbrev sem := (Std.thrD16 ℕ).sem
abbrev Resource := Part ℕ (Heap ℕ) (Std.Fml ℕ)
abbrev Config := Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Unit
abbrev Label := MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Unit
abbrev State := Option (ℕ × ℕ)

/-- Select the existing product algebra locally. -/
local instance resourceAlg : SepAlg Resource := NomSepAlg.toSepAlg ℕ

/-- The running child's formula. -/
def child : Std.Fml ℕ := ⟨.emp, 0⟩

/-- The formula of the orphan run token requires a handle to the child. -/
def orphan (c : ℕ) : Std.Fml ℕ := ⟨.hdl c .emp 0, 1⟩

def handle (c : ℕ) : Resource := hdl _ c child
def token (c t : ℕ) : Resource := runTok _ t (orphan c)

/-- The base observer owns the handle and the orphan run token. -/
def held (c t : ℕ) : Resource := (emp, (handle c).2.1, FMap.empty, (token c t).2.2.2)

def stop (c t : ℕ) : Label := .node (.stop t (handle c))

/-- From each pair of distinct names there is just one permission.
Storing the names in the state allows all permutations, with no permanent names. -/
abbrev observer (mark : Bool) : Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Unit where
  Q := State
  part q := match q with
    | some (c, t) => held c t
    | none => emp
  move q B N l b q' := ∃ c t, c ≠ t ∧ q = some (c, t) ∧ B = ∅ ∧ N = ∅ ∧
    l = stop c t ∧ b = mark ∧ q' = none

abbrev liberal (mark : Bool) := SC.Pool.Env.liberal M sem (observer mark) (fun _ => False)

/-- Known names. The child is 0 and the stopping thread is 1. -/
def D : Finset ℕ := {0, 1}

def outside : Config := ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩

/-- The old pool alone is also the merge. Its child has a running entry
and its own run token. The thread tree can take a return step. -/
def merged : Config :=
  Cfg.one ⟨FMap.empty, FMap.single 0 (child, .running)⟩ 0 (Tree.ret ()) emp (some child)

/-- The merged product adds the child's run token to the base part. -/
def whole : Resource :=
  (emp, (handle 0).2.1, FMap.empty, (token 0 1).2.2.2.insert 0 ⟨child⟩)

abbrev LibState := LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) Unit State

/-- The child's entry is private. There is no unmade stand-in. -/
def before : LibState := ⟨merged, whole, some (0, 1), ∅, {0}⟩

/-- Only the child's run token remains after the base observer's stop. -/
def after : LibState := ⟨merged, runTok _ 0 child, none, ∅, {0}⟩

abbrev source : Finset ℕ × Config × LibState := (D, outside, before)
abbrev successor : Finset ℕ × Config × LibState := (D, outside, after)
abbrev target : Finset ℕ × Config × State := (D, merged, some (0, 1))

end
end SSA.LiberalJoinCounterexample
