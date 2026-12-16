module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolValidEx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Thread.GhostStep.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ValidNotSafe.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

/-!
# The standard model: a tree that is valid on runs and is not safe
(notes/concurrent/invariant-safety.md 1.3, (N5) and (N7); §4, (H4))

    r  =  let a = fork[l ↦ −, l ↦ −] (stop);  join a;  let x = read(l);  ret ()          at  l ↦ 0

The child gets `l ↦ 0` and stops with it.  The parent joins it, reads `l` and returns.

* `Std.n5`: the tree `r`.  `Std.n5Post l`: the exit `l ↦ 0`, the results whose part is the heap `l ↦ 0`.
* `Std.n5_validRuns`: **`r` is valid on runs** with `l ↦ 0`, for the exit `l ↦ 0`.  It is equal to
  `let x = read(l); ret ()` in the order of pools (`Pool.EquivS.fork_join`), that tree is safe for the exit,
  and the order carries validity on runs down (`Pool.LeS.validRuns`).
* `Std.n5_not_safeD`: **`r` is not safe** with `l ↦ 0` for that exit, whatever names are known.  After the
  `join`, safety asks the rest from every part of `l ↦ −`, and from `l ↦ 1` the tree returns with `l ↦ 1`.

    c  =  let a = fork[emp, emp] (⊥);  join a;  ret 1        c'  =  the same, with  ret 0        at  emp

The child does not stop, so no run passes the `join` ((N7)).  Every formula here has one part.

* `Std.n7_equivS`: `c` and `c'` are equal in the order of pools.
* `Std.n7_zero_safeD`: `c'` is safe for "the result is `0`".  `Std.n7_validRuns`: `c` is valid on runs for it.
  `Std.n7_not_safeD`: `c` is not safe for it.
-/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `l ↦ −`, with the level `0`. -/
def Fml.ptAnyF (l : 𝔸) : Fml 𝔸 := ⟨.ptAny l, 0⟩

/-- `let x = read(l); ret ()` -/
def readRet (l : 𝔸) : Tree (thrSigF 𝔸 (Fml 𝔸) (modelD16 𝔸).sig).R PUnit.{1} :=
  Tree.node (⟨.inl (.inl SEOpD16.read), l⟩ : (thrSigF 𝔸 (Fml 𝔸) (modelD16 𝔸).sig).Act)
    fun _ => Tree.ret PUnit.unit

/-- **(N5)**: `let a = fork[l ↦ −, l ↦ −] (stop); join a; let x = read(l); ret ()`. -/
def n5 (l : 𝔸) : Tree (thrSigF 𝔸 (Fml 𝔸) (modelD16 𝔸).sig).R PUnit.{1} :=
  Pool.fjThen (Fml.ptAnyF l) (fun e => nomatch e) (readRet l)

/-- The exit `l ↦ 0`: the part at the end is the heap `l ↦ 0`. -/
def n5Post (l : 𝔸) : Finset 𝔸 → Set (PUnit.{1} × Part 𝔸 (Heap 𝔸) (Fml 𝔸)) :=
  fun _ => {e | e.2 = statePart (Heap.single l (Val.num 0))}

omit [Infinite 𝔸] in
theorem supports_ptAnyF {s : Set 𝔸} {l : 𝔸} (hl : l ∈ s) : Supports s (Fml.ptAnyF l) := fun π hπ => by
  show (⟨.ptAny (π l), 0⟩ : Fml 𝔸) = ⟨.ptAny l, 0⟩
  rw [hπ l hl]

/-! ## (N7): a child that does not stop -/

/-- `emp`, with the level `0`. -/
def empF : Fml 𝔸 := ⟨.emp, 0⟩

/-- **(N7)**: `let a = fork[emp, emp] (⊥); join a; ret v`. -/
def n7 (v : Val 𝔸) : Tree (thrSigF 𝔸 (Fml 𝔸) (modelD16 𝔸).sig).R (Val 𝔸) :=
  Pool.fjBot empF (fun e => nomatch e) v

/-- "The result is `0`". -/
def n7Post : Finset 𝔸 → Set (Val 𝔸 × Part 𝔸 (Heap 𝔸) (Fml 𝔸)) := fun _ => {e | e.1 = Val.num 0}

end

end Std

end SSA
