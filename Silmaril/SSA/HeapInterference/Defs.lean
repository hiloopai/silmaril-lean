module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqPool.Thms

/-!
# Heap interference in Neel Krishnaswami's concurrent λ_lab

New witnesses for *ssa-v2*, `notes/concurrent/equations.md` §4.13 at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.HeapInterference

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The only parameter is the address. -/
abbrev ctx : Ctx sig := [Ty.base SBase.loc]

/-- `none` permits any cell value, including a name. -/
def cell (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Option ℕ → Assn (model 𝔸) ctx
  | none => ptAny (.var .z)
  | some n => pt (.var .z) (numT n)

/-- The single exit returns unit with the specified cell, without tokens. -/
def target (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (n : ℕ) :
    LTyR (thr 𝔸).parts ctx (.arr .unit) :=
  .arr .unit (liftA (thr 𝔸) (cell 𝔸 (some n))).wk Fx.one

abbrev Region (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :=
  CTm (thr 𝔸) ctx (.arr .unit) .reg

abbrev done (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Region 𝔸 := CTm.retUnit (thr 𝔸) ctx

/-- The real atomic write with a unit exit. -/
def write (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (n : ℕ) : Region 𝔸 :=
  .op SEOp.write (.pair (.var .z) (numT n)) (.app .stoup .unit)

/-- With `p = q` this is literally `CTm.havoc`. Both bound witnesses have type unit. -/
def refill (p q : Option ℕ) (r : Region 𝔸) : Region 𝔸 :=
  .exhale .unit (cell 𝔸 p).wk (.inhale .unit (cell 𝔸 q).wk.wk r.wk.wk)

/-- Replacement with one fresh name and a bound unit result. The name does not
occur in the final heap predicate. -/
def specification (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (m n : ℕ) : Region 𝔸 :=
  .exhale .unit (cell 𝔸 (some m)).wk
    (.new (.inhale .unit (cell 𝔸 (some n)).wk.wk.wk (.app .stoup (.var .z))))

/-- The competitor as a region of the same language. -/
def competitor (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Region 𝔸 :=
  .inhale .unit (cell 𝔸 (some 0)).wk (.app .stoup (.var .z))

/-- A typed failure of a region equation at the indicated input and exact exit. -/
structure Counterexample (p : Option ℕ) (n : ℕ) (r s : Region 𝔸) : Prop where
  left : ∃ ε, CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
    (.reg .part (target 𝔸 n) r (liftA (thr 𝔸) (cell 𝔸 p)) ε)
  right : ∃ ε, CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
    (.reg .part (target 𝔸 n) s (liftA (thr 𝔸) (cell 𝔸 p)) ε)
  separated : ¬ PoolEqAt r s (liftA (thr 𝔸) (cell 𝔸 p))

/-- The unit-indexed heap predicate at the actual address. -/
def family (l : 𝔸) : Option ℕ → Fam 𝔸 PUnit (Heap 𝔸)
  | none => ptAnyF l
  | some n => ptF l (.num n)

abbrev Code (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] := (model 𝔸).T PUnit

def store (l : 𝔸) (n : ℕ) : Code 𝔸 :=
  Tree.bind (Tree.op (writeA l (.num n))) fun _ => Tree.ret .unit

def takeBack (l : 𝔸) (q : Option ℕ) (k : Code 𝔸) : Code 𝔸 :=
  Tree.bind (Tree.op (inhaleA .unit (family l q))) fun _ => k

def giveUp (l : 𝔸) (p : Option ℕ) (k : Code 𝔸) : Code 𝔸 :=
  Tree.bind (Tree.op (exhaleA .unit (family l p))) fun _ => k

/-- A second base thread, with no ambient frame. -/
abbrev opponent (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :=
  (model 𝔸).Mt.threadEnv emp PUnit

/-- The competitor requests the known cell from the empty heap. -/
def waiting (l : 𝔸) : (opponent 𝔸).Q :=
  (Tree.op (inhaleA .unit (ptF l (.num 0))), emp, emp)

/-- Its only action has finished. Its part is now the whole frame. -/
def holding (l : 𝔸) : (opponent 𝔸).Q :=
  (Tree.ret .unit, Heap.single l (.num 0), Heap.single l (.num 0))

end

end SSA.HeapInterference
