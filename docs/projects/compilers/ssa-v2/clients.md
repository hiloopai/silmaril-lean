# Write and validate SSA programs in Lean

**Neel Krishnaswami** wrote the intrinsically typed languages, models,
rules and proofs in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notice](../../../../NOTICES/KrishnaswamiSSA/README.md) and
[references](papers.md), including **Jad Ghalayini and Neel Krishnaswami**,
*The Denotational Semantics of SSA*. The three clients here are new
Silmaril examples. They use public imports and the original judgments.

1. [Generate a typed program](#generate-a-typed-program) and test an optimization in a monadic model.
2. [Prove a join contract](#prove-a-join-contract) using the direct and institutional forms of concurrent separation logic.
3. [Initialize a futex word](#initialize-a-futex-word) using a monitor, checked allocation and a bulk fill.

[Run all three](#run-the-clients) from a checkout or copy one Lean
block into its own file. For other compiler passes, start with the
[validation guide](../ssa-institution-atlas.md).

## Generate a typed program

The input is a natural number. Generate `n` calls to an instruction
that returns the successor of its argument. Expect exactly `x + n` at
the native exit. Deleting a call fails the test even at input zero.

First declare the opcode and its source and target types. The effect
index `.imp` permits the call. Each recursive step constructs a
`Tm` at the same context and result type. `.var .z` reads the newest
binder. In the interpretation that binder is **last** in the environment
pair. To produce native LetIter code use `toIter`. Give its evaluator
`typedTicks n` when it needs a typing derivation as data.

```lean
module
public import Silmaril.Calculi.SSABridge.Relational.Thms
public import Silmaril.SSA.CalculusInstitution.Examples

@[expose] public section
namespace GeneratedClient

open SSA Silmaril.Calculi.SSABridge
open Silmaril.Calculi.SSABridge.Relational
open Silmaril.SSA.CalculusInstitution.Examples (powerset_iff)

abbrev sig : Sig where
  Base := Unit
  POp := Empty
  EOp := Unit
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc _ := .base ()
  etrg _ := .base ()

abbrev num : sig.Ty := .base ()

def ticks : Nat → Tm sig .imp [num] num
  | 0 => .var .z
  | n + 1 => .eop () (ticks n)

def typedTicks (n : Nat) := derivation (ticks n)

def model : Interp sig TypeModel.rel.{0} where
  base _ := Nat
  pop e := e.elim
  eop _ := fun x => {Nat.succ x}

theorem returns (x n y : Nat) :
    y ∈ model.interp (ticks n) (.unit, x) ↔ y = x + n := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    change (∃ z : Nat, z ∈ model.interp (ticks n) (.unit, x) ∧ y = z + 1) ↔ _
    simp only [ih, exists_eq_left, Nat.add_assoc]

theorem nativeResult (x n y : Nat) :
    Silmaril.Isotope.LambdaSSA.Semantics.Region.Eval (step model)
      (Silmaril.Isotope.Morphism.SSAIter.envOfBound (environment model [num] (.unit, x)))
      (toRegion (ticks n)) () 0 (pack model num y) () ↔ y = x + n :=
  (packed_region_iff model (ticks n) (.unit, x) y).trans (returns x n y)

theorem rejected (n : Nat) :
    (model.map TypeModel.relEquiv).interp (ticks (n + 1)) ≠
      (model.map TypeModel.relEquiv).interp (ticks n) := by
  intro h
  have eq := (powerset_iff model _ _).mp h
  have test := (returns 0 n n).mpr (Nat.zero_add n).symm
  rw [← eq, returns] at test
  omega

end GeneratedClient
```

`returns` computes the relation by induction. `packed_region_iff`
carries that test to the native LambdaSSA graph, using the same
instruction interpretation, a unit store and the encoded result. For
arbitrary exit numbers and untyped runtime values use `region_iff`.
`powerset_iff` transfers equality **in both directions** between this
relation and its powerset Kleisli presentation. One distinguishing
input suffices to reject universal validity. Agreement in one model
only certifies that interpretation. Two empty result sets agree even
when one program faults and the other diverges.

## Prove a join contract

Suppose the caller owns an obligation token, a join handle promising
`Q` and an independent part `F`. After joining it returns unit, with
the token, `Q` and `F`. The total rule checks the level of the wait
against the caller's obligations. `W1` is a law of the nominal
separation algebra. The postcondition is weakened under the new unit
argument. The region proof is parametric in the thread model.

```lean
module
public import Silmaril.SSA.CSLAudit.Rules

@[expose] public section
namespace JoinClient

open SSA SSA.Ref
open Silmaril.SSA.SeparationInstitution.Concurrent
open scoped SSA.ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig}
  {W : Type} [NomSepAlg A W] {I : Ref.Model A S W} {T : ThrModel I}
  {Γ : Ctx S} (w : NomSepAlg.W1 A W)
  (v : Tm S .pure Γ (.base T.tid)) (Q : FmlIn T Γ) (F : CAssn T Γ)
  {m : WithTop ℕ} {O : Finset ℕ} (below : Below Q.lv m O)

include w below in
theorem joinAndReturn (φ : Fx) :
    CValidRegT (.arr .unit ((((obsA T Γ m O).star Q.assn).star F).wk) φ)
      (.join v (CTm.retUnit T Γ)) (((obsA T Γ m O).star (handle v Q)).star F) :=
  region_tot.mp (join_tot w below (Region.retUnit _ φ))

include w in
theorem framePartial {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} (h : CValidRegT L r P) :
    Region .part (L.star F) r (P.star F) :=
  ((region_tot.mpr h).frame w F).forget

end JoinClient
```

Read `region_tot` left to right to recover native `CValidRegT`
from an institutional `Region .tot`. Read it right to left to
frame a native proof. `forget` then yields partial safety. This
client proves **semantic safety**. To frame a full effect judgment
use `Valid.frame_reg` with locality. For an equation use `sem_iff`
with the chosen comparison. Two separate safety proofs do not give
equality of behavior.

- [Native contracts](../ssa-institution-adapters.md) covers the four
  refined judgments, both dynamic thread modes, compiled graphs and
  certified transfer to release/acquire.
- [The shared counter](../ssa-separation-institution.md) uses Silmaril's
  independent process API. Compose `Process.Triple` proofs with a
  shared invariant. `Counter.locked_exits` needs an additional phase
  invariant to prove the numerical result.
- [Total process contracts](../ssa-csl-audit.md) require independent
  progress even with changing frames. A blocked acquire can fail
  that test. Native total waiting uses levels and obligations.

## Initialize a futex word

Use a static SQLite mutex for a monitor and enable just `memset`.
Thread 1 holds the monitor. The proposed layout has eight bytes at
address 16. The request is for two elements of size two. The heap
returned by the lowered call has a fresh reference, four zero bytes
and absent padding at address 20. Thread 0 cannot allocate there.
The model uses the SQLite allocation policy and a separate array
request. This example makes no claim about a linked SQLite entry point.

```lean
module
public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Calloc.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Thms

@[expose] public section
namespace WordClient

open Silmaril.Machine.MemInterface.V2.Sail

def monitor := SQLiteMutex.initial (T := Nat)
def held := (SQLiteMutex.Edit.acquire (s := monitor) (t := 1) 0 .fixed rfl).apply
def access := ResourceMix.sqliteGuard (T := Nat) 0 []
def plan : Alloc.Choice := { layout := ⟨16, 8⟩ }
def start := (Alloc.empty, held, ())
def zeroed := Alloc.calloc .sqlite Alloc.empty plan (2, 2)
def allocate (t : Nat) :=
  ResourceMix.Calloc.lower (m := ⟨true, false, false⟩) rfl .sqlite access t start plan (2, 2)

theorem owner : allocate 1 = .done zeroed :=
  ResourceMix.Calloc.lower_eq _ _ _ _ _ _ _ rfl
    (by simp [ResourceMix.Calloc.Past, access, ResourceMix.sqliteGuard])

theorem other : allocate 0 = .blocked := rfl

def key : Futex.Addr := ⟨16, by decide, by decide⟩

theorem allocated : zeroed.1 = .ok (some { base := 16, generation := 0 }) := rfl
theorem initialized : Futex.readWord zeroed.2.bytes key = some 0 := by decide
theorem padding : zeroed.2.bytes 20 = none := rfl

theorem registered :
    Futex.Step zeroed.2.bytes Futex.empty (.wait (0 : Nat) key 0 .pending)
      (Function.update Futex.empty 0 (.pending key)) :=
  ⟨rfl, initialized, rfl⟩

theorem mismatch {w v : Futex.Slots Nat} {r : Futex.WaitResult}
    (h : Futex.Step zeroed.2.bytes w (.wait 0 key 1 r) v) :
    r = .mismatch ∧ v = w ∧ v 0 = .idle :=
  Futex.wait_ne h initialized (by decide)

end WordClient
```

`lower_eq` compares isolated endpoints. It requires monitor ownership
and that all pinned generations precede the next generation. The list
of dynamic mutex bindings is empty here. For the two visible requests
use `ResourceMix.Calloc.success_path`. Import the **Calloc** header
explicitly.

The futex example passes the resulting byte snapshot to `Futex.Step`.
An idle waiter expecting zero registers atomically with the comparison.
One expecting 1 must get a mismatch. The monitor key and futex address
have separate identities. No publishing thread, wake, continued
lifetime of the word or fair schedule follows from the snapshot.

## Run the clients

Run from the repository root with its pinned toolchain and Lake
dependencies. The Python command checks the Lean blocks independently
and prints the transitive axioms of the client theorems. The client
names are local to these examples.

```sh
python3 - <<'PY'
import re, subprocess
from pathlib import Path

doc = Path("docs/projects/compilers/ssa-v2/clients.md").read_text()
blocks = re.findall(r"^```lean\n(.*?)^```$", doc, re.M | re.S)
assert len(blocks) == 3
roots = sorted(set(re.findall(r"^public import (\S+)", "\n".join(blocks), re.M)))
subprocess.run(["lake", "build", "--wfail", *["+" + r for r in roots]], check=True)
for block in blocks:
    ns = re.search(r"^namespace (\w+)", block, re.M)[1]
    for name in re.findall(r"^theorem (\w+)", block, re.M):
        block += f"\n#print axioms {ns}.{name}\n"
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false",
                    "-DwarningAsError=true", "--stdin"], input=block, text=True, check=True)
PY
```
