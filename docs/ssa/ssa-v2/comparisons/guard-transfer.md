# Can an exclusive owner miss an unlock CAS?

**No, in initialized, ownership-compatible runs.** Before the CAS, the
holder of the protected resource is strictly past every free entry.
Any positive fraction of the atomic token suffices to enable
`cas(k, 1, 0)` and force every reply to be success.

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/ra/cas.md` §7.1,
lines 904–909, sketches this machine result and distinguishes it from
the local typing rule. The file at `9daa368d952fdf2143a269b7e345d5d424755cbb`
is unchanged at `7962d9f218d4ba0e1900b84d4c4e53887f9509a4`.
See the [notice and original pin][notice], [protocol port][port] and
[ghost stage][ghost]. The history invariant, run proofs and half-token
client below are new. The successor proofs adapt Krishnaswami's
`lean/SSA/RA/Atomic/{WorldAt,WorldStep,GhostWorld}.lean` to retain
the choices of parts. The frozen machines and clauses are unchanged.

## Scope and proof index

Names are in `SSA.AtomicVisibility` unless qualified.

| Claim | Evidence and hypotheses |
| --- | --- |
| Historical compatibility for any protocol | [`history_compatible`][api] recovers a semantic witness for each live message at its publication view. The same witness joins separately with every thread whose view of the location is at or below the message's time. |
| Free entries excluded | [`guard_past`][api] requires a live lock family, monotone semantics and an exclusive assertion `J` in a subpart of the thread. The whole **world** identifies the protocol. This bound needs no share in that thread. |
| Sharp unlock condition | [`unlock`][api] combines the bound with [`SSA.CASWinners.owner_unlock`][winners]. A framed `at_q ∗ J` gives initialization and a held last entry. Success is forced exactly when all free entries lie **strictly** below the thread's timestamp. The machine can always read the last entry. |
| Which executions? | [`Accounting.step`, `reaches`, `exits`][lift] construct [`Linked`][defs] choices. [`reaches_unlock`][api] works simultaneously for all qualifying owners in the constructed world. [`Guarded.init`, `step`, `reaches`, `unlock`][guarded] cover the stage with ghost nodes. |
| Sharpness | [`HalfUnlock.triple`, `owner`, `schedule`][example] use the published bit-lock instance. An allocation, fork and successful take leave the parent with the bit and exactly one half. In the same memory the stopped child's view still permits a zero mismatch. The program ends at acquisition. The theorem compares possible machine replies at the two views. |

Start from a fitting world with no atomic cells. In particular, `init`
and `Guarded.init` take local safety beside an idle frame, known support,
no handles and no scheduler locks. Ordinary memory may already exist.
Postconditions must grow with known names to construct successors.
For a step fresh for those names, the physical successor is exact.
Every finite raw run admits compatible choices up to a finite permutation
of the endpoint, including all views. The guarantee holds on **every**
linked chain from such a start. It concerns an issued CAS and makes no
scheduler progress or fairness assumption.

## Why the guard carries enough information

The lock protocol deposits `J` at 0 and the empty part at 1. It rules
out other values. Exclusivity forbids joining two parts of `J` at one
view. Monotonicity lifts two different views to their join.

At each publication, [record][history] the deposit and the whole in
which it occurred. For each name of that deposit, [count][budget] the
resources outside the location at views still low enough to read the
message. The deposit plus these resources fits within the original
capacity. The counts include history cells, handles, run tokens,
fractions, incompatible labels and scheduler lock flags. A free
scheduler lock keeps the right to acquire at its published view.
The [compatibility proof][compatible] reconstructs a product join from
these bounds. A thread still low enough to read an older zero therefore
cannot have a subpart in `J`.

The [step proof][lift] keeps the protocol on surviving cells and
deals with splits, recombination and disposal. Known names grow, so a
fresh allocation cannot recreate a discarded resource at a known name.
At the tested location an [update][reserve] puts both outputs strictly
past all old timestamps. At another location it acquires the old deposit
before redistributing resources. Unsharing ends the live history.
[Ghost actions][stage] leave memory and view unchanged and bind no names.
Cancellation against the unchanged frame keeps the acting part fixed.
No indivisible guard, single tenure, particular take or mutex is required.

[`Accounting.forget`][lift] gives the same chain for
[whole-token visibility][vis]. Tracking one share per publication alone
does not account for transfers of `J`. Independently choosing a new
ownership split at each state is outside this guarantee.
[`exclusive_snapshot` and `triple_admits_miss`][winners] still apply
to arbitrary local worlds and triples. The run theorem does not
strengthen the local typing rule.

## Public client

Save as `Client.lean`. Even with an arbitrary binder in the step,
`cas_mem` gives the empty binder needed by `MustWrite`.

```lean
import Silmaril.SSA.AtomicVisibility.Thms

open SSA SSA.Nom SSA.RAV SSA.RAV.Atomic SSA.AtomicVisibility
open scoped SSA.ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A]
  [Nominal A Fam] [Nominal A Fml] [Nominal A X]
  {sem : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {Qm : RPostQ A (CMem A Fam) Fml X} {Sp : RPostS A (CMem A Fam) Fml}
  {Q : Fam} {J : VAssn A Fam Fml} {g p : APart A Fam Fml}
  {w u : Guarded.State A Fam Fml X} {B C : Finset A} {l : A} {i : Thr A}

example (fit : Guarded.Fits sem app Qm Sp g w) (cells : w.whole.1.2 = FMap.empty)
    (path : Machine.Chain (Guarded.Linked sem app Qm Sp g) w B u)
    (L : LockFam sem app Q J) (mono : sem.Mono) (ex : CASWinners.Exclusive J)
    (hi : i ∈ u.cfg.1.threads) (sub : Sub p (u.data.pt i))
    (pre : p ∈ vstar (atTok Fml (1/2) l Q) J (u.cfg.2.view i))
    {b : Val A ⊕ PUnit.{1}} {V : RA.View A} {m : Mem A}
    (hs : (machW A Fam).ActStep
      ⟨.inl (.inr .cas), ((l, .num 1, .num 0), u.cfg.2.view i)⟩ u.mem C (b, V) m) :
    b = .inr .unit := by
  have forced := Guarded.unlock fit cells path L mono ex hi sub pre
  have raw : (Atomic.mach A).ActStep
      ⟨.inr .cas, ((l, .num 1, .num 0), u.cfg.2.view i)⟩ u.mem C (b, V) m := hs
  obtain ⟨_, step, out, names, _⟩ := raw
  obtain ⟨_, loc, _⟩ := cas_ne_none (step.trans_ne (Option.some_ne_none _))
  obtain ⟨_, rfl, _⟩ := cas_mem loc step out names
  exact forced.2 _ _ _ hs

#check HalfUnlock.schedule
#check reaches_unlock
#print axioms Guarded.unlock
```

```sh
m=Silmaril.SSA.AtomicVisibility.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 AtomicVisibility
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[port]: ../krishnaswami-protocols.md
[ghost]: ../krishnaswami-guarded.md
[winners]: cas-winners.md
[vis]: atomic-visibility.md
[api]: ../../../../Silmaril/SSA/AtomicVisibility/Unlock/Thms.lean
[lift]: ../../../../Silmaril/SSA/AtomicVisibility/Accounting/Thms.lean
[defs]: ../../../../Silmaril/SSA/AtomicVisibility/Accounting/Defs.lean
[guarded]: ../../../../Silmaril/SSA/AtomicVisibility/Guarded/Thms.lean
[example]: ../../../../Silmaril/SSA/AtomicVisibility/HalfUnlock/Thms.lean
[history]: ../../../../Silmaril/Proofs/SSA/AtomicVisibility/Accounting/History.lean
[budget]: ../../../../Silmaril/Proofs/SSA/AtomicVisibility/Accounting/Budget.lean
[compatible]: ../../../../Silmaril/Proofs/SSA/AtomicVisibility/Accounting/Compatible.lean
[reserve]: ../../../../Silmaril/Proofs/SSA/AtomicVisibility/Accounting/Reserve.lean
[stage]: ../../../../Silmaril/Proofs/SSA/AtomicVisibility/Guarded.lean
