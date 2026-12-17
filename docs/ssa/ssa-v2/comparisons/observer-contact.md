# When must a forgotten name matter again?

**On the standard SC heap, a semantic body square transfers infinitely
marked runs unless one source start repeatedly forces a private name
to reach the interface.** A name can be shared with live descendants
at feedback. Once either side forgets it, later uses of that name no
longer obstruct the proof. Unrestricted semantic uniformity remains open.

**Neel Krishnaswami**, [*ssa-v2*][notice], `notes/concurrent/refinement.md`
§4.15, row 5. His [pool proof][row] at
`e71045f52a7cb656dc32970dc2fde64ac5a110ec` and [label rule][label] at
`952a19cc2f180390b1094bccffd6788e76e9a6da` establish forward uniformity
with `KeepsNames`. The unrestricted premise is still separate at
`09a15d4ccecb905ab16935211bb858940ddeeda6`, lines 2694 and 2885.
The following independent extension adapts his SC loop, observer and
renaming arguments. It uses the released relations unchanged.

The [extension to validity on runs](run-limit.md) proves the full equation
under the same contact guard. Comparing unprojected batches at inputs
that differ by a single private swap can suffice even if contacts recur.

## Choose the result

Write `c† x` for the loop and `τ` for the change of feedback state.
The forward square compares `c x` followed by `id + τ` with
`c' (τ x)` at **every** admitted input, owned part and sufficiently
large reservation. The comparison quantifies over all fitting named
observers. No derivation, rank assumption, delay bound or fairness
condition is used.

| Public theorem | Premises and scope |
| --- | --- |
| [`SSA.Pool.UniformSwap.Contact.infs_of_not_recurs`][loop] | [`RunSquare`][defs] packages Krishnaswami’s `UnifHypR`, a source invariant stable under permutations fixing the parameters, and one-way `LeRet` on the bodies. With `¬ Recurs`, an infinitely marked execution of `c† x` gives one of `c'† (τ x)` for the same observer and start. No finite branching assumption. |
| [`SSA.Designated.Ref.UniformSwap.feedback_infs_of_not_recurs`][typed] | A pure map, partial validity **on runs** of both bodies and map, and a `PoolRelRuns.Lab` square. Gives forward `Infs` with identity exit. The guard concerns just the current parameters and obligation. [Invariant transport][fit] uses only parts admitting a start. |
| [`SSA.Designated.SC.Std.fixUnif_of_not_recurs`][std] | With **threadwise** partial validity of both bodies and map, run validity of the common exit, and the guard at all parameters and obligations, gives `PoolRelRuns.Lab` for the two full loops. Includes `Ends`, `Covers`, `DivAt`, `Infs` and joint stuckness in both directions. The heap’s finite branching modulo renaming allows binary choice. |
| [`Contact.leRet`][order] | One-way tree rule for all five tests with `UnifHypRev` and finite internal branching modulo names. For the reverse direction, Krishnaswami’s `LeRet.unif'_runs` needs no contact test. |

## What a failure requires

[`Recurs`][defs] involves only the source, its invariant, the fixed
parameters and the map. There must be **one** fitting named start and
a threshold such that **each** batch length from that threshold on
admits the following execution. The witnesses can vary with length.

1. The parent completes that many rounds with a backedge `(x,r)`
   after at least one real mark. Some descendant is still live.
   A register `U` includes the initial reservation, names made by
   observer moves and all parts received at join, acquire or destroy
   (recorded by their supports). It retains receipts even if the
   observer forgets them. The backedge result itself is excluded.
2. The parent resumes `c† x` in the observer of the remaining
   descendants. From this actual state there is an infinitely marked
   path. The private names are `supp x \ (U ∪ supp (τ x) ∪ supp r)`.
3. **Every** infinitely marked path from there exposes some private
   name while both sides still need it. [`watch`][watch] permanently
   drops an atom as soon as deleting it from the reservation leaves
   a support of either the residual pool or the observer state.
   It excludes moves whose label or new observer part needs a
   still-tracked atom. It makes no changes to the actual reservation.

[`supports_erase_iff`][replay] justifies deletion even for observer
states with no global nominal instance. `exposed_of_blocked` extracts
one finite path to such a move **with** an infinitely marked extension.
An exposure can be in the part alone, including on a quiet move.
The name need not be the same on different paths. One exposure, or
even `Recurs` itself, does not imply failure. Krishnaswami’s guard
excludes the obstruction by `not_recurs_of_keepsNames`.

## Why one surviving path suffices

[Open equivariance][perm] changes the whole test. Here the residual
pool must stay fixed when the observer resumes with a different
input. [Reserve fresh probes][reserve] for the private atoms and
extend the renaming at each step to keep *all* newly learned names
away from the probes. No infinite set of globally unused names
is needed. [Replay][retire] disjoint swaps on the observer only.
If the pool forgets an atom, its swap can become global. If the
observer forgets it, cancel the swap. While both remember, the
surviving path fixes the interface, including the observer part.

[Revisit the finite prefix][prefix] with the probes reserved in
advance. The guessing observer can now use the public register,
image, returned part and probes. Apply the body square at the
enlarged reservation. [Each stage][stage] produces a whole marked
run or reaches an actual target mark and a new source boundary
with an infinitely marked extension. This coinduction never infers
infinite marks from independent finite prefixes.

**Remaining gap.** At forced exposure neither side can generally be
renamed alone. For example, a later lock receipt can reveal a name
that was private at feedback. To justify guessing it retroactively,
one would need to show that a matching execution could already
reserve it at feedback. A later allocation in that execution could
conflict with the reservation. The client shows why recording extra
reservations alone cannot authorize a guess. The [derivation proof][rank]
uses a stronger comparison justified by induction on fixed rules.
The [history counterexample][history] uses a different machine.
Neither settles arbitrary semantic squares on the standard heap.

## Run the client

The first theorem rejects a proposed observer that treats an extra
reservation as a receipt. The second checks permanent retirement.
The last extracts the obstruction from any failed typed equation
under the stated heap hypotheses. From the repository root run

```sh
d=$(mktemp -d)
doc=docs/ssa/ssa-v2/comparisons/observer-contact.md
awk '/^```lean$/ {p=1; next} /^```$/ {p=0} p' "$doc" > "$d/Client.lean"
make check CHECK_TARGETS="+Silmaril.SSA.Refinement.UniformSwap.Contact.Thms"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.Refinement.UniformSwap.Contact.Thms

namespace SSA.Designated.SC.Std

open _root_.SSA.Std (sigD16)
open _root_.SSA.Designated.Ref
open Nom Pool Pool.UniformSwap.Contact SepAlg
open scoped Pointwise ProdAlg

-- An actual heap observer with one optional name. Even a name
-- included in N cannot be recovered from a quiet move by guessing.
def register : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit where
  Q := Option ℕ
  part _ := (Heap.empty, FMap.empty, FMap.empty, FMap.empty)
  move _ B N l _ r := B = ∅ ∧ l = .quiet ∧ ∃ i ∈ N, r = some i

instance : MulAction (FinPerm ℕ) register.Q :=
  inferInstanceAs (MulAction (FinPerm ℕ) (Option ℕ))

theorem cannot_guess : ¬ register.Named ∅ := by
  intro en
  have empty : Supports (↑(∅ : Finset ℕ) : Set ℕ) (none : Option ℕ) := fun _ _ => rfl
  have h := (en.made ∅ none ∅ {0} .quiet true (some 0) (Finset.Subset.refl _) empty
    ⟨rfl, rfl, 0, Finset.mem_singleton_self _, rfl⟩).1
  have eq := h (FinPerm.swap 0 1) (by simp [MvLbl.given])
  change some (FinPerm.swap 0 1 0) = some (0 : ℕ) at eq
  rw [FinPerm.swap_apply_left] at eq
  cases eq

-- Once the observer forgets i, no future reacquisition of i
-- restricts the path. The other side can retain i throughout.
theorem after_forgetting {E : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit} [MulAction (FinPerm ℕ) E.Q]
    {z : State (model ℕ).sig E} {i : ℕ}
    (gone : Supports (↑(z.1.erase i) : Set ℕ) z.2.2)
    (yes : (sys (model ℕ).Mt (thr ℕ).sem E).Inf z) :
    (watch (model ℕ).Mt (thr ℕ).sem E).Inf (z, {i}) := by
  by_contra bad
  obtain ⟨j, hj, exposed⟩ := exposed_of_blocked yes bad
  have same : j = i := hj
  subst j
  exact exposed.retained.2.2 gone

variable {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr ℕ).parts Γ l} {K : LTyR (thr ℕ).parts Γ k}
  {M : LTyR (thr ℕ).parts Γ m} {M' : LTyR (thr ℕ).parts Γ m'}
  {s : CTm (thr ℕ) Γ ξ l (.lab k)} {h : CTm (thr ℕ) Γ ξ m' (.lab m)}
  {t : CTm (thr ℕ) Γ ξ (.prod k m) (.lab m)} {t' : CTm (thr ℕ) Γ ξ (.prod k m') (.lab m')}

theorem obstruction (hp : h.Pure) (hs : (scRuns (thr ℕ)).ValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M)
    (bad : ¬ PoolRelRuns.Lab L (.fix s t) (h.ssubst (.fix s t')) M) :
    ∃ (γ : (model ℕ).env Γ) (o : Obs) (τ : (model ℕ).lab m → (model ℕ).lab m'),
      (∀ a, h.den γ a = Tree.ret (τ a)) ∧
      Recurs (model ℕ).Mt (thr ℕ).sem (postD M γ o) (supp γ) (t.den γ) τ := by
  by_contra! no
  exact bad (fixUnif_of_not_recurs hp hs ht ht' hh sq no)

end SSA.Designated.SC.Std
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[row]: krishnaswami-unif-runs.md
[label]: krishnaswami-fix-unif-runs.md
[defs]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/Loop/Defs.lean
[loop]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/Loop/Thms.lean
[typed]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/Labels/Thms.lean
[fit]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/Labels.lean
[std]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/Thms.lean
[order]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/Order/Thms.lean
[watch]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/Watch/Defs.lean
[replay]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/Watch/Thms.lean
[reserve]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/Reserve.lean
[retire]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/Replay.lean
[prefix]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/Prefix.lean
[stage]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/Contact/Progress.lean
[perm]: run-equivariance.md
[rank]: ranked-derivations.md
[history]: outer-uniformity.md
