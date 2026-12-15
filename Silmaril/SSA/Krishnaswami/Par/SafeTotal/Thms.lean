module

public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms
public import Silmaril.SSA.Krishnaswami.Run.Rounds.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.SafeTotal

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SafeTotal.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A loop with a variant, for a safe body

`Safe` is a partial-correctness predicate: a safe loop may run for ever.  This file gives the
rule that says it does not.

* `Safe.exits_perm`: an exit of a tree that is safe with nothing shared is in the postcondition,
  up to a renaming of the names that the run made.  The renaming fixes any set that these
  names avoid, and the frame is as it was.
* `Safe.dagger_total`: the loop `c† x` has no run that diverges and no run that is blocked, if
  each body is safe for "exit, or go round again lower in a well-founded order", and no body
  diverges or is blocked.

The invariant and the postcondition need no finite support.  A triple describes an exit up to a
renaming, so `TripleTotal.dagger` asks for supports, to carry the invariant along the renaming.
`Safe` describes every run whose names avoid the names that the thread knows, and the rounds of
a loop may be chosen to avoid any finite set (`Diverges.rounds`, `Halts.rounds`).  So the
renaming is applied to the rest of the run, and not to the invariant.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- An exit of a tree that is safe with nothing shared, whose names avoid `D'`: up to a
renaming that fixes `D'`, it is in the postcondition, with the frame as it was. -/
theorem Safe.exits_perm (hE : M.Equivariant) {D D' : Finset 𝔸} {c : Tree S.R X} {h g w w' : W}
    {Q : Set (X × W)} (hs : M.Safe {emp} D c h (fun _ => Q)) (hj : Join h g w)
    {B : Finset 𝔸} {x : X} (hex : M.Exits c w B x w') (hD : D ⊆ D') (hB : Disjoint B D') :
    ∃ (π : FinPerm 𝔸) (h' : W), (∀ a ∈ D', π a = a) ∧ Join h' g (π • w') ∧ (π • x, h') ∈ Q :=
  Safe.proof_exits_perm hE hs hj hex hD hB

/-- The rule for loops with a variant.  Each body is safe, from each state of the invariant at
`n`, for the postcondition of the loop or the invariant at some `m` below `n`; and no body
diverges or is blocked.  Then the loop does not diverge and is not blocked. -/
theorem Safe.dagger_total (hE : M.Equivariant) {c : X → Tree S.R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {ι : Type*} {r : ι → ι → Prop} (hwf : WellFounded r)
    {Q : Set (Y × W)} {J : ι → Set (X × W)}
    (hc : ∀ n x h, (x, h) ∈ J n →
      ∃ D, M.Safe {emp} D (c x) h (fun _ => sumPost Q {p | ∃ m, r m n ∧ p ∈ J m}))
    (ht : ∀ n x h, (x, h) ∈ J n → ∀ g w, SepAlg.Join h g w →
      ¬ M.Diverges (c x) w ∧ ¬ M.Blocked (c x) w)
    {n : ι} {x : X} {h : W} (hx : (x, h) ∈ J n) {g w : W} (hj : SepAlg.Join h g w) :
    ¬ M.Diverges (Tree.dagger c x) w ∧ ¬ M.Blocked (Tree.dagger c x) w :=
  Safe.proof_dagger_total hE hcs hwf hc ht hx hj

end Machine

end SSA
