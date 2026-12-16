module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.TripleThread.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Lock.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Old.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldAt.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Flip.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# `flip_at` at the level of the model (notes/concurrent/ra/cas.md 7.2)

```
flip_at() = let c = alloc(0); let k = newlock_at[∃b. c ↦ b]();
            let a = fork { lock_at(k); write(c, 0); unlock_at(k) };
            let b = fork { lock_at(k); write(c, 1); unlock_at(k) };
            join a; join b; lock_at(k); let r = read(c);
            let x = unshare(k); free(k); free(c); ret r
```

The triple `{ emp } flip_at() { r. emp ∧ (r = 0 ∨ r = 1) }` (`FlipSem.flipAt_triple`), from the
rules of `RA/Atomic/Rules.lean`, `Lock.lean`, `Old.lean` and `TripleThread.lean`.  What the lock
protects is `∃b ∈ {0, 1}. c ↦ b` (`bitAt c`), so the result is a bit.

The model is abstract, so the example is stated for any `semR`, `app` with what it uses
(`FlipSem semR app`): a family `fam c` that is the family of a lock that protects `bitAt c`, and a
formula `tok k c` whose meaning is the half token `at_½(k, fam c)`, equivariant, and `semR`
monotone in the view.  The two precisions that the clauses ask are proved from these
(`FlipSem.tok_precise`, `FlipSem.fam_precise`).

* `acell_join`, `atTok_split`, `atTok_join`: `at_{q₁+q₂}(l, Q) ⊣⊢ at_{q₁}(l, Q) ∗ at_{q₂}(l, Q)`.
  Joining needs no condition: two cells at `l` compose only if they have one family and one first
  timestamp, and the product has only the parts that compose.
* `atTok_precise`: a part has at most one sub-part that is the token `at_q(l, Q)`.
* `ptsTo_excl`, `ptsTo_precise`; `bitAt c`, `bitAt_mono`, `bitAt_excl` (`J ∗ J ⊢ ⊥`),
  `bitAt_precise`, `bitAt_write`, `bitAt_read`.
* The pieces of the program as functions of their names: `childBody`, `child`, `flipEnd`,
  `flipTail`, `flipJoin`, `flipFork2`, `flipFork1`, `flipLock`, `flipAt`; each is equivariant
  (`smul_lockAt`, `smul_childBody`, …), and every support that a rule asks is read off that.
* `FlipSem.childBody_triple`, `child_thread`, `flipEnd_triple`, `flipTail_triple`,
  `flipJoin_triple`, `flipFork2_triple`, `flipFork1_triple`, `flipLock_triple`, `flipAt_triple`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (Fam Fml) in
/-- `∃b ∈ {0, 1}. c ↦ b`: what the lock of `flip_at` protects. -/
def bitAt (c : 𝔸) : VAssn 𝔸 Fam Fml :=
  fun V => {p | ∃ b : Val 𝔸, (b = Val.num 0 ∨ b = Val.num 1) ∧ p ∈ ptsTo Fam Fml c b V}

/-! ## What the example asks of the model -/

/-- **What `flip_at` uses of the model.**  For each location `c`, a family `fam c` that is the
family of a lock that protects `∃b ∈ {0, 1}. c ↦ b`; for each `k` and `c`, a formula `tok k c`
that means the half token `at_½(k, fam c)`, equivariant, since it is in the trees; and the meaning
of formulas grows with the view. -/
structure FlipSem (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml) where
  /-- the family `Q_c` -/
  fam : 𝔸 → Fam
  /-- the formula `at_½(k, Q_c)` -/
  tok : 𝔸 → 𝔸 → Fml
  tok_smul : ∀ (π : FinPerm 𝔸) (k c : 𝔸), π • tok k c = tok (π k) (π c)
  mono : semR.Mono
  lock : ∀ c, LockFam semR app (fam c) (bitAt Fam Fml c)
  tok_sem : ∀ k c V, semR (tok k c) V = atTok Fml (1 / 2) k (fam c) V

/-! ## The program, in pieces that are functions of their names -/

section Prog

variable (Fml) (tok : 𝔸 → 𝔸 → Fml)

/-- `lock_at(k); write(c, v); unlock_at(k)`. -/
noncomputable def childBody (k c : 𝔸) (v : Val 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (lockAt Fml k) fun _ =>
    Tree.bind (opA Fml (.inl SEOpD16.write) (c, v)) fun _ => unlockAt Fml k

/-- A child: its body, then `stop`. -/
noncomputable def child (k c : 𝔸) (v : Val 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (childBody Fml k c v) fun _ => stopT 𝔸 Fml (Val 𝔸)

/-- `let x = unshare(k); free(k); free(c); ret r`. -/
noncomputable def flipEnd (k c : 𝔸) (r : Val 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (opA Fml (.inr .unshare) k) fun _ =>
    Tree.bind (opA Fml (.inl SEOpD16.free) k) fun _ =>
      Tree.bind (opA Fml (.inl SEOpD16.free) c) fun _ => Tree.ret r

/-- `lock_at(k); let r = read(c); …`. -/
noncomputable def flipTail (k c : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (lockAt Fml k) fun _ => Tree.bind (opA Fml (.inl SEOpD16.read) c) (flipEnd Fml k c)

/-- `join a; join b; …`. -/
noncomputable def flipJoin (k c a b : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (joinOp Fml a) fun _ => Tree.bind (joinOp Fml b) fun _ => flipTail Fml k c

/-- `let b = fork { lock_at(k); write(c, 1); unlock_at(k) }; …`. -/
noncomputable def flipFork2 (k c a : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.node (R := (thrSigF 𝔸 Fml (asig 𝔸)).R) ⟨.inr .fork, (tok k c, tok k c)⟩
    (Sum.elim (fun b : 𝔸 => flipJoin Fml k c a b) fun _ : PUnit.{1} => child Fml k c (Val.num 1))

/-- `let a = fork { lock_at(k); write(c, 0); unlock_at(k) }; …`. -/
noncomputable def flipFork1 (k c : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.node (R := (thrSigF 𝔸 Fml (asig 𝔸)).R) ⟨.inr .fork, (tok k c, tok k c)⟩
    (Sum.elim (fun a : 𝔸 => flipFork2 Fml tok k c a) fun _ : PUnit.{1} =>
      child Fml k c (Val.num 0))

/-- `let k = newlock_at(); …`. -/
noncomputable def flipLock (c : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (newlockAt Fml) fun k => flipFork1 Fml tok k c

/-- **`flip_at`.** -/
noncomputable def flipAt : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (opA Fml (.inl SEOpD16.alloc) (Val.num 0)) fun c => flipLock Fml tok c

end Prog

end Atomic

end RAV

end SSA
