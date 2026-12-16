module

public import Silmaril.SSA.ThreadLaws.Defs
public import Silmaril.SSA.ThreadLaws.ForkJoin.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.Proofs.SSA.ThreadLaws.ChildJoin
import Silmaril.Proofs.SSA.ThreadLaws.Nested
import Silmaril.Proofs.SSA.ThreadLaws.ReservedName
import Silmaril.Proofs.SSA.ThreadLaws.Exchange
import Silmaril.Proofs.SSA.ThreadLaws.PastTerm
import Silmaril.Proofs.SSA.ThreadLaws.FirstTerm

/-!
# Fork laws in Neel Krishnaswami's *SSA v2*

These results concern the unchanged port at `80df7eaef18731316a51ccf036a32b6eb662b033`.
The `ChildStops` pool simulations adapt Krishnaswami's later proofs at
`d313f96b7fd926454ca15d676f23000fc438d9ce` (see `ForkJoin/Thms.lean`).
The structural proofs, counterexample and comparison with `Scoped` are new.
The missing condition is also identified by Krishnaswami in `notes/concurrent/proofs-laws.md`
at `8b1cafb7222b70b267058771f45656953ae21437`. See `NOTICES/KrishnaswamiSSA`.

Substitution enters both branches of the inner fork. On the left the inner child stops,
its parent joins it and reaches bottom. On the right the child has no inhale outcome,
and the parent cannot join a running child. Deadlock is not divergence. The example
addresses the unrestricted tree field. In a typed fork, the child is already sequenced
with stop (`lean/SSA/Conc/Term.lean`).
-/

public section

namespace SSA

open Nom Ref

/-- A stop node has no return. See Krishnaswami, `lean/SSA/Conc/ChildStops.lean`. -/
theorem Tree.noRet_stopT {𝔸 Fml X : Type} {S : ActSig} :
    Tree.NoRet (Tree.stopT : Tree (thrSigF 𝔸 Fml S).R X) :=
  Pool.ThreadLaws.noRet_stopT

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-- Krishnaswami's statement for all regions and labels, proved here via scoping. -/
theorem Ref.CTm.den_stops {m : S.CTy} (t : CTm T Γ l m) (γ : I.env Γ) :
    CSemStops T l m (t.den γ) :=
  Ref.ThreadLaws.den_stops t γ

/-- Every region satisfies the path condition, independently of its typing derivation. -/
theorem Ref.CTm.den_childStops (r : CTm T Γ l .reg) (γ : I.env Γ) : Tree.ChildStops (r.den γ) :=
  r.den_stops γ

end SSA

namespace Silmaril.SSA.ThreadLaws.Nested

open _root_.SSA Nom SepAlg
open scoped ProdAlg

local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

/-- The parallel tree satisfies the safety premise on the empty part. -/
theorem safe_parallel (D : Finset ℤ) : Pool.SafeRet (Std.model ℤ).Mt T.sem D parallel emp :=
  Silmaril.Proofs.SSA.ThreadLaws.Nested.safe_parallel D

/-- The serial tree satisfies the same premise. -/
theorem safe_serial (D : Finset ℤ) : Pool.SafeRet (Std.model ℤ).Mt T.sem D serial emp :=
  Silmaril.Proofs.SSA.ThreadLaws.Nested.safe_serial D

/-- Two forks, a stop and a join reach bottom in the still environment. -/
theorem parallel_diverges (D : Finset ℤ) :
    Pool.DivAt (Std.model ℤ).Mt T.sem (Pool.Env.still Unit emp) D
      (Pool.Cfg.closed 0 parallel emp) () () :=
  Silmaril.Proofs.SSA.ThreadLaws.Nested.parallel_diverges D

/-- The only possible first step leads to a stalled pool without bottom. -/
theorem serial_not_diverges (D : Finset ℤ) :
    ¬ Pool.DivAt (Std.model ℤ).Mt T.sem (Pool.Env.still Unit emp) D
      (Pool.Cfg.closed 0 serial emp) () () :=
  Silmaril.Proofs.SSA.ThreadLaws.Nested.serial_not_diverges D

/-- The two safe instances of the raw fork-join equation disagree on `DivAt`. -/
theorem not_forkJoin : ¬ Ref.PoolEqT T parallel serial :=
  Silmaril.Proofs.SSA.ThreadLaws.Nested.not_forkJoin

/-- The exposed return in the nested child violates the path condition. -/
theorem not_childStops : ¬ Tree.ChildStops nestedBody :=
  Pool.ThreadLaws.nested_not_childStops

/-- No choice of effects can satisfy all the pinned fields in the standard heap model. -/
theorem not_poolThreadLaws (Es : Ref.EffSem (Std.model ℤ)) (𝓔 : Ref.CEffAlg T) :
    ¬ Ref.PoolThreadLaws T Es 𝓔 :=
  fun h => not_forkJoin (h.forkJoin emptyF emptyF nestedBody blocked)

end Silmaril.SSA.ThreadLaws.Nested

namespace Silmaril.SSA.ThreadLaws

open _root_.SSA Nom Ref
open scoped ProdAlg

/-- Structural scoping implies Krishnaswami's path condition. -/
theorem Scoped.childStops {𝔸 Fml X : Type} {S : ActSig}
    {c : _root_.SSA.Tree (thrSigF 𝔸 Fml S).R X} (hc : Scoped c) : Tree.ChildStops c :=
  Pool.ThreadLaws.scoped_childStops hc

/-- A stop at the root has no return path but is forbidden by structural scoping. -/
theorem childStops_stop_not_scoped {𝔸 Fml X : Type} {S : ActSig} :
    Tree.ChildStops (Tree.stopT : _root_.SSA.Tree (thrSigF 𝔸 Fml S).R X) ∧
      ¬ Scoped (Tree.stopT : _root_.SSA.Tree (thrSigF 𝔸 Fml S).R X) :=
  ⟨fun p x hx => (Tree.noRet_stopT p x hx).elim, Pool.ThreadLaws.stop_not_scoped⟩

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The pinned L2 field `forkFork`. The continuation sees the same two ids in the same
argument positions. Neither child needs to be local or terminating. The model is equivariant
and satisfies W1. Safety on each side supplies the precise splits.

The matching pool takes both forks when the first pool takes its first fork. It parks the
extra child while simulating all intervening actions and moves. One decreasing index allows
the second fork to match zero steps. Permutations fix the starting names and are undone on
finite observations. The proof covers `Ends`, `Covers`, `DivAt` and `Infs`, including runs
where the parent never takes its second fork. See Krishnaswami, `notes/concurrent/proofs-laws.md`.
-/
theorem forkFork (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {X Z₁ Z₂ : Type} [Nominal 𝔸 X] (P₁ Q₁ P₂ Q₂ : T.Fml)
    (c₁ : T.Tr Z₁) (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X) :
    PoolEqT T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b) :=
  fun _ _ _ hs hs' =>
    ⟨Pool.ThreadLaws.exchange_le hW (Model.mt_equivariant hE) T.sem_smul hs hs',
     Pool.ThreadLaws.exchange_le hW (Model.mt_equivariant hE) T.sem_smul hs' hs⟩

variable {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

/-- Every typed region in the pinned syntax has scoped returns. This includes
iteration and thread and lock nodes. No validity premise is needed. -/
theorem scoped_region (r : CTm T Γ l .reg) (γ : I.env Γ) : Scoped (r.den γ) :=
  Ref.ThreadLaws.scoped_region r γ

/-- Krishnaswami's later L2 fork-join law, `lean/SSA/Thread/PoolLawGoals.lean`.
Require only that no path to a return enters a nested fork child. The
discarded result `Z` needs no nominal instance. Safety on both trees is
part of the comparison domain of `PoolEqT`. -/
theorem forkJoin_childStops (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {X Z : Type} [Nominal 𝔸 X] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Tree.ChildStops c) :
    PoolEqT T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r) :=
  Ref.ThreadLaws.join_childStops hE hW P Q c r hc

/-- The typed equation under equivariance and W1. The body can have any
derivation that supplies validity of the two whole regions. -/
theorem forkJoinAt_of_equivariant (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {P₀ : CAssn T Γ} (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg) (r : CTm T Γ l .reg)
    (hlhs : CValidReg L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hrhs : CValidReg L (.slet (.lam r.wk) c) P₀) :
    PoolEqAt (.fork P Q c (.join (.var .z) r.wk)) (.slet (.lam r.wk) c) P₀ :=
  Ref.ThreadLaws.join_term_of P Q c r hlhs hrhs fun γ =>
    forkJoin_childStops hE hW (P.at γ) (Q.at γ) (c.den γ) (r.den γ) (c.den_childStops γ)

/-- A repaired L2 fork-join law on trees. The child can diverge, block, or
spawn other threads. Scoping prevents a continuation from entering a nested
child through a return. No locality or totality assumption on `c` is needed. -/
theorem forkJoin_scoped (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {X Z : Type} [Nominal 𝔸 X] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Scoped c) :
    PoolEqT T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r) :=
  fun _ _ _ hs hs' => Pool.ThreadLaws.scopedJoin hW (Model.mt_noInvent hI hW) (Model.mt_persAct hL hW)
    (Model.mt_equivariant hE) T.sem_smul hc r hs hs'

/-- The typed fork-join equation has no extra scoping premise. -/
theorem forkJoinAt (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {P₀ : CAssn T Γ}
    (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg) (r : CTm T Γ l .reg)
    (hlhs : CValidReg L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hrhs : CValidReg L (.slet (.lam r.wk) c) P₀) :
    PoolEqAt (.fork P Q c (.join (.var .z) r.wk)) (.slet (.lam r.wk) c) P₀ :=
  Ref.ThreadLaws.join_term hE hI hW hL P Q c r hlhs hrhs

/-- The typed fork-fork equation with the bound ids exchanged by `Ren.swap`. -/
theorem forkForkAt (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {P₀ : CAssn T Γ} (P₁ Q₁ P₂ Q₂ : FmlIn T Γ) (c₁ c₂ : CTm T Γ (.arr .unit) .reg)
    (r : CTm T (.base T.tid :: .base T.tid :: Γ) l .reg)
    (hlhs : CValidReg L (.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r)) P₀)
    (hrhs : CValidReg L (.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren Ren.swap))) P₀) :
    PoolEqAt (.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r))
      (.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren Ren.swap))) P₀ :=
  Ref.ThreadLaws.exchange_term hE hW P₁ Q₁ P₂ Q₂ c₁ c₂ r hlhs hrhs

/-- The pinned L2 fork-first equation. From the total judgment on `c`, use
just `.1` (total validity). The postcondition `Lc` may be arbitrary. The parent
`d` may fork, use locks, block, or diverge. As in `forkPast`, assume (I8),
(W1) and (I9). The proof preserves `Ends`, `Covers`, `DivAt` and `Infs` with
no fairness hypothesis. See Krishnaswami, `notes/concurrent/proofs-laws.md`. -/
theorem forkFirst (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {P₀ : CAssn T Γ} {A : S.Ty} (P Q : FmlIn T Γ) {c : CTm T Γ (.arr .unit) .reg}
    {Lc : LTyR T.parts Γ (.arr .unit)} (d : CTm T Γ (.arr A) .reg) (r : CTm T (A :: Γ) l .reg)
    (hl : c.Local) (hv : CValidRegT Lc c ((obsA T Γ Q.lv ∅).star P.assn))
    (hlhs : CValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk)) P₀)
    (hrhs : CValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAt (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  Ref.ThreadLaws.first_term hE hI hW hL P Q d r hl hv hlhs hrhs

/-- The typed L2 field `forkPast`. Only the total safety component (`.1`) of the
total judgment on `d` is needed. The model hypotheses are (I8), (W1) and (I9).
Both sides have exactly the observations of an ordinary pool after a fresh fork
and a finite run of `d` on its own part. No fairness or determinism is assumed.
See Krishnaswami, `notes/concurrent/proofs-laws.md` and `lean/SSA/Conc/EqPoolGoals.lean`.
-/
theorem forkPast (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {F : CAssn T Γ} {A : S.Ty} (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg)
    {d : CTm T Γ (.arr A) .reg} {Ld : LTyR T.parts Γ (.arr A)}
    (r : CTm T (A :: .base T.tid :: Γ) l .reg) (hl : d.Local) (hv : CValidRegT Ld d F)
    (hlhs : CValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hrhs : CValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d) (P.assn.star F)) :
    PoolEqAt (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d) (P.assn.star F) :=
  Ref.ThreadLaws.past_term hE hI hW hL P Q c r hl hv hlhs hrhs

end Silmaril.SSA.ThreadLaws

namespace Silmaril.SSA.ThreadLaws.ReservedName

open _root_.SSA Nom SepAlg
open Nested (T emptyF)
open scoped ProdAlg

local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

/-- Structural scoping rejects the unreachable parent edge for name zero. -/
theorem separates : Tree.ChildStops body ∧ ¬ Scoped body :=
  ⟨Silmaril.Proofs.SSA.ThreadLaws.ReservedName.stops,
   Silmaril.Proofs.SSA.ThreadLaws.ReservedName.not_scoped⟩

/-- A comparison on an actual part. Both safety proofs are in the conclusion,
as well as both directions of all four pool observations. -/
theorem equiv {D : Finset ℤ} (hD : 0 ∈ D) :
    Pool.Equiv (Std.model ℤ).Mt T.sem D parallel serial emp :=
  forkJoin_childStops (T := T) Std.equivariant Heap.w1 emptyF emptyF body (Tree.ret ()) separates.1
    D emp (by simp [NomSepAlg.supp_emp]) (Silmaril.Proofs.SSA.ThreadLaws.ReservedName.safe_parallel hD)
    (Silmaril.Proofs.SSA.ThreadLaws.ReservedName.safe_serial hD)

end Silmaril.SSA.ThreadLaws.ReservedName
