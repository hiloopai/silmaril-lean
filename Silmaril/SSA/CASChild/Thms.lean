module

public import Silmaril.SSA.CASChild.Defs
public import Silmaril.SSA.CASTypedContext.Thms
import Silmaril.Proofs.SSA.CASChild.Typed

/-! New Silmaril proofs of projected equivalence in typed contexts for
Neel Krishnaswami’s *ssa-v2*, `notes/concurrent/ra/cas.md` §6. See
`docs/ssa/ssa-v2/comparisons/cas-child.md` for the observations and scope. -/

@[expose] public section
namespace SSA.CASChild

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

variable {p g m n : Mem A} {a : (Atomic.asigV A).Act} {b : (Atomic.asigV A).Ret a.kind}
    {B G : Finset A} {c d : Cfg A X} {v w : Views A} {z : Res A (X × Heap A)}

/-- A physical action safe on the smaller memory has the very same reply
and allocation names there. The extra history memory has not changed. -/
theorem unframe (safe : (Atomic.mach A).step a p ≠ none) (j : Join p g m)
    (h : (Atomic.mach A).ActStep a m B b n) (fr : Disjoint B (supp a)) :
    ∃ q, Join q g n ∧ (Atomic.mach A).ActStep a p B b q :=
  Proofs.unframe safe j h fr

/-- Conversely, run an owned step with any compatible frame its fresh names avoid. -/
theorem frame (j : Join p g m) (h : (Atomic.mach A).ActStep a p B b n)
    (fr : Disjoint B (supp a)) (fg : Disjoint B (supp g)) :
    ∃ q, Join n g q ∧ (Atomic.mach A).ActStep a m B b q :=
  Proofs.frame j h fr fg

/-- No thread, lock, memory history or view can learn an avoided private name. -/
theorem fresh_step (hs : RPoolStep (Atomic.mach A) c m B d n)
    (fr : Disjoint G (supp (𝔸 := A) (c, m))) (hb : Disjoint G B) :
    Disjoint G (supp (𝔸 := A) (d, n)) :=
  Proofs.fresh_step hs fr hb

/-- Reuse of a dead name cannot make it free in a return. -/
theorem Returns.support (h : Returns c m z) : supp z ⊆ supp (𝔸 := A) (c, m) :=
  Proofs.returns_supp h

/-- Transport the previously checked view comparison to any physical pool. -/
theorem garbage (σ : Pool A X) (hv : CASContinuation.ViewsEq G v w)
    (hm : CASContinuation.MemEq G m n) : Le (σ, v) m (σ, w) n :=
  Proofs.garbage σ hv hm

/-- Ordinary outcome projection. The separate deadlock comparison is
available from the two directions of `Same`. -/
theorem Same.projected (h : Same c m d n) :
    (outR (Atomic.mach A) c m).map (fun O => Option.map (over A).eraseRun '' O) =
      (outR (Atomic.mach A) d n).map (fun O => Option.map (over A).eraseRun '' O) :=
  Proofs.project h

section Slot
variable {i : Thr A} {σ : Pool A X} {K : Y → Flip.Program A X} {out : Val A → Y} {D : Finset A}

/-- Either winner has a schedule in the given pool. Cleanup restores
all history memory, modes, locks and sibling trees. Every view agrees
off the names of the schedule. Those names can avoid any finite set. -/
theorem replay (he : ∀ (π : FinPerm A) x, π • out x = out (π • x))
    (hk : ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → ∀ y, π • K y = K (π • y))
    (tr : σ.tree i = some (Tree.bind (Flip.program out) K)) (b : Bit) (F : Finset A) :
    ∃ B w, Disjoint B F ∧ CASContinuation.ViewsEq B w v ∧
      Machine.Chain (fun (u : Cfg A X × Mem A) N z =>
        RPoolStep (Atomic.mach A) u.1 u.2 N z.1 z.2)
        ((σ, v), m) B ((σ.setTree i (K (out (toNum b))), w), m) :=
  Proofs.replay he hk tr b F

/-- Replace the physical choice at any live slot, with any finitely
capturing continuation. Both complete pools must be fault free.
Siblings may take arbitrarily many steps and may detach the focus. -/
theorem choice (he : ∀ (π : FinPerm A) x, π • out x = out (π • x))
    (hk : ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → ∀ y, π • K y = K (π • y))
    (hi : i ∈ σ.threads) :
    let c := (σ.setTree i (Tree.bind (Flip.program out) K), v)
    let d := (σ.setTree i (Tree.bind (toss (fun b => out (toNum b))) K), v)
    ¬ RPoolFaults (Atomic.mach A) c m → ¬ RPoolFaults (Atomic.mach A) d m → Same c m d m :=
  Proofs.choice he hk hi

end Slot

section Erasure
variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {M : Type} [NomSepAlg A M] {MR : Machine A (S.withView A) M} {G : S.Kind → Prop}
    {c d : St A S X × Views A} {m : M}

/-- With nonblocking base actions, ghost erasure preserves and reflects
possible deadlock itself, even when other runs can diverge. -/
theorem deadlocks_iff (he : MR.Equivariant) (hg : RStutters MR G) (nb : ∀ a w, MR.step a w ≠ some ∅)
    (h : RErases G c d) (nf : ¬ RPoolFaults MR c m) :
    RPoolDeadlocks9BA MR c m ↔ RPoolDeadlocks9BA MR d m :=
  Proofs.deadlocks_iff he hg nb h nf

end Erasure

open Designated.Ref CASChoiceTyping
open CASTypedContext (At Initial physical erase_plug)
open CASContinuation (Context start)
variable {P : Pure A} {l : P.sig.LTy} {V : RA.View A}

/-- The atomic stage satisfies the nonblocking and stuttering conditions.
This removes instructions from the whole region without projecting memory. -/
theorem erase_deadlocks (r : CTm P.threads [] .nil l .reg) (V : RA.View A) (n : Mem A)
    (safe : ¬ RPoolFaults (machine A) (St.init (Tree.forget (r.den .unit)), Views.init V) n) :
    RPoolDeadlocks9BA (machine A) (St.init (Tree.forget (r.den .unit)), Views.init V) n ↔
      RPoolDeadlocks9BA (Atomic.mach A) (CASTypedContext.physical P r V) n :=
  Proofs.erase_deadlocks r V n safe

/-- Numeric choice in the frozen signature, requiring only safety of
the physical programs. The outer label type is unrestricted. -/
theorem number_safe {l : (standard A).sig.LTy} (C : CASContinuation.Context (standard A) (.arr (.base .val)) l)
    (left : ¬ RPoolFaults (Atomic.mach A) (physical _ (C.plug number) V) m)
    (right : ¬ RPoolFaults (Atomic.mach A) (physical _ (C.plug pick) V) m) :
    Same (physical _ (C.plug number) V) m (physical _ (C.plug pick) V) m :=
  Proofs.number_safe C left right

/-- Boolean choice with the pure equality-to-one test. -/
theorem flipCas_safe {l : (tested A).sig.LTy} (C : CASContinuation.Context (tested A) (.arr (.sum .unit .unit)) l)
    (left : ¬ RPoolFaults (Atomic.mach A) (physical _ (C.plug flipCas) V) m)
    (right : ¬ RPoolFaults (Atomic.mach A) (physical _ (C.plug (CASChoice.primitive (tested A))) V) m) :
    Same (physical _ (C.plug flipCas) V) m (physical _ (C.plug (CASChoice.primitive (tested A))) V) m :=
  Proofs.flipCas_safe C left right

variable {φ ψ : Fx}

/-- Transfer the physical comparison of two typed complete fillings,
including deadlock and divergence separately, to the annotated programs. -/
theorem transport {τ σ : P.sig.Ty} {Ax : CAx P.threads} {F G : CAssn P.threads []}
    {Q : CAssn P.threads [σ]} {C : Context P (.arr τ) (.arr σ)}
    {r s : CTm P.threads [] .nil (.arr τ) .reg}
    (h : At P Ax F φ C Q ψ G) (hr : Typed P Ax F φ r) (hs : Typed P Ax F φ s)
    (init : Initial P G V m) (same : Same (physical P (C.plug r) V) m (physical P (C.plug s) V) m) :
    CASContinuation.Same (start P C r V) m (start P C s V) m :=
  Proofs.transport h hr hs init same

/-- The complete numeric choice in every resource-typed closed context,
including nested child positions. The two endpoint typings are derived. -/
theorem number_context {σ : (standard A).sig.Ty} {Ax : CAx (standard A).threads}
    {C : Context (standard A) (.arr (.base .val)) (.arr σ)} {Q : CAssn (standard A).threads [σ]}
    {F G : CAssn (standard A).threads []} (h : At (standard A) Ax F φ C Q ψ G)
    (init : Initial (standard A) G V m) :
    CASContinuation.Same (start _ C number V) m (start _ C pick V) m :=
  transport h (number_der Ax F φ) (pick_der Ax F φ) init
    (number_safe C (erase_plug _ h (number_der Ax F φ) init).2.1 (erase_plug _ h (pick_der Ax F φ) init).2.1)

/-- Section 6's Boolean choice under the same projected observation.
There is no premise on the position, hole assertion, scheduler or clocks. -/
theorem flipCas_context {σ : (tested A).sig.Ty} {Ax : CAx (tested A).threads}
    {C : Context (tested A) (.arr (.sum .unit .unit)) (.arr σ)} {Q : CAssn (tested A).threads [σ]}
    {F G : CAssn (tested A).threads []} (h : At (tested A) Ax F φ C Q ψ G)
    (init : Initial (tested A) G V m) :
    CASContinuation.Same (start _ C flipCas V) m (start _ C (primitive (tested A)) V) m :=
  transport h (flipCas_der Ax F φ) (primitive_der _ Ax F φ) init
    (flipCas_safe C (erase_plug _ h (flipCas_der Ax F φ) init).2.1
      (erase_plug _ h (primitive_der _ Ax F φ) init).2.1)

end
end SSA.CASChild
