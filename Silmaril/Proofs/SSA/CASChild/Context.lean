module

public import Silmaril.Proofs.SSA.CASChild.Fork
public import Silmaril.Proofs.SSA.CASChild.Physical

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

open CASContinuation (Context)
open Designated.Ref
open CASTypedContext (physical)
variable {P : Pure A} {i l : P.sig.LTy} {r u : CTm P.threads [] .nil i .reg}

private theorem not_name (a : A) (h : ∀ π : FinPerm A, π • a = a) : False := by
  have sub := supp_subset (t := ∅) (fun π _ => h π)
  rw [supp_name] at sub
  exact Finset.notMem_empty a (sub (Finset.mem_singleton_self a))

/- The empty value context limits the path to the literal hole. Only
stoup lets and left forks can occur. Their siblings are unrestricted. -/
private def Under (P : Pure A) {l : P.sig.LTy} (r u : CTm P.threads [] .nil l .reg) : Prop :=
  ∀ {X : Type} [Nominal A X] (K : P.interp.lab l → Flip.Program A X),
    (∀ (π : FinPerm A) y, π • K y = K (π • y)) →
    AtSlot (Tree.bind (physicalTree P r) K) (Tree.bind (physicalTree P u) K)

private inductive Lifted (P : Pure A) {i : P.sig.LTy} (r u : CTm P.threads [] .nil i .reg) :
    {Γ : Ctx P.sig} → {ξ : Comp Γ} → {l : P.sig.LTy} → {U : P.sig.CTy} →
      CCtx P.threads [] .nil i Γ ξ l U → Prop where
  | mk {l : P.sig.LTy} {C : Context P i l} : Under P (C.plug r) (C.plug u) → Lifted P r u C

private theorem sequence (t : CTm P.threads [] .nil l (.lab i)) (h : Under P r u) :
    Under P (.slet t r) (.slet t u) := by
  intro X _ K eqv
  let f : P.interp.lab i → Flip.Program A (P.interp.lab l) :=
    t.erased.den₀ P.threads (P.interp.cenv .nil .unit)
  change AtSlot (Tree.bind (Tree.bind (physicalTree P r) f) K) (Tree.bind (Tree.bind (physicalTree P u) f) K)
  rw [Tree.bind_assoc, Tree.bind_assoc]
  refine h _ fun π y => ?_
  rw [Tree.smul_bind, show π • f y = f (π • y) from label_equiv t π y]
  simp only [eqv, smul_inv_smul]

private theorem parent {c d : CTm P.threads [] .nil (.arr .unit) .reg} (p q : FmlIn P.threads [])
    (t : CTm P.threads [.base .tid] (Comp.c .nil) l .reg) (h : Under P c d) :
    Under P (.fork p q c t) (.fork p q d t) := by
  intro X _ K eqv
  simp only [physicalTree, CTm.erased, Designated.ETm.den₀]
  erw [Tree.bind_assoc, Tree.bind_assoc, Tree.thrOp₀_bind, Tree.thrOp₀_bind]
  apply fork
  · intro a; rfl
  change AtSlot (Tree.bind (Tree.bind (physicalTree P c) (fun _ => Tree.stop₀)) K)
    (Tree.bind (Tree.bind (physicalTree P d) (fun _ => Tree.stop₀)) K)
  rw [Tree.bind_assoc, Tree.bind_assoc]
  refine h _ fun π y => ?_
  rw [Tree.smul_bind, Tree.smul_stop₀]
  simp only [eqv, smul_inv_smul]

private theorem lift {Γ : Ctx P.sig} {ξ : Comp Γ} {U : P.sig.CTy} (h : Under P r u)
    (C : CCtx P.threads [] .nil i Γ ξ l U) : Lifted P r u C := by
  induction C
  case hole => exact .mk h
  case sletR t C ih => cases ih with | mk k => exact .mk (sequence t k)
  case forkL p q C t ih => cases ih with | mk k => exact .mk (parent p q t k)
  case join v C ih | detach v C ih | acquire v C ih | release v C ih | destroy v C ih =>
    cases ih
    exact (not_name (A := A) (P.interp.val v .unit) fun π => (P.interp.val_smul π v .unit).symm).elim
  all_goals rename_i ih; cases ih

private theorem initial (r u : CTm P.threads [] .nil l .reg) (V : RA.View A) :
    Placed Thr.main (physicalTree P r) (physicalTree P u) (physical P r V) (physical P u V) := by
  have ok (r : CTm P.threads [] .nil l .reg) : HasSupp (physicalTree P r) :=
    ⟨_, Designated.ETm.supports_den₀ r.erased _⟩
  refine ⟨St.tree_init_main (ok r), St.tree_init_main (ok u),
    ⟨?_, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩, rfl⟩
  rintro (a | _) out
  · rfl
  · exact (out (.inl rfl)).elim

theorem context_le {f : Bit → P.interp.lab i} (a : Prefix f (physicalTree P r))
    (b : Prefix f (physicalTree P u)) (C : Context P i l) (V : RA.View A) (m : Mem A)
    (nf : ¬ RPoolFaults (Atomic.mach A) (physical P (C.plug u) V) m) :
    Le (physical P (C.plug r) V) m (physical P (C.plug u) V) m := by
  have both : Under P r u := fun _ eqv => at_choice a b (binds eqv)
  cases lift both C with
  | mk h =>
    have e : AtSlot (Tree.bind (physicalTree P (C.plug r)) Tree.ret)
        (Tree.bind (physicalTree P (C.plug u)) Tree.ret) := h Tree.ret Tree.smul_ret
    rw [Tree.bind_ret, Tree.bind_ret] at e
    exact e (initial _ _ _) nf

end
end SSA.CASChild.Proofs
