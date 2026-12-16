module

public import Silmaril.SSA.Refinement.TypedEndpoints.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.TEqChoice.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.Proofs.SSA.Refinement.TypedEndpoints.Blocked

/-!
# When P7 and P9(a) require I0

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.4,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
His two-branch example gives necessity for each universal bridge in a
machine with a scheduler and persistent actions.
-/

public section

namespace SSA.Refinement.TypedEndpoints

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s D : Finset A}

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

open Machine SepAlg

variable (flip : M.Sched) {a : S.Act} {x : X} {h : W}

include hW hE hI in
/-- An action blocked on the owned state stays blocked in every compatible
frame by persistence. The other branch makes agreement with return symmetric. -/
theorem blocked_agree (pers : M.PersAct a) (blocked : M.step a h = some ∅)
    (ha : supp a ⊆ s) (hx : supp x ⊆ s) (hh : supp h ⊆ s) :
    M.AgreeNom s (flip.oplus (Tree.node a fun _ => Tree.ret x) (Tree.ret x)) (Tree.ret x) h :=
  Proofs.blocked_agree hW hE hI flip pers blocked ha hx hh

include hW hE hI in
/-- The choice and the return are safe with an exact result and unchanged part.
They are equal at that type, with no token and no stop post. -/
theorem blocked_teq (pers : M.PersAct a) (blocked : M.step a h = some ∅)
    (ha : supp a ⊆ s) (hx : supp x ⊆ s) (hh : supp h ⊆ s) :
    let b := flip.oplus (Tree.node a fun _ => Tree.ret x) (Tree.ret x)
    let p : Part A W F := (h, emp)
    M.TEqRev sem (fun _ => {(x, p)}) (fun _ => ∅) s (Tree.thrF b) (Tree.thrF (Tree.ret x)) p :=
  Proofs.blocked_teq hW hE hI flip pers blocked ha hx hh

omit [Nominal A X] in
/-- At the stationary observer the choice has a stuck run and return has none.
This separation needs no machine laws or knowledge of the supports. -/
theorem blocked_endpoints (t : A) (x : X) (blocked : M.step a h = some ∅) :
    let b := flip.oplus (Tree.node a fun _ => Tree.ret x) (Tree.ret x)
    let p : Part A W F := (h, emp)
    let E := Pool.Env.still X (emp : Part A W F)
    StuckAt M sem E D (Cfg.one Tbl.nil t (Tree.thrF b) p none) .unit .unit ∧
      ¬ StuckAt M sem E D (Cfg.one Tbl.nil t (Tree.ret x) p none) .unit .unit :=
  Proofs.blocked_endpoints flip t x blocked

/-- The deadlock observation already refutes the forward five-clause comparison. -/
theorem blocked_not_le (t : A) (x : X) (blocked : M.step a h = some ∅) :
    let b := flip.oplus (Tree.node a fun _ => Tree.ret x) (Tree.ret x)
    ¬ NoFault.LeS M sem (fun _ => ∅) s (Tree.thrF b) (Tree.thrF (Tree.ret x)) (h, emp) :=
  Proofs.blocked_not_le flip t x blocked

include hW hM hE hI hsem flip in
/-- For a machine with binary choice and an inhabited result type, universal
P7 for the proposed order is equivalent to I0. -/
theorem i0_iff_teq [Nonempty X] :
    (∀ a w, M.step a w ≠ some ∅) ↔
      ∀ (Q : Finset A → Set (X × Part A W F)) Sp s c d p, Monotone Q → Monotone Sp →
        M.TEqRev sem Q Sp s c d p → NoFault.EquivS M sem Sp s c d p :=
  Proofs.i0_iff_teq hW hM hE hI hsem flip

include hW hM hE hI hsem flip in
/-- P9(a) restricted to the empty stop post is already equivalent to I0 under
the same machine laws. Persistence and choice are used in the reverse implication. -/
theorem i0_iff_agreeNom [Nonempty X] :
    (∀ a w, M.step a w ≠ some ∅) ↔
      ∀ s (b e : Tree S.R X) (p : Part A W F), supp p ⊆ s →
        Supports (↑s : Set A) b → Supports (↑s : Set A) e →
        M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) s (Tree.thrF b) p →
        M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) s (Tree.thrF e) p →
        M.AgreeNom s b e p.1 → NoFault.EquivS M sem (fun _ => ∅) s (Tree.thrF b) (Tree.thrF e) p :=
  Proofs.i0_iff_agreeNom hW hM hE hI hsem flip

end SSA.Refinement.TypedEndpoints
