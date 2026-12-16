module

public import Silmaril.SSA.Refinement.NoFault.Rigidity.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
public import Silmaril.SSA.Refinement.RunOrder.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Reverse
import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Progress

/-!
# Reversal below a terminating deterministic base program

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.5(ii–iii),
4.13 at `1df3cb17934d33043540b19d20eeca6dc938c1b3`. See
`NOTICES/KrishnaswamiSSA`. These independent proofs allow fresh names in
the result and the owned state, and arbitrary thread nodes on the lower side.
-/

public section

namespace SSA.Refinement.DeterministicPools

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s D : Finset A} {p : Part A W F} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F}
  {Sp : Finset A → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

variable (hW : NomSepAlg.W1 A W) (hM : Machine.Acts M.PersAct b) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable {L : Set (Tree (thrSigF A F S).R X)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- A finite open run preserves fit. Until return the original id is
the only live thread, still at a lifted machine tree with the same
tokens. There is no assumption about outputs or termination. -/
theorem reached_base {v : Finset A × Cfg A S W F X × E.Q}
    (fit : Fits sem (Cfg.one T t (Tree.thrF b) p o) (E.part q))
    (run : (sys M sem E).Reach (D, Cfg.one T t (Tree.thrF b) p o, q) v) :
    Fits sem v.2.1 (E.part v.2.2) ∧ (v.2.1.pool.dom = ∅ ∨
      ∃ (U : Tbl A W F) (d : Tree S.R X) (h : W), v.2.1 = Cfg.one U t (Tree.thrF d) (h, p.2) o) :=
  ⟨Proofs.fits_reach run fit, (Proofs.shape run).imp_right And.right⟩

omit [Infinite A] in
/-- Support for the base program is already part of supporting its lift. -/
theorem supports_base (hs : Supports (↑s : Set A) (Tree.thrF (𝔸 := A) (Fml := F) b)) :
    Supports (↑s : Set A) b := Proofs.supports_base hs

include hW hM in
/-- If the base program cannot fault on the owned state, its lift lies in the no-fault domain. -/
theorem domain (hb : Supports (↑s : Set A) b) (nf : ¬ M.Faults b p.1) :
    NoFault.Domain M sem Sp s (Tree.thrF b) p :=
  Proofs.domain hW hM hb nf

include hW hM in
/-- Autonomous divergence after any finite open prefix projects to
divergence of the original program at the owned state. -/
theorem diverges_alone (known : Known E D (Cfg.one T t (Tree.thrF b) p o) q)
    (nf : ¬ M.Faults b p.1) {r : E.Q} (dv : DivAt M sem E D (Cfg.one T t (Tree.thrF b) p o) q r) :
    M.Diverges b p.1 :=
  Proofs.diverges_alone hW hM known nf dv

include hW hM in
/-- With I0, fault freedom and absence of divergence on the part
rule out both divergence and joint deadlock at every observer endpoint. -/
theorem total_of_progress (h0 : ∀ a w, M.step a w ≠ some ∅) (hb : Supports (↑s : Set A) b)
    (nf : ¬ M.Faults b p.1) (nd : ¬ M.Diverges b p.1) :
    NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p :=
  Proofs.total_of_progress hW hM h0 hb nf nd

include hW in
/-- With I9, it suffices to rule out faults, blocking and divergence
on the owned state. No global defined-action totality is required. -/
theorem total_of_local (loc : Machine.Acts M.LocalAct b) (hb : Supports (↑s : Set A) b)
    (nf : ¬ M.Faults b p.1) (nb : ¬ M.Blocked b p.1) (nd : ¬ M.Diverges b p.1) :
    NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p :=
  Proofs.total_of_local hW loc hb nf nb nd

include hW hM hE hI in
/-- Total-mode safety of the lifted base tree implies totality on runs
under I0. This does not extend total-mode safety to arbitrary open waits. -/
theorem total_of_typed {lvl : F → ℕ} {Q : PostT A W F X} {P : PostP A W F}
    {m : WithTop ℕ} {O : Finset ℕ}
    (h0 : ∀ a w, M.step a w ≠ some ∅) (safe : M.SafeDTotRev True sem lvl Q P s (Tree.thrF b) p m O) :
    NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p :=
  Proofs.total_of_typed hW hM hE hI h0 safe

include hW hM hI hsem in
/-- A common concrete result before the observer moves. The upper
witness is an exit on the owned state with its private names fresh for
the start. This part needs neither determinism nor machine equivariance. -/
theorem finish (hb : Supports (↑s : Set A) b) (nf : ¬ M.Faults b p.1)
    (total : NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p)
    (le : NoFault.On M sem {Observations.dead} L Sp s c (Tree.thrF b) p)
    (sub : s ⊆ D) (st : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    ∃ B x h K K', M.Exits b p.1 B x h ∧ Disjoint B D ∧
      (sys M sem E).SReach (D, Cfg.one T t c p o, q) (K, Cfg.oneRet T t x (h, p.2) o, q) ∧
      (sys M sem E).SReach (D, Cfg.one T t (Tree.thrF b) p o, q) (K', Cfg.oneRet T t x (h, p.2) o, q) :=
  Proofs.finish hW hM hI hsem hb nf total le sub st stop fit

include hW hM hE hI hsem in
/-- Any finite upper prefix can finish autonomously. The lower pool can
finish *before* any move, then reach that exact pool and observer state.
If the prefix already ended, its completion is the identity. Infinite
marked interaction also admits a lower witness that finishes first. -/
theorem schedules (hc : Supports (↑s : Set A) c) (hb : Supports (↑s : Set A) b)
    (det : M.OneOut b p.1) (total : NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p)
    (le : NoFault.On M sem {Observations.dead} L Sp s c (Tree.thrF b) p)
    (sub : s ⊆ D) (st : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t (Tree.thrF b) p o) (E.part q)) :
    let U := sys M sem E
    let upper := (D, Cfg.one T t (Tree.thrF b) p o, q)
    let lower := (D, Cfg.one T t c p o, q)
    (∀ u, U.Reach upper u → ∃ w v K, U.SReach u w ∧ w.2.1.pool.dom = ∅ ∧
      U.SReach lower v ∧ v.2.1.pool.dom = ∅ ∧ U.Reach v (K, w.2)) ∧
    (U.Inf upper → ∃ v, U.SReach lower v ∧ v.2.1.pool.dom = ∅ ∧ U.Inf v) :=
  Proofs.schedules hW hM hE hI hsem hc hb det total le sub st stop fit

include hW hM hE hI hsem in
/-- The five observations reverse on any domain with supported endpoints.
One outcome at the owned state suffices. No uniform bound on names or length is used. -/
theorem reverse (hc : Supports (↑s : Set A) c) (hb : Supports (↑s : Set A) b)
    (det : M.OneOut b p.1) (total : NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p)
    (le : NoFault.On M sem {Observations.dead} L Sp s c (Tree.thrF b) p) :
    NoFault.On M sem {Observations.dead} L Sp s (Tree.thrF b) c p :=
  Proofs.reverse hW hM hE hI hsem hc hb det total le

include hW hM hE hI hsem in
/-- The §4.5(ii) implication on the no-fault domain, with §4.5(iii) totality. -/
theorem rigid (det : M.psiDet X s b p.1)
    (total : NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p)
    (le : NoFault.LeS M sem Sp s c (Tree.thrF b) p) :
    NoFault.LeS M sem Sp s (Tree.thrF b) c p :=
  reverse hW hM hE hI hsem le.left.supports (supports_base le.right.supports)
    (Machine.psiDet_iff.mp det _ _ (SepAlg.join_emp p.1)) total le

include hW hM hE hI hsem in
/-- Under I0, one finite exit on the part selects the terminating
branch of Ψ_det. Its value and state may carry private names. -/
theorem rigid_of_exit (h0 : ∀ a w, M.step a w ≠ some ∅) (det : M.psiDet X s b p.1)
    {B : Finset A} {x : X} {h : W} (exit : M.Exits b p.1 B x h)
    (le : NoFault.LeS M sem Sp s c (Tree.thrF b) p) :
    NoFault.LeS M sem Sp s (Tree.thrF b) c p :=
  let one := Machine.psiDet_iff.mp det _ _ (SepAlg.join_emp p.1)
  rigid hW hM hE hI hsem det
    (total_of_progress hW hM h0 (supports_base le.right.supports) one.1 (one.of_exit exit).1) le

include hW hE hI hsem in
/-- For local actions, “always ends” can be checked entirely on the part. -/
theorem rigid_of_local (loc : Machine.Acts M.LocalAct b) (det : M.psiDet X s b p.1)
    (nb : ¬ M.Blocked b p.1) (nd : ¬ M.Diverges b p.1)
    (le : NoFault.LeS M sem Sp s c (Tree.thrF b) p) :
    NoFault.LeS M sem Sp s (Tree.thrF b) c p :=
  rigid hW (loc.mono (fun _ h => h.persAct)) hE hI hsem det
    (total_of_local hW loc (supports_base le.right.supports) (Machine.psiDet_safe det) nb nd) le

include hW hM hE hI hsem in
/-- The same conclusion below a unit *equal* to the lift. -/
theorem equiv_of_le {d : Tree (thrSigF A F S).R X} (det : M.psiDet X s b p.1)
    (total : NoFault.RunTotal M sem Set.univ Sp s d p)
    (eq : NoFault.EquivS M sem Sp s d (Tree.thrF b) p) (le : NoFault.LeS M sem Sp s c d p) :
    NoFault.EquivS M sem Sp s c d p :=
  ⟨le, eq.1.trans (rigid hW hM hE hI hsem det (eq.2.runTotal rfl total) (le.trans eq.1))⟩

include hW hM hE hI hsem in
/-- Reversal for Krishnaswami's SC order on valid runs, §4.13 (R0).
Both triples are preserved. No monotonicity condition on the stop post is needed. -/
theorem rigid_runs (det : M.psiDet X s b p.1)
    (total : NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p)
    (le : Pool.LeR M sem Sp s c (Tree.thrF b) p) :
    Pool.LeR M sem Sp s (Tree.thrF b) c p :=
  let h := (RunOrder.on_valid le.valid le.valid').mp ⟨le.shows, le.stuck⟩
  let k := (RunOrder.on_valid le.valid' le.valid).mpr (rigid hW hM hE hI hsem det total h)
  ⟨le.valid', le.valid, k.1, k.2⟩

include hW hM hE hI hsem in
/-- On the earlier revised-safe domain the *same* base tree witnesses
the released unit predicate. This does not infer nodewise safety from run validity. -/
theorem detU (det : M.psiDet X s b p.1)
    (total : NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p)
    (le : Observations.Order M sem {Observations.dead} Sp s c (Tree.thrF b) p) :
    Pool.DetU M sem Sp s c p :=
  let hb := supports_base le.base.safe'.supports
  ⟨b, hb, det, le.base, (NoFault.on_safe_iff.mp (reverse hW hM hE hI hsem le.base.safe.supports hb
    (Machine.psiDet_iff.mp det _ _ (SepAlg.join_emp p.1)) total (NoFault.on_safe_iff.mpr le))).base⟩

end SSA.Refinement.DeterministicPools
