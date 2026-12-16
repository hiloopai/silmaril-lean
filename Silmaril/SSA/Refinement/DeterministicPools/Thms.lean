module

public import Silmaril.SSA.Refinement.NoFault.Rigidity.Thms
public import Silmaril.SSA.Refinement.RunOrder.Thms
import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Reverse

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

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable {L : Set (Tree (thrSigF A F S).R X)}

omit [Infinite A] in
/-- Support for the base program is already part of supporting its lift. -/
theorem supports_base (hs : Supports (↑s : Set A) (Tree.thrF (𝔸 := A) (Fml := F) b)) :
    Supports (↑s : Set A) b := Proofs.supports_base hs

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
/-- The same conclusion below a unit *equal* to the lift. -/
theorem equiv_of_le {d : Tree (thrSigF A F S).R X} (det : M.psiDet X s b p.1)
    (total : NoFault.RunTotal M sem Set.univ Sp s d p)
    (eq : NoFault.EquivS M sem Sp s d (Tree.thrF b) p) (le : NoFault.LeS M sem Sp s c d p) :
    NoFault.EquivS M sem Sp s c d p :=
  ⟨le, eq.1.trans (rigid hW hM hE hI hsem det (eq.2.runTotal rfl total) (le.trans eq.1))⟩

include hW hM hE hI hsem in
/-- The two comparison fields of SC `LeR` reverse. Its two run triples
are retained verbatim, with no monotonicity condition on the stop post. -/
theorem reverse_valid (det : M.psiDet X s b p.1)
    (total : NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p)
    (hc : Pool.ValidRuns M sem (fun _ => Set.univ) Sp s c p)
    (hb : Pool.ValidRuns M sem (fun _ => Set.univ) Sp s (Tree.thrF b) p)
    (shows : ShowsLeS M sem Sp s c (Tree.thrF b) p) (stuck : ShowsStuckS M sem Sp s c (Tree.thrF b) p) :
    ShowsLeS M sem Sp s (Tree.thrF b) c p ∧ ShowsStuckS M sem Sp s (Tree.thrF b) c p :=
  (RunOrder.on_valid hb hc).mpr (rigid hW hM hE hI hsem det total
    ((RunOrder.on_valid hc hb).mp ⟨shows, stuck⟩))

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
