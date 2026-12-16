module

public import Silmaril.SSA.Refinement.NoFault.Rigidity.Defs
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
import Silmaril.Proofs.SSA.Refinement.NoFault.Return

/-!
# Nonblocking runs and the two rigid bounds

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §§4.5(ii), 4.11, revision
`a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.NoFault

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c c' : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {σ : Cfg A S W F X} {T : Tbl A W F} {t : A} {o : Option F} {x : X}

variable {v : Finset A × Cfg A S W F X × E.Q}
variable {L : Set (Tree (thrSigF A F S).R X)}

omit [∀ k, Nominal A (S.Arg k)] in
/-- The trees avoiding any selected subfamily form a lower set. -/
theorem On.avoids {ps : Set (Test A S W F X)} (sub : ps ⊆ tests)
    (h : On M sem tests L Sp s c c' p) (ha : Avoids M sem ps Sp s c' p) :
    Avoids M sem ps Sp s c p :=
  Proofs.avoids sub h ha

omit [∀ k, Nominal A (S.Arg k)] in
/-- When the lower tree cannot show any of the tests, four observations
and membership of both trees in the chosen domain suffice. -/
theorem on_iff_of_avoids (ha : Avoids M sem tests Sp s c p) :
    On M sem tests L Sp s c c' p ↔ c ∈ L ∧ c' ∈ L ∧ ShowsLeS M sem Sp s c c' p :=
  ⟨fun h => ⟨h.left, h.right, h.shows⟩, fun ⟨l, r, h⟩ => ⟨l, r, fun E _ B q t T o hd hk ho hf =>
    ⟨showsLeS_iff.mp h E B q t T o hd hk ho hf,
      fun P hP q' a => (ha E B q t T o hd hk ho hf P hP q' a).elim⟩⟩⟩

omit [∀ k, Nominal A (S.Arg k)] in
/-- Each reached, live, non-bottom pool has an internal step, even if the observer can move. -/
theorem Avoids.enabled (sep : Separates tests) (h : Avoids M sem tests Sp s c p)
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) v)
    (hl : v.2.1.pool.dom ≠ ∅) (nb : ¬ v.2.1.AtBot) : ∃ w, (sys M sem E).step v w :=
  Proofs.enabled sep h hd hk ho hf hr hl nb

omit [∀ k, Nominal A (S.Arg k)] in
/-- With all named observers, excluding joint dead states is equivalent to
internal progress off bottom whenever threads remain. -/
theorem avoids_dead_iff :
    Avoids M sem {dead} Sp s c p ↔
      ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D q t T o,
        s ⊆ D → Start E D T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
        ∀ v, (sys M sem E).Reach (D, Cfg.one T t c p o, q) v →
          v.2.1.pool.dom ≠ ∅ → ¬ v.2.1.AtBot → ∃ w, (sys M sem E).step v w :=
  Proofs.avoids_dead_iff

omit [∀ k, Nominal A (S.Arg k)] in
/-- The proposed nonblocking predicate implies the frozen unit predicate. -/
theorem Avoids.nbU (h : Avoids M sem {dead} Sp s c p) : NbU M sem Sp s c p :=
  Proofs.nbU h

omit [∀ k, Nominal A (S.Arg k)] in
/-- Bottom cannot witness any of the live, non-bottom tests. -/
theorem avoids_bot : Avoids M sem tests Sp s ⊥ p :=
  Proofs.avoids_bot

omit [∀ k, Nominal A (S.Arg k)] in
/-- Below bottom, autonomous divergence is possible after **every** finite open run. -/
theorem On.below_bot (sep : Separates tests) (h : On M sem tests L Sp s c ⊥ p)
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) v) : (sys M sem E).Div v :=
  Proofs.below_bot sep h hd hk ho hf hr

omit [∀ k, Nominal A (S.Arg k)] in
/-- The whole comparison reverses below bottom, without machine laws or tree support. -/
theorem On.bot_rigid (sep : Separates tests) (h : On M sem tests L Sp s c ⊥ p) :
    On M sem tests L Sp s ⊥ c p :=
  Proofs.bot_rigid sep h

omit [∀ k, Nominal A (S.Arg k)] in
/-- A singleton return cannot witness a separating test. -/
theorem avoids_ret (sep : Separates tests) : Avoids M sem tests Sp s (Tree.ret x) p :=
  Proofs.avoids_ret sep

/-- Below a supported return, no reached state diverges and every reached live pool can step. -/
theorem On.progress (sep : Separates tests) (h : On M sem tests L Sp s c (Tree.ret x) p)
    (hx : Supports (↑s : Set A) (Tree.ret x : Tree (thrSigF A F S).R X))
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) v) :
    ¬ (sys M sem E).Div v ∧ (v.2.1.pool.dom ≠ ∅ → ∃ w, (sys M sem E).step v w) :=
  Proofs.progress sep h hx hd hk ho hf hr

/-- Every autonomous prefix can complete to the exact final configuration of the return. -/
theorem On.finish (sep : Separates tests) (h : On M sem tests L Sp s c (Tree.ret x) p)
    (hx : Supports (↑s : Set A) (Tree.ret x : Tree (thrSigF A F S).R X))
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).SReach (D, Cfg.one T t c p o, q) v) :
    ∃ D', (sys M sem E).SReach v (D', Cfg.oneRet T t x p o, q) :=
  Proofs.finish sep h hx hd hk ho hf hr

variable (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hW hE hsem in
/-- Both trees are supported. No nodewise safety or fault hypothesis is required. -/
theorem On.return_rigid (sep : Separates tests) (h : On M sem tests L Sp s c (Tree.ret x) p)
    (hc : Supports (↑s : Set A) c)
    (hx : Supports (↑s : Set A) (Tree.ret x : Tree (thrSigF A F S).R X)) :
    On M sem tests L Sp s (Tree.ret x) c p :=
  Proofs.return_rigid hW hE hsem sep h hc hx

include hW hE hsem in
/-- In the new order support is supplied by the two domain conjuncts. -/
theorem Order.return_rigid (sep : Separates tests) (h : Order M sem tests Sp s c (Tree.ret x) p) :
    Order M sem tests Sp s (Tree.ret x) c p :=
  On.return_rigid hW hE hsem sep h h.left.supports h.right.supports

include hW hE hsem in
/-- The two readings of read-only in §4.5(ii), both in the **new** order. -/
theorem readOnly_iff :
    ((∃ x : X, NoFault.LeS M sem Sp s c (Tree.ret x) p) ∨ NoFault.LeS M sem Sp s c ⊥ p) ↔
      ((∃ x : X, EquivS M sem Sp s c (Tree.ret x) p) ∨ EquivS M sem Sp s c ⊥ p) :=
  ⟨Or.imp (fun ⟨x, h⟩ => ⟨x, h, Order.return_rigid hW hE hsem dead_laws.2 h⟩)
    (fun h => ⟨h, On.bot_rigid dead_laws.2 h⟩),
    Or.imp (fun ⟨x, h⟩ => ⟨x, h.1⟩) And.left⟩

include hW hE hsem in
/-- The frozen `RoU` follows on a revised-safe lower tree. -/
theorem roU_of_safe (hc : M.SafeDRev sem (fun _ => Set.univ) Sp s c p)
    (h : (∃ x : X, NoFault.LeS M sem Sp s c (Tree.ret x) p) ∨ NoFault.LeS M sem Sp s c ⊥ p) :
    Pool.RoU M sem Sp s c p :=
  Proofs.roU_of_safe hW hE hsem hc h

/-- Bottom rigidity on the earlier domain with the same extra tests. -/
theorem observations_bot_rigid (sep : Separates tests)
    (h : Observations.Order M sem tests Sp s c ⊥ p) :
    Observations.Order M sem tests Sp s ⊥ c p :=
  on_safe_iff.mp (On.bot_rigid sep (on_safe_iff.mpr h))

end SSA.Refinement.NoFault
