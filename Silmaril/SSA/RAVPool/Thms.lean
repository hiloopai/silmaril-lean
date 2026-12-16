module

public import Silmaril.SSA.RAVPool.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.Proofs.SSA.RAVPool.Counterexample
import Silmaril.Proofs.SSA.RAVPool.Laws
import Silmaril.Proofs.SSA.RAVPool.Safety

/-!
# Direct open-pool comparison (RA-O)

New proofs for Neel Krishnaswami's *ssa-v2* at b387723.
The open environment is specified by its public policy. It passes
actual histories and views, but cannot branch on their hidden data.
-/

public section

namespace SSA.RAV.OpenPool

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F]
  {M : Machine A S W}
  {H : Over M U} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {x y : State S E U} {w : Finset A × Cfg A S W F X × E.Q} {b : Bool}

/-- The slot representation recovers the original SC part exactly. -/
theorem Valid.erase_part (hv : Valid H E x) (i : Slot A) :
    H.eraseP (partAt E x i) = x.1.2.1.part (E.part x.1.2.2) i :=
  Prod.ext (hv i).erase rfl

/-- Any SC subproduct lifts using the actual slot histories and tokens. -/
theorem Valid.parts (hv : Valid H E x) {J : Finset (Slot A)} {z : Part A W F}
    (hj : BigJoin (x.1.2.1.part (E.part x.1.2.2)) J z) :
    ∃ p, BigJoin (partAt E x) J p ∧ H.eraseP p = z :=
  Proofs.parts hv hj

/-- Project a thread step, including its result and fresh names. -/
theorem step_erase (h : (system H sem E).step x y) : (sys M sem E).step x.1 y.1 :=
  Proofs.stepErase h

/-- Project an environment move, preserving the mark exactly. -/
theorem move_erase (h : (system H sem E).move x b y) : (sys M sem E).move x.1 b y.1 :=
  Proofs.moveErase h

/-- Projection is a simulation even without a thread safety premise. -/
theorem erase_sim : Sys.Sim (system H sem E) (sys M sem E) (fun x y => x.1 = y) :=
  Proofs.down

variable [Nominal A X] [MulAction (FinPerm A) E.Q]
  {s : Cfg A S W F X} {q : E.Q} {D : Finset A}

/-- Keep a prescribed part history while lifting every other slot. -/
theorem extend_history (hk : Known E D s q) {i : Slot A} {x : U × RA.View A}
    (hx : Current H D (footprint s (E.part q) i) x) :
    ∃ r, Valid H E ((D, s, q), r) ∧ r i = x :=
  Proofs.extend hk hx

/-- Realize a given SC step, including its concrete names. -/
theorem Calibrated.lift_step (hx : Calibrated H sem E x) (hs : (sys M sem E).step x.1 w) :
    ∃ r, (system H sem E).step x (w, r) ∧ Calibrated H sem E (w, r) :=
  Proofs.stepLift hx hs

/-- Realize a given move, including the same mark. -/
theorem Calibrated.lift_move (hx : Calibrated H sem E x) (hs : (sys M sem E).move x.1 b w) :
    ∃ r, (system H sem E).move x b (w, r) ∧ Calibrated H sem E (w, r) :=
  Proofs.moveLift hx hs

/-- Converse simulation from arbitrary calibrated histories. -/
theorem lift_sim : Sys.Sim (sys M sem E) (system H sem E)
    (fun y x => x.1 = y ∧ Calibrated H sem E x) :=
  Proofs.up

/-- Calibration persists along every open RA run. -/
theorem Calibrated.reach (hx : Calibrated H sem E x) (hr : (system H sem E).Reach x y) :
    Calibrated H sem E y :=
  Proofs.preserved hx hr

/-- No fault in the ownership, synchronization or erased action checks. -/
theorem Calibrated.not_fault (hx : Calibrated H sem E x) :
    ¬ Fault M sem x.1.2.1 (E.part x.1.2.2) :=
  GoodQRev.not_fault hx.good

/-- No extra race in a base action on the unerased product. -/
theorem Calibrated.base_safe (hx : Calibrated H sem E x) {t : A} {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF A F S).R ⟨.inl k, v⟩ → Tree (thrSigF A F S).R X} {p : Part A W F} {m : U}
    (ht : x.1.2.1.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : BigJoin (fun i => (x.2 i).1) x.1.2.1.slots m) :
    H.MR.step ⟨k, (v, (x.2 (.thr t)).2)⟩ m ≠ none :=
  Proofs.baseSafe hx ht hj

/-- Every reachable public state has a reachable calibrated realization. -/
theorem Calibrated.lift_reach (hx : Calibrated H sem E x) (hr : (sys M sem E).Reach x.1 w) :
    ∃ r, (system H sem E).Reach x (w, r) ∧ Calibrated H sem E (w, r) :=
  Proofs.reachLift hx hr

/-- Exact ends, finite coverage, divergence and marked infinity agree. -/
theorem Calibrated.shows_iff (hx : Calibrated H sem E x) (a : Report S E) :
    shows H sem E x a ↔ scShows M sem E x.1 a :=
  Proofs.compare hx a

/-- Two different current histories of the same public pool are
indistinguishable to the named environment. -/
theorem Calibrated.same_reports (hx : Calibrated H sem E x) (hy : Calibrated H sem E y)
    (he : x.1 = y.1) (a : Report S E) : shows H sem E x a ↔ shows H sem E y a := by
  rw [hx.shows_iff, hy.shows_iff, he]

variable {Sp : Finset A → Set (Part A W F)} {c d : Tree (thrSigF A F S).R X}
  {p : Part A U F} {V : RA.View A} {l : A}

/-- One-sided RA-O with a monotone stop postcondition. -/
theorem refines_iff (hm : ∀ K L, K ⊆ L → Sp K ⊆ Sp L)
    (hc : H.Cur V p.1) (hv : supp (𝔸 := A) V ⊆ D) (hp : supp (𝔸 := A) p.1 ⊆ D) :
    Refines H sem Sp D V c d p ↔ LeSRev M sem Sp D c d (H.eraseP p) :=
  Proofs.refine_iff hm hc hv hp

/-- RA-O for mutual refinement, including threads allowed to stop. -/
theorem related_iff (hm : ∀ K L, K ⊆ L → Sp K ⊆ Sp L)
    (hc : H.Cur V p.1) (hv : supp (𝔸 := A) V ⊆ D) (hp : supp (𝔸 := A) p.1 ⊆ D) :
    Related H sem Sp D V c d p ↔ EquivSRev M sem Sp D c d (H.eraseP p) :=
  and_congr (refines_iff hm hc hv hp) (refines_iff hm hc hv hp)

/-- RA-O for the source equivalence of return-safe trees. -/
theorem related_ret_iff (hc : H.Cur V p.1) (hv : supp (𝔸 := A) V ⊆ D)
    (hp : supp (𝔸 := A) p.1 ⊆ D) :
    Related H sem (fun _ => ∅) D V c d p ↔ EquivRev M sem D c d (H.eraseP p) :=
  related_iff (fun _ _ _ => Set.Subset.rfl) hc hv hp

/-- One-way acquire–release for any share. -/
theorem Refines.acquire_release (hm : ∀ K L, K ⊆ L → Sp K ⊆ Sp L)
    (hc : H.Cur V p.1) (hv : supp (𝔸 := A) V ⊆ D) (hp : supp (𝔸 := A) p.1 ⊆ D)
    (hs : RSafeD H.MR (H.semUp sem) (H.upQ fun _ => Set.univ) (H.upS Sp)
      D V (acquireN l (releaseN l c)) p)
    (ht : RSafeD H.MR (H.semUp sem) (H.upQ fun _ => Set.univ) (H.upS Sp) D V c p) :
    Refines H sem Sp D V (acquireN l (releaseN l c)) c p :=
  Proofs.acquireRelease hm hc hv hp hs ht

/-- The whole-cell equation for public observations. Neither
reachability from a closed start nor equality of raw views is required. -/
theorem Related.acquire_release (hm : ∀ K L, K ⊆ L → Sp K ⊆ Sp L)
    (hc : H.Cur V p.1) (hv : supp (𝔸 := A) V ⊆ D) (hp : supp (𝔸 := A) p.1 ⊆ D)
    (he : ∀ (π : FinPerm A) (φ : F) (w : Part A W F), w ∈ sem φ → π • w ∈ sem (π • φ))
    {Q : F} {p₀ : Part A U F} (hw : Join p₀ (SSA.cell U l (LCell.full false Q)) p)
    (hs : RSafeD H.MR (H.semUp sem) (H.upQ fun _ => Set.univ) (H.upS Sp)
      D V (acquireN l (releaseN l c)) p)
    (ht : RSafeD H.MR (H.semUp sem) (H.upQ fun _ => Set.univ) (H.upS Sp) D V c p) :
    Related H sem Sp D V (acquireN l (releaseN l c)) c p :=
  Proofs.wholeRelease hm hc hv hp he hw hs ht

/-! ## What can change before erasure? -/

variable {g : Part A W F} {r : Store A U} {t : A}

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- An actual run with no environment moves, starting with a free lock
and an unheld share. The original lock and thread histories are restored
in the free lock and outbox. Both carry the join of the two input views. -/
theorem acquire_release_return {x : X} {cl : LCell F} {p p₀ w : Part A W F}
    (hf : Fits sem s (E.part q)) (hv : Valid H E ((D, s, q), r))
    (ht : s.pool.val t = some (acquireN l (releaseN l (Tree.ret x)), p))
    (hh : cl.held = false) (hj : Join p₀ (SSA.cell W l cl) p)
    (hl : s.lk.val l = some (cl.fml, .free w)) :
    ∃ K r', (system H sem E).SReach ((D, s, q), r) ((K, (s.dropThr t).putOut t x p, q), r') ∧
      r' (.lock l) = ((r (.lock l)).1, (r (.thr t)).2 ⊔ (r (.lock l)).2) ∧
      r' (.out t) = ((r (.thr t)).1, (r (.thr t)).2 ⊔ (r (.lock l)).2) :=
  Proofs.publish hf hv ht hh hj hl

omit [Nominal A X] in
/-- Under a still environment, a single return preserves every lock slot. -/
theorem return_preserves_lock {T : Tbl A W F} {p : Part A W F} {x : X} {o : Option F}
    {y : State S (Pool.Env.still X g) U}
    (h : (system H sem (Pool.Env.still X g)).Reach
      ((D, Cfg.one T t (Tree.ret x) p o, PUnit.unit), r) y) :
    y.2 (.lock l) = r (.lock l) :=
  Proofs.return_lock h

/-- Two publicly equivalent trees from calibrated starts with a whole
cell. One can finish publishing 1 at `a`. The other can reach the same
public end but never publishes anything except 0 there. -/
theorem raw_publication_distinguishes (t l a : A) :
    let H := over A
    let sem : Unit → Set (Part A (Heap A) Unit) := fun _ => {emp}
    let E := Pool.Env.still Unit (emp : Part A (Heap A) Unit)
    let V := RA.View.zero.set a 1
    let p := SSA.cell (RAV.Mem A) l (LCell.full false ())
    let c : Tree (thrSigF A Unit (Std.asigD16 A)).R Unit := Tree.ret ()
    let d := acquireN l (releaseN l c)
    ∃ (D : Finset A) (T : Tbl A (Heap A) Unit) (r : Store A (RAV.Mem A)),
      let x := ((D, Cfg.one T t d (H.eraseP p) none, PUnit.unit), r)
      let y := ((D, Cfg.one T t c (H.eraseP p) none, PUnit.unit), r)
      Related H sem (fun _ => ∅) D V d c p ∧ Calibrated H sem E x ∧ Calibrated H sem E y ∧
      r (.thr t) = (p.1, V) ∧ T.lk.val l = some ((), .free emp) ∧ (r (.lock l)).2 = RA.View.zero ∧
      ∃ z, (system H sem E).Reach x z ∧ z.1.2.1.pool.dom = ∅ ∧
        shows H sem E y (.ends z.1.2.1 PUnit.unit) ∧ (z.2 (.lock l)).2.ts a = 1 ∧
        ∀ u, (system H sem E).Reach y u → (u.2 (.lock l)).2.ts a = 0 :=
  Proofs.strict t l a

end SSA.RAV.OpenPool
