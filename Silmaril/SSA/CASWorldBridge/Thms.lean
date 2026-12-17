module

public import Silmaril.SSA.CASWorldBridge.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Valid.Thms
import Silmaril.Proofs.SSA.CASWorldBridge.Product
import Silmaril.Proofs.SSA.CASWorldBridge.World
import Silmaril.Proofs.SSA.CASWorldBridge.Rename
import Silmaril.Proofs.SSA.CASWorldBridge.Runs
import Silmaril.Proofs.SSA.CASWorldBridge.Step
import Silmaril.Proofs.SSA.CASWorldBridge.Typed
import Silmaril.Proofs.SSA.CASWorldBridge.Detached

/-!
# Step-one invariant and native RA worlds

Silmaril proofs of the corrected claim in Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/ra/cas.md` §4.5. See the [guide](../../../docs/ssa/ssa-v2/comparisons/cas-world-bridge.md).
-/

public section
namespace SSA.CASWorldBridge

open Nom SepAlg RAV Pool
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W B F X : Type} [NomSepAlg A W] [NomSepAlg A B] [Nominal A F] [Nominal A X]
  {M : Machine A S W} {R : Over M B}
  {sem : F → Set (Part A W F)} {t : A} {g : Part A W F} {D E : Finset A}
  {s : St A S X} {V : Views A} {m : B} {σ : Cfg A S W F X} {τ : Tok A F}

/-- Lift the finite product inside the given memory, retaining every token. -/
theorem split_product {I : Type} [DecidableEq I] (R : Over M B)
    {u : Finset I} {f : I → Part A W F} {z : Part A B F}
    (h : BigJoin f u (R.eraseP z)) :
    ∃ p : I → Part A B F, BigJoin p u z ∧ ∀ i ∈ u, R.eraseP (p i) = f i :=
  Proofs.split_product R h

/-- Reindex the SC pool and lift it to the native slots, without safety or name bounds. -/
theorem decompose (hc : Corr t D s σ) (hf : FitsAt sem σ g (R.erase m, τ)) :
    ∃ p, Decomposition R t g s σ (m, τ) p :=
  Proofs.decompose hc hf

/-- A specified environment part with the right erasure is preserved exactly. -/
theorem Decomposition.frame_eq {p : WSlot A → Part A B F} (hp : Decomposition R t g s σ (m, τ) p)
    {G : Part A B F} (hs : Sub G.1 m) (he : R.eraseP G = g) : p .env = G :=
  Proofs.frame_eq hp hs he

variable {p : WSlot A → Part A B F} {f : F}
  {Q : Set (X × Part A W F)} {Sp : Set (Part A W F)}

/-- No extra hypothesis about the main thread is needed for unrestricted SC posts. -/
theorem main_univ (h : RInv R sem t g D (s, V) m σ) :
    MainPost M sem Set.univ Set.univ t D σ :=
  Proofs.main_univ h

/-- Exact criterion at the original names (`E = D`) or any enlargement.
Necessity of the detached-child condition is for this slot correspondence. -/
theorem world_iff (h : RInv R sem t g D (s, V) m σ) (hf : FitsAt sem σ g (R.erase m, τ))
    (hp : Decomposition R t g s σ (m, τ) p) (hm : MainPost M sem Q Sp t D σ) (hD : D ⊆ E) :
    World R sem Q Sp (p .env) E s V m (data t σ f p) (m, τ) ↔
      supp V ⊆ E ∧ supp (m, τ) ⊆ E ∧ Detached sem f s σ :=
  Proofs.world_iff h hf hp hm hD

/-- Construct the native world at the least enlargement containing both supports.
The scheduler, views, memory and tokens are unchanged. -/
theorem good (h : RInv R sem t g D (s, V) m σ) (hm : MainPost M sem Q Sp t D σ)
    (hd : Detached sem f s σ) :
    ∃ τ p, FitsAt sem σ g (R.erase m, τ) ∧ Decomposition R t g s σ (m, τ) p ∧
      World R sem Q Sp (p .env) (D ∪ supp V ∪ supp (m, τ)) s V m (data t σ f p) (m, τ) :=
  Proofs.good h hm hd

/-- Second proof via the native world. Neither SC fault freedom
nor an a priori bound on view or memory support is required. -/
theorem not_faults (h : RInv R sem t g D (s, V) m σ) (hd : Detached sem f s σ) :
    ¬ RPoolFaults R.MR (s, V) m :=
  Proofs.not_faults h hd

/-- An unrestricted snapshot with no satisfiable formula. Both supports
are bounded, yet no world exists at any names or with any choice of parts
or main posts. This makes no reachability claim. -/
theorem detached_counterexample (R : Over M B) (f : F) (x : X) :
    let sem : F → Set (Part A W F) := fun _ => ∅
    ∃ (t a : A) (D : Finset A) (s : St A S X) (V : Views A) (σ : Cfg A S W F X),
      RInv R sem t emp D (s, V) emp σ ∧ FitsAt sem σ emp (R.erase emp, emp) ∧
      supp V ⊆ D ∧ supp (emp : Part A B F) ⊆ D ∧ s.mode a = some .detached ∧
      ∀ E Q Sp G d z, ¬ RAV.Good (Beside.refl R.MR) (R.semUp sem)
        (WExt.none (Beside.refl R.MR)) Q Sp G E s V emp d z :=
  Proofs.detached_counterexample R f x

/-- Equivariance of the step-one relation, including its pool correspondence and currency. -/
theorem rename (hs : ∀ (π : FinPerm A) q p, p ∈ sem q → π • p ∈ sem (π • q))
    (π : FinPerm A) (h : RInv R sem t g D (s, V) m σ) :
    RInv R sem (π t) (π • g) (D.map π.toEmbedding) (π • s, π • V) (π • m) (π • σ) :=
  Proofs.rename hs π h

/-- Move hidden pool names away from an allocation. This fixes the scheduler,
all views, the memory and the specified physical frame. -/
theorem Framed.freshen {G : B}
    (hs : ∀ (π : FinPerm A) q p, p ∈ sem q → π • p ∈ sem (π • q))
    (hq : ∀ (π : FinPerm A) y, y ∈ Q → π • y ∈ Q)
    (h : Framed R sem Q G t D (s, V) m σ τ) {U : Finset A}
    (hu : Disjoint U (supp s ∪ supp V ∪ supp m)) :
    ∃ t' D' σ' τ', Framed R sem Q G t' D' (s, V) m σ' τ' ∧ Disjoint U D' :=
  Proofs.freshen hs hq h hu

variable {G : B} {c c' : St A S X × Views A} {n : B} {U : Finset A}

/-- The original invariant persists with more known names. In particular,
both invariants can use the enlargement chosen by `good`. -/
theorem enlarge (h : RInv R sem t g D c m σ) (he : D ⊆ E) : RInv R sem t g E c m σ :=
  Proofs.enlarge h he

/-- Initialize the SC witness from local safety, with an arbitrary physical frame. -/
theorem Framed.init {r : Tree (thrSigF A F S).R X} {k : B} {v : RA.View A}
    (ht : t ∈ D) (hs : M.SafeDRev sem (fun _ => Q) (fun _ => ∅) D r (R.erase k, emp))
    (hj : Join k G m) (hv : R.Cur v k) :
    Framed R sem Q G t D (St.init (Tree.forget r), Views.init v) m
      (Cfg.closed t r (R.erase k, emp)) emp :=
  Proofs.init ht hs hj hv

/-- An actual step with fresh binders preserves the main identifier, return
assertion, absence of a main run token, and physical frame. -/
theorem Framed.step (f : F) (h : Framed R sem Q G t D c m σ τ)
    (hs : RPoolStep R.MR c m U c' n) (hd : Disjoint U D) :
    ∃ D' σ' τ', Framed R sem Q G t D' c' n σ' τ' :=
  Proofs.step f h hs hd

/-- Reconstruct the native world with the original return and empty stop posts. -/
theorem Framed.paired (h : Framed R sem Q G t D c m σ τ) (hd : Detached sem f c.1 σ) :
    Paired R sem Q f G c m :=
  Proofs.paired h hd

/-- Every literal finite scheduler prefix, starting in an arbitrary framed
pool. No hypothesis on the steps' binders or the scheduling of siblings. -/
theorem Framed.reaches (hs : ∀ (π : FinPerm A) q p, p ∈ sem q → π • p ∈ sem (π • q))
    (hq : ∀ (π : FinPerm A) y, y ∈ Q → π • y ∈ Q) (he : emp ∈ sem f)
    (h : Framed R sem Q G t D c m σ τ) (hr : RPoolReaches R.MR c m c' n) :
    Paired R sem Q f G c' n :=
  Proofs.reaches hs hq he h hr

/-- The closed-program rule. Currency is needed only on the owned part.
The conclusion holds before termination and for every reachable pool. -/
theorem closed {r : Tree (thrSigF A F S).R X} {k : B} {v : RA.View A}
    (hs : ∀ (π : FinPerm A) q p, p ∈ sem q → π • p ∈ sem (π • q))
    (hq : ∀ (π : FinPerm A) y, y ∈ Q → π • y ∈ Q) (he : emp ∈ sem f)
    (safe : M.SafeDRev sem (fun _ => Q) (fun _ => ∅) D r (R.erase k, emp))
    (hj : Join k G m) (hv : R.Cur v k)
    (hr : RPoolReaches R.MR (St.init (Tree.forget r), Views.init v) m c' n) :
    Paired R sem Q f G c' n :=
  Proofs.closed hs hq he safe hj hv hr

/-- Recover the return assertion and a current part disjoint from the unchanged frame. -/
theorem Paired.done (h : Paired R sem Q f G c m) {x : X} (hx : c.1.Done x) :
    ∃ (q : Part A B F) (r b : B), (x, R.eraseP q) ∈ Q ∧
      R.Cur (c.2.view Thr.main) q.1 ∧ Join q.1 r b ∧ Join b G m :=
  Proofs.done h hx

open _root_.SSA.Designated.SC _root_.SSA.Designated.Ref

variable {L : Sig} {Δ : L.BaseDes} {N : L.ThrDes}
  {I : Model A Δ W} {T : ThrModel I.toInterpretation N}
  {l : L.LTy}

/-- A closed resource typing supplies both equivariances and the safety premise.
The native world retains the designated exit assertion with the input obligation. -/
theorem typed_closed (R : Over I.Mt B) {r : CTm T [] .nil l .reg} {K : LTyR T.parts [] l}
    {P : CAssn T []} (valid : CValidReg K r P) {f : T.Fml} (he : emp ∈ T.sem f)
    {k G m n : B} {v : RA.View A} {o : Obs}
    (pre : (((R.erase k, emp), o) : LPart A W T.Fml) ∈ P.sat PUnit.unit)
    (hj : Join k G m) (hv : R.Cur v k) {c : St A I.sig (I.lab l) × Views A}
    (hr : RPoolReaches R.MR (St.init (Tree.forget (r.den PUnit.unit)), Views.init v) m c n) :
    Paired R T.sem (postD K PUnit.unit o) f G c n :=
  Proofs.typed_closed R valid he pre hj hv hr

end SSA.CASWorldBridge
