module

public import Silmaril.SSA.StageObservers.Finite.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Defs
import Silmaril.Proofs.SSA.StageObservers.Peer
import Silmaril.Proofs.SSA.StageObservers.Cutoff

/-! A marked suffix without steps of the principal in Neel Krishnaswami's
SC pools. See `docs/ssa/ssa-v2/comparisons/stage-observers.md`. -/

public section

universe u

namespace SSA.Pool.StageObservers
open Nom SepAlg
open scoped Pointwise ProdAlg
open StageForward (Full Real Compare)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} {t : 𝔸} {s : Full S E}

variable {Z : Type u} [Nominal 𝔸 Z] {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {u : Full S E} {v : Real S E Z}

/-- Peer steps and all observer moves need no new continuation reading.
The round before binding is valid. Already started rest threads are retained. -/
theorem peer_suffix (hw : NomSepAlg.W1 𝔸 W) (rel : FRelOf sem E (Sound M sem E) d u v)
    (valid : Valid M sem (E.resume M sem d fun _ => False) Q Sp t v)
    (hi : (peers M sem E t).Inf u) :
    (W3r M sem E d').joined.Inf v :=
  Proofs.peer_suffix hw rel valid hi

variable [MulAction (FinPerm 𝔸) E.Q] {A X : Type u} [Nominal 𝔸 A] [Nominal 𝔸 X]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {τ : A → X}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {sd D K : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : Option Fml} {p : Part 𝔸 W Fml} {q : E.Q} {a : A}

/-- Beyond one positive threshold every width works for every feedback
continuation if a reachable suffix can mark without scheduling the principal. -/
theorem cutoff_of_peers
    (hw : NomSepAlg.W1 𝔸 W) (hp : ∀ k, M.PersAct k) (he : M.Equivariant) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (r : Part 𝔸 W Fml), r ∈ sem φ → π • r ∈ sem (π • φ))
    (mono : ∀ K L, K ⊆ L → J K ⊆ J L) (hc : FunSupports (↑sd : Set 𝔸) c)
    (body : ∀ K x r, sd ⊆ K → Supports (↑K : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) →
      (x, r) ∈ J K → ValidRuns M sem (fun L => sumPost Set.univ (J L)) (fun _ => ∅) K (c x) r)
    (sub : sd ⊆ K) (ha : Supports (↑K : Set 𝔸) a) (mem : (a, p) ∈ J K) (st : Start E K T t p tk q)
    (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (path : (sys M sem E).Reach (K, Cfg.one T t (Tree.dagger c a) p tk, q) s)
    (tail : (peers M sem E t).Inf s) :
    ∃ k : ℕ, 0 < k ∧ ∀ n ≥ k, ∀ d : A → Tree (thrSigF 𝔸 Fml S).R Y,
      Infs M sem E K (Cfg.one T t (Tree.cutOff c d n a) p tk) q :=
  Proofs.cutoff_of_peers hw hp he hi hs mono hc body sub ha mem st fit path tail

/-- The forward marked clause if some infinite suffix can omit the principal's steps. -/
theorem infs_of_peers
    (h : UnifHypR M sem J J' sd c b τ) (cmp : Compare M sem J sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (st : Start E K T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (path : (sys M sem E).Reach (K, Cfg.one T t (Tree.dagger c a) p tk, q) s)
    (tail : (peers M sem E t).Inf s) :
    Infs M sem E K (Cfg.one T t (Tree.dagger b (τ a)) p tk) q :=
  Proofs.infs_of_peers h cmp sub larger ha mem st fit path tail

end SSA.Pool.StageObservers
