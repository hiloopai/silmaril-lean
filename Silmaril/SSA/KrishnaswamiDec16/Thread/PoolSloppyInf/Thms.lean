module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyElim.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolSloppyInf

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyInf.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# (P7): `≈_T` gives the clauses `divAt` and `infs`, and so `≃`

`TEq.showsInfS`: two thread trees that are equal at a type make pools with the same divergences
and the same infinite runs, through any number of thread nodes.  `TEq.equivS`: with the finite
runs (`TEq.showsFin`, `Thread/PoolBridgeFin.lean`), their pools show the same.

* `link_inf`: the pool of one thread with the tree `c`, beside `E`, has an infinite run with its
  steps as moves, marked at the states of `E` in `F`; `c` and `c'` are in `≈_T`.  Then the pool
  with `c'` has one.  The run is a run of the pool with exchanges (`mark_le_gsys`), the link is
  pushed in front of it (`push`), and the exchanges are taken out (`gsys_inf_real`).
* The clause `infs` is the case in which no step is marked.
* The clause `divAt` is the case of `E` that may halt at the state of the divergence, renamed,
  with the steps marked at the halted states: a divergence at such a state is an infinite run
  with the steps as moves, and an infinite run with the steps as moves beside this environment,
  which marks no move, comes to a divergence at such a state (`Sys.mark_inf_cases`).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

/-- **A link in front of an infinite run of the pool of one thread.**  The steps are moves,
marked at the states of `E` in `F`. -/
theorem link_inf (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D I : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hFm : E.Marks F D) (hS : Start E D T t p o q) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    (hl : M.TEqRev sem (fun _ => Set.univ) Sp I c c' p) (hID : I ⊆ D)
    (hi : (markSys M sem E F).Inf (D, Cfg.one T t c p o, q)) :
    (markSys M sem E F).Inf (D, Cfg.one T t c' p o, q) :=
  proof_link_inf hW hM hE hI hsem hFm hS hSp hfit hl hID hi

end Pool

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

open Pool in
/-- **(P7) for the infinite runs.**  Two thread trees that are equal at a type make pools with
the same divergences and the same infinite runs. -/
theorem TEqRev.showsInfS (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : M.TEqRev sem (fun _ => Set.univ) Sp s c c' p) :
    ShowsInfS M sem Sp s c c' p :=
  TEqRev.proof_showsInfS hW hM hE hI hsem h

open Pool in
/-- **(P7).**  Two thread trees that are equal at a type, for postconditions that grow with the
names known, make pools that show the same: the ends and the finite traces are `TEq.showsFin`, the
divergences and the infinite runs are `TEq.showsInfS`, and safety is in `≈_T`. -/
theorem TEqRev.equivS (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {s : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hQ : Monotone Q)
    (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp s c c' p) : EquivSRev M sem Sp s c c' p :=
  TEqRev.proof_equivS hW hM hE hI hsem hQ hSp h

end Machine

end SSA
