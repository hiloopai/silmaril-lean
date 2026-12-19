module

public import Silmaril.SSA.StageSelfLock.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Comparison.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Stage.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdMove.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdStep.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveHypA.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAdvanceRun.Thms

/-! Transfer the invariant at a held table and the existential run proof at every table.

Independent proof work on Neel Krishnaswami’s SSA-v2.
See `docs/ssa/ssa-v2/comparisons/stage-self-lock.md` and `NOTICES/KrishnaswamiSSA`. -/

public section
noncomputable section

namespace SSA.StageSelfLock.Proofs
universe u
open Nom SepAlg Pool V7f394f5c.SC.Pool
open V2a3fbcd1.SC.Pool (LzSt)
open SC.Pool (LibSt)
open V4648594c.SC.Pool (BkGh)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A']
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G sd : Finset 𝔸} {F : E.Q → Prop}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

theorem noExp_of_held {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Vc314fd3e.SC.Pool.Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Ve2a996fe.SC.Pool.Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (held : AllHeld r.2.1.toTbl) (g : Part 𝔸 W Fml) :
    V76b54c82.SC.Pool.NoExp sem l.2.1 g pre x := by
  intro _ _ _ _ _ n hn unheld
  have hv := (x.pool.lk.hdom n).mp (Finset.mem_sdiff.mp hn).1
  cases he : x.pool.lk.val n with
  | none => exact (hv he).elim
  | some e =>
    obtain ⟨e', hv', free⟩ := mh_real_free h he (unheld _ he)
    exact Bool.noConfusion ((held _ e' hv').symm.trans free)

variable {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Vc314fd3e.SC.Pool.Env.goOn M sem E F (Tree.go c)).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Ve2a996fe.SC.Pool.Env.lazyOf M sem E G Rs F).Q}

/-- At an empty real outbox the stored rounds see the current table. If that
table has no free locks, the two historical no-exposure tests are vacuous. -/
theorem previous_of_held (hf : FwdAtW M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    (hi : S4Inv M sem E own G Rs F Jr J c c' τ sd θ pre x r l)
    (out : r.2.1.out = FMap.empty) (held : AllHeld r.2.1.toTbl) :
    V76b54c82.SC.Pool.S4Inv M sem E own G Rs F Jr J c c' τ sd θ pre x r l := by
  obtain ⟨t, o, u, Ls, h⟩ := hi
  have shared : ∀ p ∈ Ls, p.1.2.2.1.toTbl = u.2.1.toTbl := by
    intro p hp
    obtain ⟨a, pa, ja, _⟩ := (h.rounds.rounds p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)).rel
    exact pa.tbl.symm.trans ja.split.1.tbl
  have hu : AllHeld u.2.1.toTbl := by
    obtain ⟨p, hp, v, hv, _, hr⟩ := h.head
    rcases hv with rfl | ⟨_, hn, _⟩
    · rw [hr, shared p (List.mem_of_mem_head? hp)] at held
      exact held
    · exact (hn out).elim
  refine ⟨t, o, u, Ls, ⟨⟨h.sdG, h.rounds, h.colours, h.head, ?_, h.later, h.tin, h.startJ⟩,
    ⟨h.i2, h.i2k, h.i3, ?_, noExp_of_held hf held _, h.i5, h.i6, h.i6k,
      h.restPriv, h.restPrivR, h.preKn⟩⟩⟩
  · intro p hp
    have a := h.i1 p hp
    exact ⟨a.real, a.fwd.previous, a.run, a.free, a.fixD, a.startD, a.snD, a.start, a.fit0, a.preKn⟩
  · intro p hp
    have a := h.i1 p hp
    obtain ⟨_, _, _, _, _, _, he, _⟩ := a.real
    apply noExp_of_held a.fwd.toFwdAtW
    rw [he, shared p hp]
    exact hu

/-- Only the inclusion of the chosen relation changes. The revised S3 theorems
supply the universally quantified observer premise for the released proof. -/
theorem historical_run {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} :
    V76b54c82.SC.Pool.FwdRunOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro hf hp hc _ hu hrel hj
  have h := V7f394f5c.SC.Pool.fwdRunOk hf hp hc
    (fun e _ g rs f jr =>
      ⟨fwdStepOk e own g rs f (Sum.map id τ) (Tree.go c) jr,
       fwdMoveOk e own g rs f (Sum.map id τ) (Tree.go c) jr⟩) hu hrel hj
  obtain ⟨rel, sub, start, step, move⟩ := h
  exact ⟨rel, fun _ _ _ _ _ _ hv => (sub _ _ _ _ _ _ hv).previous, start, step, move⟩

end SSA.StageSelfLock.Proofs
