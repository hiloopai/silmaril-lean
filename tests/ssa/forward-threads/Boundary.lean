module

import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdPriv.Thms

/-! Independent Silmaril client of Neel Krishnaswami's forward simulation proofs.
See NOTICES/KrishnaswamiSSA. -/

universe u

namespace SSA.V3d458426.SC.Pool.ForwardClients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt TokSame)
open _root_.SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

variable {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

/-- Characterize the new state relation at the *same* pair of states. No move
or run conclusion follows just by projecting the earlier fields. -/
theorem state_iff :
    FwdAt M sem E own G Rs F τz d θ pre gh x r l ↔
      SSA.V96c4f21a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l ∧
      (∀ i ∈ l.2.1.slots, Disjoint (tkn (l.2.1.part (LzSt.shown x) i)) x.priv) ∧
      PrivOk sem l.2.1.toTbl x.priv x.pool.pool.dom ∧
      (∀ (ℓ : 𝔸) (R : Fml), x.pool.lk.val ℓ = some (R, .held) → ℓ ∉ x.priv →
        ∀ (R' : Fml) (e : LockE (Part 𝔸 W Fml)), l.2.1.lk.val ℓ = some (R', e) → R' = R) := by
  constructor
  · intro h
    exact ⟨⟨h.fixG, h.names, h.restOut, h.gKnown, h.st, h.env, h.round, h.proph,
      h.every, h.rest, h.tbl, h.restTbl, h.dirty, h.dirtyTh, h.prodR, h.phase,
      h.libFree, h.tkFree, h.gFree, h.keyFree, h.slotFree, h.privTk, h.freeSeen, h.freeWait,
      h.pcFreeL, h.knownL, h.knownR, h.fitL, h.fitR⟩,
      h.slotPriv, ⟨h.privLk, h.privTh⟩, h.cpHeld⟩
  · rintro ⟨h, hs, ht, hc⟩
    exact ⟨h.fixG, h.names, h.restOut, h.gKnown, h.st, h.env, h.round, h.proph,
      h.every, h.rest, h.tbl, h.restTbl, h.dirty, h.dirtyTh, h.prodR, h.phase,
      h.libFree, h.tkFree, h.gFree, h.keyFree, h.slotFree, h.privTk, h.freeSeen, h.freeWait,
      h.pcFreeL, hs, ht.1, ht.2, hc, h.knownL, h.knownR, h.fitL,
      h.fitR⟩

/-- Preserve the two table clauses across a step and a subsequent move.
The move has its own freshness and token premises. -/
theorem stepThenMove {σ σ' σ'' : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml}
    {A P B N : Finset 𝔸} {t : 𝔸} {lb : MvLbl 𝔸 W Fml Z}
    (same : TokSame sem) (initial : PrivOk sem σ.toTbl A P)
    (step : Step M sem σ g t B N σ') (slots : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A)
    (born : Disjoint B P) (move : Move sem σ' g lb σ'' g') (env : Disjoint (tkn g) A)
    (made : Disjoint lb.made P) : PrivOk sem σ''.toTbl A P :=
  fwdp_move same move (fwdp_step same step initial slots born) env made

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
/-- The running-thread exception matters even for a singleton interpretation.
This is a table test. It makes no claim about reachability. -/
theorem runningException (t a : 𝔸) (φ : Fml) :
    let T : Tbl 𝔸 W Fml := ⟨FMap.empty, FMap.single t (φ, .running)⟩
    let denote := fun _ : Fml => ({runTok W a φ} : Set (Part 𝔸 W Fml))
    TokSame denote ∧ PrivOk denote T {a} ∅ ∧ ¬ PrivOk denote T {a} {t} := by
  dsimp only
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro _ p q hp hq
    rw [Set.mem_singleton_iff.mp hp, Set.mem_singleton_iff.mp hq]
  · intro n R e h
    simp [FMap.empty] at h
  · intro n R e h
    by_cases hn : n = t
    · subst n
      simp at h
      exact Or.inr ⟨h.2.symm, by simp⟩
    · simp [FMap.single, hn] at h
  · intro h
    rcases h.2 t φ .running (by simp) with clean | ⟨_, outside⟩
    · have noToken := clean (runTok W a φ) (Set.mem_singleton _)
      exact Finset.disjoint_left.mp noToken (by simp [tkn, runTok]) (Finset.mem_singleton_self _)
    · exact outside (Finset.mem_singleton_self _)

end SSA.V3d458426.SC.Pool.ForwardClients
