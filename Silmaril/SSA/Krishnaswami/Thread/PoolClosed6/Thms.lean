module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolClosed6

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed6.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

/-- The environment that does not move is an environment with names: it has the names of `g` for
good. -/
theorem Env.still_named {g : Part 𝔸 W Fml} {G : Finset 𝔸} (hg : supp g ⊆ G) :
    (Env.still X g).Named G :=
  Env.proof_still_named hg

/-- The names of the pool of one thread with the empty table, beside the environment that does
not move, are known, if those of `g`, the id of the thread and those of its part are. -/
theorem start_still {g k : Part 𝔸 W Fml} {D : Finset 𝔸} {t₀ : 𝔸} (hg : supp g ⊆ D)
    (ht₀ : t₀ ∈ D) (hk : supp k ⊆ D) :
    Start (Env.still X g) D ⟨FMap.empty, FMap.empty⟩ t₀ k none PUnit.unit :=
  ⟨Env.still_named hg, ht₀, Tbl.supports_iff.2 ⟨FMap.supports_empty, FMap.supports_empty⟩, hk,
    fun _ h => (nomatch h), fun _ _ => rfl⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pool of a closed program is the pool of one thread with the empty table. -/
theorem Cfg.closed_eq_one (t₀ : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (k : Part 𝔸 W Fml) :
    Cfg.closed t₀ c k = Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none := rfl

/-! ## The runs beside the environment that does not move -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step beside the environment that does not move is a step beside `g`. -/
theorem estep_still_iff {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × PUnit.{u + 1}} :
    (sys M sem (Env.still X g)).step s s' ↔ ∃ B, GStep M sem g s.1 s.2.1 B s'.1 s'.2.1 :=
  proof_estep_still_iff

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The runs of a pool beside the environment that does not move are its runs beside `g`. -/
theorem reach_still_iff {u u' : PUnit.{u + 1}} :
    (sys M sem (Env.still X g)).Reach (D, σ, u) (D', σ', u') ↔
      ∃ B, RunG M sem g D σ B D' σ' :=
  proof_reach_still_iff

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A pool diverges beside the environment that does not move exactly if it diverges beside
`g`. -/
theorem div_still_iff {u : PUnit.{u + 1}} :
    (sys M sem (Env.still X g)).Div (D, σ, u) ↔ DivG M sem g D σ :=
  proof_div_still_iff

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `E`, beside the environment that does not move: a run beside `g` that ends with no thread. -/
theorem ends_still_iff {u u' : PUnit.{u + 1}} :
    Ends M sem (Env.still X g) D σ u σ' u' ↔
      σ'.pool.dom = ∅ ∧ ∃ B D', RunG M sem g D σ B D' σ' :=
  proof_ends_still_iff

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `D`, beside the environment that does not move: the pool diverges beside `g`. -/
theorem divAt_still_iff {u u' : PUnit.{u + 1}} :
    DivAt M sem (Env.still X g) D σ u u' ↔ DivG M sem g D σ :=
  proof_divAt_still_iff

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `A` for a finite trace, beside the environment that does not move: it has one state. -/
theorem covers_still {u u' : PUnit.{u + 1}} : Covers M sem (Env.still X g) D σ u u' :=
  ⟨D, σ, Sys.Reach.refl _⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `A` for an infinite trace, beside the environment that does not move: it makes no move. -/
theorem not_infs_still {u : PUnit.{u + 1}} : ¬ Infs M sem (Env.still X g) D σ u :=
  proof_not_infs_still

/-! ## The names that a run makes -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The names that a run makes were not known at its start. -/
theorem RunG.disjoint {B : Finset 𝔸} (h : RunG M sem g D σ B D' σ') : Disjoint B D :=
  RunG.proof_disjoint h

/-- For a machine that invents no name, the names that a run made, among those of its result and
its last state, are the names that were not known at the start. -/
theorem RunG.res_eq (hI : M.NoInvent) (hR : Rel M sem t₀ g D σs w σ) (hw : supp w ⊆ D)
    {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') (h0 : σ'.pool.dom = ∅) {x : X}
    {p : Part 𝔸 W Fml} (hout : σ'.out.val t₀ = some (x, p)) {τ' : Tok 𝔸 Fml}
    (hF' : FitsAt sem σ' g (w', τ')) :
    Res.mk B (x, w') = Res.mk (supp (x, w') \ D) (x, w') :=
  RunG.proof_res_eq hI hR hw hrun h0 hout hF'

/-! ## Closed programs -/

/-- **(P5), the results.**  Let `c` be safe with the part `k`, let the pool of the one thread `t₀` with
`c` and `k` and the empty table fit `g`, with the state `w`, and let the names of `w` be known.  For a
machine that invents no name, the outcomes of the runs of the scheduler from `w` that exit are
`νB. (x, w')`, for what the pool shows by `Ends` beside the environment that does not move: a pool
with no thread, with `x` for the main thread in the outbox, and with the whole `w'`.  `B` is the
names of `(x, w')` that were not known at the start. -/
theorem exitsTo_closed_iff_ends (hE : M.Equivariant) (hI : M.NoInvent)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeD sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) (hw : supp w ⊆ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W) (τ' : Tok 𝔸 Fml),
        Ends M sem (Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) PUnit.unit σ'
          PUnit.unit ∧
        σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧
        o = Res.mk (supp (x, w') \ D) (x, w') :=
  proof_exitsTo_closed_iff_ends hE hI hs hF hτ ht₀ hw

/-- **(P5), divergence.**  Let `c` be safe with the part `k`, and let the pool of the one thread `t₀`
with `c` and `k` and the empty table fit `g`, with the state `w`.  A run of the scheduler from `w`
diverges exactly if the pool has `DivAt` beside the environment that does not move. -/
theorem diverges_closed_iff_divAt (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeD sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    M.withSched.Diverges (run (St.init (Tree.forget c))) w ↔
      DivAt M sem (Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) PUnit.unit
        PUnit.unit := by
  rw [divAt_still_iff]
  exact diverges_closed_iff hE hs hF hτ ht₀

end Pool

end SSA
