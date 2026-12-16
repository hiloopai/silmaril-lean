module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolFrameRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFrameRun.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Sims

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {f : Part 𝔸 W Fml}

theorem FrRelRev.atBot_iff {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : FrRelRev M sem E t f u v) : u.2.1.AtBot ↔ v.2.1.AtBot :=
  FrRelRev.proof_atBot_iff h

/-- **(P1), a step or a move, down.**  A pool beside `E`, with `f` in the part of `t`, is simulated by
the pool without, beside `E` with `f`. -/
theorem frame_simRev :
    Sys.Sim (sys M sem E) (sys M sem (E.framed sem t f)) (FrRelRev M sem E t f) :=
  proof_frame_simRev

/-- **(P1), a step or a move, up.**  A pool beside `E` with `f` is simulated by the pool with `f` in the
part of `t`, beside `E`. -/
theorem unframe_simRev :
    Sys.Sim (sys M sem (E.framed sem t f)) (sys M sem E) (fun v u => FrRelRev M sem E t f u v) :=
  proof_unframe_simRev

/-! ## Runs -/

/-- The pool of one thread with `f` in its part, and the pool without, beside `E` with `f`. -/
theorem FrRelRev.one {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRetRev M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) :
    FrRelRev M sem E t f (D, Cfg.one T t c pf o, q) (D, Cfg.one T t c p o, (q, some gf)) :=
  FrRelRev.proof_one hs hpf hgf

/-- **(P1), for runs, down.**  A run of the pool of `t` with the part `p · f`, beside `E`, is a run of
the pool of `t` with the part `p`, beside `E` with `f`: with `f` in the part of the environment until
`t` returns, and then in the part that it returns. -/
theorem frame_reachRev {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRetRev M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u') :
    ∃ v', (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v' ∧
      FrRelRev M sem E t f u' v' :=
  proof_frame_reachRev hs hpf hgf h

/-- **(P1), for runs, up.**  A run of the pool of `t` with the part `p`, beside `E` with `f`, is a run of
the pool of `t` with the part `p · f`, beside `E`. -/
theorem unframe_reachRev {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRetRev M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf)
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v') :
    ∃ u', (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u' ∧ FrRelRev M sem E t f u' v' :=
  proof_unframe_reachRev hs hpf hgf h

end Sims

/-! ## The order -/

/-- A thread that is safe and does not stop is so with a frame. -/
theorem SafeRetRev.frame {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : SafeRetRev M sem D c p) (hpf : Join p f pf) : SafeRetRev M sem D c pf :=
  SafeRetRev.proof_frame h hpf

/-- **(P1), for the order (D10).**  `c ≤ c'` at `p` implies `c ≤ c'` at `p · f`. -/
theorem LeRev.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : LeRev M sem D c c' p) (hpf : Join p f pf) : LeRev M sem D c c' pf :=
  LeRev.proof_frame hW hsem h hpf

/-- `c ≃ c'` at `p` implies `c ≃ c'` at `p · f`. -/
theorem EquivRev.frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : EquivRev M sem D c c' p) (hpf : Join p f pf) : EquivRev M sem D c c' pf :=
  ⟨LeRev.frame hW hsem h.1 hpf, LeRev.frame hW hsem h.2 hpf⟩

end Pool

end SSA
