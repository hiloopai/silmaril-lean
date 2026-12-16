module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolFrameRun.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.PoolFrameRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolFrameRun.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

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

variable {I : Finset 𝔸 → Cfg 𝔸 S W Fml X → E.Q × Option (Part 𝔸 W Fml) →
  Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 W Fml → Prop}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FrRelOf.atBot_iff {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : FrRelOf E t f I u v) : u.2.1.AtBot ↔ v.2.1.AtBot :=
  FrRelOf.proof_atBot_iff h

/-- **(P1), a step or a move, down.**  A pool beside `E`, with `f` in the part of `t`, is simulated by
the pool without, beside `E` with `f`. -/
theorem frame_sim_of (hI : FrInv M sem E t f I) :
    Sys.Sim (sys M sem E) (sys M sem (E.framed sem t f)) (FrRelOf E t f I) :=
  proof_frame_sim_of hI

/-- **(P1), a step or a move, up.**  A pool beside `E` with `f` is simulated by the pool with `f` in the
part of `t`, beside `E`. -/
theorem unframe_sim_of (hI : FrInv M sem E t f I) :
    Sys.Sim (sys M sem (E.framed sem t f)) (sys M sem E) (fun v u => FrRelOf E t f I u v) :=
  proof_unframe_sim_of hI

/-- A thread that is safe and does not stop has what the frame asks. -/
theorem frInv_safeRet : FrInv M sem E t f fun D _ _ c p => SafeRetRev M sem D c p :=
  proof_frInv_safeRet

/-- A pool none of whose runs beside `E` with `f` comes to a fault, or to `t` at `stop`, has what the
frame asks. -/
theorem frInv_sound : FrInv M sem E t f fun D σ x _ _ => FrSound M sem E t f D σ x :=
  proof_frInv_sound

/-- **(P1), a step or a move, down**, for a thread that is safe and does not stop. -/
theorem frame_sim_safe :
    Sys.Sim (sys M sem E) (sys M sem (E.framed sem t f)) (FrRelSafe M sem E t f) :=
  frame_sim_of frInv_safeRet

/-- **(P1), a step or a move, up**, for a thread that is safe and does not stop. -/
theorem unframe_sim_safe :
    Sys.Sim (sys M sem (E.framed sem t f)) (sys M sem E) (fun v u => FrRelSafe M sem E t f u v) :=
  unframe_sim_of frInv_safeRet

/-! ## Runs -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pool of one thread with `f` in its part, and the pool without, beside `E` with `f`. -/
theorem FrRelOf.one {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hs : I D (Cfg.one T t c p o) (q, some gf) c p) (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) :
    FrRelOf E t f I (D, Cfg.one T t c pf o, q) (D, Cfg.one T t c p o, (q, some gf)) := by
  rw [← Cfg.one_setThr T t c p pf o]
  exact FrRelOf.thr (FMap.val_single_self _ _) hpf hgf hs

/-- The pool of one thread with `f` in its part, and the pool without, beside `E` with `f`. -/
theorem FrRelSafe.one {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRetRev M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) :
    FrRelSafe M sem E t f (D, Cfg.one T t c pf o, q) (D, Cfg.one T t c p o, (q, some gf)) := by
  rw [← Cfg.one_setThr T t c p pf o]
  exact FrRelOf.thr (FMap.val_single_self _ _) hpf hgf hs

/-- **(P1), for runs, down.**  A run of the pool of `t` with the part `p · f`, beside `E`, is a run of
the pool of `t` with the part `p`, beside `E` with `f`: with `f` in the part of the environment until
`t` returns, and then in the part that it returns. -/
theorem frame_reach_safe {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRetRev M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u') :
    ∃ v', (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v' ∧
      FrRelSafe M sem E t f u' v' :=
  frame_sim_safe.reach (FrRelSafe.one hs hpf hgf) h

/-- **(P1), for runs, up.**  A run of the pool of `t` with the part `p`, beside `E` with `f`, is a run of
the pool of `t` with the part `p · f`, beside `E`. -/
theorem unframe_reach_safe {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRetRev M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf)
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v') :
    ∃ u', (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u' ∧ FrRelSafe M sem E t f u' v' :=
  unframe_sim_safe.reach (R := fun v u => FrRelSafe M sem E t f u v) (FrRelSafe.one hs hpf hgf) h

end Sims

end Pool

end SSA
