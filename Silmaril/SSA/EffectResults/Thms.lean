module

public import Silmaril.SSA.EffectResults.Defs
public import Silmaril.SSA.ClosedPoolSafety.Conflict.Thms
import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms
import Silmaril.Proofs.SSA.EffectResults.Predicates
import Silmaril.Proofs.SSA.EffectResults.Schedule
import Silmaril.Proofs.SSA.EffectResults.Typing

/-!
# T5 for Neel Krishnaswami's concurrent SSA

New proofs for the scheduler and the effects of *ssa-v2*, `notes/concurrent/theorems.md`.
`standard` allows effect transfer by equality. See `Result` for the three literal
outcome statements and `conflict` for a program that also has a blocked run.
-/

public section

universe u
namespace SSA.EffectResults

open Nom SepAlg Machine Ref ClosedPoolSafety
open scoped ProdAlg

section Pools

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {D : Finset A} {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}
  {t : Tree (thrSigF A F S).R X} {Q : Finset A → Set (X × Part A W F)} {k g w : W}

/-- The original existential segment condition gives an actual pool exit or
divergence. There is no fault even on schedules other than the chosen one. -/
theorem pool_nb [Nonempty F] (hE : M.Equivariant) (hW : NomSepAlg.W1 A W)
    (hP : ∀ a, M.PersAct a) {𝒬 : Set (X × Part A W F)}
    (hn : M.PiSafe sem M.psiNb (thrGen .nb) (fun _ => 𝒬) (fun _ => ∅) D t (k, emp))
    (hk : supp k ⊆ D) (hj : Join k g w) :
    ¬ M.PoolFaults (St.init (Tree.forget t)) w ∧
      (M.PoolDiverges (St.init (Tree.forget t)) w ∨
        ∃ B x w', M.PoolExits (St.init (Tree.forget t)) w B x w') :=
  Proofs.pool_nb hE hW hP hn hk hj

/-- With the pinned generators, deterministic closed threads cannot fork. -/
theorem pool_det (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 A W)
    (hP : ∀ a, M.PersAct a)
    (hs : M.PiSafe sem M.psiDet (thrGen .det) Q (fun _ => ∅) D t (k, emp)) (hj : Join k g w) :
    NoThreads M (St.init (Tree.forget t)) w ∧ M.withSched.OneOut (run (St.init (Tree.forget t))) w :=
  Proofs.pool_det hE hI hW hP hs hj

/-- A read-only closed thread has the sequential read-only property in each frame. -/
theorem pool_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 A W)
    (hP : ∀ a, M.PersAct a)
    (hs : M.PiSafe sem M.psiRo (thrGen .ro) Q (fun _ => ∅) D t (k, emp)) (hj : Join k g w) :
    NoThreads M (St.init (Tree.forget t)) w ∧ M.withSched.RoOut (run (St.init (Tree.forget t))) w :=
  Proofs.pool_ro hE hI hW hP hs hj

end Pools

section Programs

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] (.arr A) .reg}
  {ε : 𝓔.E []} {μ : Mode} {π : Pred} {h g w : W}

/-- The original effect clause alone suffices. Run the closed term in the
full ghost machine, from a satisfying part and any compatible frame. -/
theorem effect [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hv : CEffReg (EffSem.std hE hI hW hL) (.arr A Q φ) r P (𝓔.fx ε)) (he : 𝓔.pred π ε)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) : Result r w π :=
  Proofs.effect hE hI hW hL hv he hp hj

/-- T5 in either mode without effect transfer by equality. -/
theorem typed [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hW' : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {R : CRule → Prop}
    (hr : ¬ R .eqEffectReg) (hl : ¬ R .eqEffectLab)
    (hd : CDerOn Sg 𝓔 Ax R (.reg μ (.arr A Q φ) r P ε)) (he : 𝓔.pred π ε)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) : Result r w π := by
  have hv := CDerOn.valid_std hE hI hW hW' hL hS hr hl hd
  cases μ <;> exact effect hE hI hW hL hv.2 he hp hj

/-- T5 with all rules. Equality must validate the inner laws and preserve
the original effect predicates. -/
theorem typed_of_eq [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hW' : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (E : EqSem T)
    (hs : E.Sat (EffSem.std hE hI hW hL) 𝓔 Ax false) (hk : E.KeepsEff (EffSem.std hE hI hW hL))
    (hd : CDer Sg 𝓔 Ax (.reg μ (.arr A Q φ) r P ε)) (he : 𝓔.pred π ε)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) : Result r w π := by
  have hv := CDer.valid_std hE hI hW hW' hL hS E hs hk hd
  cases μ <;> exact effect hE hI hW hL hv.2 he hp hj

end Programs

open SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- T5 at the standard heap model, discharging all model and equality laws. -/
theorem standard {A : sig.Ty} {Q : CAssn (thr 𝔸) [A]} {φ ε : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] (.arr A) .reg} {μ : Mode} {π : Pred} {h g w : Heap 𝔸}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (.arr A Q φ) r P ε)) (he : ε.has π)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) : Result r w π :=
  typed_of_eq equivariant noInvent Heap.w1 w2 localAct specs_valid (teqEq 𝔸)
    sat_teqEq_inner keepsEff_teqEq hd he hp hj

/-- Every T5 conclusion coexists with a reachable deadlock, even with
the standard specifications, heap equations and an inhabited precondition. -/
theorem conflict (w : Heap 𝔸) :
    (∀ π, Result (Conflict.program (𝔸 := 𝔸)) w π) ∧
      (model 𝔸).M.PoolDeadlocks (closedPool (Conflict.program (𝔸 := 𝔸))) w :=
  ⟨fun π => standard conflict_typed (Fx.has_one π) conflict_initial (join_comm (join_emp w)),
    conflict_blocked w⟩

end SSA.EffectResults
