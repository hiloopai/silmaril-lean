module

public import Silmaril.SSA.ClosedPoolSafety.Defs
import Silmaril.Proofs.SSA.ClosedPoolSafety.Pool
import Silmaril.Proofs.SSA.ClosedPoolSafety.Progress
import Silmaril.Proofs.SSA.ClosedPoolSafety.Typing

/-!
# All-runs progress for Neel Krishnaswami's concurrent SSA

The results use the actual pool and scheduler of *ssa-v2*. Partial
correctness and nonblocking together still allow divergence. In total mode
an exit exists even when the effect permits waiting.
-/

public section

universe u

namespace SSA.ClosedPoolSafety

open Nom SepAlg Machine Ref
open scoped ProdAlg

section Pools

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml X : Type u} [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {𝒬 : Set (X × Part 𝔸 W Fml)}
  {D : Finset 𝔸} {σ : St 𝔸 S X} {k g w : W}

/-- Any lawful segment predicate suffices to exclude scheduler waits when the
thread generators have `nb`. This also covers runs in a larger machine. -/
theorem pool_enabled [Nonempty Fml] (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {N : Machine 𝔸 S W} (hs : M.Sub N)
    {Ψ : M.SegPred} (hl : M.SegLaws Ψ) {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hn : M.PiSafe sem Ψ (thrGen .nb) (fun _ => 𝒬) (fun _ => ∅) D c (k, emp))
    (hk : supp k ⊆ D) (hj : Join k g w) {w' : W}
    (hr : N.PoolReaches (St.init (Tree.forget c)) w σ w') :
    (∀ i t, σ.tree i = some t → ¬ Ended t → σ.Enabled i) ∧
    ((∃ x, σ.Done x) ∨ ∃ i, σ.Enabled i) :=
  Proofs.pool_enabled hE hW hP hs hl hn hk hj hr

/-- K5 for a closed thread satisfying all-runs nonblocking. -/
theorem pool_nonblocking [Nonempty Fml] (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hn : M.PiSafe sem (mustNb M) (thrGen .nb) (fun _ => 𝒬) (fun _ => ∅) D c (k, emp))
    (hk : supp k ⊆ D) (hj : Join k g w) :
    ¬ M.PoolFaults (St.init (Tree.forget c)) w ∧ ¬ M.PoolDeadlocks (St.init (Tree.forget c)) w :=
  Proofs.pool_nonblocking hE hW hP hn hk hj

/-- A safe, unstuck configuration is done, has a thread at bottom, or can step. -/
theorem progress (hE : M.Equivariant) (hI : M.NoInvent)
    (hf : ¬ M.PoolFault σ w) (hb : ¬ M.PoolStuck σ w) :
    (∃ x, σ.Done x) ∨ (∃ i, σ.tree i = some ⊥) ∨ ∃ B σ' w', M.PoolStep σ w B σ' w' :=
  Proofs.progress hE hI hf hb

/-- K2 and K8 give an actual finite pool exit from total scheduler behavior. -/
theorem pool_exit (hE : M.Equivariant) (hI : M.NoInvent)
    (hf : ¬ M.withSched.Faults (run σ) w) (hb : ¬ M.withSched.Blocked (run σ) w)
    (hd : ¬ M.withSched.Diverges (run σ) w) : ∃ B x w', M.PoolExits σ w B x w' :=
  Proofs.pool_exit hE hI hf hb hd

/-- Every finite pool execution of a total program extends to a concrete exit. -/
theorem total_progress (hE : M.Equivariant) (hI : M.NoInvent)
    (hf : ¬ M.withSched.Faults (run σ) w) (hb : ¬ M.withSched.Blocked (run σ) w)
    (hd : ¬ M.withSched.Diverges (run σ) w) {σ' : St 𝔸 S X} {w' : W}
    (hr : M.PoolReaches σ w σ' w') :
    ¬ M.PoolFault σ' w' ∧ ¬ M.PoolStuck σ' w' ∧ ¬ M.PoolDiverges σ' w' ∧
      ((∃ x, σ'.Done x) ∨ ∃ B τ v, M.PoolStep σ' w' B τ v) ∧
      ∃ B x v, M.PoolExits σ' w' B x v :=
  Proofs.total_progress hE hI hf hb hd hr

end Pools

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}

/-- The model specifications imply the new generator obligations. -/
theorem generators (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    EffGens (allRuns hE hI hW hL) Sg 𝓔 :=
  Proofs.generators hE hI hW hL hSg

/-- T1 for all judgement forms, in the fragment without effect transfer by equality. -/
theorem valid_allRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hW' : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {R : CRule → Prop}
    (hr : ¬ R .eqEffectReg) (hl : ¬ R .eqEffectLab) {j : CJudg T 𝓔}
    (hd : CDerOn Sg 𝓔 Ax R j) : j.Valid (allRuns hE hI hW hL) :=
  CDerOn.valid hE hI hW hW' hL hSg (generators hE hI hW hL hSg) hr hl hd

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []} {h g w : W}

/-- For the original interpretation too, no live thread waits for a lock or a join. -/
theorem effect_enabled (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) {Es : EffSem I}
    (heff : CEffReg Es (.arr A Q φ) r P (𝓔.fx ε)) (hnb : 𝓔.pred .nb ε)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) {σ : St 𝔸 I.sig (I.ty A)} {w' : W}
    (hr : I.M.PoolReaches (closedPool r) w σ w') :
    (∀ i t, σ.tree i = some t → ¬ Ended t → σ.Enabled i) ∧
    ((∃ x, σ.Done x) ∨ ∃ i, σ.Enabled i) :=
  Proofs.effect_enabled hE hW hL heff hnb hp hj hr

/-- The effect clause alone suffices for the full ghost machine. -/
theorem effect_nonblocking (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (heff : CEffReg (allRuns hE hI hW hL) (.arr A Q φ) r P (𝓔.fx ε))
    (hnb : 𝓔.pred .nb ε)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) :
    ¬ I.M.PoolFaults (closedPool r) w ∧ ¬ I.M.PoolDeadlocks (closedPool r) w :=
  Proofs.effect_nonblocking hE hI hW hL heff hnb hp hj

/-- T1′ in either mode. No reachable pool faults or is stuck in any initial frame. -/
theorem typed_nonblocking (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hW' : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {R : CRule → Prop}
    (hr : ¬ R .eqEffectReg) (hl : ¬ R .eqEffectLab) {μ : Mode}
    (hd : CDerOn Sg 𝓔 Ax R (.reg μ (.arr A Q φ) r P ε)) (hnb : 𝓔.pred .nb ε)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) :
    ¬ I.M.PoolFaults (closedPool r) w ∧ ¬ I.M.PoolDeadlocks (closedPool r) w :=
  Proofs.typed_nonblocking hE hI hW hW' hL hSg hr hl hd hnb hp hj

/-- With effect transfer by equality, the equality must preserve the stronger predicates. -/
theorem typed_nonblocking_of_eq (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hW' : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (E : EqSem T)
    (hs : E.Sat (allRuns hE hI hW hL) 𝓔 Ax false) (hk : E.KeepsEff (allRuns hE hI hW hL))
    {μ : Mode} (hd : CDer Sg 𝓔 Ax (.reg μ (.arr A Q φ) r P ε)) (hnb : 𝓔.pred .nb ε)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) :
    ¬ I.M.PoolFaults (closedPool r) w ∧ ¬ I.M.PoolDeadlocks (closedPool r) w :=
  Proofs.typed_nonblocking_of_eq hE hI hW hW' hL hSg E hs hk hd hnb hp hj

end SSA.ClosedPoolSafety
