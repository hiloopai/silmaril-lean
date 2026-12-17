module

public import Silmaril.SSA.BasePreservation.JointExits.Inline.Defs
public import Silmaril.SSA.BasePreservation.JointExits.Thms
import Silmaril.Proofs.SSA.BasePreservation.JointExits.Prefix

/-! # Necessary exit conditions for total inline programs

New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/inline-loss.md`. -/

public section

namespace SSA.BasePreservation.JointExits
open Nom Ref SepAlg SSA.Std BaseStructure BaseStructure.Standard
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {l : sig.LTy} {γ : (model N).env Γ} {r : RTm (model N) Γ l .reg}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {H : EffAlg (model N)}
  {q z : N} {w : Heap N}
local notation "Md" => model N
local notation "Addr" => Ty.base Std.SBase.loc

/-- A run losing an allocated key precludes read-only behaviour. -/
theorem Drops.not_ro {c : (Md).T ((Md).lab l)} (h : Drops c w q) : ¬ (Md).M.RoOut c w :=
  Proofs.Drops.not_ro h

/-- Transport the head test along a value substitution. -/
theorem StartsFree.substitute (h : StartsFree r γ q) (σ : Subst Γ Δ)
    (δ : (Md).env Δ) (e : (Md).substEnv σ δ = γ) : StartsFree (r.subst σ) δ q :=
  Proofs.StartsFree.substitute h σ δ e

/-- A total typing of a free and an arbitrary tail must allow a run losing the key. -/
theorem free_drops {ε : H.E Γ} (d : Der (specs N) H (.reg .tot L r P ε))
    {h s : Heap N} (hh : h ∈ P.sat γ) (j : Join h s w) (t : StartsFree r γ q) :
    Drops (r.den γ) w q :=
  Proofs.free_drops d hh j t

/-- A positive test survives even substitutions which add visible names. -/
theorem Exposes.substitute (h : Exposes q z r γ) (σ : Subst Γ Δ)
    (δ : (Md).env Δ) (e : (Md).substEnv σ δ = γ) : Exposes q z (r.subst σ) δ :=
  Proofs.Exposes.substitute h σ δ e

/-- Every total derivation admits two ownerships of z at the same return.
At least one real execution loses q. The crossed heaps need not be executions. -/
theorem Exposes.force {ε : H.E Γ} (p : Exposes q z r γ) (d : Der (specs N) H (.reg .tot L r P ε))
    {h s : Heap N} (hh : h ∈ P.sat γ) (j : Join h s w) (hz : z ∉ w.dom) :
    Drops (r.den γ) w q ∧ Cross z s (L.post γ) (L.post γ) :=
  Proofs.Exposes.force p d hh j hz

/-- No one-name replacement specification works, even after arbitrary
totally typed postcomposition. This excludes the typing premise only. -/
theorem Exposes.no_replace {r : RTm Md Γ (.arr A) .reg} (p : Exposes q z r γ)
    {Q : Assn Md (A :: Addr :: Γ)} (hq : NoChoice Q) (hz : z ∈ supp γ) {w : Heap N}
    (hw : w ∈ P.sat γ) (hn : z ∉ w.dom) (ε : H.E Γ) (φ : Fx) :
    ¬ Der (specs N) H (.reg .tot (.arr A (freshExit Q) φ) r P ε) :=
  Proofs.Exposes.no_replace p hq hz hw hn ε φ

end SSA.BasePreservation.JointExits
