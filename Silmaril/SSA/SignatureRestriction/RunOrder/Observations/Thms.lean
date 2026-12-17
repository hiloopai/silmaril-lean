module

public import Silmaril.SSA.SignatureRestriction.Execution.Thms
public import Silmaril.SSA.SignatureRestriction.RA.Typed.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR.Defs
public import Silmaril.SSA.Refinement.ClosedOverPlus.Defs

/-!
# Deadlock-sensitive observations under signature restriction

Neel Krishnaswami’s *ssa-v2*, concurrent refinement §4.14 and theorems §6.6.
Each scheduler is compared with its own restriction at the same input.
-/

public section

namespace SSA.SignatureRestriction

open Nom RAV Refinement.ClosedOverPlus

variable {𝔸 W Mem : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem]

section Pools

variable {X : Type} [Nominal 𝔸 X] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} {hf : f.RetBij}
  {L : Machine 𝔸 S W} {M : Machine 𝔸 U W} {σ : St 𝔸 S X} {τ : St 𝔸 U X}

/-- Including blocking in the SC outcome preserves equality under a contraction. -/
theorem outPlus_eq (hE : M.Equivariant) (h : PRelab f hf σ τ) (w : W) :
    (M.restrict f).withSched.outPlus (run σ) w = M.withSched.outPlus (run τ) w := by
  rw [Machine.outPlus, Machine.outPlus, out_eq hE h w, (scheduled hE h w).2.2.2]

/-- Raw RA outcomes, including possible deadlock, even for a machine without an SC overlay. -/
theorem Viewed.Agrees.outPlus {A : Machine 𝔸 (S.withView 𝔸) Mem}
    {B : Machine 𝔸 (U.withView 𝔸) Mem} (a : Viewed.Agrees A B σ τ) (v : Views 𝔸) (m : Mem) :
    outRPlus A (σ, v) m = outRPlus B (τ, v) m := by
  rw [outRPlus, outRPlus, a.out v m, a.deadlocks v m]

/-- Restricting an overlay leaves its erasure of bound outcomes unchanged. -/
theorem Viewed.erased_eq (R : Over M Mem) (e : L = M.restrict f) (h : PRelab f hf σ τ)
    (v : Views 𝔸) (m : Mem) :
    erased (Viewed.overlay hf R e) (σ, v) m = erased R (τ, v) m :=
  congrArg (fun o => Option.map (fun O => Option.map (Option.map R.eraseRun) '' O) o)
    ((Viewed.scheduled R.equivariant h).outPlus v m)

/-- Even a failure of agreement between erased RA and SC is preserved and reflected
at this input. A stale view need not satisfy either side. -/
theorem Viewed.erasure_iff (R : Over M Mem) (e : L = M.restrict f) (h : PRelab f hf σ τ)
    (v : Views 𝔸) (m : Mem) :
    erased (Viewed.overlay hf R e) (σ, v) m = L.withSched.outPlus (run σ) (R.erase m) ↔
      erased R (τ, v) m = M.withSched.outPlus (run τ) (R.erase m) := by
  rw [Viewed.erased_eq R e h v m, e, outPlus_eq R.sc_equivariant h]

end Pools

section Typed

open Designated.Ref

variable {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  {h : Sig.Hom s t} {I : Designated.Ref.Model 𝔸 C W}
  {p : SignatureTransport.Restriction h I B} {T : ThrModel I.toInterpretation (h.thr N)}
  {X Y : NomCat.{0,0} 𝔸} {e : X = Y} {c : (p.thread T).Tr X} {d : T.Tr Y}

/-- Cast the exit carrier of the observation. Applicable to both regions and labels. -/
theorem ScheduledAt.outPlus {w : W} (a : ScheduledAt h I p.flip p.loc T e c d w) :
    (e ▸ p.model.Mt.withSched.outPlus (run (St.init (Tree.forget c))) w :
      Option (Set (Option (Option (Res 𝔸 (Y × W)))))) =
      I.Mt.withSched.outPlus (run (St.init (Tree.forget d))) w := by
  cases e
  simp only [Machine.outPlus, a.outcomes, a.blocked]

/-- Cast the exit carrier after erasing the RA history. No local validity or currency premise. -/
theorem Viewed.ScheduledAt.closed {R : Over I.Mt Mem} (a : Viewed.ScheduledAt p T R.MR e c d)
    (V : RA.View 𝔸) (m : Mem) :
    (e ▸ closed (Viewed.restricted p R) c V m :
      Option (Set (Option (Option (Res 𝔸 (Y × W)))))) = closed R d V m := by
  cases e
  exact congrArg (fun o => Option.map (fun O => Option.map (Option.map R.eraseRun) '' O) o)
    (Viewed.Agrees.outPlus a (Views.init V) m)

end Typed

end SSA.SignatureRestriction
