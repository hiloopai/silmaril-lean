module

public import Silmaril.SSA.MixedSCBounds.World.Thms
public import Silmaril.SSA.MixedDerivations.Stage.Thms
public import Silmaril.SSA.MixedDesignations.Model.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.Atomic.StageRel.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety Silmaril.SSA.MixedDerivations
open SSA.Designated.RAV.Atomic (aPart interp erasure)
open Silmaril.SSA.MixedDesignations (packThreads)
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] {N : Atomic.sig.ThrDes}
  {T : SSA.Designated.Ref.ThrModel (interp 𝔸 F) N} {app : F → Val 𝔸 → T.Fml}
  {l : Atomic.sig.LTy} {P : SSA.Designated.Ref.PostL T l} {D : Finset 𝔸}
  {c : T.Tr ((interp 𝔸 F).lab l)} {V : RA.View 𝔸} {o : Obs} {p g z : Atomic.APart 𝔸 F T.Fml}

/-- Accept the operation-independent safety relation of Krishnaswami's
atomic stage directly. Its four clauses, view requirements, and
cell-preserving result coincide with the mixed ones. -/
theorem stage_safe_iff :
    (aPart T app).safe P D c (V, p, o) ↔
      ASafeG (SSA.Ref.TyDen (Std.base 𝔸)) (meaning T.sem) app
        (fun _ => resultSet P o) (fun _ => ∅) D V c p := by
  rw [safe_eq]
  have he : (erasure 𝔸 F).upS (fun _ => (∅ : Set (SSA.Part 𝔸 (State 𝔸 F) T.Fml))) =
      fun _ => ∅ := by
    funext E
    exact Set.ext fun _ => ⟨And.left, False.elim⟩
  change Atomic.ASafeW _ app _ ((erasure 𝔸 F).upS (fun _ => ∅)) D V c p ↔ _
  rw [he]
  rfl

/-- Use world_ra_post and world_sc_post at the original denotation,
without a signature homomorphism or any read-only effect premise. -/
theorem stage_world [Nonempty T.Fml] (h : (aPart T app).safe P D c (V, p, o))
    (hi : Initial (packThreads T) app D V p g z) :
    ∃ d, AGoodG (SSA.Ref.TyDen (Std.base 𝔸)) (meaning T.sem) app (fun _ => resultSet P o)
      (fun _ => ∅) g D (St.init (Tree.forget c)) (Views.init V) z.1.1 d z := by
  obtain ⟨_, _, he, hg, hp⟩ := hi.fits
  let t : 𝔸 → T.Fml := fun _ => Classical.arbitrary _
  exact ⟨_, Good.init (W := stageWorld (SSA.Ref.TyDen (Std.base 𝔸)) (meaning T.sem) app)
    t t (stage_safe_iff.mp h) he hg hp hi.handles hi.locks hi.support⟩

end Silmaril.Proofs.SSA.MixedSCBounds
