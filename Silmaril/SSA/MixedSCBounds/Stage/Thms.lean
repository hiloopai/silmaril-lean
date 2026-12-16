module

public import Silmaril.SSA.MixedSCBounds.World.Thms
public import Silmaril.SSA.MixedDerivations.Stage.Thms
public import Silmaril.SSA.MixedDesignations.Model.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.Atomic.StageRel.Thms
import Silmaril.Proofs.SSA.MixedSCBounds.Stage

public section
namespace Silmaril.SSA.MixedSCBounds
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
        (fun _ => resultSet P o) (fun _ => ∅) D V c p :=
  Proofs.SSA.MixedSCBounds.stage_safe_iff

/-- Use world_ra_post and world_sc_post at the original denotation,
without a signature homomorphism or any read-only effect premise. -/
theorem stage_world [Nonempty T.Fml] (h : (aPart T app).safe P D c (V, p, o))
    (hi : Initial (packThreads T) app D V p g z) :
    ∃ d, AGoodG (SSA.Ref.TyDen (Std.base 𝔸)) (meaning T.sem) app (fun _ => resultSet P o)
      (fun _ => ∅) g D (St.init (Tree.forget c)) (Views.init V) z.1.1 d z :=
  Proofs.SSA.MixedSCBounds.stage_world h hi

/-- Apply a valid instruction (the conclusion of OpXAt), region
or label at the known input part. The interpretation already
imposes the NoCell observation guard. -/
theorem stage_valid [Nonempty T.Fml] {A : Set (SSA.Part 𝔸 (State 𝔸 F) T.Fml × Obs)}
    {s : Finset 𝔸} (h : (aPart T app).ValidAt P s c A)
    (hi : Initial (packThreads T) app D V p g z) (hp : (project p, o) ∈ A) (hs : s ⊆ D) :
    ∃ d, AGoodG (SSA.Ref.TyDen (Std.base 𝔸)) (meaning T.sem) app (fun _ => resultSet P o)
      (fun _ => ∅) g D (St.init (Tree.forget c)) (Views.init V) z.1.1 d z :=
  stage_world (h (V, p, o) hp D hs hi.known) hi

end Silmaril.SSA.MixedSCBounds
