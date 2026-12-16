module

public import Silmaril.SSA.MixedSCBounds.Ghost.Thms
public import Silmaril.SSA.MixedDerivations.World.Thms
import Silmaril.Proofs.SSA.MixedSCBounds.World

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open Silmaril.SSA.MixedSafety Silmaril.SSA.MixedDerivations
open scoped ProdAlg

variable {𝔸 F X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 X]

/-- Hiding the view and projecting histories is well defined on
nominal results, even when the view holds additional names. -/
theorem erase_result {B C : Finset 𝔸} {x y : X} {V U : RA.View 𝔸} {m n : Mem 𝔸}
    (h : Res.mk B (x, V, m) = Res.mk C (y, U, n)) :
    Res.mk B (x, erase m) = Res.mk C (y, erase n) :=
  Proofs.SSA.MixedSCBounds.erase_result h

section World
variable {I L : Type} {El : I → Type} [∀ i, Nominal 𝔸 (El i)] [Nominal 𝔸 L]
  {sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L} {app : F → Val 𝔸 → L}
  {P : Post 𝔸 F L X} {D : Finset 𝔸} {vs : Views 𝔸} {s : St 𝔸 (signature 𝔸 F El) X}
  {g z : Atomic.APart 𝔸 F L} {o : Obs}

/-- Recover information about the *physical* final memory. The
main thread owns a subpart of the whole producing this memory.
The original frame still fits in its complement. -/
theorem world_ra_post {B : Finset 𝔸} {x : X} {U : RA.View 𝔸} {n : Mem 𝔸}
    (h : ∃ d, AGoodG El sem app (fun _ => resultSet P o) (fun _ => ∅) g D s vs z.1.1 d z)
    (hx : RPoolExitsV (pool 𝔸 F El) (s, vs) z.1.1 B x U n) :
    ∃ (C : Finset 𝔸) (y : X) (W : RA.View 𝔸) (p rest whole : Atomic.APart 𝔸 F L),
      Res.mk B (x, U, n) = Res.mk C (y, W, whole.1.1) ∧
      (y, W, p) ∈ resultSet P o ∧ Join p rest whole ∧ SSA.Sub g rest :=
  Proofs.SSA.MixedSCBounds.world_ra_post h hx

/-- Every strong SC exit also satisfies the typed postcondition
on a holding in the final heap beside the original frame. -/
theorem world_sc_post {B : Finset 𝔸} {x : X} {w : Heap 𝔸}
    (h : ∃ d, AGoodG El sem app (fun _ => resultSet P o) (fun _ => ∅) g D s vs z.1.1 d z)
    (hx : (sc 𝔸 F El).PoolExits s (erase z.1.1) B x w) :
    ∃ (C : Finset 𝔸) (y : X) (U : RA.View 𝔸) (p rest whole : Atomic.APart 𝔸 F L),
      Res.mk B (x, w) = Res.mk C (y, erase whole.1.1) ∧
      (y, U, p) ∈ resultSet P o ∧ Join p rest whole ∧ SSA.Sub g rest :=
  Proofs.SSA.MixedSCBounds.world_sc_post h hx

end World

variable {S : Sig} {I : SSA.Guarded.Ref.Interpretation 𝔸 S (State 𝔸 F)}
  {T : SSA.Guarded.Ref.ThrModel I} {f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)}
  {app : F → Val 𝔸 → T.Fml} {hb : f.RetBij} {P : Post 𝔸 F T.Fml X} {D : Finset 𝔸}
  {V : RA.View 𝔸} {c : T.Tr X} {g z : Atomic.APart 𝔸 F T.Fml} {o : Obs}

theorem sc_not_faults (h : Starts T f app hb P D V c o g z) :
    ¬ (sc 𝔸 F I.ty).PoolFaults (start T f hb c) (erase z.1.1) :=
  (sc_below F I.ty).not_faults (sc_equivariant F I.ty) h.not_faults

theorem ra_post {B : Finset 𝔸} {x : X} {U : RA.View 𝔸} {n : Mem 𝔸}
    (h : Starts T f app hb P D V c o g z)
    (hx : RPoolExitsV (pool 𝔸 F I.ty) (start T f hb c, Views.init V) z.1.1 B x U n) :
    ∃ (C : Finset 𝔸) (y : X) (W : RA.View 𝔸) (p rest whole : Atomic.APart 𝔸 F T.Fml),
      Res.mk B (x, U, n) = Res.mk C (y, W, whole.1.1) ∧
      (y, W, p) ∈ resultSet P o ∧ Join p rest whole ∧ SSA.Sub g rest :=
  world_ra_post h hx

theorem sc_post {B : Finset 𝔸} {x : X} {w : Heap 𝔸}
    (h : Starts T f app hb P D V c o g z)
    (hx : (sc 𝔸 F I.ty).PoolExits (start T f hb c) (erase z.1.1) B x w) :
    ∃ (C : Finset 𝔸) (y : X) (U : RA.View 𝔸) (p rest whole : Atomic.APart 𝔸 F T.Fml),
      Res.mk B (x, w) = Res.mk C (y, erase whole.1.1) ∧
      (y, U, p) ∈ resultSet P o ∧ Join p rest whole ∧ SSA.Sub g rest :=
  world_sc_post h hx

end Silmaril.SSA.MixedSCBounds
