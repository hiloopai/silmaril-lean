module

public import Silmaril.SSA.MixedSCBounds.Ghost.Thms
public import Silmaril.SSA.MixedDerivations.World.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open Silmaril.SSA.MixedSafety Silmaril.SSA.MixedDerivations
open scoped ProdAlg

variable {𝔸 F X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 X]

/-- Hiding the view and projecting histories is well defined on
nominal results, even when the view holds additional names. -/
theorem erase_result {B C : Finset 𝔸} {x y : X} {V U : RA.View 𝔸} {m n : Mem 𝔸}
    (h : Res.mk B (x, V, m) = Res.mk C (y, U, n)) :
    Res.mk B (x, erase m) = Res.mk C (y, erase n) := by
  let f (p : X × RA.View 𝔸 × Mem 𝔸) := (p.1, erase p.2.2)
  have hf : ∀ (π : FinPerm 𝔸) p, f (π • p) = π • f p :=
    fun π p => Prod.ext rfl (erase_smul π p.2.2)
  have he := congrArg (Res.map f hf) h
  simpa only [Res.map_mk] using he

variable {S : Sig} {I : SSA.Guarded.Ref.Interpretation 𝔸 S (State 𝔸 F)}
  {T : SSA.Guarded.Ref.ThrModel I} {f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)}
  {app : F → Val 𝔸 → T.Fml} {hb : f.RetBij} {P : Post 𝔸 F T.Fml X} {D : Finset 𝔸}
  {V : RA.View 𝔸} {c : T.Tr X} {g z : Atomic.APart 𝔸 F T.Fml} {o : Obs}

/-- A mixed world for a typed region or label also constrains every
strong SC exit. The protocol share and current view belong to an
existential proof witness. The SC state contains neither. -/
theorem sc_post {B : Finset 𝔸} {x : X} {w : Heap 𝔸}
    (h : Starts T f app hb P D V c o g z)
    (hx : (sc 𝔸 F I.ty).PoolExits (start T f hb c) (erase z.1.1) B x w) :
    ∃ (C : Finset 𝔸) (y : X) (U : RA.View 𝔸) (n : Mem 𝔸) (p : Atomic.APart 𝔸 F T.Fml),
      Res.mk B (x, w) = Res.mk C (y, erase n) ∧ (y, U, p) ∈ resultSet P o := by
  obtain ⟨C, y, U, n, hr, eq⟩ := (sc_below F I.ty).exits (sc_equivariant F I.ty) h.not_faults hx
  obtain ⟨K, a, W, m, _, p, he, _, hp⟩ := h.exits hr
  exact ⟨K, a, W, m, p, eq.trans (erase_result he), hp⟩

end Silmaril.Proofs.SSA.MixedSCBounds
