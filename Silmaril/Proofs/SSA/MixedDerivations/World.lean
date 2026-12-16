module

public import Silmaril.SSA.MixedDerivations.World.Defs

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

variable {X : Type} [Nominal 𝔸 X] {A : Post 𝔸 F T.Fml X} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : T.Tr X} {p g z : Atomic.APart 𝔸 F T.Fml} {o : Obs}

theorem starts [Nonempty T.Fml] (hb : f.RetBij) (h : Initial T app D V p g z)
    (hs : Held (machine f) (meaning T.sem) (clauses T f app) A D V c p o) :
    Starts T f app hb A D V c o g z := by
  obtain ⟨x, gx, hi, hx, hp⟩ := h.fits
  have ht := relabel_safe (ghostMap_retBij hb) hs
  let t : 𝔸 → T.Fml := fun _ => Classical.arbitrary T.Fml
  exact ⟨_, Good.init (W := stageWorld I.ty (meaning T.sem) app)
    t t ht hi hx hp h.handles h.locks h.support⟩

end Silmaril.Proofs.SSA.MixedDerivations
