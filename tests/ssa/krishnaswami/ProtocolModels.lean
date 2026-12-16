module

import Silmaril.SSA.KrishnaswamiProtocols.Dom.ContStrong.Thms
import Silmaril.SSA.KrishnaswamiProtocols.Sig.AlongHom.Thms
import Silmaril.SSA.Krishnaswami.Seg.Res.Thms

/-!
# Clients of Neel Krishnaswami's SSA model constructions

Silmaril examples for `ssa-v2` at `1e57f9a6`. In particular, specialize
interpretation transport to the quotient by machine bisimilarity.
-/

universe u

open SSA SSA.Nom CategoryTheory

noncomputable example {Act : Type u} (R : Act → Type u) : StrongElgotMonad (Type u) :=
  (Tree.contMonad R).toStrongElgotMonad

example (M : ContMonad.{u}) {X Y : Type u} (f : X → M.T (Y ⊕ X)) (x : X) :
    M.dg f x = M.bind (f x) (Sum.elim M.ret (M.dg f)) :=
  M.dg_fix f x

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {R : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (R.Arg k)] [∀ k, Nominal 𝔸 (R.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 R W) (Fml : Type u) [Nominal 𝔸 Fml]
  (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  {S : Sig} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}

example (I : Interp S (fsTree 𝔸 (thrSigF 𝔸 Fml R)).toIndexed) (r : LTm S Γ L P) :
    HEq ((I.alongHom (M.toRes Fml hE hI hW)).interpL r)
      (I.alongL (M.toRes Fml hE hI hW).toIndexedMap P (I.interpL r)) :=
  I.alongHom_interpL (M.toRes Fml hE hI hW) r

example {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) (I : Interp S (fsTree 𝔸 R).toIndexed) (r : LTm S Γ L P) :
    HEq ((I.alongHom (M.seg hE hI hW hN)).interpL r)
      (I.alongL (M.seg hE hI hW hN).toIndexedMap P (I.interpL r)) :=
  M.seg_interpL hE hI hW hN I r
