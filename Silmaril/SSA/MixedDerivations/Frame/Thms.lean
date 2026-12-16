module

public import Silmaril.SSA.MixedDerivations.Control.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Frame

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg Pointwise

variable {𝔸 F L X Y : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 L]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {N : Machine 𝔸 (S.withView 𝔸) (Atomic.CMem 𝔸 F)} {sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L}
  {E : XFam 𝔸 S (Atomic.CMem 𝔸 F) L} {V : RA.View 𝔸} {p : Atomic.APart 𝔸 F L}
  {A : Post 𝔸 F L X} {B : Post 𝔸 F L Y} {D s : Finset 𝔸} {o : Obs}
  {c : SSA.Tree (thrSigF 𝔸 L S).R X}

/-- Frame a logical assertion, including its obligation token. The
history supporting the frame stays current as the view grows. -/
theorem held_frame (hg : ViewGrows N) {P R : Set (LPart 𝔸 (State 𝔸 F) L)}
    (h : ∀ q t, (project q, t) ∈ P → Known D V q → Held N sem E A D V c q t)
    (hp : (project p, o) ∈ star P R) (hk : Known D V p) :
    Held N sem E (fun x => star (A x) R) D V c p o :=
  Proofs.SSA.MixedDerivations.held_frame hg h hp hk

end Silmaril.SSA.MixedDerivations
