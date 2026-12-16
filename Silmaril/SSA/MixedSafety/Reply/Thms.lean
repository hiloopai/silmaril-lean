module

public import Silmaril.SSA.MixedSafety.Reply.Defs
public import Silmaril.SSA.MixedSafety.Visibility.Thms

import Silmaril.Proofs.SSA.MixedSafety.Reply

public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg SSA.RAV
open scoped ProdAlg

variable {𝔸 W Y : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Y]
  {I : Type} (El : I → Type) [∀ i, Nominal 𝔸 (El i)]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem read_some {P : Fam 𝔸 Y W} {w : W} {b : Y} :
    read P w = some b ↔ P.Functional ∧ Reads P w b :=
  Proofs.SSA.MixedSafety.read_some

omit [Infinite 𝔸] in
/-- Exact criterion for all replies and faults to survive cell erasure. -/
theorem visible_iff {C : Type} [NomSepAlg 𝔸 C] {P : Fam 𝔸 Y (W × C)} (hf : P.Functional) :
    Visible P ↔ ∀ w c, read P (w, c) = read P (w, emp) :=
  Proofs.SSA.MixedSafety.visible_iff hf

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Ret k)] {M₀ : Machine 𝔸 S W}

/-- Normal form for the actual thread step. There is never an empty
set of outcomes at a ghost kind. -/
theorem thread_reply (hW : NomSepAlg.W1 𝔸 W) (g : GKind I) (a : GKind.Arg 𝔸 El W g) (w : W) :
    (M₀.withGhostTD16 El).step ⟨.inr g, a⟩ w =
      (reply El g a w).map (fun b => {Res.mk ∅ (b, w)}) :=
  Proofs.SSA.MixedSafety.thread_reply El hW g a w

/-- The quotient does not create hidden outcomes or change the memory. -/
theorem ghostOut_singleton {M : Type} [NomSepAlg 𝔸 M] (V : RA.View 𝔸) (m : M) (b : Y) (w : W) :
    ghostOut V m {Res.mk ∅ (b, w)} = {Res.mk ∅ ((b, V), m)} :=
  Proofs.SSA.MixedSafety.ghostOut_singleton V m b w

end Silmaril.SSA.MixedSafety
