module

public import Silmaril.SSA.FiniteFeedback.Defs
import Silmaril.Proofs.SSA.FiniteFeedback.Unroll

/-!
# Finite iteration of Neel Krishnaswami's concurrent simulation square

New proofs for *ssa-v2* §§4.6 and 4.14. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.FiniteFeedback

open Nom Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k j j' : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ j} {J' : LTyR T.parts Γ j'}
  {s : CTm T Γ l (.lab k)} {t : CTm T Γ (.prod k j) (.lab j)}
  {t' : CTm T Γ (.prod k j') (.lab j')} {h : CTm T Γ j' (.lab j)}

variable (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)

include hE hW

/-- Any finite unrolling with a valid tail respects the exit type. -/
theorem unroll_valid (hs : CValidLab L s K) (ht : CValidLab (.prod K J) t J)
    {d : CTm T Γ l (.lab j)} (hd : CValidLab L d J) (n : ℕ) : CValidLab L (unroll s t d n) J :=
  Proofs.unroll_valid hE hW hs ht hd n

/-- Move the mediator from the exhausted back edge to the front of a
finite unrolling in any model of equality. The base and the tail may
be effectful. No determinism or totality is used. -/
theorem unroll_square {A : EqSem T} (hs : CValidLab L s K) (ht : CValidLab (.prod K J) t J)
    (ht' : CValidLab (.prod K J') t' J') (hh : CValidLab J' h J)
    (square : CEqLab A (.prod K J')
      (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) (.slet t' h) J)
    {d : CTm T Γ l (.lab j')} (hd : CValidLab L d J') (n : ℕ) :
    CEqLab A L (unroll s t (.slet d h) n) (.slet (unroll s t' d n) h) J :=
  Proofs.unroll_square hE hW hs ht ht' hh square hd n

end SSA.FiniteFeedback
