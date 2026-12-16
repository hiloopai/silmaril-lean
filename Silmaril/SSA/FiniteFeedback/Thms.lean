module

public import Silmaril.SSA.OuterSoundness.Thms
public import Silmaril.SSA.FiniteFeedback.Splice.Thms
public import Silmaril.SSA.FiniteFeedback.Unroll.Thms
import Silmaril.Proofs.SSA.FiniteFeedback.Exit

/-!
# Finite exits of Neel Krishnaswami’s two feedback programs

New proofs for *ssa-v2* §§4.6 and 4.14. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.FiniteFeedback

open Nom Ref
open scoped ProdAlg

section Model

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k j j' : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ j} {J' : LTyR T.parts Γ j'}
  {s : CTm T Γ l (.lab k)} {t : CTm T Γ (.prod k j) (.lab j)}
  {t' : CTm T Γ (.prod k j') (.lab j')} {h : CTm T Γ j' (.lab j)}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

/-- Finite open-pool exits agree under the one-round pool equation with
explicit stoup lets. The base, both rounds and the mediator need only
partial safety. No bound on the number of rounds is assumed. -/
theorem exits_let (hs : CValidLab L s K) (ht : CValidLab (.prod K J) t J)
    (ht' : CValidLab (.prod K J') t' J') (hh : CValidLab J' h J)
    (square : CEqLab (EqSem.pool T hE hI hW hL) (.prod K J')
      (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) (.slet t' h) J) :
    ExitsAt (.fix s t) (.slet (.fix s t') h) J :=
  Proofs.exits_let hE hW hI hL hs ht ht' hh square

/-- The substituted terms of §4.6 have identical sets of completed
open-pool observations. The mediator runs before the second loop. The
equation premise is tested only at inputs satisfying the first invariant. -/
theorem exits (hs : CValidLab L s K) (ht : CValidLab (.prod K J) t J)
    (ht' : CValidLab (.prod K J') t' J') (hh : CValidLab J' h J)
    (square : CEqLab (EqSem.pool T hE hI hW hL) (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') J) :
    ExitsAt (.fix s t) (h.ssubst (.fix s t')) J :=
  Proofs.exits hE hW hI hL hs ht ht' hh square

end Model

section Heap

open SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k j j' : sig.LTy}
  {L : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {J : LTyR (thr 𝔸).parts Γ j} {J' : LTyR (thr 𝔸).parts Γ j'}
  {s : CTm (thr 𝔸) Γ l (.lab k)} {t : CTm (thr 𝔸) Γ (.prod k j) (.lab j)}
  {t' : CTm (thr 𝔸) Γ (.prod k j') (.lab j')} {h : CTm (thr 𝔸) Γ j' (.lab j)}

local notation "Der" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

/-- The standard heap, with the printed unit stoups, round grades
and total mediator. Either flag on the derived square suffices. The
determinism and nonblocking tests in §4.6 are unnecessary for exits. -/
theorem standard {b : Bool} {ε ε' εh : Fx}
    (hs : Der (.lab .part L s K))
    (ht : Der (.lab .part ((LTyR.prod K J).set Fx.one) t (J.set ε)))
    (ht' : Der (.lab .part ((LTyR.prod K J').set Fx.one) t' (J'.set ε')))
    (hh : Der (.lab .tot (J'.set Fx.one) h (J.set εh)))
    (square : Der (.eqLab b (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') J)) :
    ExitsAt (.fix s t) (h.ssubst (.fix s t')) J :=
  Proofs.standard hs ht ht' hh square

end Heap

end SSA.FiniteFeedback
