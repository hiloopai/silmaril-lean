module

public import Silmaril.SSA.MixedSafety.Interface.Defs
public import Silmaril.SSA.MixedSafety.Stage.Thms
public import Silmaril.SSA.MixedSafety.CellTest.Thms
import Silmaril.Proofs.SSA.MixedSafety.Interface

public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Ref
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : ModelD16 𝔸 S (State 𝔸 F)} (T : ThrModelD16 I)
  (f : ActSig.Hom 𝔸 (actSigOf S I.base) (Atomic.asig 𝔸))
  (sem : RSem 𝔸 (Atomic.CMem 𝔸 F) T.Fml) (app : F → Val 𝔸 → T.Fml)

/-- The actual holding judgement on a typed tree, interpreted in the
mixed stage. The obligation token survives the return. -/
theorem aPart_iff (hb : f.RetBij) (hi : f.Inj) {l : S.LTy} {Post : PostL T l}
    {D : Finset 𝔸} {V : RA.View 𝔸} {p : LPart 𝔸 (Atomic.CMem 𝔸 F) T.Fml}
    {c : T.Tr (I.lab l)} :
    (aPart T f sem app).safe Post D c (V, p) ↔
      ASafeG I.ty sem app (fun _ => {y |
        (y.1, (logical y.2.2.1, y.2.2.2)) ∈ postP Post p.2 ∧ Cur y.2.1 y.2.2.1.1})
        (fun _ => ∅) D V (Tree.relabel (ghostMap I.ty (State 𝔸 F) f) (ghostMap_retBij hb) c) p.1 :=
  (relabel_iff (ghostMap_retBij hb) (ghostMap_inj hi)).symm

/-- Decision 68 on the actual stage. The signature map is arbitrary.
No assumption on the continuation beyond the typed rule is used. -/
theorem aPart_observe : ObserveWhen (aPart T f sem app) (fun _ P => NoCell P) :=
  Proofs.SSA.MixedSafety.aPart_observe T f sem app

/-- With unrestricted families, the released Observe field fails for
this very holding judgement. Any one full cell suffices. -/
theorem aPart_not_observe (q : F) (a : 𝔸) (V : RA.View 𝔸) :
    ¬ (aPart T f sem app).Observe :=
  Proofs.SSA.MixedSafety.aPart_not_observe T f sem app q a V

/-- Giving the logical machine access to cells instead breaks fault
reflection. No choice of the memory map can repair this comparison. -/
theorem no_beside_logical (I : ModelD16 𝔸 S (State 𝔸 F)) (q : F) (a : 𝔸) (V : RA.View 𝔸) :
    ¬ Nonempty (Beside (pool 𝔸 F I.ty)
      (ghostMach I.ty (Atomic.machC 𝔸 F) logical (auxiliary 𝔸 F))) :=
  Proofs.SSA.MixedSafety.no_beside_logical I q a V

end Silmaril.SSA.MixedSafety
