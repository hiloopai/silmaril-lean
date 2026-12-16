module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Typing.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeCSL.Typing

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent

open _root_.SSA Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {V : Type} (fresh : BitVec 8 → V) (policy : Bulk.Policy)

theorem w2 : NomSepAlg.W2 Nat (Resource V) :=
  Proofs.w2

theorem deterministic : (model fresh policy).Deterministic Action.bulk :=
  Proofs.deterministic fresh policy

theorem specs_valid (k : sig.EOp) :
    ((specs fresh policy).sp k).Valid ((specs fresh policy).fresh k) :=
  Proofs.specs_valid fresh policy k

theorem valid {T : ThrModel (model fresh policy)} {𝓔 : CEffAlg T} {Ax : CAx T}
    {R : CRule → Prop} (reg : ¬ R .eqEffectReg) (lab : ¬ R .eqEffectLab)
    {j : CJudg T 𝓔} (der : CDerOn (specs fresh policy) 𝓔 Ax R j) :
    j.Valid (EffSem.std (equivariant fresh policy) (noInvent fresh policy) w1
      (localAct fresh policy)) :=
  Proofs.valid fresh policy reg lab der

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent
