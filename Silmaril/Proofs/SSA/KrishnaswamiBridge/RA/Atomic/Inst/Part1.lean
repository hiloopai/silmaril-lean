module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Inst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Inst.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic.Counting

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem IFml.proof_perm_eq_self {π : FinPerm 𝔸} :
    ∀ {F : IFml 𝔸}, (∀ a ∈ F.names, π a = a) → IFml.perm π F = F
  | .bit c, h => congrArg IFml.bit (h c (by simp [IFml.names]))
  | .pts c v, h => by
    show IFml.pts (π c) (π • v) = IFml.pts c v
    rw [h c (by simp [IFml.names]),
      Val.smul_eq_self fun a ha => h a (by simp [IFml.names, ha])]
  | .emp, _ => rfl
  | .bot, _ => rfl
  | .tok q k (.lock c), h => by
    show IFml.tok q (π k) (IFam.lock (π c)) = IFml.tok q k (IFam.lock c)
    rw [h k (by simp [IFml.names]), h c (by simp [IFml.names])]
  | .tok q k .counter, h => by
    show IFml.tok q (π k) IFam.counter = IFml.tok q k IFam.counter
    rw [h k (by simp [IFml.names])]
  | .tok q k (.count c), h => by
    show IFml.tok q (π k) (IFam.count (π c)) = IFml.tok q k (IFam.count c)
    rw [h k (by simp [IFml.names]), h c (by simp [IFml.names])]
  | .tok q k (.msg x), h => by
    show IFml.tok q (π k) (IFam.msg (π x)) = IFml.tok q k (IFam.msg x)
    rw [h k (by simp [IFml.names]), h x (by simp [IFml.names])]
  | .star A B, h => by
    show IFml.star (IFml.perm π A) (IFml.perm π B) = IFml.star A B
    rw [IFml.proof_perm_eq_self fun a ha => h a (by simp [IFml.names, ha]),
      IFml.proof_perm_eq_self fun a ha => h a (by simp [IFml.names, ha])]

end Atomic.Counting

end RAV

end SSA
