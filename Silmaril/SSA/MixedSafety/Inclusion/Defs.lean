module

public import Silmaril.SSA.MixedSafety.Heap.Thms
public import Silmaril.SSA.MixedSafety.Stage.Defs

@[expose] public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] (S : ActSig.{0}) {I : Type} (El : I → Type)
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ i, Nominal 𝔸 (El i)]
  (H C : Type) [NomSepAlg 𝔸 H] [NomSepAlg 𝔸 C]

/-- Embed the three family arguments. The thread machine still rejects
inhale, exhale and new. -/
def liftArg : (g : GKind I) → GKind.Arg 𝔸 El H g → GKind.Arg 𝔸 El (H × C) g
  | .observe _, P | .inhale _, P | .exhale _, P => liftHeap C P
  | .new, a => a

/-- Inclusion of the signature with heap families into the one with
heap-and-cell families. Machine arguments and all replies are identical. -/
def heapIncl : ActSig.Hom 𝔸 (ghostSig 𝔸 S El H) (ghostSig 𝔸 S El (H × C)) where
  kind := id
  arg
    | .inl _, a => a
    | .inr g, a => liftArg 𝔸 El H C g a
  ret _ b := b
  arg_smul π k a := by
    rcases k with k | g
    · rfl
    · cases g <;> first | rfl | exact liftHeap_smul π a
  ret_smul _ k _ := by cases k <;> rfl

theorem heapIncl_bij : (heapIncl 𝔸 S El H C).RetBij := fun _ => Function.bijective_id

end Silmaril.SSA.MixedSafety
