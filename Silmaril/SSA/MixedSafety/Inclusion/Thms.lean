module

public import Silmaril.SSA.MixedSafety.Inclusion.Defs
import Silmaril.Proofs.SSA.MixedSafety.Inclusion

public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] {S : ActSig.{0}} {I : Type} (El : I → Type)
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ i, Nominal 𝔸 (El i)]
  {H C : Type} [NomSepAlg 𝔸 H] [NomSepAlg 𝔸 C]

theorem heapIncl_inj : (heapIncl 𝔸 S El H C).Inj :=
  Proofs.SSA.MixedSafety.heapIncl_inj El

variable [Infinite 𝔸] {M : Type} [NomSepAlg 𝔸 M]
  {A B : ActSig.{0}} [∀ k, Nominal 𝔸 (A.Ret k)] [∀ k, Nominal 𝔸 (B.Ret k)]
  (N : Machine 𝔸 (S.withView 𝔸) M) (H₀ : Machine 𝔸 A H) (C₀ : Machine 𝔸 B (H × C))
  (see : M → H) (cells : M → C)

/-- Exact restriction, even if the projection supplies arbitrary cells.
Lifted tests ignore them. This compares the full outcome sets. -/
theorem heap_restrict (hh : NomSepAlg.W1 𝔸 H) (hc : NomSepAlg.W1 𝔸 C) :
    (ghostMach El N (fun m => (see m, cells m)) C₀).restrict (heapIncl 𝔸 S El H C).withView =
      ghostMach El N see H₀ :=
  Proofs.SSA.MixedSafety.heap_restrict El N H₀ C₀ see cells hh hc

variable {F : Type} [Nominal 𝔸 F]

/-- Recover Neel Krishnaswami's released R2 machine, including its
ghost operations, by lifting the standard heap families. -/
theorem restrict_machG :
    (pool 𝔸 F (Ref.TyDen (Std.base 𝔸))).restrict
      (heapIncl 𝔸 (Atomic.asig 𝔸) (Ref.TyDen (Std.base 𝔸)) (Heap 𝔸) (Cells 𝔸 F)).withView =
      Atomic.machG 𝔸 :=
  heap_restrict _ (Atomic.mach 𝔸) (Std.machD16 𝔸) (auxiliary 𝔸 F)
    RAV.erase (fun _ => emp) Heap.w1 FMap.w1

end Silmaril.SSA.MixedSafety
