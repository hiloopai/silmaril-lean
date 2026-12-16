module

public import Silmaril.SSA.MixedSCBounds.Strong.Defs
import Silmaril.Proofs.SSA.MixedSCBounds.Strong

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem emit_step {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Ret k)] {W : Type} [NomSepAlg 𝔸 W]
    {M : Machine 𝔸 S W} {a : S.Act} {z z' : W} {r : Option (S.Ret a.kind × W)}
    {B : Finset 𝔸} {b : S.Ret a.kind} (e : M.step a z = emit r) :
    M.ActStep a z B b z' ↔ B = ∅ ∧ r = some (b, z') :=
  Proofs.SSA.MixedSCBounds.emit_step e

theorem emit_smul {Y : Type} [Nominal 𝔸 Y] (π : FinPerm 𝔸) (r : Option Y) :
    emit (𝔸 := 𝔸) (r.map (π • ·)) = (emit r).map (fun O => (π • ·) '' O) :=
  Proofs.SSA.MixedSCBounds.emit_smul π r

theorem cas_iff {l : 𝔸} {w u : Val 𝔸} {h h' : Heap 𝔸} {B : Finset 𝔸} {b : Val 𝔸 ⊕ PUnit.{1}} :
    (strong 𝔸).ActStep ⟨.inr .cas, (l, w, u)⟩ h B b h' ↔
      B = ∅ ∧ compareSwap l w u h = some (b, h') :=
  emit_step rfl

theorem xchg_iff {l : 𝔸} {u b : Val 𝔸} {h h' : Heap 𝔸} {B : Finset 𝔸} :
    (strong 𝔸).ActStep ⟨.inr .xchg, (l, u)⟩ h B b h' ↔
      B = ∅ ∧ exchange l u h = some (b, h') :=
  emit_step rfl

theorem strong_equivariant : (strong 𝔸).Equivariant :=
  Proofs.SSA.MixedSCBounds.strong_equivariant

theorem emit_not_blocked {Y : Type} [Nominal 𝔸 Y] (r : Option Y) : emit (𝔸 := 𝔸) r ≠ some ∅ :=
  Proofs.SSA.MixedSCBounds.emit_not_blocked r

theorem strong_not_blocked (a : (Atomic.asig 𝔸).Act) (h : Heap 𝔸) :
    (strong 𝔸).step a h ≠ some ∅ :=
  Proofs.SSA.MixedSCBounds.strong_not_blocked a h

end Silmaril.SSA.MixedSCBounds
