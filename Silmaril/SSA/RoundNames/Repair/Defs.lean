module

public import Silmaril.SSA.RoundNames.Access.Thms

/-! Value replacement in Neel Krishnaswami’s standard heap pool. -/

@[expose] public section
namespace SSA.Pool.RoundNames
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] {S : ActSig}
  {sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)}

/-- Parts differ at most in the values stored at owned heap addresses.
The entire token component, including formulas and shares, is unchanged. -/
def SameLayout (p p' : Part 𝔸 (Heap 𝔸) Fml) : Prop :=
  p'.1.dom = p.1.dom ∧ p'.2 = p.2

/-- A local repair by the side owning g. The middle step changes
only heap values. The other threads, tokens, outbox and rest stay fixed.
The last step gives back exactly the original outside part. -/
def Repair (sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)) (σ : Cfg 𝔸 S (Heap 𝔸) Fml X)
    (g : Part 𝔸 (Heap 𝔸) Fml) (a : 𝔸) (Q : Fml) (r r' : Part 𝔸 (Heap 𝔸) Fml) : Prop :=
  let held := σ.toTbl.lkIns a (Q, .held)
  let done := σ.toTbl.lkIns a (Q, .free r')
  ∃ g₁ g₂, TAct sem σ.toTbl g (.acquire a r) held g₁ ∧ Fits sem (σ.withTbl held) g₁ ∧
    SameLayout g₁ g₂ ∧ Fits sem (σ.withTbl held) g₂ ∧
    TAct sem held g₂ (.release a r') done g ∧ Fits sem (σ.withTbl done) g

end SSA.Pool.RoundNames
