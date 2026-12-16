module

public import Silmaril.SSA.RegionExchange.Thms
public import Silmaril.SSA.AssertionPowerset.HeapRules.Thms
import Silmaril.Proofs.SSA.RegionExchange.Heap.Laws

/-! # Region exchange for Neel Krishnaswami's four heap instructions -/

@[expose] public section

namespace Silmaril.SSA.RegionExchange

open _root_.SSA AssertionPowerset AssertionPowerset.HeapTheory SSA.SepAlg
variable (D : Data) [DecidableEq D.Loc] {Γ : Ctx D.sig} {L : D.sig.LTy} {A B : D.sig.Ty}

/-- Instantiate the paired schema using the existing §4.7 heap law. -/
theorem heap_primitive {f g : Kind} (h : f.independent g) : Primitive D.spec (Law D) f g :=
  Proofs.heap_primitive D h

/-- No free/alloc pair may cross. For all other pairs the separated
typings suffice for any location type with decidable equality. The existing
soundness theorem for the whole heap theory assumes infinitely many locations. -/
theorem heap_exchange {r : Reg D.sig Γ (.arr A)} {s : Reg D.sig Γ (.arr B)}
    {k : Reg D.sig (B :: A :: Γ) L} {U V : D.spec.Refine Γ .reg} {F : D.spec.Env Γ → Set D.State}
    {J : D.spec.Refine Γ (.lab (.arr A))} {K : D.spec.Refine Γ (.lab (.arr B))}
    {Q : D.spec.Refine Γ (.lab L)}
    (ind : ∀ f ∈ Spec.uses r, ∀ g ∈ Spec.uses s, Kind.independent f g)
    (dr : D.spec.Typed r U J) (ds : D.spec.Typed s V K)
    (dk : D.spec.Typed k
      (fun p _ => star (star (J p.1.1 p.1.2) (K p.1.1 p.2)) (F p.1.1)) (fun p => Q p.1.1)) :
    D.spec.Proves (Law D) false (first r s k) (second r s k)
      (fun γ x => star (star (U γ x) (V γ x)) (F γ)) Q :=
  exchange (fun f hf g hg => heap_primitive D (ind f hf g hg)) dr ds dk

end Silmaril.SSA.RegionExchange
