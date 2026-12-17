module

import Silmaril.SSA.CASTypedContext.Thms

namespace SSA
open SepAlg RAV CASChoice CASContinuation CASChoiceTyping CASTypedContext
open Designated.Ref (CAx CAssn)
open scoped ProdAlg

-- Require the initial obligation at the hole. No syntactic position premise.
example {σ : RAV.Atomic.sig.Ty} {C : Context (standard ℕ) (.arr (.base .val)) (.arr σ)}
    {Ax : CAx (standard ℕ).threads} {Q : CAssn (standard ℕ).threads [σ]}
    {G : CAssn (standard ℕ).threads []} {φ ψ : Fx} {V : RA.View ℕ} {m : Mem ℕ}
    (h : At (standard ℕ) Ax (Designated.Ref.obsA (standard ℕ).threads [] ⊤ ∅) φ C Q ψ G)
    (init : Initial (standard ℕ) G V m) :
    projected (standard ℕ) (C.plug number) V m = projected (standard ℕ) (C.plug pick) V m :=
  (projected_iff _ h (number_der _ _ _) (pick_der _ _ _) init).mp
    (CASTypedContext.number_context h init.live (by simp) V m).observed

-- An actual child. Its parent keeps the initial obligation and may frame any memory.
example (V : RA.View ℕ) (m : Mem ℕ) :
    let P := tested ℕ
    let C := joined P (.sum .unit .unit)
    InChild P _ C ∧
    ¬ RPoolFaults (Atomic.mach ℕ) (physical P (C.plug flipCas) V) m ∧
    ¬ RPoolFaults (Atomic.mach ℕ) (physical P (C.plug (primitive P)) V) m ∧
    (observed (start P C flipCas V) m = observed (start P C (primitive P) V) m ↔
      projected P (C.plug flipCas) V m = projected P (C.plug (primitive P)) V m) := by
  intro P C
  let Ax : CAx P.threads := fun _ _ _ _ => False
  let h := joined_der P Ax (.sum .unit .unit) (Designated.Ref.obsA P.threads [] ⊤ ∅)
  have init := Initial.main P V m
  have cas := flipCas_der Ax (Designated.Ref.obsA P.threads [] 0 ∅) Fx.one
  have coin := primitive_der P Ax (Designated.Ref.obsA P.threads [] 0 ∅) Fx.one
  exact ⟨.fork, (erase_plug P h cas init).2.1, (erase_plug P h coin init).2.1,
    projected_iff P h cas coin init⟩

-- Erasing ghost instructions alone leaves the physical history discriminator intact.
example :
    let P := tested ℕ
    let C := publish ℕ
    outR (Atomic.mach ℕ) (physical P (C.plug flipCas) RA.View.zero) emp ≠
      outR (Atomic.mach ℕ) (physical P (C.plug (primitive P)) RA.View.zero) emp := by
  intro P C
  let Ax : CAx P.threads := fun _ _ _ _ => False
  let F := Designated.Ref.obsA P.threads [] ⊤ ∅
  have init := Initial.main P RA.View.zero emp
  have c := publish_der Ax F
  have cas := (erase_plug P c (flipCas_der Ax F Fx.none) init).2.2
  have coin := (erase_plug P c (primitive_der P Ax F Fx.none) init).2.2
  exact fun he => publish_ne (cas.trans (he.trans coin.symm))

end SSA
