module

public import Silmaril.SSA.Krishnaswami.Lab.Fix.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lab.Fix

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Fix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm

namespace LEqv

variable {Γ : Ctx S} {L L' M N : S.LTy}

/-- (Bekić), ssa.md §2.5: `fix s (k. ⟨t[ρ/k], u[ρ/k]⟩) = ⟨m, n[⟨s, m⟩]⟩`. -/
theorem fix_bekic (s : Lbl S Γ L L') (t : Lbl S Γ (.prod (.prod L' M) N) M)
    (u : Lbl S Γ (.prod (.prod L' M) N) N) :
    LEqv (fix s (pair (t.ssubst assocL) (u.ssubst assocL)))
      (pair (bekicM s t u) (fix (pair s (bekicM s t u)) u)) :=
  proof_fix_bekic s t u

/-- The pair of equations "`M` is `t` of `N`, `N` is `u` of `M`", solved for `M` first. -/
theorem fix_dinat_aux (s : Lbl S Γ L L') (t : Lbl S Γ (.prod L' N) M)
    (u : Lbl S Γ (.prod L' M) N) :
    LEqv (fix s (pair (t.ssubst (pair (fst stoup) (snd (snd stoup))))
        (u.ssubst (pair (fst stoup) (fst (snd stoup))))))
      (pair (fix s (t.ssubst (pair (fst stoup) u)))
        (u.ssubst (pair s (fix s (t.ssubst (pair (fst stoup) u)))))) :=
  proof_fix_dinat_aux s t u

/-- (Dinat), ssa.md §2.5:
`fix s (k. u[⟨fst k, t⟩ / k]) = u[⟨s, fix s (k. t[⟨fst k, u⟩ / k])⟩ / k]`. -/
theorem fix_dinat (s : Lbl S Γ L L') (t : Lbl S Γ (.prod L' N) M) (u : Lbl S Γ (.prod L' M) N) :
    LEqv (fix s (u.ssubst (pair (fst stoup) t)))
      (u.ssubst (pair s (fix s (t.ssubst (pair (fst stoup) u))))) :=
  proof_fix_dinat s t u

end LEqv

end SSA
