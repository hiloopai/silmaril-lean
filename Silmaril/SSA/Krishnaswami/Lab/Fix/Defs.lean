module

public import Silmaril.SSA.Krishnaswami.Lab.Derived.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Fix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_lab: three lemmas about `fix` (ssa.md §2.5)

* `LEqv.fix_dead` (Dead): a component of a fix that the other components do not use can be
  dropped.
* `LEqv.fix_bekic` (Bekić): a fix at a pair is computed one component at a time.
* `LEqv.fix_dinat` (Dinat): dinaturality of fix, which λ_lab does not take as an axiom.

They are derived from `fix_beta`, `fix_nat`, `fix_diag` and `fix_unif`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm

/-- `fst t = a` when `t = ⟨a, b⟩`. -/
theorem LEqv.fst_of_pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t : Lbl S Γ L (.prod M₁ M₂)}
    {a : Lbl S Γ L M₁} {b : Lbl S Γ L M₂} (h : LEqv t (pair a b)) : LEqv (fst t) a :=
  (LEqv.fst_congr h).trans (LEqv.fst_pair _ _)

/-- `snd t = b` when `t = ⟨a, b⟩`. -/
theorem LEqv.snd_of_pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t : Lbl S Γ L (.prod M₁ M₂)}
    {a : Lbl S Γ L M₁} {b : Lbl S Γ L M₂} (h : LEqv t (pair a b)) : LEqv (snd t) b :=
  (LEqv.snd_congr h).trans (LEqv.snd_pair _ _)

/-- Close a goal `LEqv a b` where `b` is `a` with some `&`-β redexes contracted, possibly under
stoup substitutions into the same term. -/
syntax "lab_beta" : tactic

macro_rules
  | `(tactic| lab_beta) => `(tactic| first
    | exact LEqv.refl _
    | (apply LEqv.pair_congr <;> lab_beta)
    | (apply LEqv.fst_congr; lab_beta)
    | (apply LEqv.snd_congr; lab_beta)
    | (apply LEqv.fst_of_pair; lab_beta)
    | (apply LEqv.snd_of_pair; lab_beta)
    | (apply LEqv.ssubst_right; lab_beta))

namespace LTm

variable {Γ : Ctx S} {L L' M N : S.LTy}

/-- `ρ`: the re-bracketing of a stoup `k : L' & (M & N)` to `(L' & M) & N`. -/
abbrev assocL : Lbl S Γ (.prod L' (.prod M N)) (.prod (.prod L' M) N) :=
  pair (pair (fst stoup) (fst (snd stoup))) (snd (snd stoup))

/-- `t^`: a term in stoup `k : L' & M`, used in stoup `k : L' & (M & N)`. -/
abbrev dropR (t : Lbl S Γ (.prod L' M) M) : Lbl S Γ (.prod L' (.prod M N)) M :=
  t.ssubst (pair (fst stoup) (fst (snd stoup)))

/-- `n[k₁] = fix k₁ (k. u)` of (Bekić). -/
abbrev bekicN (u : Lbl S Γ (.prod (.prod L' M) N) N) : Lbl S Γ (.prod L' M) N :=
  fix stoup u

/-- `m = fix s (k₁. t[⟨k₁, n[k₁]⟩ / k])` of (Bekić). -/
abbrev bekicM (s : Lbl S Γ L L') (t : Lbl S Γ (.prod (.prod L' M) N) M)
    (u : Lbl S Γ (.prod (.prod L' M) N) N) : Lbl S Γ L M :=
  fix s (t.ssubst (pair stoup (bekicN u)))

end LTm

namespace LEqv

variable {Γ : Ctx S} {L L' M N : S.LTy}

/-- (Dead), ssa.md §2.5: `fst (fix s (k. ⟨t^, u⟩)) = fix s (k. t)`. -/
theorem fix_dead (s : Lbl S Γ L L') (t : Lbl S Γ (.prod L' M) M)
    (u : Lbl S Γ (.prod L' (.prod M N)) N) :
    LEqv (fst (fix s (pair (dropR t) u))) (fix s t) :=
  (LEqv.fix_unif s (fst stoup) t (pair (dropR t) u) (.fst .stoup)
    (LEqv.fst_pair _ _).symm).symm

end LEqv

end SSA
