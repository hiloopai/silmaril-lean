module

public import Silmaril.SSA.BaseInsertion.Signature.Redirect
public import Silmaril.SSA.BaseRuleRepair.Records.Defs

/-!
# Testing a record equation with a name supplied from outside

New countermodel tests for Neel Krishnaswami's *ssa-v2*, base §4.11
and theory §1.9. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature.RecordTests

open Ref Nom SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}

/-- Add a parameter for the redirect target. An argument to a label is
still a separate input. No new parameter is added to the derivation. -/
def external {C : sig.CTy} (t : RTm (model N) Γ l C) : RTm (model N) (loc :: Γ) l C :=
  redirect .z t.wk

/-- The two closed-over computations differ only in how they get a pointer. -/
inductive Source
  | opaque
  | direct

/-- Release one pointer cell. Its contents determine the returned address.
If the pointer is already in the old environment, return the fresh fallback. -/
def release : Assn (model N) (loc :: loc :: loc :: Γ) :=
  ⟨fun δ => {w | ∃ a : N, w = Heap.single δ.1.2 (.name a) ∧
      δ.2 = if a ∈ supp (𝔸 := N) δ.1.1.1 then δ.1.1.2 else a}, by
    rintro π ⟨⟨⟨γ, b⟩, c⟩, y⟩ w ⟨a, rfl, hy⟩
    change y = if a ∈ supp γ then b else a at hy
    subst y
    refine ⟨π a, Heap.smul_single .., ?_⟩
    change π (if a ∈ supp γ then b else a) = if π a ∈ supp (π • γ) then π b else π a
    simp only [mem_supp_smul, FinPerm.inv_apply_self]
    split <;> rfl⟩

/-- Each source returns one location fresh for the initial environment. -/
def draw : Source → RTm (model N) Γ (.arr loc) .reg
  | .opaque => .new (.op .reserve (ptr .z) (.exhale loc release (.app .stoup (.var .z))))
  | .direct => .new (.app .stoup (.var .z))

/-- Claim a zero cell at the returned address. -/
def claim : RTm (model N) (loc :: Γ) finish .reg :=
  .inhale .unit (pointed N (ptr .z)).wk (.app .stoup .unit)

/-- Delay the claim until called. The thunk adds only a name-free binder. -/
def mark (s : Source) : RTm (model N) Γ finish (.lab finish) :=
  .lam (RTm.slet (.lam claim) (draw s)).wk

/-- Ignore every entry argument and call the single unit exit. -/
def call : (k : sig.LTy) → RTm (model N) Γ finish (.lab k)
  | .arr _ => .lam (.app .stoup .unit)
  | .prod i j => .pair (call i) (call j)
  | .top => .top

/-- Try both claims before entering a silent infinite loop. -/
def test (s : Source) : RTm (model N) Γ l (.lab k) :=
  .slet (.fix .stoup (.snd .stoup)) (.slet (mark s) (.slet (mark s) (call k)))

end SSA.BaseInsertion.Signature.RecordTests
