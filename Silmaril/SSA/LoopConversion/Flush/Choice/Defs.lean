module

public import Silmaril.SSA.LoopConversion.Flush.Defs

/-!
# Two loops distinguished by a closed completion

An example for the two directions of Neel Krishnaswami’s *ssa-v2*,
`notes/concurrent/ghost.md`, lines 237–265 and 319–320 at
`40205948d21147ae5b2b42aff969102051e0c930`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.Designated.SC.Std.Flush.Choice
open Designated.Ref SSA.Std Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section

abbrev Γ : Ctx sigD16 := [.base .loc]
abbrev ξ := Comp.all9BA Γ
abbrev V : sigD16.Ty := .base .val
abbrev arg : sigD16.LTy := .arr V
abbrev addr : Tm sigD16 .pure (V :: ξ.ctx) (.base .loc) := .var (.s .z)
abbrev rhs : Tm sigD16 .pure (V :: ξ.ctx) V := .var .z
abbrev writeParam := flush (A := ℕ) (ξ := ξ) addr rhs

-- The address is in the environment. The loop parameter is the desired value.
def numbers : CAssn (thr ℕ) (V :: Γ) :=
  ⟨fun γ => {q | ∃ i, q.1.1.val γ.1.2 = some (.num i)}, fun π γ q ⟨i, hi⟩ =>
    ⟨i, by change (π • q.1.1).val (π γ.1.2) = _; simp [hi]⟩⟩

def old : LTyR (thr ℕ).parts Γ arg := .arr V numbers Fx.none

def synced : LTyR (thr ℕ).parts Γ arg :=
  .arr V ⟨fun γ => {q | q.1.1.val γ.1.2 = some γ.2}, fun π γ q hi => by
    change (π • q.1.1).val (π γ.1.2) = some (π • γ.2)
    change q.1.1.val γ.1.2 = some γ.2 at hi
    simp [hi]⟩ Fx.none

abbrev round := CTm (thr ℕ) Γ ξ (.prod arg arg) (.lab arg)

/-- Exit or jump back with the same parameter. -/
def jump (b : Bool) : CTm (thr ℕ) (V :: Γ) ξ.c (.prod arg arg) .reg :=
  .app (if b then .fst .stoup else .snd .stoup) (.var .z)

/-- Use the nondeterministic binary choice of the standard heap. -/
def either : round := .lam (.choice (jump true) (jump false))

/-- Always feed back. -/
def back : round := .snd .stoup

scoped instance tokenAlg : SepAlg (Tok ℕ (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg

abbrev resources := Part ℕ (Heap ℕ) (thr ℕ).Fml
scoped instance partAlg : SepAlg resources := (inferInstance : NomSepAlg ℕ resources).toSepAlg

abbrev config := Pool.Cfg ℕ (model ℕ).sig (Heap ℕ) (thr ℕ).Fml (Val ℕ)
abbrev part (i : ℕ) : resources := (Heap.single 4 (.num i), emp)
abbrev observer := Pool.Env.still (Val ℕ) (emp : resources)
abbrev env : (model ℕ).env Γ := ((), 4)
abbrev names (i j : ℕ) := insert 0 (supp env ∪ supp (Val.num j : Val ℕ) ∪ supp (𝔸 := ℕ) (part i))

def start (b : CTm (thr ℕ) Γ ξ arg (.lab arg)) (i j : ℕ) : config :=
  Pool.Cfg.one .nil 0 (b.den env (.num j)) (part i) none

def finish (i j : ℕ) : config := Pool.Cfg.oneRet .nil 0 (.num j) (part i) none

end
end SSA.Designated.SC.Std.Flush.Choice
