module

public import Silmaril.SSA.VariantLoop.Defs
public import Silmaril.SSA.UniformTotal.Example.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Defs

/-! An overlapping two-round loop for **Neel Krishnaswami**'s total SC
semantics. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section

namespace SSA.Pool.VariantLoop.Example
open Designated Designated.Ref Designated.SC Designated.SC.Std Nom
open scoped Pointwise ProdAlg
open TotalBounds.Example (T K Γ holding before after exactAt smul_holding)

/-- Feedback and the phase after feedback. Both arguments are name-free. -/
abbrev Phase : SSA.Std.sigD16.LTy := .prod K K
abbrev beginPhase : (model ℕ).lab Phase := Sum.inl ()
abbrev endPhase : (model ℕ).lab Phase := Sum.inr ()

/-- The second obligation already includes level zero, at a different ceiling. -/
abbrev higher := Obs.obs 2 {0}

/-- Both ceilings require the held level on return. -/
def goal (ℓ : ℕ) : PostL T K :=
  fun _ => {q | q = holding ℓ after ∨ q = holding ℓ higher}

/-- At entry, bound one suffices for the higher ceiling. Bound two
also covers the lower ceiling with an empty initial lockset. -/
def slice (ℓ n : ℕ) : PostL T Phase :=
  Sum.elim (fun _ => {q | (1 ≤ n ∧ q = holding ℓ higher) ∨ (2 ≤ n ∧ q = holding ℓ before)})
    (fun _ => goal ℓ ())

/-- One feedback and then an exit. The lower tree does no lock operations. -/
def step : (model ℕ).lab Phase → T.Tr ((model ℕ).lab (.prod K Phase)) :=
  Sum.elim (fun _ => Tree.ret (.inr endPhase)) (fun _ => Tree.ret (.inl ()))

/-- With the larger bound, release and reacquire the entire level-zero
lock on the first round. The second round simply exits. -/
def upper (ℓ n : ℕ) : (model ℕ).lab Phase → T.Tr ((model ℕ).lab (.prod K Phase)) :=
  Sum.elim (fun _ => if 2 ≤ n then releaseN ℓ (acquireN ℓ (step beginPhase)) else step beginPhase)
    (fun _ => step endPhase)

def plan (ℓ : ℕ) : Plan T K Phase ℕ := countdown (upper ℓ)

/-! ## The same loop as an SC term with a stored-value ghost -/

/-- A private name represents one. Each natural number is also
representable without any name. -/
def rank : Val ℕ → ℕ
  | .num n => n
  | .name _ => 1

theorem rank_smul (π : FinPerm ℕ) (v : Val ℕ) : rank (π • v) = rank v := by
  cases v <;> rfl

abbrev Ghost : SSA.Std.sigD16.Ty := .base .val

def less (u v : T.parts.ty Ghost) : Prop := rank u < rank v

theorem less_smul (π : FinPerm ℕ) (m n : T.parts.ty Ghost) (h : less m n) : less (π • m) (π • n) := by
  cases m <;> cases n <;> exact h

/-- The initial phase of the product record depends on the ghost. -/
def start : CAssn T (Ghost :: Γ) :=
  ⟨fun δ => slice δ.1.2 (rank δ.2) beginPhase, fun π δ q h => by
    change π • q ∈ slice (π δ.1.2) (rank (π • δ.2)) beginPhase
    rw [rank_smul]
    exact h.imp (fun u => ⟨u.1, by rw [u.2, smul_holding]⟩) (fun u => ⟨u.1, by rw [u.2, smul_holding]⟩)⟩

def finish : LTyR T.parts Γ K := .arr .unit ((exactAt after).or (exactAt higher)).wk Fx.one

def entry : LTyR T.parts (Ghost :: Γ) Phase := .prod (.arr .unit start.wk Fx.one) finish.wk

def bodyPost := LTyR.prod finish.wk (entry.lower less less_smul)

def body : CTm T Γ (Comp.all Γ) (.prod K Phase) (.lab Phase) :=
  .pair (.snd (.snd .stoup)) (.fst .stoup)

def loop : CTm T Γ (Comp.all Γ) K (.lab Phase) := .fix .stoup body

/-- The three public indices used for recursion. The hidden domain
also includes named values and arbitrarily large numerals. -/
def indices : Set (T.parts.ty Ghost) := {v | ∃ n ≤ 2, v = .num n}

namespace Split

/-- Here both ceilings start without level zero. Require it on return
only at ceiling one. This reuses the single-lock example of UniformTotal. -/
abbrev high := Obs.obs 2 ∅
abbrev out := TotalBounds.Example.result high

/-- A common initial slice. Rank two sends both holdings to the same
feedback argument, where the record now separates them. -/
def initial : CAssn T (Ghost :: Γ) :=
  ⟨fun δ => {q | rank δ.2 = 2 ∧ q ∈ ((exactAt high).or (exactAt before)).sat δ.1},
    fun π δ q h => ⟨(rank_smul π δ.2).trans h.1, ((exactAt high).or (exactAt before)).smul_mem π δ.1 q h.2⟩⟩

def token (n : ℕ) : Obs := if n = 0 then high else before

def feedback : CAssn T (Ghost :: Γ) :=
  ⟨fun δ => (exactAt (token (rank δ.2))).sat δ.1, fun π δ q h => by
    change π • q ∈ (exactAt (token (rank (π • δ.2)))).sat (π • δ.1)
    rw [rank_smul]
    exact (exactAt _).smul_mem π δ.1 q h⟩

def entry : LTyR T.parts (Ghost :: Γ) Phase :=
  .prod (.arr .unit initial.wk Fx.one) (.arr .unit feedback.wk Fx.one)

def bodyPost := LTyR.prod out.wk (entry.lower less less_smul)

end Split
end SSA.Pool.VariantLoop.Example
