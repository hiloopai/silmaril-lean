module

public import Silmaril.SSA.SSAClosure.Convert.Thms
public import Silmaril.SSA.SSAClosure.Runtime.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Denot.Thms

/-! # Source execution with lexical captures and nondeterministic effects -/

@[expose] public section

namespace SSA.Closure

variable {M : Schema} {Γ : Ctx M.sig} {R : M.T} (I : Runtime M)

abbrev Outcome (R : M.T) := I.val R ⊕ Call M I.ground

def outcomes (R : M.T) : Outcome I R ≃ I.val (.sum R (M.packet M.sites)) :=
  Equiv.sumCongr (Equiv.refl _) transfers

/-- Save the source activation restricted to the lexical free variables. -/
def Runtime.close {k : M.Kind} {E : Ctx M.sig} (i : M.Site k E) (ρ : Ren E Γ)
    (γ : I.ctx Γ) : Datum M I.ground (M.code k) :=
  .saved i (Datum.store _ (I.pack E (I.model.ren ρ γ)))

/-- One source activation. The only environment consulted for a label
literal is its creating activation. No target terms or packets are run. -/
def Body.eval : {Γ : Ctx M.sig} → Body M R Γ → I.ctx Γ → Set (Outcome I R)
  | _, .ret v, γ => {Sum.inl (I.model.interpP v.tm γ)}
  | _, .call f a, γ => {Sum.inr (resume (I.model.interpP f.tm γ) (I.model.interpP a.tm γ))}
  | _, .abort v, γ => (I.model.interpP v.tm γ).elim
  | _, .label i ρ b, γ => b.eval (γ, I.close i ρ γ)
  | _, .let_ v b, γ => b.eval (γ, I.model.interpP v.tm γ)
  | _, .pop p v b, γ => b.eval (γ, I.pureOp p (I.model.interpP v.tm γ))
  | _, .eop f v b, γ =>
    {z | ∃ y ∈ I.effectOp f (I.model.interpP v.tm γ), z ∈ b.eval (γ, y)}
  | _, .letpair v b, γ =>
    let ab := I.model.interpP v.tm γ
    b.eval ((γ, ab.1), ab.2)
  | _, .case v l r, γ =>
    Sum.elim (fun a => l.eval (γ, a)) (fun b => r.eval (γ, b)) (I.model.interpP v.tm γ)

namespace Program

variable (P : Program M Γ R)

/-- Enter the body identified by the stored code address. -/
def next : Call M I.ground → Set (Outcome I R)
  | .enter i env a => (P.block i).eval I (I.locals _ env, a)

/-- Some finite sequence of dynamic calls returns the result. -/
inductive Runs : Call M I.ground → I.val R → Prop
  | ret {c v} : Sum.inl v ∈ P.next I c → Runs c v
  | tail {c c' v} : Sum.inr c' ∈ P.next I c → Runs c' v → Runs c v

/-- Returning behaviors of a whole program, including direct return from main. -/
def results (γ : I.ctx Γ) : Set (I.val R) :=
  {v | Sum.inl v ∈ P.main.eval I γ ∨ ∃ c, Sum.inr c ∈ P.main.eval I γ ∧ P.Runs I c v}

/-- Infinite sequences of completed activations, starting at main.
An unavailable primitive result alone is not an infinite path. -/
def Infinite (γ : I.ctx Γ) : Prop :=
  ∃ c : Nat → Call M I.ground, Sum.inr (c 0) ∈ P.main.eval I γ ∧
    ∀ n, Sum.inr (c (n + 1)) ∈ P.next I (c n)

/-- Infinite dispatcher paths at the fixed ambient context of the emitted loop. -/
def InfiniteLoop (γ : I.ctx Γ) : Prop :=
  ∃ p : Nat → I.val (M.packet M.sites), Sum.inr (p 0) ∈ I.model.interp P.main.step γ ∧
    ∀ n, Sum.inr (p (n + 1)) ∈
      I.model.interp (dispatch M.sites P.block (Δ := M.packet M.sites :: Γ)) ((γ, p 0), p n)

end Program

end SSA.Closure
