module

public import Silmaril.SSA.Krishnaswami.Ord.Strict.Thms

/-!
# Ghalayini and Krishnaswami's ANF and SSA rules in the two-effect calculus

See *The Denotational Semantics of SSA*, Figures 23–25 and equations
19, 20 and 28. The syntax and the iteration clause come from Neel
Krishnaswami's `lean/SSA/Ord/Strict.lean`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Ord.Paper

variable {S : Sig} {Γ Δ L N : Ctx S} {ε : Eff} {A : S.Ty}

def isVar : Tm S ε Γ A → Bool
  | .var _ => true
  | _ => false

/-- Figure 23. Even the arguments of pure constructors must be variables. -/
def atomic : Tm S ε Γ A → Bool
  | .var _ | .unit => true
  | .pop _ a | .eop _ a | .inl a | .inr a | .abort a => isVar a
  | .pair a b => isVar a && isVar b
  | _ => false

/-- Figure 24. The scrutinee of a binary let may be atomic. -/
def Normal {Γ L : Ctx S} : Rgn S Γ L → Prop
  | .br _ a => isVar a
  | .let_ a r | .letpair a r => atomic a ∧ Normal r
  | .case a r s => isVar a ∧ Normal r ∧ Normal s
  | .wh _ r W => Normal r ∧ ∀ ⦃A⦄ x, Normal (W (A := A) x)

/-- Figure 25 allows nested cases of terminators. Abort is a unary RHS. -/
def Terminator {Γ L : Ctx S} : Rgn S Γ L → Prop
  | .br _ a => isVar a
  | .case a r s => isVar a ∧ Terminator r ∧ Terminator s
  | _ => False

/-- Each basic block ends in a terminator with one group, possibly empty. -/
def Basic {Γ L : Ctx S} : Rgn S Γ L → Prop
  | .let_ a r | .letpair a r => atomic a ∧ Basic r
  | .wh _ t W => Terminator t ∧ ∀ ⦃A⦄ x, Basic (W (A := A) x)
  | _ => False

/-- Prioritize the atomic clause over the recursive operand clauses. -/
def prefer (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : Rgn S (A :: Δ) L)
    (fallback : Rgn S Δ L) : Rgn S Δ L :=
  if atomic a then .let_ (a.ren ρ) r else fallback

/-- Equation 20. The renaming accounts for the fresh names introduced
in the continuation. The final clause extends the paper with iteration. -/
def name : {ε : Eff} → {Γ Δ L : Ctx S} → {A : S.Ty} → Tm S ε Γ A → Ren Γ Δ →
    Rgn S (A :: Δ) L → Rgn S Δ L
  | ε, _, _, _, _, .var x, ρ, r => .let_ (.var (ε := ε) (ρ x)) r
  | ε, _, _, _, _, .unit, _, r => .let_ (.unit (ε := ε)) r
  | ε, _, _, _, _, .pop p a, ρ, r => prefer (.pop p a) ρ r <|
      name a ρ (.let_ (.pop p (.var (ε := ε) .z)) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .eop f a, ρ, r => prefer (.eop f a) ρ r <|
      name a ρ (.let_ (.eop f (.var .z)) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .let_ a b, ρ, r => name a ρ (name b ρ.lift (r.ren Ren.wk.lift))
  | ε, _, _, _, _, .pair a b, ρ, r => prefer (.pair a b) ρ r <|
      name a ρ (name b (ρ.comp Ren.wk)
        (.let_ (.pair (.var (ε := ε) (.s .z)) (.var .z)) (r.ren (Ren.wk.comp Ren.wk).lift)))
  | _, _, _, _, _, .letpair a b, ρ, r =>
      name a ρ (.letpair (.var (ε := .pure) .z)
        (name b (ρ.comp Ren.wk).lift.lift (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)))
  | ε, _, _, _, _, .inl a, ρ, r => prefer (.inl a) ρ r <|
      name a ρ (.let_ (.inl (.var (ε := ε) .z)) (r.ren Ren.wk.lift))
  | ε, _, _, _, _, .inr a, ρ, r => prefer (.inr a) ρ r <|
      name a ρ (.let_ (.inr (.var (ε := ε) .z)) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .case a b c, ρ, r =>
      name a ρ (.case (.var (ε := .pure) .z)
        (name b (ρ.comp Ren.wk).lift (r.ren (Ren.wk.comp Ren.wk).lift))
        (name c (ρ.comp Ren.wk).lift (r.ren (Ren.wk.comp Ren.wk).lift)))
  | ε, _, _, _, _, .abort a, ρ, r => prefer (.abort a) ρ r <|
      name a ρ (.let_ (.abort (.var (ε := ε) .z)) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .iter (A := A) a b, ρ, r =>
      name a ρ (.wh [A] (.br .z (.var .z)) fun _ x =>
        match x with
        | .z => name b (ρ.comp Ren.wk).lift
            (.case (.var (ε := .pure) .z)
              ((r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift).lren (Ren.appR [A]))
              (.br .z (.var .z))))

abbrev anfLet (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) L) := name a (Ren.id Γ) r

/-- Equation 19, including the traversal of every where-group. -/
def anf {Γ L : Ctx S} : Rgn S Γ L → Rgn S Γ L
  | .br ℓ a => anfLet a (.br ℓ (.var .z))
  | .let_ a r => anfLet a (anf r)
  | .letpair a r => anfLet a (.letpair (.var (ε := .pure) .z) ((anf r).ren Ren.wk.lift.lift))
  | .case a r s =>
      anfLet a (.case (.var (ε := .pure) .z) ((anf r).ren Ren.wk.lift) ((anf s).ren Ren.wk.lift))
  | .wh N r W => .wh N (anf r) fun _ x => anf (W x)

end SSA.Ord.Paper
