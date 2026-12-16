module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Write

/-! The unrenamed block and its scoped copy perform identical effectful instructions. -/

public section

namespace SSA.Closure.Paths.Proofs

open SSA.Ord

variable {M : Schema} {I : Runtime M} {A B C E : Type}

/-- Match the whole local computation, including an invocation with no answers.
There is deliberately no rule for a jump inside a block. -/
inductive Pairs (R : A → B → Prop) : Plan I A → Plan I B → Prop where
  | done {a b} : R a b → Pairs R (.done a) (.done b)
  | ask {q k l} : (∀ y : Reply I q, Pairs R (k y) (l y)) → Pairs R (.ask q k) (.ask q l)

variable {R : A → B → Prop} {p : Plan I A} {q : Plan I B}

theorem Pairs.bind (h : Pairs R p q) {S : C → E → Prop} {k : A → Plan I C} {l : B → Plan I E}
    (f : ∀ x y, R x y → Pairs S (k x) (l y)) : Pairs S (p.bind k) (q.bind l) := by
  induction h with
  | done h => exact f _ _ h
  | ask _ ih => exact .ask ih

private theorem Pairs.mono (h : Pairs R p q) {S : A → B → Prop}
    (f : ∀ x y, R x y → S x y) : Pairs S p q := by
  induction h with
  | done h => exact .done (f _ _ h)
  | ask _ ih => exact .ask ih

variable (I) {Δ Φ T J : Ctx M.sig}

theorem block_pairs (b : Blk M.sig Δ T J) (ρ : Ren Δ Φ) (δ : I.ctx Φ) :
    Pairs (fun v u => Kept (I := I) (E := T) δ v ∧ u = I.model.ren (extLift T ρ) v)
      (Graph.locals I (b.ren (Ren.id _) ρ) δ) (Graph.locals I b (I.model.ren ρ δ)) := by
  induction b generalizing Φ with
  | end_ => exact .done ⟨fun _ _ => rfl, rfl⟩
  | let_ v b ih | pop _ v b ih =>
    erw [Blk.ren, Graph.locals, Graph.locals, Val.tm_ren, I.model.interpP_ren]
    specialize ih ρ.lift
    rw [I.model.ren_lift] at ih
    refine Pairs.mono (ih _) ?_
    exact fun _ _ h => ⟨h.1.cons, h.2⟩
  | letpair v b ih =>
    erw [Blk.ren, Graph.locals, Graph.locals, Val.tm_ren, I.model.interpP_ren]
    specialize ih ρ.lift.lift
    rw [I.model.ren_lift, I.model.ren_lift] at ih
    refine Pairs.mono (ih _) ?_
    exact fun _ _ h => ⟨h.1.cons.cons, h.2⟩
  | eop f v b ih =>
    erw [Blk.ren, Graph.locals, Graph.locals, Val.tm_ren, I.model.interpP_ren]
    apply Pairs.ask
    intro y
    specialize ih ρ.lift
    rw [I.model.ren_lift] at ih
    refine Pairs.mono (ih _) ?_
    exact fun _ _ h => ⟨h.1.cons, h.2⟩

end SSA.Closure.Paths.Proofs
