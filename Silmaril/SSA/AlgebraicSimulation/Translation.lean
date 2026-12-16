module

public import Silmaril.SSA.AlgebraicSimulation.Language

@[expose] public section
namespace Silmaril.SSA.AlgebraicSimulation

variable {P Q R F G H : Symbols} {X Y W E : Type}

theorem term_id (e : Term P X Y) : e.map id = e := by
  induction e <;> simp [Term.map, *]

theorem term_comp (e : Term P X Y) (f : Rename P Q) (g : Rename Q R) :
    e.map (fun o => g (f o)) = (e.map f).map g := by
  induction e <;> simp [Term.map, *]

theorem term_eval (e : Term P X Y) (f : Rename P Q) (p : Pure Q) (x : X) :
    (e.map f).eval p x = e.eval (fun o => p (f o)) x := by
  induction e <;> simp [Term.map, Term.eval, *]

theorem code_id (c : Code P F X) : c.map id id = c := by
  induction c <;> simp [Code.map, term_id, *]

theorem code_comp (c : Code P F X) (p : Rename P Q) (q : Rename Q R)
    (f : Rename F G) (g : Rename G H) :
    c.map (fun o => q (p o)) (fun o => g (f o)) = (c.map p f).map q g := by
  induction c <;> simp [Code.map, term_comp, *]

theorem code_eval (c : Code P F X) (p : Rename P Q) (f : Rename F G)
    (v : Pure Q) (h : Ordered G W E) (w : W) :
    (c.map p f).eval v h w = c.eval (fun o => v (p o)) (fun o => h (f o)) w := by
  induction c generalizing w <;> simp [Code.map, Code.eval, term_eval, *]

theorem equation_id (e : Equation P) : e.map id = e := by
  simp [Equation.map, term_id]

theorem equation_comp (e : Equation P) (f : Rename P Q) (g : Rename Q R) :
    e.map (fun o => g (f o)) = (e.map f).map g := by
  simp [Equation.map, term_comp]

theorem equation_holds (e : Equation P) (f : Rename P Q) (p : Pure Q) :
    (e.map f).holds p ↔ e.holds (fun o => p (f o)) := by
  simp [Equation.map, Equation.holds, term_eval]

variable {S T U : Signature}

def SigMap.identity (S : Signature) : SigMap S S where
  pure := id
  ordered := id
  preserves e h := by rw [equation_id]; exact h

def SigMap.then (f : SigMap S T) (g : SigMap T U) : SigMap S U where
  pure o := g.pure (f.pure o)
  ordered o := g.ordered (f.ordered o)
  preserves e h := by rw [equation_comp]; exact g.preserves _ (f.preserves e h)

/-- Pull back both assignments. The target model proves every translated
equation, so the reduct needs no new model assumptions. -/
def reduct (f : SigMap S T) (M : Model T W E) : Model S W E where
  pure o := M.pure (f.pure o)
  ordered o := M.ordered (f.ordered o)
  lawful e h := (equation_holds e f.pure M.pure).mp (M.lawful _ (f.preserves e h))

theorem reduct_id (M : Model S W E) : reduct (.identity S) M = M := rfl

theorem reduct_comp (f : SigMap S T) (g : SigMap T U) (M : Model U W E) :
    reduct (f.then g) M = reduct f (reduct g M) := rfl

end Silmaril.SSA.AlgebraicSimulation
