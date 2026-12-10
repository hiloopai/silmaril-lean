module

public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Thms
public import Silmaril.Logic.Lem.Numeric.Vector.Thms

/-! # Semantic rules for sized operations inside the standard expression checker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Core (Fragment Ctx TypeModel Model TyEnv Env Term)
open Elaboration (Premise Frame)

variable {T : TypeModel} {F : Fragment} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {a : Core.Ty ps.length}

/-- A premise records the actual source child, lexical context and elaborated term. -/
def child (e : Surface.Expr) (u : Term F Γ a) : Premise F ps := ⟨ls, Γ, e.val, a, u⟩

abbrev ClosedSize (x : Surface.Length) (v : Nat) :=
  ∃ p, Source.LengthOf [] x.val p ∧ p.eval Fin.elim0 = v

def eval {n d : Nat} {G : Ctx n d} {b : Core.Ty n} (M : @Model (Vector.types T) F)
    (t : Term F G b) (δ : TyEnv n) (ρ : @Env _ _ (Vector.types T) δ G) :=
  letI := Vector.types T
  t.eval M δ ρ

/-- The parent is specified by observations at every environment. These rules
do not depend on how the primitive or the child terms were obtained. -/
inductive Step (M : @Model (Vector.types T) F) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) :
    Surface.ExprNode → {a : Core.Ty ps.length} → Term F Γ a → List (Premise F ps) → Prop where
  | bit {b} {t : Term F Γ Vector.bit} :
      (∀ δ ρ, eval M t δ ρ = b) → Step M ps ls Γ (.lit (.bit b)) t []
  | literal {xs : List Surface.Expr} {a} (us : Fin xs.length → Term F Γ a)
      {t : Term F Γ (Vector.vec a xs.length)} :
      (∀ δ ρ i, eval M t δ ρ i = eval M (us i) δ ρ) →
      Step M ps ls Γ (.vector xs) t (List.ofFn fun i => child (ls := ls) (xs.get i) (us i))
  | index {x first a w} (u : Term F Γ (Vector.vec a w)) (i : Fin w)
      {t : Term F Γ a} : ClosedSize first i.val →
      (∀ δ ρ, eval M t δ ρ = eval M u δ ρ i) →
      Step M ps ls Γ (.access x first none) t [child (ls := ls) x u]
  | slice {x first last a w lo hi} (u : Term F Γ (Vector.vec a w))
      {t : Term F Γ (Vector.vec a (hi-lo))} (ordered : lo ≤ hi) (fits : hi ≤ w) :
      ClosedSize first lo → ClosedSize last hi →
      (∀ δ ρ (j : Fin (hi-lo)), eval M t δ ρ j = eval M u δ ρ (⟨lo+j.val, by omega⟩ : Fin w)) →
      Step M ps ls Γ (.access x first (some last)) t [child (ls := ls) x u]

def vectorStep (T : TypeModel) (w : Frame) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode) (a : Core.Ty ps.length)
    (t : Term w.frag Γ a) (cs : List (Premise w.frag ps)) : Prop :=
  ∃ h : w.types = Vector.types T, Step (w.runtimeAt h) ps ls Γ e t cs

end Silmaril.Logic.Lem.Numeric.Adapter
