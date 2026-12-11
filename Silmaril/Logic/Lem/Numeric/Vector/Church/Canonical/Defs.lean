module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Syntax
public import Silmaril.Logic.Lem.Core.Library.Defs

/-! # Canonical inputs and outputs for selector-encoded Lem types -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church

open Core (Term Ctx Fragment Hom)
variable {n d : Nat} {G : Fragment} {Γ : Ctx n d}

abbrev endo (a : Core.Ty n) := a.arr a

/-- Rebuild every coordinate after transforming it. At width zero
this ignores the input and produces the unique empty encoding. -/
def mapVector (a : Core.Ty n) (w : Nat) : Term pure Γ (.arr (endo a) (endo (code a w))) :=
  .lam (.lam (literal a w fun i => .app (.var 1) (.app (.var 0) (project a w i))))

def normalizeNamed (c : Core.TypeCtor) (ws : Fin c.numArity → Nat) (ts : Fin c.arity → Core.Ty n)
    (args : ∀ i, Term G Γ (endo (ts i))) : Term G Γ (endo (named c ws ts)) :=
  if h : vectorHead = c then by
    subst c
    exact .app ((mapVector (ts 0) (ws 0)).map fromPure) (args 0)
  else .lam (.var 0)

variable {F : Fragment} (D : Hom Core.Data.fragment G) (L : Hom Core.Lists.fragment G)

/-- Generate an endomorphism of the translated carrier. A function
normalizes its input before application and its output afterwards. -/
def normalize : (a : Core.Ty n) → {d : Nat} → {Γ : Ctx n d} → Term G Γ (endo (translate a))
  | .param _, _, _ | .nat, _, _ | .bool, _, _ => .lam (.var 0)
  | .arr a b, _, _ => .lam (.lam (.app (normalize b) (.app (.var 1) (.app (normalize a) (.var 0)))))
  | .prod a b, _, _ =>
      let x := translate a
      let y := translate b
      .lam (.app (.app ((Core.Data.pair x y).map D) (.app (normalize a) (.app ((Core.Data.fst x y).map D) (.var 0))))
        (.app (normalize b) (.app ((Core.Data.snd x y).map D) (.var 0))))
  | .list a, _, _ =>
      let x := translate a
      .app (.app ((Core.Lists.foldr x (.list x)).map L)
        (.lam (.lam (.app (.app ((Core.Lists.cons x).map L) (.app (normalize a) (.var 1))) (.var 0)))))
        ((Core.Lists.nil x).map L)
  | .named c ws ts, _, _ => normalizeNamed c ws (fun i => translate (ts i)) fun i => normalize (ts i)

/-- Quantify over the full target carrier. The body sees only the
canonical representative of each target input. -/
def Inline.canonical (p : Core.Sentence F) (impl : Inline.On G (Lem.ToHOL.refs p.body)) : Core.Sentence G :=
  let Δ := fun i => translate (p.ctx i)
  let body := Inline.onTerm (Δ := Δ) (fun _ => rfl) p.body impl
  let pred := Classes.abstractArgs Δ (Indreln.Binders.rename (Indreln.Binders.inner Δ Δ) body)
  ⟨p.params, p.depth, Δ, pred.apps (fun i => .app (normalize D L (p.ctx i)) (.var i))⟩

def readEnv {T U : Core.TypeModel} (p : Core.Sentence F)
    (h : ∀ δ i, (relation T U δ (p.ctx i)).readable) (δ : Core.TyEnv p.params)
    (σ : @Core.Env _ _ U δ (fun i => translate (p.ctx i))) : @Core.Env _ _ (types T) δ p.ctx :=
  fun i => ((relation T U δ (p.ctx i)).back (h δ i)).read (σ i)

end Silmaril.Logic.Lem.Numeric.Vector.Church
