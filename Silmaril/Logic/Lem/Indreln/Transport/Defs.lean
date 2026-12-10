module

public import Silmaril.Logic.Lem.Indreln.Compile.Defs

/-! # Changing the imported symbols of a linked block -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln

open Core

variable {F G : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}

def Atom.map (f : Hom F G) (a : Atom F σ Γ) : Atom G σ Γ :=
  ⟨a.rel, fun j => (a.args j).map f⟩

def Premise.map (f : Hom F G) : Premise F σ Γ → Premise G σ Γ
  | .test t => .test (t.map f)
  | .call a => .call (a.map f)
  | .both p q => .both (p.map f) (q.map f)
  | .either p q => .either (p.map f) (q.map f)

def Rule.map (f : Hom F G) (r : Rule F σ) : Rule G σ :=
  ⟨r.name, r.locals, r.premise.map f, r.head.map f⟩

def Block.map (f : Hom F G) (B : Block F σ) : Block G σ where
  names := B.names
  rules := B.rules.map (Rule.map f)
  wf := by
    simpa only [WellFormed, List.map_map, Function.comp_def, Rule.map, Atom.map] using B.wf

/-- The lifted map keeps all newly declared predicate identities. -/
def liftHom (σ : Signature n m) (f : Hom F G) :
    Hom (F.sum (declarations σ)) (G.sum (declarations σ)) :=
  fun s => Sum.map (f s) id

end Silmaril.Logic.Lem.Indreln
