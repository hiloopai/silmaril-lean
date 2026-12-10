module

public import Silmaril.Logic.Lem.Reconstruction.Files

/-! # Compute the final symbol map and linked claim syntax directly on erased bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction
open Core Elaboration
variable {F G H : Fragment}

def Matrix.map (f : Hom F G) : Matrix F → Matrix G
  | .concrete b => .concrete (b.map f)
  | .schema ls ds e b => .schema ls ds e (b.map f)

/-- Close over the entire displayed context. A malformed Boolean body has no sentence. -/
def Matrix.sentence? : Matrix F → Option (Sentence F)
  | .concrete b => (b.check Fin.elim0 .bool).map Term.close
  | .schema _ ds _ b => (b.check ds.ctx .bool).map Term.close

abbrev Goal (F : Fragment) := Job × Matrix F

def Goal.map (f : Hom F G) (q : Goal F) : Goal G := (q.1, q.2.map f)

def goal {v} (q : Obligation v) : Goal v.frag :=
  (q.job, (eraseMatrix q.body).map q.extension.hom)

structure Projection (F G : Fragment) where
  hom : Hom F G
  goals : List (Goal G)

def Projection.comp (f : Projection F G) (g : Projection G H) : Projection F H :=
  ⟨f.hom.comp g.hom, f.goals.map (Goal.map g.hom) ++ g.goals⟩

theorem Equation.fragment {w u k ns spec e sig b} (h : Equation w u k ns spec e sig b) :
    w.frag.sum (single sig.scheme) = u.frag := by
  obtain ⟨t, ht⟩ := h.lowers.hasType.exists_term
  exact congrArg World.frag (h.next t ht)

/-- This needs only the fresh summand for an ordinary definition, the
given extension for an installer and renaming of explicit references.
It evaluates no definition and runs no type inference. -/
def Script.link {w jobs v} (s : Script w jobs v) (h : s.Typed) : Projection w.frag v.frag :=
  match s, h with
  | .done _, _ => ⟨Hom.id _, []⟩
  | .install ext rest, h => (Projection.mk ext.hom []).comp (rest.link h.2.2)
  | .defn _ _ rest, h => (Projection.mk (h.1.fragment ▸ Hom.left) []).comp (rest.link h.2)
  | .claim (k := k) (ns := ns) (kind := kind) (e := e) b rest, h =>
    let r := rest.link h.2
    ⟨r.hom, (.claim k ns kind e, b.map r.hom) :: r.goals⟩

def Chain.link {reg w fs out v t} (s : Chain reg w fs out v) (h : s.Typed t) : Projection w.frag v.frag :=
  match s, h with
  | .nil .., _ => ⟨Hom.id _, []⟩
  | .cons a tail, h => (a.script.link h.1.typed).comp (tail.link h.2)

def Batch.link {reg w t inputs} (b : Batch reg w) (h : b.Typed t inputs) : Projection w.frag b.world.frag :=
  b.chain.link h.2

end Silmaril.Logic.Lem.Reconstruction
