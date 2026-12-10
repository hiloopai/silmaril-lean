module

public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Compare
public import Silmaril.Logic.Lem.Datatype.Operators.Thms

/-! # Extensional inspection of parsed constructor layouts

The kernel can compute a list of fields even when two finite indexing
functions in the dependent schema are only propositionally equal.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Source
open Core Datatype
variable {H : Header}

def fields (l : Layout H) := List.ofFn l.field

def body : Body H → (List String × List (List (Field H))) ⊕ (List String × List (Field H))
  | .variant names bs => .inl (names, List.ofFn (fields ∘ bs))
  | .record names fs => .inr (names, List.ofFn fs)

def shape (G : Datatype.Group H) := List.ofFn (body ∘ G.body)

variable {G A : Datatype.Group H} {D : TypeModel} (h : G.Realizes D)
  (e : G = A) (ν : Sizes H.lengths) (δ : TyEnv H.params)
  (i : H.Index) (c : A.Tag i)

def tag : G.Tag i := c.cast (congrArg (fun g => (g.body i).count) e.symm)

def slot (j : A.Slot i c) : G.Slot i (tag e i c) := j.cast (by cases e; rfl)

def test := h.test ν δ i (tag e i c)

def project (x : Val δ (H.self ν i)) (j : A.Slot i c) : Val δ (A.args ν i c j) :=
  cast (by cases e; rfl) (h.select ν δ i (tag e i c) x (slot e i c j))

theorem test_eq : test h e ν δ i c = (e ▸ h).test ν δ i c := by cases e; rfl

theorem project_eq : project h e ν δ i c = (e ▸ h).select ν δ i c := by cases e; rfl

/-- Keep the exact parsed scheme for kernel reduction. The empty vector of
size arguments is written as in numeric type erasure. -/
def sizes (i : Fin 0) : Nat := (([] : List (NumExpr 0)).get i).eval Fin.elim0

/-- The stock allocator starts with protected builtins and their lexical bindings. -/
abbrev old := Elaboration.scalarTypes ++ Elaboration.scalarTypes.reverse

theorem reheader {H' : Header} (e : H = H') :
    (e ▸ G : Datatype.Group H').Realizes D ↔ G.Realizes D := by cases e; rfl

structure Checked (P : Datatype.Adapter.Prepared) (H : Datatype.Header) (G : Datatype.Group H) where
  f : Datatype.Adapter.Family
  one : P.families = [f]
  hd : f.schema.header = H
  eq : (hd ▸ f.schema.group : Datatype.Group H) = G

namespace Checked
variable {P : Datatype.Adapter.Prepared} {H : Datatype.Header} {G : Datatype.Group H}
  (p : Checked P H G) {D : TypeModel}

theorem valid : p.f.schema.group.Realizes D ↔ G.Realizes D :=
  (reheader p.hd).symm.trans (iff_of_eq (congrArg (fun J => J.Realizes D) p.eq))

include p in
theorem law : G.Realizes P.types :=
  p.valid.mp (P.realizes _ (p.one.symm ▸ List.mem_singleton_self _))

theorem original (h : G.Realizes D) : (p.hd ▸ p.f.schema.group : Datatype.Group H).Realizes D :=
  p.eq.symm ▸ h

/-- The same typed symbols can be used on every model realizing the
allocated family. The plan at its own carriers is definitionally unchanged. -/
def plan (h : G.Realizes D) : Datatype.Adapter.Prepared :=
  { P with types := D, realizes := fun f m => by rw [p.one, List.mem_singleton] at m; subst f; exact p.valid.mpr h }

theorem plan_law : p.plan p.law = P := rfl

end Checked

end Silmaril.Logic.Lem.Library.Structural.Source
