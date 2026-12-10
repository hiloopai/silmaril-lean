module

public import Silmaril.Logic.Lem.Core.Notation
public import Silmaril.Logic.Lem.Datatype.Operators.Thms
public import Silmaril.Logic.Lem.Recursion.Nominal.Thms

/-! # Linked Core rendition of Lem's polymorphic `to_num_bintree`

At Lem commit `3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`,
`tests/backends/classes2.lem` combines leaf values using a type class and
overloaded addition. Here both operations are explicit arguments.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Nominal.Count

open Core

variable (old : List TypeCtor)

abbrev header : Datatype.Header := ⟨["Classes2"], ["bintree"], 1, 0, old⟩
abbrev root : Fin 1 := 0
abbrev leaf : Fin 2 := 0
abbrev node : Fin 2 := 1

abbrev family : Datatype.Group (header old) :=
  ⟨fun _ => .variant ["Leaf", "Node"] (Fin.cases
    ⟨1, fun _ => .atom ⟨.param 0, trivial⟩⟩
    (fun _ => ⟨2, fun _ => .member root⟩))⟩

abbrev tree : Ty 1 := (header []).self Fin.elim0 root
abbrev method : Ty 1 := .arr (.param 0) .nat
abbrev add : Ty 1 := .arr .nat (.arr .nat .nat)
abbrev result : Ty 1 := .arr method (.arr add .nat)

def sig : Signature 1 1 := ⟨fun _ => tree, fun _ => result⟩

abbrev frag := (family old).fragment

variable {d : Nat} {Γ : Ctx 1 d}

/-- A datatype operation at the identity type assignment. -/
def op {c : (family old).Tag root} {a : Ty 1}
    (s : (family old).Op Fin.elim0 root c a) : Term (frag old) Γ a :=
  (s.ref Ty.param).term a.subst_id

def test : Term (frag old) Γ (.arr tree .bool) := op old (c := node) .test
def get : Term (frag old) Γ (.arr tree (.param 0)) :=
  op old (Datatype.Group.Op.get (G := family old) (i := root) (c := leaf) (0 : Fin 1))
def child (j : Fin 2) : Term (frag old) Γ (.arr tree tree) :=
  op old (Datatype.Group.Op.get (G := family old) (i := root) (c := node) j)

/-- In the node case indices two and three under the lambdas are
the right and left answers, respectively. Both receive the same
counting and addition operations. -/
def body : Body (frag old) sig (one tree) result :=
  .branch (.app (test old) (.var 0))
    (.call 0 (.app (child old 0) (.var 0))
      (.call 0 (.app (child old 1) (.var 1))
        (.ret (.lam (.lam
          (lem_app% (.var 0) [lem_app% (.var 3) [.var 1, .var 0],
            lem_app% (.var 2) [.var 1, .var 0]]))))))
    (.ret (.lam (.lam (.app (.var 1) (.app (get old) (.var 2))))))

def group : Group (frag old) sig := ⟨fun _ => .plain (body old)⟩

variable {old} {I : TypeModel} (h : (family old).Realizes I) (δ : TyEnv 1)

@[instance_reducible] def order : WellFoundedRelation (@Key I _ _ sig δ) :=
  Nominal.order h Fin.elim0 δ (fun x => ⟨root, x.2⟩)

def algebra (m : Val δ method) (plus : Nat → Nat → Nat) :
    (family old).Algebra ((header old).values I Fin.elim0 δ) (fun _ => Nat) :=
  fun _ => Fin.cases (fun xs => m (xs (0 : Fin 1)))
    (fun _ xs => plus (xs (0 : Fin 2)) (xs (1 : Fin 2)))

/-- Both source clauses with the dictionaries made explicit. The
constructor arguments are independent of the compiled tag tests. -/
def Equations (q : Val δ tree → Val δ result) : Prop :=
  (∀ xs m plus, q (h.make Fin.elim0 δ root leaf xs) m plus = m (xs (0 : Fin 1))) ∧
  (∀ xs m plus, q (h.make Fin.elim0 δ root node xs) m plus =
    plus (q (xs (0 : Fin 2)) m plus) (q (xs (1 : Fin 2)) m plus))

end Silmaril.Logic.Lem.Recursion.Nominal.Count
