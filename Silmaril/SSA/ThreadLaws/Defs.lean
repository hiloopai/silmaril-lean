module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.Krishnaswami.Std.Thr.Thms

/-!
# The fork laws of Neel Krishnaswami's *SSA v2*

New witnesses for `lean/SSA/Conc/EqPoolGoals.lean` at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.ThreadLaws.Nested

open _root_.SSA Nom
open scoped Pointwise ProdAlg

/-- Krishnaswami's standard heap and thread model with integer names. -/
noncomputable abbrev T := Std.thr ℤ

/-- All transfers have empty footprint. -/
def emptyF : Std.Fml ℤ := ⟨.emp, 0⟩

/-- The empty family at the empty type. -/
def impossible : Fam ℤ ((Std.model ℤ).ty .zero) (Heap ℤ) :=
  ⟨fun _ => ∅, ∅, fun _ _ _ => Set.smul_set_empty⟩

/-- Inhale at the empty type is safe with no outcome. -/
noncomputable def blocked : T.Tr Unit :=
  _root_.SSA.Tree.node ⟨.inl (.inr (.inhale .zero)), impossible⟩ fun _ => ⊥

/-- Unlike `forkT`, a raw fork leaves the child's returns exposed to substitution. -/
noncomputable def raw (parent child : T.Tr Unit) : T.Tr Unit :=
  _root_.SSA.Tree.node ⟨.inr .fork, (emptyF, emptyF)⟩
    (Sum.elim (fun a => Ref.joinT T a parent) fun _ => child)

/-- The nested child returns and the nested parent joins it before diverging. -/
noncomputable def nestedBody : T.Tr Unit := raw ⊥ (Tree.ret ())

/-- Fork the nested body and join it before the blocked continuation. -/
noncomputable def parallel : T.Tr Unit :=
  Ref.forkT T emptyF emptyF nestedBody fun a => Ref.joinT T a blocked

/-- Bind the same continuation into both branches of the nested body. -/
noncomputable def serial : T.Tr Unit := Tree.bind nestedBody fun _ => blocked

end Silmaril.SSA.ThreadLaws.Nested

namespace Silmaril.SSA.ThreadLaws

open _root_.SSA Nom

variable {𝔸 : Type} {S : ActSig} {Fml : Type}

/-- The main thread cannot stop. Children are sequenced with stop, so that a
continuation attached to the main thread can never capture a child's return.
Includes general iteration, which can diverge. No safety judgment is built in. -/
inductive Scoped : {Y : Type} → _root_.SSA.Tree (thrSigF 𝔸 Fml S).R Y → Prop
  | bot {Y : Type} : Scoped (⊥ : _root_.SSA.Tree (thrSigF 𝔸 Fml S).R Y)
  | ret {Y : Type} (x : Y) : Scoped (Tree.ret x)
  | node {Y : Type} {a : (thrSigF 𝔸 Fml S).Act}
      {κ : (thrSigF 𝔸 Fml S).R a → _root_.SSA.Tree (thrSigF 𝔸 Fml S).R Y} :
      a.kind ≠ .inr .fork → a.kind ≠ .inr .stop → (∀ b, Scoped (κ b)) →
      Scoped (_root_.SSA.Tree.node a κ)
  | fork {Y Z : Type} (P Q : Fml) (c : _root_.SSA.Tree (thrSigF 𝔸 Fml S).R Z)
      {r : 𝔸 → _root_.SSA.Tree (thrSigF 𝔸 Fml S).R Y} :
      (∀ a, Scoped (r a)) →
      Scoped (_root_.SSA.Tree.node ⟨.inr .fork, (P, Q)⟩
        (Sum.elim r fun _ => Tree.bind c fun _ => Tree.stopT))
  | bind {Y Z : Type} {e : _root_.SSA.Tree (thrSigF 𝔸 Fml S).R Y}
      {k : Y → _root_.SSA.Tree (thrSigF 𝔸 Fml S).R Z} :
      Scoped e → (∀ x, Scoped (k x)) → Scoped (Tree.bind e k)
  | loop {Y Z : Type} {d : Y → _root_.SSA.Tree (thrSigF 𝔸 Fml S).R (Z ⊕ Y)} :
      (∀ y, Scoped (d y)) → ∀ y, Scoped (Tree.dagger d y)

end Silmaril.SSA.ThreadLaws
