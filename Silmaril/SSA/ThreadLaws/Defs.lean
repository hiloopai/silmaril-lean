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
