module

public import Silmaril.SSA.IndexedKrishnaswami.Blocks

/-! # Restrict a flat continuation to one summand using only ordinary SSA values -/

@[expose] public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect} {Γ J : Ctx S} {n : Nat}

/-- Replace the newest variable by a tag. Older variables keep their positions. -/
def AtomSubst.tag (f : Form d n) (A : Fin n → S.Ty) (i : Fin n) :
    AtomSubst d (sum.fold A :: Γ) (A i :: Γ)
  | _, .z => .tag f A i (.var .z)
  | _, .s x => .var (.s x)

def Exit.arm (f : Form d n) (A : Fin n → S.Ty) (k : Exit d S (sum.fold A :: Γ) J)
    (i : Fin n) : Exit d S (A i :: Γ) J :=
  k.subst (AtomSubst.tag f A i)

theorem AtomSubst.tag_toSubst (f : Form d n) (A : Fin n → S.Ty) (i : Fin n) :
    (tag (Γ := Γ) f A i).toSubst = Subst.wk.cons (Iter.inj A i (.var .z)) := by
  funext B x
  cases x <;> simp [tag, toSubst, Atom.expand, Ord.inj_tm, SSA.Ord.Val.tm, Subst.cons, Subst.wk]

theorem Exit.arm_rgn (f : Form d n) (A : Fin n → S.Ty)
    (k : Exit d S (sum.fold A :: Γ) J) (i : Fin n) :
    (arm f A k i).expand.rgn = k.expand.rgn.subst (Subst.wk.cons (Iter.inj A i (.var .z))) := by
  rw [arm, subst_rgn, AtomSubst.tag_toSubst]

end SSA.Indexed
