module

public import Silmaril.SSA.SeparationComparison.Havoc.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
import Silmaril.Proofs.SSA.SeparationComparison.Standard

/-! New proofs of the heap exchanges in Neel Krishnaswami's *ssa-v2*,
parallel §7.6 and concurrent (A5). See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison
open Nom SepAlg Machine SSA.Std

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {Q : Fam A ((model A).ty .unit) (Heap A)} {h p r : Heap A} {n : Finset A}

/-- Every standard action other than free releases no room. -/
theorem std_noRelease (a : (asig A).Act) (hn : a.kind ≠ SEOp.free) :
    NoRelease (model A).Mt ⟨.inl a.kind, a.arg⟩ :=
  Proofs.std_noRelease a hn

/-- The allocation case needs only the same name and separation premises as read and write. -/
theorem std_commute_havoc (a : (asig A).Act) (hn : a.kind ≠ SEOp.free)
    {k : (asig A).R a → (model A).T X}
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hh : supp h ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (hd : Q.Determinate) (j : Join r p h) (hp : p ∈ Q.sat PUnit.unit)
    (ok : (mach A).step a r ≠ none) :
    (model A).Mt.AgreeNom n
      (((model A).havocT Q).bind fun _ => ((model A).act a.kind a.arg).bind k)
      (((model A).act a.kind a.arg).bind fun x => ((model A).havocT Q).bind fun _ => k x) h :=
  Proofs.std_commute_havoc a hn ha hq hh hk hd j hp ok

/-- A later havoc absorbs the earlier one, also for free. -/
theorem std_havoc_past (a : (asig A).Act) {k : (asig A).R a → (model A).T X}
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hh : supp h ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (hd : Q.Determinate) (j : Join r p h) (hp : p ∈ Q.sat PUnit.unit)
    (ok : (mach A).step a r ≠ none) :
    (model A).Mt.AgreeNom n
      (((model A).havocT Q).bind fun _ => ((model A).act a.kind a.arg).bind fun x =>
        ((model A).havocT Q).bind fun _ => k x)
      (((model A).act a.kind a.arg).bind fun x => ((model A).havocT Q).bind fun _ => k x) h :=
  Proofs.std_havoc_past a ha hq hh hk hd j hp ok

/-- The allocated address is returned. The havoc can change the contents of the old cell. -/
theorem alloc_cross_havoc (l : A) (v old : Val A) (hl : h.val l = some old) :
    (model A).Mt.AgreeNom (insert l (supp v ∪ supp h))
      (((model A).havocT (ptAnyF l)).bind fun _ => allocT v)
      ((allocT v).bind fun x => ((model A).havocT (ptAnyF l)).bind fun _ => Tree.ret x) h :=
  Proofs.alloc_cross_havoc l v old hl

end SSA.SeparationComparison
