module

public import Silmaril.SSA.IndexedKrishnaswami.Structure
public import Silmaril.SSA.Krishnaswami.Iter.SemSubst.Thms

/-! # Ordered tuples in Neel Krishnaswami's indexed Elgot Freyd semantics -/

@[expose] public section

namespace SSA.Indexed.Iter

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe w v u
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {K : IndexedElgotFreyd.{w} V} {S : Sig} (I : Interp S K)

/-- Bind the head before the tail. The tail sees the original context.
The final pure map pairs their results. No commutativity of effects is assumed. -/
def sequence {X : V} : {n : Nat} → (A : Fin n → S.Ty) →
    (∀ i, K.Hom X (I.ty (A i))) → K.Hom X (I.ty (product.fold A))
  | 0, _, _ => K.pure (toUnit _)
  | 1, _, x => x 0
  | _ + 2, A, x =>
    K.bind (x 0) (K.bind (K.reidx (fst _ _) (sequence (fun i => A i.succ) (fun i => x i.succ)))
      (K.pure (lift (fst _ _ ≫ snd _ _) (snd _ _))))

variable {Γ : Ctx S} {ε : Eff}

theorem interp_tuple : ∀ {n} (A : Fin n → S.Ty) (x : ∀ i, Tm S ε Γ (A i)),
    I.interp (tuple A x) = sequence I A (fun i => I.interp (x i))
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | _ + 2, A, x => by
      rw [sequence, ← interp_tuple (fun i => A i.succ) (fun i => x i.succ)]
      rfl

/-- Dropping, repeating or permuting positions affects only the pure result map. -/
theorem interp_reindexAfter {m n} (A : Fin n → S.Ty) (f : Fin m → Fin n)
    (x : ∀ i, Tm S .imp Γ (A i)) :
    I.interp (reindexAfter A f x) =
      K.bind (sequence I A (fun i => I.interp (x i)))
        (K.pure (I.interpP (reindex A f (.var .z : Tm S .pure (product.fold A :: Γ) _)))) := by
  simp only [reindexAfter, Interp.interp, interp_tuple, Interp.interp_up]

end SSA.Indexed.Iter
