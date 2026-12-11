module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes.Defs

public section
namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes.Proofs
open Core Elaboration Library

variable {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}
  {x : String} {T : HOL.Pointed} {t : Surface.Target}

theorem known (h : Represents x T) : head x ∈ Standard.fixed := by cases h <;> decide

theorem interpret (h : Represents x T) (p : Prepared t) :
    p.types.interpret (head x) = fun _ _ => T := by
  rw [show p.types.interpret (head x) = _ from p.retained _ (known h)]
  cases h <;> rfl

theorem represents_of_fixed (h : head x ∈ Standard.fixed) : ∃ A, Represents x A := by
  simp [Standard.fixed, head, Scalar.heads, scalarTypes, Numbers.FixedTypes.heads,
    Word.itselfHead, Word.wordHead, float32Head, float64Head, realHead, Numbers.Rational.head,
    Numeric.vectorHead, Sugar.Sets.head, Collections.mapHead, Scalar.head] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_, by constructor⟩

theorem unique (p : Prepared t) {A B : HOL.Pointed} (h : Represents x A) (k : Represents x B) :
    A = B := congrFun (congrFun ((interpret h p).symm.trans (interpret k p)) Fin.elim0) Fin.elim0

theorem denotes_iff (h : Represents x T) (p : Prepared t) (D : TypeModel) :
    Denotes D x ↔ D.interpret (head x) = fun _ _ => T := by
  constructor
  · intro all
    have eq := unique p (all 0 Fin.elim0) h
    change D.interpret (head x) Fin.elim0 (fun _ => ⟨Bool, false⟩) = T at eq
    funext ns ts
    have a : ns = Fin.elim0 := funext fun i => i.elim0
    have b : ts = fun _ => ⟨Bool, false⟩ := funext fun i => i.elim0
    rwa [a, b]
  · intro alg n δ
    change Represents x (D.interpret (head x) _ _)
    rw [alg]
    exact h

theorem prepared (p : Prepared t) (hd : w.types = p.types)
    (i : Reconstruction.Whole.Installation contract f s d pub) : law i := by
  intro h
  obtain ⟨T, ref⟩ := represents_of_fixed h.known
  change Denotes v.types _
  rw [f.types_eq, hd]
  exact (denotes_iff ref p _).mpr (interpret ref p)

private theorem name_eq (h k : Header f s d pub) : h.name = k.name := by
  simpa using h.written.symm.trans k.written

theorem meaning_iff (h : Header f s d pub) (p : Prepared t) (ref : Represents h.name.val T)
    (i : Reconstruction.Whole.Installation contract f s d pub) (N : Interpretation v.frag) :
    meaning i N ↔ (N.reduct f.hom).types.interpret (head h.name.val) = fun _ _ => T := by
  constructor
  · exact fun all => (denotes_iff ref p N.types).mp (all h)
  · intro eq k
    rw [name_eq k h]
    exact (denotes_iff ref p N.types).mpr eq

end Silmaril.Logic.Lem.Standard.Denotation.Whole.NumTypes.Proofs
