module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Publication

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Proofs
open Core Elaboration
variable {H : Header} {G : Group H} {U : Profiles} {C : Description U}
  (L : Labels G C)

private theorem published {k y} {fs : List Key} (mem : k ∈ fs) (eq : L.family? k = some y) :
    (Adapter.publishKeys fs L.family?).lookup k = some y := by
  induction fs with
  | nil => cases mem
  | cons a xs ih =>
    by_cases e : k = a
    · subst a; simp [Adapter.publishKeys, eq]
    · have rest := ih ((List.mem_cons.mp mem).resolve_left e)
      unfold Adapter.publishKeys at *
      cases hx : L.family? a <;> simp [hx, List.lookup_cons, show (k == a) = false by simp [e], rest]

variable [Labels.Carriers C] [Labels.View C]

theorem exports (ks fs : List Key) (w : World) (fresh : ∀ k ∈ ks, (w.lookup k).isNone)
    (free : ∀ k ∈ fs, (w.familyAt k).isNone) (h : L.Realizes w.types) (i : H.Index) (c : G.Tag i)
    (x : String) (name : (G.body i).constructorName c = some x)
    (ok : Adapter.Presents (if (U.head H i).numArity = 0 then ks else fs) G i c) :
    L.Published (w.install (L.primitives ks fs w fresh h)).frame h i c x := by
  let _ := w.types
  let k := H.modulePath ++ [x]
  refine ⟨⟨(L.keyed k).comp Hom.right, rfl⟩, ?_⟩
  by_cases z : (U.head H i).numArity = 0
  · rw [ite_eq_left z] at ok ⊢
    simp only [Adapter.Presents, name] at ok
    simp only [World.frame, World.install, World.batch, Labels.primitives, Labels.names, ok.1, ok.2, ↓reduceIte]
    rfl
  · rw [ite_eq_right z] at ok ⊢
    simp only [Adapter.Presents, name] at ok
    have eq : L.family? k = some ((L.ctorFamily i c).map (L.keyed k)) := by simp [Labels.family?, k, ok.2]
    exact World.install_family (L.primitives ks fs w fresh h) (Option.isNone_iff_eq_none.mp (free k ok.1)) (published L ok.1 eq)

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Proofs
