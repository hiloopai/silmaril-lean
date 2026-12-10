module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Rules

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Modal0

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.Modal0
open Form Judgment

variable {c : Calculus} {k : Frame} {Γ : List Judgment} {L R : Context} {p q : Formula}

theorem infer {r ps j} (h : Step c r ps j)
    (hs : ∀ a ∈ ps, (system c).derives Γ a) : (system c).derives Γ j := by
  obtain ⟨ts, ht, e⟩ := Silmaril.Consequence.DerivationSystem.exists_trees hs
  exact ⟨.infer r j ts, .infer (e.symm ▸ h) ht, rfl⟩

theorem one {r a b} (h : Step c r [a] b) (d : (system c).derives Γ a) :
    (system c).derives Γ b := infer h (List.forall_mem_singleton.mpr d)

theorem two {r a b j} (h : Step c r [a, b] j)
    (d : (system c).derives Γ a) (e : (system c).derives Γ b) :
    (system c).derives Γ j :=
  infer h (List.forall_mem_cons.mpr ⟨d, List.forall_mem_singleton.mpr e⟩)

theorem lk₀ {r z} (h : LK0.Step ops r [] z) : (system c).derives Γ (judgment z) :=
  infer (.lk h) (by simp)

theorem lk₁ {r x z} (h : LK0.Step ops r [x] z) (d : (system c).derives Γ (judgment x)) :
    (system c).derives Γ (judgment z) :=
  one (.lk h) d

theorem lk₂ {r x y z} (h : LK0.Step ops r [x, y] z)
    (d : (system c).derives Γ (judgment x)) (e : (system c).derives Γ (judgment y)) :
    (system c).derives Γ (judgment z) :=
  two (.lk h) d e

theorem skipAll (s : Side) (L : Context) : (system c).derives Γ (.star s L []) := by
  induction L with
  | nil => exact infer (.star0 s) (by simp)
  | cons p L ih => exact one (.star2 s p L []) ih

theorem takeAll (s : Side) (L : Context) :
    (system c).derives Γ (.star s (L.map s.modal) (L.map (c.frame.take s))) := by
  induction L with
  | nil => exact skipAll s []
  | cons p L ih => exact one (.star1 s p _ _) ih

theorem boxL (h : Derives c Γ (p :: L) R) : Derives c Γ (box p :: L) R := by
  apply one (.boxL [] p L R)
  simpa [judgment] using lk₁ (.thinLS (p :: L) (c.frame.copy (box p)) [] R)
    (by simpa [judgment] using h)

theorem diaR (h : Derives c Γ L (p :: R)) : Derives c Γ L (dia p :: R) := by
  apply one (.diaR L [] p R)
  simpa [judgment] using lk₁ (.thinRS L (p :: R) (c.frame.copy (dia p)) [])
    (by simpa [judgment] using h)

theorem piBase (h : c.frame = .s43) (L R B D : Context) :
    (system c).derives Γ (.pi L [] R [] B D) :=
  infer (.s43pi0 h L R B D) (by simp)

theorem boxR (h : Derives (.regular k) Γ (L.map (k.take .left)) (p :: R.map (k.take .right))) :
    Derives (.regular k) Γ (L.map box) (box p :: R.map dia) := by
  by_cases e : k = .s43
  · subst k
    apply infer (.pi2 rfl _ [] p _ (L.map box) [] [box p] (R.map dia) (Or.inr (by simp)))
    simp only [List.forall_mem_cons]
    refine ⟨takeAll .left L, skipAll .right _, one (.star1 .left p _ _) (skipAll .left _),
      one (.star2 .right _ _ _) (takeAll .right R), ?_, by simp⟩
    exact two (.s43pi2 rfl p [] [] [] _ _) (piBase rfl ..) h
  · apply infer (Step.boxR (c := .regular k) e _ [] _ (L.map (k.take .left)) [] (R.map (k.take .right)) p)
    simp only [List.forall_mem_cons]
    exact ⟨takeAll .left L, skipAll .right [], takeAll .right R, h, by simp⟩

theorem diaL (h : Derives (.regular k) Γ (p :: L.map (k.take .left)) (R.map (k.take .right))) :
    Derives (.regular k) Γ (dia p :: L.map box) (R.map dia) := by
  by_cases e : k = .s43
  · subst k
    apply infer (.pi1 rfl [] p _ _ (L.map box) [dia p] [] (R.map dia) (Or.inr (by simp)))
    simp only [List.forall_mem_cons]
    refine ⟨one (.star2 .left _ _ _) (takeAll .left L), one (.star1 .right p _ _) (skipAll .right _),
      skipAll .left _, takeAll .right R, ?_, by simp⟩
    exact two (.s43pi1 rfl p [] [] [] _ _) (piBase rfl ..) h
  · apply infer (Step.diaL (c := .regular k) e [] _ _ [] (L.map (k.take .left)) (R.map (k.take .right)) p)
    simp only [List.forall_mem_cons]
    exact ⟨skipAll .left [], takeAll .left L, takeAll .right R, h, by simp⟩

theorem unguarded : Derives .literal [] [] [box bot] := by
  apply infer (.pi2 rfl [] [] bot [] [] [] [] [] (.inl rfl))
  simp only [List.forall_mem_cons]
  exact ⟨skipAll .left [], skipAll .right [], skipAll .left _, skipAll .right _,
    piBase rfl .., by simp⟩

theorem empty : Derives .literal [] [] [] :=
  lk₂ (.cut [] [] (box bot)) unguarded
    (one (.boxL [] bot [] []) (lk₀ (.falseL [] [box bot] [])))

theorem collapse (L R : Context) : Derives .literal [] L R := by
  simpa [judgment] using lk₁ (.thinRS (L ++ []) [] R [])
    (lk₁ (.thinLS [] L [] []) empty)

theorem reflexivity (p : Formula) : Derives c Γ [] [imp (box p) p] :=
  lk₁ (.impR [] [] _ _ []) (boxL (lk₀ (.basic [] p [] [] [])))

theorem distribution (k : Frame) (p q : Formula) :
    Derives (.regular k) Γ [] [imp (box (imp p q)) (imp (box p) (box q))] := by
  refine lk₁ (.impR [] [] _ _ []) (lk₁ (.impR [_] [] _ _ []) ?_)
  apply boxR (L := [imp p q, p]) (R := [])
  have h : Derives (.regular k) Γ [imp p q, p] [q] :=
    lk₂ (.impL [] p q [p] [q]) (lk₀ (.basic [] p [] [q] [])) (lk₀ (.basic [] q [p] [] []))
  by_cases e : k = .t
  · subst k
    exact h
  · simp only [List.map_cons, List.map_nil, Frame.take, e, ↓reduceIte, Side.modal]
    exact boxL (lk₁ (.exchLS [] [box p] [imp p q] [] [q])
      (boxL (lk₁ (.exchLS [] [imp p q] [p] [] [q]) h)))

theorem four (h : k ≠ .t) (p : Formula) : Derives (.regular k) Γ [] [imp (box p) (box (box p))] := by
  refine lk₁ (.impR [] [] _ _ []) (boxR (L := [p]) (R := []) ?_)
  simp only [List.map_cons, List.map_nil, Frame.take, h, ↓reduceIte, Side.modal]
  exact lk₀ (.basic [] _ [] [] [])

private theorem half (p q : Formula) :
    Derives (.regular .s43) Γ [] [imp (box p) q, box (imp (box q) p)] := by
  refine lk₁ (.impR [] [] _ _ [_]) (lk₁ (.thinRS [_] [] [q] [_]) ?_)
  refine boxR (L := [p]) (R := []) (lk₁ (.impR [box p] [] (box q) p []) ?_)
  exact boxL (lk₀ (.basic [] p [box q] [] []))

/-- Both right boxes are active. The two recursive π steps have different premises. -/
theorem linearity (p q : Formula) :
    Derives (.regular .s43) Γ [] [disj (box (imp (box p) q)) (box (imp (box q) p))] := by
  let a := imp (box p) q
  let b := imp (box q) p
  refine lk₁ (.disjR [] [] (box a) (box b) []) ?_
  apply infer (.pi2 rfl [] [] a [box b] [] [] [box a, box b] [] (Or.inr (by simp)))
  simp only [List.forall_mem_cons]
  refine ⟨skipAll .left [], skipAll .right [], takeAll .left [a, b], skipAll .right _, ?_, by simp⟩
  refine two (.s43pi2 rfl a [] [] [box b] [] []) ?_ (half p q)
  exact two (.s43pi2 rfl b [] [box a] [] [] []) (piBase rfl ..)
    (lk₁ (.exchRS [] [] [b] [box a] []) (half q p))

theorem literal_step {r ps j} (h : Step (.regular .s43) r ps j) : Step .literal r ps j := by
  cases h with
  | lk e => exact .lk e
  | star0 => exact .star0 _
  | star1 => exact .star1 ..
  | star2 => exact .star2 ..
  | boxL => exact .boxL ..
  | diaR => exact .diaR ..
  | boxR h | diaL h => exact (h rfl).elim
  | s43pi0 => exact .s43pi0 rfl ..
  | s43pi1 => exact .s43pi1 rfl ..
  | s43pi2 => exact .s43pi2 rfl ..
  | pi1 _ a p b r B X Y D => exact .pi1 rfl a p b r B X Y D (.inl rfl)
  | pi2 _ l a p b B X Y D => exact .pi2 rfl l a p b B X Y D (.inl rfl)

end Silmaril.Proofs.Logic.Isabelle.Logics.Modal0
