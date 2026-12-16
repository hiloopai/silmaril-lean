module

public import Silmaril.SSA.NonblockingPaths.Defs

/-! # Recording the history requires no additional names -/

public section

universe u

namespace SSA.NonblockingPaths.Proofs

open Nom SepAlg Machine

variable {A W : Type u} {E : Env A W} [MulAction (FinPerm A) E.Q] {G : Finset A}

theorem start_supported {q : E.Q} (h : Supports (↑G : Set A) q) :
    Supports (↑G : Set A) (show (history E).Q from (q, [])) := by
  intro π hπ
  change (π • q, []) = (q, [])
  rw [h π hπ]

variable [DecidableEq A] [NomSepAlg A W]

theorem named (h : E.Named G) : (history E).Named G where
  frame π hπ s := h.frame π hπ s.1
  move π hπ s N b t m := by
    refine ⟨h.move π hπ s.1 N b t.1 m.1, ?_⟩
    change t.2.map (Move.rename π) = s.2.map (Move.rename π) ++ [_]
    rw [m.2, List.map_append]
    rfl
  made D s N b t hD hs m := by
    have hq : Supports (↑D : Set A) s.1 := fun π hπ => congrArg Prod.fst (hs π hπ)
    have ht := h.made D s.1 N b t.1 hD hq m.1
    intro π hπ
    have old : s.2.map (Move.rename π) = s.2 :=
      congrArg Prod.snd (hs π (fun a ha => hπ a (Finset.mem_union_left N ha)))
    have fresh : N.map π.toEmbedding = N :=
      FinPerm.map_eq_of_fixes (fun a ha => hπ a (Finset.mem_union_right D ha))
    change (π • t.1, t.2.map (Move.rename π)) = (t.1, t.2)
    rw [m.2, List.map_append, List.map_singleton, old]
    simp only [Move.rename, ht π hπ, fresh]

end SSA.NonblockingPaths.Proofs
