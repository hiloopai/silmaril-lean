module

public import Silmaril.SSA.BasePreservation.Observation.Defs

/-! Rebuild the fresh exit from the exact allocation postcondition. -/

public section

namespace SSA.BasePreservation.Observation.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} (v : Tm sig .pure Γ data)

theorem post_iff (γ : (model N).env Γ) (a : N) (x : (model N).ty result) (w : Heap N) :
    w ∈ (post v).sat ((γ, a), x) ↔ x = (a, (model N).val v γ) ∧ w = Heap.single a ((model N).val v γ) := by
  change (x = (model N).val (.pair (.var .z) (v.wk (B := addr)) : Tm sig .pure (addr :: Γ) result) (γ, a) ∧
    w = Heap.single ((model N).val (.var .z : Tm sig .pure (addr :: Γ) addr) (γ, a))
      ((model N).val (v.wk (B := addr)) (γ, a))) ↔ _
  simp only [Model.val, Model.var, Tm.wk, Model.val_ren]
  rw [(model N).renEnv_wk (A := addr)]

theorem sample_total :
    Der (specs N) (HeapTypicality.effects N)
      (.reg .tot (.arr result (freshExit (post v)) .one) (sample v) .emp Fx.detNb) := by
  let Z : Assn (model N) (addr :: Γ) := Assn.emp.and Assn.fresh
  refine .subEffectReg (ε := Fx.detNb.both (Fx.one.both Fx.one)) ?_ ?_
  · refine .conseq (Der.opFresh (Sg := specs N) (𝓔 := HeapTypicality.effects N)
      (f := .alloc) (ε := Fx.one.both Fx.one) (F := .emp) v .unit rfl ?_) ?_
    · refine .conseq (Der.observe (𝓔 := HeapTypicality.effects N) (ε := Fx.one) (F := Z) v.wk ?_ ?_) ?_
      · exact fun δ => ptValF_functional δ.2
      · refine .conseq (.app .stoup (.pair (.var (.s .z)) (.var .z)) (Fx.one_le _)) ?_
        rintro ⟨⟨γ, a⟩, y⟩ w ⟨⟨p, q, hp, ⟨rfl, hf⟩, hj⟩, he⟩
        obtain rfl := join_func hj (join_emp p)
        change y = (model N).val (v.wk (B := addr)) (γ, a) at he
        change w = Heap.single a ((model N).val (v.wk (B := addr)) (γ, a)) at hp
        rw [Tm.wk, Model.val_ren, Model.renEnv_wk] at he hp
        change w ∈ (freshExit (post v)).sat (γ, (model N).val
          (.pair (.var (.s .z)) (.var .z) : Tm sig .pure (data :: addr :: Γ) result) ((γ, a), y))
        simp only [Model.val, Model.var]
        refine ⟨a, ?_, hf⟩
        change w ∈ (post v).sat ((model N).renEnv Ren.swap ((γ, (a, y)), a))
        rw [Model.renEnv_swap]
        exact (post_iff v γ a _ w).mpr ⟨by rw [he], hp⟩
      · rintro ⟨γ, a⟩ w ⟨⟨p, q, hp, hq, hj⟩, hf⟩
        refine ⟨p, q, ?_, ⟨hq, hf⟩, hj⟩
        change p = Heap.single a ((model N).val (v.wk (B := addr)) (γ, a))
        rw [Tm.wk, Model.val_ren, Model.renEnv_wk]
        exact hp
    · exact fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩
  · exact ⟨fun h => h.elim, fun _ => ⟨trivial, trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩⟩
end SSA.BasePreservation.Observation.Proofs
