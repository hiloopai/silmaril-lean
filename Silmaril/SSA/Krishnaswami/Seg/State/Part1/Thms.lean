module

public import Silmaril.SSA.Krishnaswami.Seg.State.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.State.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/State.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a s e u v

namespace SSA.Seg

open Nom

variable {S : Type s} {E : Type e}

namespace StObs

variable {lab : E → S → Prop} {X Y Z : Type u}

theorem body_round {f : X → StObs lab (Y ⊕ X)} {m : Mark} {x x' : X} {p p' : S} :
    (m, Sum.inr (x', p')) ∈ (body f (x, p)).ex ↔ (m, (Sum.inr x', p')) ∈ ((f x).run p).ex :=
  proof_body_round

theorem body_exit {f : X → StObs lab (Y ⊕ X)} {m : Mark} {x : X} {y : Y} {p p' : S} :
    (m, Sum.inl (y, p')) ∈ (body f (x, p)).ex ↔ (m, (Sum.inl y, p')) ∈ ((f x).run p).ex :=
  proof_body_exit

/-- Rounds with no move keep the dead ends of the position. -/
theorem reach_kept {f : X → StObs lab (Y ⊕ X)} {m : Mark} {z z' : X × S}
    (h : Obs.Reach (body f) m z z') (hm : m.moved = false) (d : E) (hl : lab d z.2) :
    lab d z'.2 :=
  proof_reach_kept h hm d hl

/-- Iteration. -/
def dagger (f : X → StObs lab (Y ⊕ X)) (x : X) : StObs lab Y where
  run p := Obs.dagger (labS lab) (body f) (x, p)
  kept p m y p' h hm d hl := by
    obtain ⟨m₁, ⟨x₁, p₁⟩, m₂, hr, he, rfl⟩ := Obs.mem_dagger_ex.1 h
    have hm' : m₁.moved = false ∧ m₂.moved = false := by simpa using hm
    exact (f x₁).kept p₁ m₂ _ p' (body_exit.1 he) hm'.2 d (reach_kept hr hm'.1 d hl)

/-! ## The laws -/

theorem ret_bind (x : X) (f : X → StObs lab Y) : bind (ret x) f = f x :=
  ext_run fun _ => Obs.ret_bind _ _

theorem bind_ret (s : StObs lab X) : bind s ret = s :=
  ext_run fun p => Obs.bind_ret (s.run p)

theorem bind_assoc (s : StObs lab X) (f : X → StObs lab Y) (g : Y → StObs lab Z) :
    bind (bind s f) g = bind s fun x => bind (f x) g :=
  ext_run fun _ => Obs.bind_assoc _ _ _

theorem Le.antisymm {s s' : StObs lab X} (h : Le s s') (h' : Le s' s) : s = s' :=
  ext_run fun p => Obs.Le.antisymm (h p) (h' p)

/-- Sequencing is monotone. -/
theorem bind_mono {s s' : StObs lab X} {f g : X → StObs lab Y} (h : Le s s')
    (h' : ∀ x, Le (f x) (g x)) : Le (bind s f) (bind s' g) :=
  fun p => Obs.bind_mono (h p) fun xp => h' xp.1 xp.2

/-- Iteration is monotone. -/
theorem dagger_mono {f g : X → StObs lab (Y ⊕ X)} (h : ∀ x, Le (f x) (g x)) (x : X) :
    Le (dagger f x) (dagger g x) :=
  fun p => Obs.dagger_mono _ (fun xp => Obs.map_mono distr (h xp.1 xp.2)) (x, p)

end StObs

end SSA.Seg
