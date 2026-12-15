module

public import Silmaril.SSA.Krishnaswami.Seg.State.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/State.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a s e u v

namespace SSA.Seg

open Nom

variable {S : Type s} {E : Type e}

namespace StObs

variable {lab : E → S → Prop} {X Y Z : Type u}

theorem proof_dagger_fix (f : X → StObs lab (Y ⊕ X)) (x : X) :
    dagger f x = bind (f x) (Sum.elim ret (dagger f)) := by
  refine ext_run fun p => ?_
  show Obs.dagger (labS lab) (body f) (x, p) = _
  rw [Obs.dagger_fix]
  show Obs.bind (Obs.map distr ((f x).run p)) _ = _
  rw [Obs.bind_map]
  show _ = Obs.bind ((f x).run p) _
  congr 1
  funext ⟨e, p'⟩
  cases e <;> rfl

theorem proof_dagger_nat (f : X → StObs lab (Y ⊕ X)) (g : Y → StObs lab Z) (x : X) :
    bind (dagger f x) g =
      dagger (fun x => bind (f x)
        (Sum.elim (fun y => bind (g y) fun z => ret (Sum.inl z)) fun x' => ret (Sum.inr x'))) x := by
  refine ext_run fun p => ?_
  show Obs.bind (Obs.dagger (labS lab) (body f) (x, p)) (fun yp => (g yp.1).run yp.2) =
    Obs.dagger (labS lab) (body _) (x, p)
  rw [Obs.dagger_nat]
  congr 1
  funext ⟨x, p⟩
  show Obs.bind (Obs.map distr ((f x).run p)) _ = Obs.map distr (Obs.bind ((f x).run p) _)
  rw [Obs.bind_map, Obs.map_bind]
  congr 1
  funext ⟨e, p'⟩
  cases e with
  | inl y =>
    show Obs.bind ((g y).run p') (fun y' => Obs.ret (Sum.inl y')) =
      Obs.map distr (Obs.bind ((g y).run p') fun zp => Obs.ret (Sum.inl zp.1, zp.2))
    rw [Obs.map_bind]
    congr 1
    funext ⟨z, p''⟩
    rw [Obs.map_ret]
    rfl
  | inr x' =>
    show Obs.ret (Sum.inr (x', p')) = Obs.map distr (Obs.ret (Sum.inr x', p'))
    rw [Obs.map_ret]
    rfl

theorem proof_dagger_codiag (f : X → StObs lab ((Y ⊕ X) ⊕ X)) (x : X) :
    dagger (dagger f) x =
      dagger (fun x => bind (f x) (Sum.elim ret fun x' => ret (Sum.inr x'))) x := by
  refine ext_run fun p => ?_
  show Obs.dagger (labS lab) (body (dagger f)) (x, p) = Obs.dagger (labS lab) (body _) (x, p)
  have h1 : body (dagger f) = Obs.dagger (labS lab) (body2 f) := by
    funext ⟨x, p⟩
    show Obs.map distr (Obs.dagger (labS lab) (body f) (x, p)) = _
    rw [Obs.dagger_map]
    congr 1
    funext ⟨x, p⟩
    show Obs.map _ (Obs.map distr ((f x).run p)) = _
    rw [Obs.map_map]
    rfl
  have hf : ∀ (z : X × S) (m : Mark) (z' : X × S), (m, Sum.inr z') ∈ (body2 f z).ex →
      m.moved = false → ∀ d, labS lab d z → labS lab d z' := by
    rintro ⟨x, p⟩ m ⟨x', p'⟩ ⟨⟨e, q⟩, he, h2⟩ hm d hl
    rcases e with (y | x'') | x''
    · exact absurd h2 (by simp [distr])
    · exact absurd h2 (by simp [distr])
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h2)
      exact (f x).kept p m _ _ he hm d hl
  rw [h1, Obs.dagger_codiag _ _ hf]
  congr 1
  funext ⟨x, p⟩
  rw [Obs.mergeBody_eq]
  show Obs.map _ (Obs.map _ ((f x).run p)) = Obs.map distr (Obs.bind ((f x).run p) _)
  rw [Obs.map_map, Obs.map_bind, ← Obs.bind_ret_eq_map]
  congr 1
  funext ⟨e, p'⟩
  rcases e with (y | x') | x'
  · show Obs.ret _ = Obs.map distr (Obs.ret (Sum.inl y, p'))
    rw [Obs.map_ret]
    rfl
  · show Obs.ret _ = Obs.map distr (Obs.ret (Sum.inr x', p'))
    rw [Obs.map_ret]
    rfl
  · show Obs.ret _ = Obs.map distr (Obs.ret (Sum.inr x', p'))
    rw [Obs.map_ret]
    rfl

theorem proof_dagger_unif (f : X → StObs lab (Y ⊕ X)) (g : Z → StObs lab (Y ⊕ Z)) (t : Z → X)
    (h : ∀ z, f (t z) =
      bind (g z) (Sum.elim (fun y => ret (Sum.inl y)) fun z' => ret (Sum.inr (t z'))))
    (z : Z) : dagger f (t z) = dagger g z := by
  refine ext_run fun p => ?_
  refine Obs.dagger_unif (labS lab) (labS lab) (body f) (body g) (fun zp => (t zp.1, zp.2))
    (fun _ _ => Iff.rfl) ?_ (z, p)
  rintro ⟨z, p⟩
  show Obs.map distr ((f (t z)).run p) = Obs.bind (Obs.map distr ((g z).run p)) _
  rw [h z, Obs.bind_map]
  show Obs.map distr (Obs.bind ((g z).run p) _) = _
  rw [Obs.map_bind]
  congr 1
  funext ⟨e, p'⟩
  cases e with
  | inl y =>
    show Obs.map distr (Obs.ret (Sum.inl y, p')) = Obs.ret _
    rw [Obs.map_ret]
    rfl
  | inr z' =>
    show Obs.map distr (Obs.ret (Sum.inr (t z'), p')) = Obs.ret _
    rw [Obs.map_ret]
    rfl

end StObs

end SSA.Seg
