module

public import Silmaril.SSA.KrishnaswamiProtocols.Dom.ContStrong.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Dom/ContStrong.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace ContMonad

variable (M : ContMonad.{u}) {Δ X X' Y Z : Type u}

theorem proof_dg_nat (f : X → M.T (Y ⊕ X)) (g : Y → M.T Z) (x : X) :
    M.bind (M.dg f x) g =
      M.dg (fun x => M.bind (f x)
        (Sum.elim (fun y => M.bind (g y) fun z => M.ret (Sum.inl z))
          fun x' => M.ret (Sum.inr x'))) x := by
  have h := congrFun (M.iter_bind (Δ := PUnit.{u + 1}) (fun p => f p.2) (fun q => g q.2))
    (PUnit.unit, x)
  refine h.trans ?_
  show M.iter _ _ = M.iter _ _
  congr 1

theorem proof_dg_unif (f : X → M.T (Y ⊕ X)) (g : X' → M.T (Y ⊕ X')) (h : X → X')
    (hyp : ∀ x, M.bind (f x) (Sum.elim (fun y => M.ret (Sum.inl y))
      fun x' => M.ret (Sum.inr (h x'))) = g (h x)) (x : X) :
    M.dg f x = M.dg g (h x) := by
  refine congrFun (M.iter_unif (Δ := PUnit.{u + 1}) (fun p => h p.2) (fun p => f p.2)
    (fun p => g p.2) ?_) (PUnit.unit, x)
  funext p
  refine Eq.trans ?_ (hyp p.2)
  show M.bind (f p.2) _ = M.bind (f p.2) _
  congr 1

theorem proof_dg_str (f : X → M.T (Y ⊕ X)) (d : Δ) (x : X) :
    M.bind (M.dg f x) (fun y => M.ret (d, y)) =
      M.dg (fun q : Δ × X => M.bind (f q.2)
        (Sum.elim (fun y => M.ret (Sum.inl (q.1, y))) fun x' => M.ret (Sum.inr (q.1, x'))))
        (d, x) := by
  rw [M.proof_dg_nat]
  refine M.proof_dg_unif _ _ (fun x => (d, x)) (fun x => ?_) x
  rw [M.bind_assoc]
  show _ = M.bind (f x) _
  congr 1
  funext z
  cases z with
  | inl y => simp [M.ret_bind]
  | inr x' => simp [M.ret_bind]

@[expose]
def proof_toMonad : Monad (Type u) where
  obj X := M.T X
  map f := ↾fun t => M.bind t fun x => M.ret (f x)
  map_id X := by
    refine TypeModel.hom_ext' fun t => ?_
    exact M.bind_ret t
  map_comp f g := by
    refine TypeModel.hom_ext' fun t => ?_
    change M.bind t (fun x => M.ret (g (f x))) =
      M.bind (M.bind t fun x => M.ret (f x)) fun y => M.ret (g y)
    simp only [M.bind_assoc, M.ret_bind]
  η :=
    { app X := ↾fun x => M.ret x
      naturality := by
        intro X Y f
        refine TypeModel.hom_ext' fun x => ?_
        change M.ret (f x) = M.bind (M.ret x) fun x => M.ret (f x)
        rw [M.ret_bind] }
  μ :=
    { app X := ↾fun tt => M.bind tt fun t => t
      naturality := by
        intro X Y f
        refine TypeModel.hom_ext' fun tt => ?_
        change M.bind (M.bind tt fun t => M.ret (M.bind t fun x => M.ret (f x))) (fun t => t) =
          M.bind (M.bind tt fun t => t) fun x => M.ret (f x)
        simp only [M.bind_assoc, M.ret_bind] }
  assoc X := by
    refine TypeModel.hom_ext' fun ttt => ?_
    change M.bind (M.bind ttt fun tt => M.ret (M.bind tt fun t => t)) (fun t => t) =
      M.bind (M.bind ttt fun tt => tt) fun t => t
    simp only [M.bind_assoc, M.ret_bind]
  left_unit X := by
    refine TypeModel.hom_ext' fun t => ?_
    change M.bind (M.ret t) (fun t => t) = t
    rw [M.ret_bind]
  right_unit X := by
    refine TypeModel.hom_ext' fun t => ?_
    change M.bind (M.bind t fun x => M.ret (M.ret x)) (fun t => t) = t
    simp only [M.bind_assoc, M.ret_bind, M.bind_ret]

@[expose]
def proof_toStrongMonad : StrongMonad (Type u) where
  toMonad := M.proof_toMonad
  str Δ X := M.str Δ X
  str_naturality {Δ Δ' X X'} u f := by
    refine TypeModel.hom_ext' fun (p : Δ × M.T X) => ?_
    obtain ⟨d, t⟩ := p
    change M.bind (M.bind t fun x => M.ret (f x)) (fun x' => M.ret ((u d, x') : Δ' × X')) =
      M.bind (M.bind t fun x => M.ret ((d, x) : Δ × X))
        fun q => M.ret ((u q.1, f q.2) : Δ' × X')
    simp only [M.bind_assoc, M.ret_bind]
  str_leftUnitor X := by
    refine TypeModel.hom_ext' fun (p : PUnit × M.T X) => ?_
    obtain ⟨d, t⟩ := p
    change M.bind (M.bind t fun x => M.ret ((d, x) : PUnit × X)) (fun q => M.ret q.2) = t
    simp only [M.bind_assoc, M.ret_bind, M.bind_ret]
  str_associator A B X := by
    refine TypeModel.hom_ext' fun (p : (A × B) × M.T X) => ?_
    obtain ⟨⟨a, b⟩, t⟩ := p
    change M.bind (M.bind t fun x => M.ret (((a, b), x) : (A × B) × X))
        (fun q => M.ret ((q.1.1, q.1.2, q.2) : A × B × X)) =
      M.bind (M.bind t fun x => M.ret ((b, x) : B × X)) fun y => M.ret ((a, y) : A × B × X)
    simp only [M.bind_assoc, M.ret_bind]
  str_eta Δ X := by
    refine TypeModel.hom_ext' fun (p : Δ × X) => ?_
    obtain ⟨d, x⟩ := p
    change M.bind (M.ret x) (fun x => M.ret ((d, x) : Δ × X)) = M.ret (d, x)
    rw [M.ret_bind]
  str_mu Δ X := by
    refine TypeModel.hom_ext' fun (p : Δ × M.T (M.T X)) => ?_
    obtain ⟨d, tt⟩ := p
    change M.bind (M.bind tt fun t => t) (fun x => M.ret ((d, x) : Δ × X)) =
      M.bind (M.bind (M.bind tt fun t => M.ret ((d, t) : Δ × M.T X))
        fun q => M.ret (M.bind q.2 fun x => M.ret ((q.1, x) : Δ × X))) fun t => t
    simp only [M.bind_assoc, M.ret_bind]

theorem proof_toStrongMonad_ext_apply {X Y : Type u} (k : X ⟶ M.T Y) (t : M.T X) :
    M.proof_toStrongMonad.ext k t = M.bind t fun x => k x := by
  change M.bind (M.bind t fun x => M.ret (k x)) (fun t => t) = _
  simp only [M.bind_assoc, M.ret_bind]

open Distributive in
@[expose]
noncomputable def proof_toStrongElgotMonad : StrongElgotMonad (Type u) where
  toStrongMonad := M.proof_toStrongMonad
  dagger f := ↾M.dg fun x => f x
  fixpoint {X Y} f := by
    refine TypeModel.hom_ext' fun x => ?_
    refine (M.dg_fix (fun x => f x) x).trans ?_
    refine Eq.trans ?_ (M.proof_toStrongMonad_ext_apply _ (f x)).symm
    congr 1
  naturality {X Y Z} f g := by
    refine TypeModel.hom_ext' fun x => ?_
    refine (M.proof_toStrongMonad_ext_apply g _).trans ?_
    refine (M.proof_dg_nat (fun x => f x) (fun y => g y) x).trans ?_
    show M.dg _ x = M.dg _ x
    congr 1
    funext x
    refine Eq.trans ?_ (M.proof_toStrongMonad_ext_apply _ (f x)).symm
    congr 1
  codiagonal {X Y} f := by
    refine TypeModel.hom_ext' fun x => ?_
    refine Eq.trans ?_ (M.dg_codiag (fun x => f x) x).symm
    show M.dg _ x = M.dg _ x
    congr 1
  uniformity {X Y Z} f g h hyp := by
    refine TypeModel.hom_ext' fun x => ?_
    refine M.proof_dg_unif (fun x => f x) (fun z => g z) (fun x => h x) (fun x => ?_) x
    refine Eq.trans ?_ (congrArg (fun k : X ⟶ M.T (Y ⊕ Z) => k x) hyp)
    show M.bind (f x) _ = M.bind (f x) _
    congr 1
    funext z
    cases z <;> rfl
  strength Δ {X Y} f := by
    refine TypeModel.hom_ext' fun (p : Δ × X) => ?_
    obtain ⟨d, x⟩ := p
    refine (M.proof_dg_str (fun x => f x) d x).trans ?_
    show M.dg _ (d, x) = M.dg _ (d, x)
    congr 1
    funext q
    refine Eq.trans ?_ (M.bind_assoc (f q.2) (fun z => M.ret ((q.1, z) : Δ × (Y ⊕ X)))
      (fun z => M.ret (distl Δ Y X z))).symm
    refine congrArg (M.bind (f q.2)) (funext fun z => ?_)
    refine Eq.trans ?_ (M.ret_bind _ _).symm
    cases z <;> rfl

end ContMonad

end SSA
