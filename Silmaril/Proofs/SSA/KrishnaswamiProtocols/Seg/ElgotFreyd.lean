module

public import Silmaril.SSA.KrishnaswamiProtocols.Seg.ElgotFreyd.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/ElgotFreyd.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

universe a u v

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸)

section Plain

variable {D X Y Z : Type u} [Nominal 𝔸 D] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem proof_bind_pure_bind (m : M.T X) {t : X → Y} (ht : FsFun 𝔸 t) {l : Y → M.T Z} (hl : M.Adm l) :
    M.bind (M.bind m fun x => M.ret (t x)) l = M.bind m fun x => l (t x) := by
  rw [M.bind_assoc m (M.adm_pure ht) hl]
  congr 1
  funext x
  exact M.ret_bind _ hl

theorem proof_dagger_str {f : X → M.T (Y ⊕ X)} (hf : M.Adm f) (d : D) (x : X) :
    M.bind (M.dagger f x) (fun y => M.ret (d, y)) =
      M.dagger (fun q : D × X => M.bind (f q.2)
        (Sum.elim (fun y => M.ret (Sum.inl (q.1, y))) fun x' => M.ret (Sum.inr (q.1, x'))))
        (d, x) := by
  have hF : M.Adm (fun q : D × X => M.bind (f q.2)
      (Sum.elim (fun y => M.ret (Sum.inl (q.1, y))) fun x' => M.ret (Sum.inr (q.1, x')))) := by
    refine M.adm_bind (M.adm_comp hf FsFun.snd) ?_
    have h : FsFun 𝔸 (fun p : (D × X) × (Y ⊕ X) =>
        (Sum.elim (fun y => Sum.inl (p.1.1, y)) (fun x' => Sum.inr (p.1.1, x')) p.2 :
          (D × Y) ⊕ (D × X))) :=
      FsFun.of_equivariant (by rintro π ⟨⟨d, x⟩, y | x'⟩ <;> rfl)
    have e : (fun p : (D × X) × (Y ⊕ X) =>
        Sum.elim (fun y => M.ret (Sum.inl (p.1.1, y)))
          (fun x' => M.ret (Sum.inr (p.1.1, x'))) p.2) =
        fun p => M.ret (Sum.elim (fun y => Sum.inl (p.1.1, y))
          (fun x' => Sum.inr (p.1.1, x')) p.2 : (D × Y) ⊕ (D × X)) := by
      funext ⟨q, z⟩; cases z <;> rfl
    rw [e]
    exact M.adm_pure h
  rw [M.dagger_nat x hf (M.adm_pair d)]
  refine (M.dagger_unif (t := fun x => (d, x)) hF (M.adm_nat hf (M.adm_pair d))
    (fsFun_pair d) (fun x => ?_) x).symm
  rw [M.bind_assoc (f x) (M.adm_elim (M.adm_bind' (M.adm_pair d) (M.adm_pure FsFun.inl))
    (M.adm_pure FsFun.inr))
    (M.adm_elim (M.adm_pure FsFun.inl) (M.adm_pure (FsFun.comp FsFun.inr (fsFun_pair d))))]
  congr 1
  funext z
  cases z with
  | inl y =>
    show _ = M.bind (M.bind (M.ret (d, y)) fun z => M.ret (Sum.inl z)) _
    rw [M.ret_bind _ (M.adm_pure FsFun.inl),
      M.ret_bind _ (M.adm_elim (M.adm_pure FsFun.inl)
        (M.adm_pure (FsFun.comp FsFun.inr (fsFun_pair d))))]
    rfl
  | inr x' =>
    show _ = M.bind (M.ret (Sum.inr x')) _
    rw [M.ret_bind _ (M.adm_elim (M.adm_pure FsFun.inl)
        (M.adm_pure (FsFun.comp FsFun.inr (fsFun_pair d))))]
    rfl

end Plain

variable {A B C Δ : NomCat.{a, u} 𝔸}

open Distributive in
@[expose]
def proof_toFreyd : Freyd.{max u v} (NomCat.{a, u} 𝔸) where
  Hom := M.KHom
  comp f g := M.kcomp f g
  J u := M.kJ u
  act Δ _ _ f := M.kact Δ f
  copair f g := M.kcopair f g
  id_comp f := khom_ext fun x => M.ret_bind x f.2
  comp_id f := khom_ext fun x => M.bind_ret (f.1 x)
  assoc f g h := khom_ext fun x => M.bind_assoc (f.1 x) g.2 h.2
  J_comp u v := khom_ext fun x => (M.ret_bind (u.toFun x) (M.kJ v).2).symm
  act_comp Δ {A B C} f g := khom_ext fun (p : Δ.carrier × A.carrier) => by
    show M.bind (M.bind (f.1 p.2) g.1) (fun c => M.ret ((p.1, c) : Δ.carrier × C.carrier)) =
      M.bind (M.bind (f.1 p.2) fun b => M.ret ((p.1, b) : Δ.carrier × B.carrier)) (M.kact Δ g).1
    rw [M.bind_assoc (f.1 p.2) g.2 (M.adm_pair p.1),
      M.proof_bind_pure_bind (f.1 p.2) (fsFun_pair p.1) (M.kact Δ g).2]
    rfl
  act_J Δ {A B} u := khom_ext fun (p : Δ.carrier × A.carrier) =>
    M.ret_bind (u.toFun p.2) (M.adm_pair p.1)
  act_natural {Δ' Δ A B} u f := khom_ext fun (p : Δ'.carrier × A.carrier) =>
    (M.ret_bind ((u.toFun p.1, p.2) : Δ.carrier × A.carrier) (M.kact Δ f).2).trans
      (M.proof_bind_pure_bind (f.1 p.2) (fsFun_pair p.1) (M.kJ (u ▷ B)).2).symm
  act_unit {A B} f := khom_ext fun (p : (𝟙_ (NomCat.{a, u} 𝔸) ⊗ A).carrier) =>
    ((M.proof_bind_pure_bind (f.1 p.2) (fsFun_pair (D := (𝟙_ (NomCat.{a, u} 𝔸)).carrier) p.1)
      (M.kJ (λ_ B).hom).2).trans (M.bind_ret (f.1 p.2))).trans (M.ret_bind p.2 f.2).symm
  act_assoc Δ Δ' {A B} f := khom_ext fun (p : (Δ.carrier × Δ'.carrier) × A.carrier) =>
    (M.proof_bind_pure_bind (f.1 p.2) (fsFun_pair p.1) (M.kJ (α_ Δ Δ' B).hom).2).trans
      ((M.ret_bind ((p.1.1, p.1.2, p.2) : Δ.carrier × Δ'.carrier × A.carrier)
        (M.kact Δ (M.kact Δ' f)).2).trans
        (M.proof_bind_pure_bind (f.1 p.2) (fsFun_pair p.1.2) (M.adm_pair p.1.1))).symm
  inl_copair f g := khom_ext fun x => M.ret_bind _ (M.kcopair f g).2
  inr_copair f g := khom_ext fun x => M.ret_bind _ (M.kcopair f g).2
  copair_ext {A B C h h'} hl hr := khom_ext fun (z : A.carrier ⊕ B.carrier) => by
    rcases z with x | y
    · have e := congrArg (fun k : M.KHom A C => k.1 x) hl
      exact (M.ret_bind _ h.2).symm.trans (e.trans (M.ret_bind _ h'.2))
    · have e := congrArg (fun k : M.KHom B C => k.1 y) hr
      exact (M.ret_bind _ h.2).symm.trans (e.trans (M.ret_bind _ h'.2))
  zero_ext f g := khom_ext fun (e : PEmpty) => e.elim

open Distributive in
@[expose]
def proof_toElgotFreyd : ElgotFreyd.{max u v} (NomCat.{a, u} 𝔸) where
  toFreyd := M.proof_toFreyd
  dagger f := M.kdagger f
  fixpoint {A B} f := khom_ext fun x => by
    refine (M.dagger_fix (X := A.carrier) (Y := B.carrier) x f.2).trans ?_
    show M.bind (f.1 x) _ = M.bind (f.1 x) _
    congr 1
  naturality {A B C} f g := khom_ext fun x => by
    refine (M.dagger_nat (X := A.carrier) (Y := B.carrier) (Z := C.carrier) x f.2 g.2).trans ?_
    show M.dagger _ x = M.dagger _ x
    congr 1
  codiagonal {A B} f := khom_ext fun x => by
    refine Eq.trans ?_ (M.dagger_codiag (X := A.carrier) (Y := B.carrier) x f.2).symm
    show M.dagger _ x = M.dagger _ x
    congr 1
    funext x
    show M.bind (f.1 x) _ = M.bind (f.1 x) _
    congr 1
    funext z
    rcases z with (y | x') | x' <;> rfl
  uniformity {A A' B} f g h hyp := khom_ext fun x => by
    show M.dagger f.1 x = M.bind (M.ret (h.toFun x)) (M.dagger g.1)
    rw [M.ret_bind _ (M.adm_dagger (X := A'.carrier) (Y := B.carrier) g.2)]
    refine (M.dagger_unif (X := A'.carrier) (Y := B.carrier) (Z := A.carrier) (t := h.toFun)
      g.2 f.2 (FsFun.of_equivariant fun π x => (h.smul' π x).symm) (fun x => ?_) x).symm
    have e := congrArg (fun k : M.KHom A (B ⊕ₒ A') => k.1 x) hyp
    refine ((M.ret_bind _ g.2).symm.trans e.symm).trans ?_
    show M.bind (f.1 x) _ = M.bind (f.1 x) _
    congr 1
    funext z
    cases z <;> rfl
  strength Δ {A B} f := khom_ext fun (p : Δ.carrier × A.carrier) => by
    refine (M.proof_dagger_str (D := Δ.carrier) (X := A.carrier) (Y := B.carrier) f.2 p.1 p.2).trans ?_
    show M.dagger _ p = M.dagger _ p
    congr 1
    funext q
    refine Eq.trans ?_
      (M.proof_bind_pure_bind (f.1 q.2) (fsFun_pair q.1) (M.kJ (distl Δ B A)).2).symm
    refine congrArg (M.bind (f.1 q.2)) (funext fun z => ?_)
    cases z <;> rfl

end ElgotMonad

end SSA
