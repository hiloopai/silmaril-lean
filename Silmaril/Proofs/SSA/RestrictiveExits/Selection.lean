module

public import Silmaril.Proofs.SSA.RestrictiveExits.Rulings

/-! Selection for ghost operations on a bounded separation algebra. -/

@[expose] public section
namespace SSA.RestrictiveTest

open Ref Nom SepAlg Answer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m : S.LTy} {p : S.CTy}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {o : Oracle I}

variable {A B : S.Ty} {P : Assn I (A :: Γ)} {γ : I.env Γ}

theorem select_some (h : ∃ a, emp ∈ P.sat (γ,a)) (k) :
    ∃ x, emp ∈ P.sat (γ,x) ∧ select P γ k = ret x :=
  ⟨(chooseValue h).val, (chooseValue h).property, dite_eq_left h⟩

theorem select_none (h : ¬ ∃ a, emp ∈ P.sat (γ,a)) (k) : select P γ k = k :=
  dite_eq_right h

theorem select_one {a : I.ty A} (h : emp ∈ P.sat (γ,a))
    (hu : ∀ b, emp ∈ P.sat (γ,b) → b = a) (k) : select P γ k = ret a := by
  obtain ⟨b, hb, e⟩ := select_some ⟨a, h⟩ k
  rwa [hu b hb] at e

theorem select_fun {a : I.ty A} (h : emp ∈ P.sat (γ,a)) (hf : (P.fam γ).Functional) (k) :
    select P γ k = ret a :=
  select_one h (fun _ hu => hf (join_emp emp) (join_emp emp) hu h) k

theorem select_lift (P : Assn I (A :: Γ)) (γ : I.env Γ) (b : I.ty B) k :
    select (P.ren Ren.wk.lift) (γ,b) k = select P γ k := by
  simp only [select, Assn.ren, Assn.map]
  congr 1
  funext a
  rw [I.renEnv_lift, I.renEnv_wk]

theorem select_comm {α β δ : Type} (P : α → Prop) (Q : β → Prop)
    (f : α → β → Answer δ) (b : Bool) :
    (pick P (if b then mark else fault)).thenDo (fun a =>
      (pick Q (if b then mark else fault)).thenDo (f a)) =
    (pick Q (if b then mark else fault)).thenDo (fun c =>
      (pick P (if b then mark else fault)).thenDo (fun a => f a c)) := by
  unfold pick
  by_cases hp : ∃ x, P x <;> by_cases hq : ∃ x, Q x <;> cases b <;> simp [hp, hq, thenDo, ret]

theorem test_one (u : CTm T (A :: Γ) l p) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    test o (u.subst₁ v) γ = test o u (γ, I.val v γ) := by
  rw [CTm.subst₁, test_subst, I.substEnv_cons, I.substEnv_id]

theorem test_swap (u : CTm T (B :: A :: Γ) l p) (γ : I.env Γ) (a : I.ty A) (b : I.ty B) :
    test o (u.ren Ren.swap) ((γ,b),a) = test o u ((γ,a),b) := by
  rw [test_ren, I.renEnv_swap]

theorem test_swap_env (u : CTm T (B :: A :: Γ) l p) (δ : I.env (A :: B :: Γ)) :
    test o (u.ren Ren.swap) δ = test o u ((δ.1.1,δ.2),δ.1.2) :=
  test_swap u δ.1.1 δ.2 δ.1.2

theorem stuck_swap (u : CTm T (B :: A :: Γ) l p) (γ : I.env Γ) (a : I.ty A) (b : I.ty B) :
    stuck o (u.ren Ren.swap) ((γ,b),a) = stuck o u ((γ,a),b) := by
  rw [(both_ren o u Ren.swap _).2, I.renEnv_swap]

theorem remove_lift (P : Assn I (A :: Γ)) (γ : I.env Γ) (b : I.ty B) :
    remove (P.ren Ren.wk.lift) (γ,b) = remove P γ := by
  simp only [remove, select, Assn.ren, Assn.map, I.renEnv_lift, I.renEnv_wk]

theorem witness_lift (P : Assn I (A :: Γ)) (γ : I.env Γ) (b : I.ty B) :
    witness (P.ren Ren.wk.lift) (γ,b) = witness P γ := by
  simp only [witness, Assn.ren, Assn.map, I.renEnv_lift, I.renEnv_wk]

theorem matched (h : ∃ a, emp ∈ P.sat (γ,a)) (u : CTm T Γ l .reg) :
    test o (.inhale A P (.exhale .unit P.wk u.wk.wk)) γ () = test o u γ () := by
  obtain ⟨a, ha, e⟩ := select_some h mark
  have he : remove (P.wk (A := .unit)) (γ,a) = ret PUnit.unit :=
    by apply select_one <;> first | exact ha | exact fun _ _ => rfl
  simp only [test, e, ret_then, he]
  rw [test_wk, test_wk]

open Classical in
theorem havoc (Q : Assn I Γ) (u : CTm T Γ l .reg) :
    test o (CTm.havoc Q u) γ () = if emp ∈ Q.sat γ then test o u γ ()
      else if (Q.sat γ).Nonempty then mark else fault := by
  unfold CTm.havoc
  split
  next h =>
    have h₁ : remove (Q.wk (A := .unit)) γ = ret PUnit.unit :=
      by apply select_one <;> first | exact h | exact fun _ _ => rfl
    have h₂ : select ((Q.wk (A := .unit)).wk (A := .unit)) (γ,PUnit.unit) mark = ret PUnit.unit :=
      by apply select_one <;> first | exact h | exact fun _ _ => rfl
    simp only [test, h₁, ret_then, h₂]
    rw [test_wk, test_wk]
  next h =>
    have he : ¬ ∃ a, emp ∈ (Q.wk (A := .unit)).sat (γ,a) := fun ⟨_, hv⟩ => h hv
    simp only [test, remove, select_none he]
    have eq : (∃ a, ((Q.wk (A := .unit)).sat (γ,a)).Nonempty) ↔ (Q.sat γ).Nonempty :=
      ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨(), hp⟩⟩
    unfold missing
    simp only [eq]
    split <;> rfl

class Peak (𝔸 W : Type) [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] where
  full : W
  covers : ∀ w : W, ∃ v, Join v w full
  maximal : ∀ {v w : W}, Join v full w → v = emp

variable {F : CAssn T Γ} {w : LPart 𝔸 W T.Fml}

theorem lifted {Q : Assn I Γ} (h : w ∈ ((liftA T Q).star F).sat γ) :
    ∃ u ∈ Q.sat γ, u = emp → w ∈ F.sat γ := by
  obtain ⟨u, v, ⟨hu, he, ho⟩, hv, j⟩ := h
  refine ⟨_, hu, fun k => ?_⟩
  have e : u = emp := Prod.ext (Prod.ext k he) ho
  subst u
  exact join_func (join_comm (join_emp v)) j ▸ hv

theorem remove_nonempty {q : W} {a : I.ty A} (hp : q ∈ P.sat (γ,a)) (ne : q ≠ emp)
    (hd : (P.fam γ).Determinate) : remove P γ = mark := by
  have h : ¬ ∃ b, emp ∈ P.sat (γ,b) := by
    rintro ⟨b, hb⟩
    exact ne (hd (join_emp q) (join_comm (join_emp q)) hb hp).2
  unfold remove
  rw [select_none h, missing, ite_eq_left (show ∃ b, (P.sat (γ,b)).Nonempty from ⟨a, q, hp⟩)]

theorem remove_emp {a : I.ty A} (h : emp ∈ P.sat (γ,a)) (hd : (P.fam γ).Determinate) :
    remove P γ = ret a := select_fun h hd.functional _

theorem witness_fun [Peak 𝔸 W] {a : I.ty A} {q : W} (h : q ∈ P.sat (γ,a))
    (hf : (P.fam γ).Functional) : witness P γ = ret a := by
  have hp : ∃ b, (P.sat (γ,b)).Nonempty := ⟨a, q, h⟩
  rw [witness, pick, dite_eq_left hp]
  obtain ⟨v, hv⟩ := (chooseValue hp).property
  obtain ⟨_, j⟩ := Peak.covers (𝔸 := 𝔸) v
  obtain ⟨_, k⟩ := Peak.covers (𝔸 := 𝔸) q
  exact congrArg ret (hf j k hv h)

theorem lift_at {Q : Assn I Γ} (h : emp ∈ Q.sat γ) (hw : w ∈ F.sat γ) :
    w ∈ ((liftA T Q).star F).sat γ :=
  ⟨emp, w, ⟨h,rfl,rfl⟩, hw, join_comm (join_emp w)⟩

variable [Peak 𝔸 W]

theorem available (h : P.Avail) : ∃ a, emp ∈ P.sat (γ,a) := by
  obtain ⟨a, u, hu, _, hj⟩ := h γ (Peak.full 𝔸)
  exact ⟨a, Peak.maximal (𝔸 := 𝔸) (join_comm hj) ▸ hu⟩

variable [Subsingleton (I.base I.loc)]

theorem available_new {P : Assn I (A :: .base I.loc :: Γ)} (h : P.AvailNu) (x : I.base I.loc) :
    ∃ a, emp ∈ P.sat ((γ,x),a) := by
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) γ ∪ supp (Peak.full 𝔸 : W))
  simp only [Finset.mem_union, not_or] at hb
  obtain ⟨a,u,hu,_,hj⟩ := h γ (Peak.full 𝔸) b hb.1 hb.2
  rw [Peak.maximal (𝔸 := 𝔸) (join_comm hj), Subsingleton.elim (I.ofName b) x] at hu
  exact ⟨a, hu⟩

omit [Peak 𝔸 W] in
theorem new_fresh (x : I.base I.loc) :
    w ∈ (Assn.fresh (I := T.parts) (A := .base I.loc)).sat (γ,x) := by
  have h : supp (𝔸 := 𝔸) x = ∅ :=
    Finset.subset_empty.mp (supp_subset (t := ∅) (fun _ _ => Subsingleton.elim _ _))
  change Disjoint (supp (𝔸 := 𝔸) x) (supp γ)
  rw [h]
  exact Finset.disjoint_empty_left _

end SSA.RestrictiveTest
