module

public import Silmaril.Proofs.SSA.Conservativity.Rulings

/-! Selection for ghost operations on a singleton separation algebra. -/

@[expose] public section
namespace SSA.Conservativity.Counter

open Ref Nom SepAlg Answer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m : S.LTy} {p : S.CTy}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {o : (f : S.EOp) → I.ty (S.etrg f)}

variable {A B : S.Ty} {P : Assn I (A :: Γ)} {γ : I.env Γ}

theorem select_some (h : ∃ a, emp ∈ P.sat (γ,a)) (k) :
    ∃ x, emp ∈ P.sat (γ,x) ∧ select P γ k = ret x :=
  ⟨h.choose, h.choose_spec, dite_eq_left h⟩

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

theorem matched (h : ∃ a, emp ∈ P.sat (γ,a)) (u : CTm T Γ l .reg) :
    test o (.inhale A P (.exhale .unit P.wk u.wk.wk)) γ () = test o u γ () := by
  obtain ⟨a, ha, e⟩ := select_some h mark
  have he : select (P.wk (A := .unit)) (γ,a) fault = ret PUnit.unit :=
    by apply select_one <;> first | exact ha | exact fun _ _ => rfl
  simp only [test, e, ret_then, he]
  rw [test_wk, test_wk]

open Classical in
theorem havoc (Q : Assn I Γ) (u : CTm T Γ l .reg) :
    test o (CTm.havoc Q u) γ () = if emp ∈ Q.sat γ then test o u γ () else fault := by
  unfold CTm.havoc
  split
  next h =>
    have h₁ : select (Q.wk (A := .unit)) γ fault = ret PUnit.unit :=
      by apply select_one <;> first | exact h | exact fun _ _ => rfl
    have h₂ : select ((Q.wk (A := .unit)).wk (A := .unit)) (γ,PUnit.unit) mark = ret PUnit.unit :=
      by apply select_one <;> first | exact h | exact fun _ _ => rfl
    simp only [test, h₁, ret_then, h₂]
    rw [test_wk, test_wk]
  next h =>
    have e : select (Q.wk (A := .unit)) γ fault = fault :=
      select_none (fun ⟨_, hv⟩ => h hv) _
    simp only [test, e, thenDo]

variable [Subsingleton W] {F : CAssn T Γ} {w : LPart 𝔸 W T.Fml}

theorem lifted {Q : Assn I Γ} (h : w ∈ ((liftA T Q).star F).sat γ) :
    emp ∈ Q.sat γ ∧ w ∈ F.sat γ := by
  obtain ⟨u, v, ⟨hu, he, ho⟩, hv, j⟩ := h
  have e : u = emp := Prod.ext (Prod.ext (Subsingleton.elim _ _) he) ho
  subst u
  exact ⟨hu, join_func (join_comm (join_emp v)) j ▸ hv⟩

omit [Subsingleton W] in
theorem lift_at {Q : Assn I Γ} (h : emp ∈ Q.sat γ) (hw : w ∈ F.sat γ) :
    w ∈ ((liftA T Q).star F).sat γ :=
  ⟨emp, w, ⟨h,rfl,rfl⟩, hw, join_comm (join_emp w)⟩

theorem available (h : P.Avail) : ∃ a, emp ∈ P.sat (γ,a) := by
  obtain ⟨a, u, hu, _⟩ := h γ emp
  exact ⟨a, Subsingleton.elim u emp ▸ hu⟩

variable [Subsingleton (I.base I.loc)]

theorem available_new {P : Assn I (A :: .base I.loc :: Γ)} (h : P.AvailNu) (x : I.base I.loc) :
    ∃ a, emp ∈ P.sat ((γ,x),a) := by
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) γ ∪ supp (emp : W))
  simp only [Finset.mem_union, not_or] at hb
  obtain ⟨a,u,hu,_⟩ := h γ emp b hb.1 hb.2
  rw [Subsingleton.elim u emp, Subsingleton.elim (I.ofName b) x] at hu
  exact ⟨a, hu⟩

omit [Subsingleton W] in
theorem new_fresh (x : I.base I.loc) :
    w ∈ (Assn.fresh (I := T.parts) (A := .base I.loc)).sat (γ,x) := by
  have h : supp (𝔸 := 𝔸) x = ∅ :=
    Finset.subset_empty.mp (supp_subset (t := ∅) (fun _ _ => Subsingleton.elim _ _))
  change Disjoint (supp (𝔸 := 𝔸) x) (supp γ)
  rw [h]
  exact Finset.disjoint_empty_left _

end SSA.Conservativity.Counter
