module

public import Silmaril.SSA.BasePreservation.FixBeta.Defs

/-! Extend the domain test in Silmaril's `BaseStructure.Read` to
follow projections and label pairs, which Krishnaswami's fix β inserts. -/

public section

namespace SSA.BasePreservation.FixBeta.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg
open Silmaril.SSA.StoupRead (someZero Arg)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Γ : Ctx Std.sig}

private def Admits : {Γ : Ctx Std.sig} → {l : Std.sig.LTy} → {P : Std.sig.CTy} →
    RTm (Std.model 𝔸) Γ l P → (Std.model 𝔸).env Γ → Arg 𝔸 P → Finset 𝔸 → Prop
  | _, _, _, .fst t, γ, x, D => Admits t γ (.inl x) D
  | _, _, _, .snd t, γ, x, D => Admits t γ (.inr x) D
  | _, _, _, .pair t u, γ, x, D =>
    match x with
    | .inl a => Admits t γ a D
    | .inr a => Admits u γ a D
  | _, _, _, .lam r, γ, x, D => Admits r (γ, x) () D
  | _, _, _, .app t v, γ, _, D => Admits t γ ((Std.model 𝔸).val v γ) D
  | _, _, _, .op .read v r, γ, _, D =>
      (show 𝔸 from (Std.model 𝔸).val v γ) ∈ D ∧ ∃ b, Admits r (γ, b) () D
  | _, _, _, .observe _ P r, γ, _, D =>
      ∃ x h F, h ∈ P.sat (γ, x) ∧ Disjoint h.dom F ∧ h.dom ∪ F ⊆ D ∧
        ∀ h' ∈ P.sat (γ, x), Disjoint h'.dom F → Admits r (γ, x) () (h'.dom ∪ F)
  | _, _, _, _, _, _, _ => True

variable {l k : Std.sig.LTy} {𝓔 : EffAlg (Std.model 𝔸)}

private def RegBound (r : RTm (Std.model 𝔸) Γ l .reg) (Q : Assn (Std.model 𝔸) Γ) :=
  ∀ γ w, w ∈ Q.sat γ → Admits r γ () w.dom

private def LabBound (t : RTm (Std.model 𝔸) Γ l (.lab k)) (M : LTyR (Std.model 𝔸) Γ k) :=
  ∀ γ a w, w ∈ M.at γ a → Admits t γ a w.dom

private def Bound : Judg (Std.model 𝔸) 𝓔 → Prop
  | .reg _ _ r Q _ => RegBound r Q
  | .lab _ _ t M => LabBound t M
  | _ => True

variable {Γ Δ : Ctx Std.sig} {l k : Std.sig.LTy} {P : Std.sig.CTy}
variable {𝓔 : EffAlg (Std.model 𝔸)}

private theorem mono (t : RTm (Std.model 𝔸) Γ l P) {D E : Finset 𝔸}
    (h : D ⊆ E) (γ : (Std.model 𝔸).env Γ) (x : Arg 𝔸 P) :
    Admits t γ x D → Admits t γ x E := by
  induction t <;> try exact fun _ => trivial
  case fst ih | snd ih | lam ih => exact ih _ _
  case pair ih ik => cases x <;> first | exact ih _ _ | exact ik _ _
  case app ih => exact ih _ _
  case op f _ _ ih =>
    cases f <;> try exact fun _ => trivial
    rintro ⟨hv, b, hb⟩
    exact ⟨h hv, b, ih _ _ hb⟩
  case observe =>
    rintro ⟨a, p, F, hp, hd, he, hr⟩
    exact ⟨a, p, F, hp, hd, he.trans h, hr⟩

private theorem admits_ren (t : RTm (Std.model 𝔸) Γ l P) (ρ : Ren Γ Δ)
    (δ : (Std.model 𝔸).env Δ) (x : Arg 𝔸 P) (D : Finset 𝔸) :
    Admits (t.ren ρ) δ x D ↔ Admits t ((Std.model 𝔸).renEnv ρ δ) x D := by
  induction t generalizing Δ D <;> try rfl
  case fst ih | snd ih => exact ih _ _ _ _
  case pair ih ik => cases x <;> first | exact ih _ _ _ _ | exact ik _ _ _ _
  case lam ih => simp only [RTm.ren, Admits, ih, (Std.model 𝔸).renEnv_lift ρ δ]
  case app ih => simp only [RTm.ren, Admits, ih, Model.val_ren]
  case op f _ _ ih =>
    cases f <;> try rfl
    simp only [RTm.ren, Admits, ih, (Std.model 𝔸).renEnv_lift ρ δ, Model.val_ren]
  case observe ih =>
    simp only [RTm.ren, Admits, ih, Assn.ren, Assn.map, (Std.model 𝔸).renEnv_lift ρ δ]

private theorem admits_wk (t : RTm (Std.model 𝔸) Γ l P) {B : Std.sig.Ty}
    (γ : (Std.model 𝔸).env Γ) (b : (Std.model 𝔸).ty B) (x : Arg 𝔸 P) (D : Finset 𝔸) :
    Admits (t.wk (A := B)) (γ, b) x D ↔ Admits t γ x D := by
  rw [RTm.wk, admits_ren, Model.renEnv_wk]

omit [Infinite 𝔸] in
private theorem grows {a b c : Heap 𝔸} (h : Join a b c) :
    a.dom ⊆ c.dom := by
  rw [Heap.join_dom h]
  exact Finset.subset_union_left

private theorem op_bound {f : Std.SEOp} {v : Tm Std.sig .pure Γ (Std.sig.esrc f)}
    {e : Tm Std.sig .pure Γ ((Std.specs 𝔸).sp f).G} {F : Assn (Std.model 𝔸) Γ}
    {r : RTm (Std.model 𝔸) (Std.sig.etrg f :: Γ) l .reg}
    (ih : RegBound r ((((Std.specs 𝔸).sp f).postAt v e).star F.wk)) :
    RegBound (.op f v r) ((((Std.specs 𝔸).sp f).preAt v e).star F) := by
  cases f <;> try exact fun _ _ _ => trivial
  rintro γ w ⟨p, q, hp, hq, j⟩
  have eq : p = Heap.single ((Std.model 𝔸).val v γ) ((Std.model 𝔸).val e γ) := hp
  refine ⟨grows j ?_, (Std.model 𝔸).val e γ, ih _ w ⟨p, q, ⟨rfl, eq⟩, hq, j⟩⟩
  rw [eq]
  exact Finset.mem_singleton_self _

private theorem observe_bound {A : Std.sig.Ty} {P : Assn (Std.model 𝔸) (A :: Γ)}
    {F : Assn (Std.model 𝔸) Γ} {r : RTm (Std.model 𝔸) (A :: Γ) l .reg}
    {e : Tm Std.sig .pure Γ A}
    (ih : RegBound r (((P.subst e).star F).wk.and (Assn.eqTop e))) :
    RegBound (.observe A P r) ((P.subst e).star F) := by
  rintro γ w ⟨p, q, hp, hq, j⟩
  let x := (Std.model 𝔸).val e γ
  refine ⟨x, p, q.dom, hp, j.1, (Heap.join_dom j).symm.subset, ?_⟩
  intro u hu hd
  exact ih (γ, x) (Heap.union u q) ⟨⟨u, q, hu, hq, hd, rfl⟩, rfl⟩

private theorem app_bound {A : Std.sig.Ty} {Q : Assn (Std.model 𝔸) (A :: Γ)}
    {t : RTm (Std.model 𝔸) Γ l (.lab (.arr A))} {φ : Fx}
    (ih : LabBound t (.arr A Q φ)) (v : Tm Std.sig .pure Γ A) :
    RegBound (.app t v) (Q.subst v) := by
  intro γ w hw
  change Admits t γ ((Std.model 𝔸).val v γ) w.dom
  exact ih γ _ w hw

private theorem frame_r {r : RTm (Std.model 𝔸) Γ l .reg} {Q F : Assn (Std.model 𝔸) Γ}
    (h : RegBound r Q) : RegBound r (Q.star F) := by
  rintro γ w ⟨p, _, hp, _, j⟩
  exact mono _ (grows j) _ _ (h γ p hp)

private theorem frame_l {t : RTm (Std.model 𝔸) Γ l (.lab k)} {M : LTyR (Std.model 𝔸) Γ k}
    {F : Assn (Std.model 𝔸) Γ} (h : LabBound t M) : LabBound t (M.star F) := by
  intro γ a w hw
  rw [LTyR.at_star] at hw
  obtain ⟨p, _, hp, _, j⟩ := hw
  exact mono _ (grows j) _ _ (h γ a p hp)

private theorem exists_r {r : RTm (Std.model 𝔸) Γ l .reg} {A : Std.sig.Ty}
    {Q : Assn (Std.model 𝔸) (A :: Γ)} (h : RegBound r.wk Q) : RegBound r Q.ex := by
  rintro γ w ⟨b, hb⟩
  exact (admits_wk r γ b () _).mp (h (γ, b) w hb)

private theorem change_fx {t : RTm (Std.model 𝔸) Γ l (.lab k)} {M N : LTyR (Std.model 𝔸) Γ k}
    (he : M.set Fx.none = N.set Fx.none) (h : LabBound t M) : LabBound t N := by
  intro γ a w hw
  rw [← LTyR.at_eq_of_set_eq he] at hw
  exact h γ a w hw

set_option maxHeartbeats 1200000 in
private theorem necessary {j : Judg (Std.model 𝔸) 𝓔} (d : Der (Std.specs 𝔸) 𝓔 j) : Bound j := by
  induction d
  all_goals try assumption
  case fst ih => exact fun γ a w hw => ih γ (.inl a) w hw
  case snd ih => exact fun γ a w hw => ih γ (.inr a) w hw
  case pair ih ik =>
    intro γ a w hw
    cases a with
    | inl x => exact ih γ x w hw
    | inr x => exact ik γ x w hw
  case app _ _ ih => exact app_bound ih _
  case lam ih => exact fun γ a w hw => ih (γ, a) w hw
  case subLab h ih => exact fun γ a w hw => ih γ a w (h.sound.1 γ a hw)
  case meet h g =>
    intro γ a w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (h γ a w) (g γ a w)
  case frameLab h => exact frame_l h
  case exLab t _ h =>
    intro γ a w hw
    rw [LTyR.at_ex] at hw
    obtain ⟨b, hb⟩ := hw
    exact (admits_wk t γ b a _).mp (h (γ, b) a w hb)
  case thenLab h =>
    intro γ a w hw
    rw [LTyR.at_seq] at hw
    exact h γ a w hw
  case eqEffectLab _ he _ _ h _ _ => exact change_fx he h
  case bot => exact fun _ _ h => h.elim
  case conseq hp h => exact fun γ w hw => h γ w (hp γ hw)
  case or h g => exact fun γ w hw => hw.elim (h γ w) (g γ w)
  case frameReg h => exact frame_r h
  case roInv h =>
    rintro γ w ⟨p, _, hp, _, j⟩
    exact mono _ (grows j) _ _ (h γ p hp.1)
  case exReg h => exact exists_r h
  case opFresh f v e F r ε hf _ ih =>
    cases f <;> try exact fun _ _ _ => trivial
    cases hf
  case observe ih => exact observe_bound ih
  case op ih => exact op_bound ih
  all_goals first | exact trivial | exact fun _ _ _ => trivial | exact fun _ _ _ _ => trivial

private theorem reject (φ : Fx) :
    ¬ LabBound (unfoldOnce (Read.exit 𝔸) (Read.body 𝔸)) (Read.input 𝔸 φ) := by
  intro d
  obtain ⟨a⟩ := Infinite.nonempty 𝔸
  let γ : (Std.model 𝔸).env [Invariant.loc] := ((), a)
  let w := Heap.single a (.num 0)
  have hw : w ∈ (Read.input 𝔸 φ).at γ () := by
    change w ∈ (Invariant.cell 𝔸).sat γ
    simp only [Invariant.cell, Std.pt, Set.mem_ofPred_eq, Std.val_numT, Model.val, Model.var, γ, w]
  obtain ⟨x, h, D, ⟨z, rfl⟩, hd, hs, go⟩ := d γ () w hw
  change Disjoint {z} D at hd
  change {z} ∪ D ⊆ {a} at hs
  have za : z = a := Finset.mem_singleton.mp (hs (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
  have empty : D = ∅ := by
    apply Finset.subset_empty.mp
    intro y hy
    have ya := Finset.mem_singleton.mp (hs (Finset.mem_union_right _ hy))
    exact (Finset.disjoint_left.mp hd (Finset.mem_singleton.mpr (ya.trans za.symm)) hy).elim
  subst D
  have atAny (u : 𝔸) := (go (Heap.single u (.num 0)) ⟨u, rfl⟩ (Finset.disjoint_empty_right _)).1
  obtain ⟨i, j, ne⟩ := exists_pair_ne 𝔸
  have hi := atAny i
  have hj := atAny j
  rw [Finset.union_empty] at hi hj
  exact ne ((Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj))

theorem no_unfold (m : Mode) (φ : Fx) :
    ¬ Der (Std.specs 𝔸) 𝓔
      (.lab m (Read.out 𝔸) (unfoldOnce (Read.exit 𝔸) (Read.body 𝔸)) (Read.input 𝔸 φ)) :=
  fun d => reject φ (necessary d)

theorem no_unfold_call (m : Mode) (ε : 𝓔.E [Invariant.loc]) :
    ¬ Der (Std.specs 𝔸) 𝓔 (.reg m (Read.out 𝔸)
      (.app (unfoldOnce (Read.exit 𝔸) (Read.body 𝔸)) .unit) (Invariant.cell 𝔸) ε) :=
  fun d => reject .none (fun γ _ w hw => necessary d γ w hw)

end SSA.BasePreservation.FixBeta.Proofs
