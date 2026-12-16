module

public import Silmaril.SSA.BaseS7.Commute.Defs

/-! New Silmaril proofs for Neel Krishnaswami's base commute rule.
See NOTICES/KrishnaswamiSSA. -/

public section
noncomputable section

namespace SSA.BaseS7.Commute.Proofs

open Nom Ref SSA.Std SepAlg HeapTypicality
open Silmaril.SSA.MorphismCompleteness
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

local notation "G" => system N

/-- A syntactic obstruction indexed by an upper bound on the owned keys.
It survives passing to a subheap at frame or read-only invariance. -/
private inductive Bad : {Γ : Ctx sig} → {l : sig.LTy} →
    RTm (model N) Γ l .reg → (model N).env Γ → Finset N → Prop
  | free {Γ l γ D} {v : Tm sig .pure Γ addr} {r : RTm (model N) (.unit :: Γ) l .reg} :
      (model N).val v γ ∉ D → Bad (.op SEOp.free v r) γ D
  | alloc {Γ l γ D} (avoid : N) {v : Tm sig .pure Γ (.base .val)}
      {r : RTm (model N) (addr :: Γ) l .reg} :
      (∀ x : N, x ≠ avoid → Bad r (γ, x) (insert x D)) → Bad (.op SEOp.alloc v r) γ D
  | choice {Γ l γ} (a : N) {v : Tm sig .pure Γ .unit} {r : RTm (model N) (bit :: Γ) l .reg} :
      Bad r (γ, Sum.inl PUnit.unit) ∅ → Bad (.op SEOp.ch v r) γ {a}

private theorem bad_ren {r : RTm (model N) Γ l .reg} {γ : (model N).env Γ} {D : Finset N}
    (h : Bad r γ D) {Δ : Ctx sig} (ρ : Ren Γ Δ) (δ : (model N).env Δ)
    (eq : (model N).renEnv ρ δ = γ) : Bad (r.ren ρ) δ D := by
  induction h generalizing Δ with
  | free hn => exact .free (by rwa [Model.val_ren, eq])
  | alloc a _ ih => exact .alloc a (fun x hx => ih x hx ρ.lift (δ, x) (by rw [Model.renEnv_lift, eq]))
  | choice a _ ih => exact .choice a (ih ρ.lift (δ, _) (by rw [Model.renEnv_lift, eq]))

omit [Infinite N] in
private theorem left {p q w : Heap N} (j : Join p q w) : p.dom ⊆ w.dom :=
  by rw [Heap.join_dom j]; exact Finset.subset_union_left

/-- On a subheap of the singleton, the two-cell instance is impossible.
The weak instance consumes the only key and admits an empty result heap. -/
private theorem singleton_choice {p q w : Heap N} {a : N} {b : N ⊕ N}
    (hp : p ∈ (choiceSpec N).pre () b) (hj : Join p q w) (hw : w.dom ⊆ {a}) :
    emp ∈ (choiceSpec N).post () b (.inl ()) ∧ q.dom ⊆ ∅ := by
  have hd := (left hj).trans hw
  cases b with
  | inl x =>
    obtain rfl : p = Heap.single x (.num 0) := hp
    have he := Finset.mem_singleton.mp (hd (mem_dom_single x _))
    subst x
    refine ⟨trivial, fun y hy => ?_⟩
    have ha := Finset.mem_singleton.mp (hw (left (join_comm hj) hy))
    subst y
    exact (Finset.disjoint_left.mp hj.1 (mem_dom_single _ _) hy).elim
  | inr x =>
    obtain ⟨y, j⟩ := hp
    have hx := Finset.mem_singleton.mp (hd (left j (mem_dom_single _ _)))
    have hy := Finset.mem_singleton.mp (hd (left (join_comm j) (mem_dom_single _ _)))
    subst x
    subst y
    exact (Finset.disjoint_left.mp j.1 (mem_dom_single _ _) (mem_dom_single _ _)).elim

private def Pass (r : RTm (model N) Γ l .reg) (P : Assn (model N) Γ) :=
  ∀ γ w D, w ∈ P.sat γ → w.dom ⊆ D → ¬ Bad r γ D

private theorem op {f : sig.EOp} (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((G).sp f).G)
    {r : RTm (model N) (sig.etrg f :: Γ) l .reg} {F : Assn (model N) Γ}
    (h : Pass r ((((G).sp f).postAt v e).star F.wk) ∨
      ((G).fresh f ∧ Pass r (((((G).sp f).postAt v e).star F.wk).and .fresh))) :
    Pass (.op f v r) ((((G).sp f).preAt v e).star F) := by
  rintro γ w D ⟨p, q, hp, hq, hj⟩ hd bad
  cases bad with
  | free hn =>
    obtain ⟨x, rfl⟩ := hp
    exact hn (hd (left hj (mem_dom_single _ _)))
  | choice a hb =>
    obtain ⟨he, hD⟩ := singleton_choice hp hj hd
    rcases h with h | ⟨hf, _⟩
    · exact h (γ, Sum.inl PUnit.unit) q ∅ ⟨emp, q, he, hq, join_comm (join_emp q)⟩ hD hb
    · cases hf
  | @alloc _ _ _ _ a v r hb =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (insert a (supp (𝔸 := N) γ ∪ D))
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hx
    have j := Heap.join_single (h := q) (fun h => hx.2.2 (hd (left (join_comm hj) h))) ((model N).val v γ)
    have keys : (q.set x ((model N).val v γ)).dom ⊆ insert x D := by
      rw [Heap.join_dom j, Heap.single_dom]
      exact Finset.union_subset (((left (join_comm hj)).trans hd).trans (Finset.subset_insert _ _))
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
    rcases h with h | ⟨_, h⟩
    · exact h (γ, x) _ _ ⟨_, _, rfl, hq, join_comm j⟩ keys (hb x hx.1)
    · refine h (γ, x) _ _ ⟨⟨_, _, rfl, hq, join_comm j⟩, ?_⟩ keys (hb x hx.1)
      change Disjoint (supp (𝔸 := N) x) (supp γ)
      rw [supp_name, Finset.disjoint_singleton_left]
      exact hx.2.1

private def Necessary {H : EffAlg (model N)} : Judg (model N) H → Prop
  | .reg _ _ r P _ => Pass r P
  | _ => True

private theorem necessary (T : Specs (model N)) {H : EffAlg (model N)} {j : Judg (model N) H}
    (d : Der { contracts N with ax := T.ax } H j) : Necessary j := by
  induction d with
  | op v e _ ih => exact op v e (.inl ih)
  | opFresh v e hf _ ih => exact op v e (.inr ⟨hf, ih⟩)
  | forgetReg _ ih | narrowReg _ _ ih | thenReg _ _ ih | subEffectReg _ _ ih | eqEffectReg _ _ _ ih _ _ => exact ih
  | conseq _ hp ih => exact fun γ w D h => ih γ w D (hp γ h)
  | or _ _ ih ik => exact fun γ w D h => h.elim (ih γ w D) (ik γ w D)
  | bot => exact fun _ _ _ h => h.elim
  | frameReg _ _ ih =>
    rintro γ w D ⟨p, _, hp, _, hj⟩ hw
    exact ih γ p D hp ((left hj).trans hw)
  | roInv _ _ _ _ _ ih =>
    rintro γ w D ⟨p, _, hp, _, hj⟩ hw
    exact ih γ p D hp.1 ((left hj).trans hw)
  | exReg _ ih =>
    rintro γ w D ⟨x, hx⟩ hw hb
    exact ih (γ, x) w D hx hw (bad_ren hb Ren.wk (γ, x) (by rw [Model.renEnv_wk]))
  | _ => first | exact trivial | intro γ w D h hd bad; cases bad

theorem no_typing (T : Specs (model N)) {H : EffAlg (model N)} (μ : Mode) (L : LTyR (model N) [addr] (.arr .unit))
    (ε : H.E [addr]) : ¬ Der { contracts N with ax := T.ax } H (.reg μ L (chooseFirst N) (input N) ε) := by
  intro d
  obtain ⟨a⟩ := (inferInstance : Nonempty N)
  let γ : (model N).env [addr] := ((), a)
  apply necessary T d γ (Heap.single a (.num 0)) {a}
  · rw [input, mem_pt, val_numT]
    simp only [γ, Model.val, Model.var]
  · rw [Heap.single_dom]
  refine .choice a (.alloc a (fun x hx => .free ?_))
  simp only [γ, Model.val, Model.var]
  simpa using Ne.symm hx

end SSA.BaseS7.Commute.Proofs
