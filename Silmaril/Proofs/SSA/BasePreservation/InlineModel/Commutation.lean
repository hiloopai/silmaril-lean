module

public import Silmaril.Proofs.SSA.BasePreservation.InlineModel.Replacement

/-! # Move name generation past the record and the allocation

Original results for Neel Krishnaswami’s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {A B : sig.Ty} {l k : sig.LTy} {T : sig.CTy}
local notation "Md" => model N

namespace Proofs

variable {m : Mode} {ε δ : Fx} {L : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {r s : RTm (model N) Γ l .reg} {a : Keys Γ} {i : Option ℕ}
  {K : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}

open Classical in
def after (a : Keys Γ) (t : RTm Md (Addr :: Γ) k .reg) (n : ℕ) : Assn Md Γ where
  sat γ := (a.cells (some (if a.Hit t γ then 1 else n))).sat γ
  smul_mem := by
    intro π γ w h
    have e : a.Hit t (π • γ) ↔ a.Hit t γ :=
      ⟨fun k => by simpa using k.move π⁻¹, fun k => k.move π⟩
    rw [e]
    exact Assn.smul_mem _ π _ _ h

def named (Q : Assn Md Γ) : Assn Md (Addr :: Addr :: Γ) :=
  Q.wk.wk.and (.eqTop (.var .z))

theorem unique_named (p : HeapTypicality.Exact P) : NoChoice (named P) :=
  ⟨fun δ _ _ _ _ h k => p δ.1 h.1 k.1, fun _ _ _ _ _ _ _ _ _ _ h k => h.2.trans k.2.symm⟩

def here (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) :
    RTm (model N) (Addr :: Γ) (.arr Addr) .reg := .app .stoup (.var .z)

theorem here_valid (Q : Assn Md Γ) :
    ValidReg .tot (LTyR.arr Addr (freshExit (named Q)) .one).wk (here N Γ)
      (Q.wk.and .fresh) .one := by
  apply (ValidReg.app (ValidLab.stoup .tot _) (.var .z)).conseq
  rintro ⟨γ, x⟩ w ⟨h, k⟩
  change Disjoint (supp (𝔸 := N) (x : N)) (supp γ) at k
  rw [supp_name, Finset.disjoint_singleton_left] at k
  change w ∈ (freshExit (named Q)).sat (γ, (Md).val (.var .z) ((γ, x) : (Md).env (Addr :: Γ)))
  rw [Model.val_var, freshExit_iff]
  exact ⟨x, k, h, by change x = (Md).val (.var .z) (γ, x); rw [Model.val_var]; rfl⟩

theorem hit_comm (a : Keys Γ) (t : RTm Md (Addr :: Addr :: Γ) k .reg)
    (γ : (Md).env Γ) (x : N) (hx : x ∉ supp γ) :
    a.wk.Hit t (γ, x) ↔ a.Hit (.new (t.ren Ren.swap)) γ := by
  unfold Keys.Hit
  rw [Keys.read_wk]
  apply Iff.symm
  apply Mark.comm
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert]
  exact fun h => hx (h.elim (fun e => e.symm ▸ Keys.visible γ a.q)
    (fun h => h.elim (fun e => e.symm ▸ Keys.visible γ a.z)
      (fun h => h.elim (fun e => e.symm ▸ Keys.visible γ a.d) id)))

theorem log_fresh (a : Keys Γ) (t : RTm Md (Addr :: Addr :: Γ) k .reg) (n : ℕ)
    (r : RTm Md (Addr :: Γ) l .reg) :
    AgreeReg (.slet (.lam r) (.new (logKey (a.wk.pick t) (here N Γ))))
      (.slet (.lam r) (logKey (a.pick (.new (t.ren Ren.swap))) (.new (here N Γ))))
      (a.cells (some n)) := by
  classical
  let b := RTm.new (t.ren Ren.swap)
  let Q := after a b n
  let L := LTyR.arr Addr (freshExit (named Q)) Fx.one
  have e : HeapTypicality.Exact Q := fun γ => Keys.fixed a _ γ
  have u : ValidReg .tot L (.new (here N Γ)) Q (Fx.detNb.both .one) :=
    ValidReg.new Std.equivariant Std.noInvent Heap.w1 (here_valid Q)
  have v := log_update (a := a) (t := b) (P := .emp) (i := some n) u (by
    rintro γ _ _ _ x rfl h _ _ g _ hg j
    obtain rfl := Option.some.inj (h.resolve_left (by simp))
    rw [join_func (join_comm j) (join_emp _)]
    exact hg)
  rw [Std.emp_star] at v
  have o := log_update (a := a.wk) (t := t) (P := Assn.emp.and .fresh) (i := some n) (here_valid Q) (by
    rintro ⟨γ, y⟩ _ _ _ x ⟨rfl, p⟩ h _ _ g _ hg j
    obtain rfl := Option.some.inj (h.resolve_left (by simp))
    rw [join_func (join_comm j) (join_emp _)]
    refine ⟨?_, p⟩
    change Disjoint (supp (𝔸 := N) (y : N)) (supp γ) at p
    rw [supp_name, Finset.disjoint_singleton_left] at p
    rw [Keys.cells_wk, hit_comm a t γ y p] at hg
    exact hg)
  rw [Keys.cells_wk, ← Assn.and_pure_star_eq Assn.isPure_fresh, Std.emp_star] at o
  have f := ValidReg.new Std.equivariant Std.noInvent Heap.w1 o
  exact same_producers f ⟨trivial, trivial, trivial⟩ v ⟨trivial, trivial, trivial⟩ (Keys.fixed a n)
    (unique_named e) r

theorem log_post {U : Assn Md (Addr :: Γ)} (γ : (Md).env Γ) {b : RTm Md Γ k .reg}
    {d : (Md).lab k → (Md).T ((Md).lab l)} (h : Tree.bind (b.den γ) d = r.den γ) :
    Tree.bind ((logKey U b).den γ) d = (logKey U r).den γ := by
  rw [log_bind U b, Tree.bind_assoc, log_bind U r]
  congr 1
  funext x
  exact h

theorem fresh_agree (a : Keys Γ) (t : RTm Md (Addr :: Addr :: Γ) k .reg)
    (r : RTm Md (Addr :: Γ) l .reg) :
    AgreeReg (.new (logKey (a.wk.pick t) r))
      (logKey (a.pick (.new (t.ren Ren.swap))) (.new r)) (P.star (a.cells none)) := by
  rintro γ w ⟨h, b, u, ⟨n, _, p⟩, j⟩
  have g := (log_fresh a t n r).frame P γ w ⟨b, h, ⟨n, Or.inr rfl, p⟩, u, join_comm j⟩
  let d := (RTm.lam r).den γ
  have unit (x : N) : Tree.bind ((here N Γ).den (γ, x)) d = r.den (γ, x) := by
    rw [here, RTm.den, RTm.den, Model.val_var, Tree.ret_bind]; rfl
  have one : Tree.bind ((RTm.new (here N Γ)).den γ) d = (RTm.new r).den γ := by
    rw [RTm.den, RTm.den, Tree.bind_assoc]
    congr 1
    funext x
    exact unit x
  have two : Tree.bind ((RTm.new (logKey (a.wk.pick t) (here N Γ))).den γ) d =
      (RTm.new (logKey (a.wk.pick t) r)).den γ := by
    rw [RTm.den, RTm.den, Tree.bind_assoc]
    congr 1
    funext x
    exact log_post (r := r) (b := here N Γ) (γ, x) (unit x)
  rw [← two, ← log_post (U := a.pick (.new (t.ren Ren.swap))) γ one]
  exact g

def bothNames (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) :
    RTm (model N) (Addr :: Addr :: Γ) (.arr (.prod Addr Addr)) .reg :=
  .app .stoup (.pair (.var (.s .z)) (.var .z))

theorem den_names (γ : (Md).env Γ) (x y : N) :
    (bothNames N Γ).den ((γ, x), y) = Tree.ret (x, y) := by
  rw [bothNames, RTm.den, RTm.den, val_pair, Model.val_var, Model.val_var]; rfl

theorem alloc_top {b : RTm Md (Addr :: Γ) l .reg} (v : Tm sig .pure Γ (sig.esrc .alloc))
    (h : ValidReg .part L.wk b .top .none) : ValidReg .part L (.op SEOp.alloc v b) .top .none := by
  have u := (action .alloc v .unit (F := .top) (h.conseq (fun _ _ _ => trivial))).none
  exact u.conseq (fun _ w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp _)⟩)

theorem new_top {b : RTm Md (Addr :: Γ) l .reg} (h : ValidReg .part L.wk b .top .none) :
    ValidReg .part L (.new b) .top .none :=
  (ValidReg.new Std.equivariant Std.noInvent Heap.w1 (h.conseq fun _ _ _ => trivial)).none

theorem alloc_comm (v : Tm sig .pure Γ (sig.esrc .alloc)) (t : RTm Md (Addr :: Addr :: Γ) l .reg) :
    AgreeReg (.new (.op SEOp.alloc v.wk t)) (.op SEOp.alloc v (.new (t.ren Ren.swap))) P := by
  let r := bothNames N Γ
  let left : RTm Md Γ (.arr (.prod Addr Addr)) .reg := RTm.new (.op SEOp.alloc v.wk r)
  let right : RTm Md Γ (.arr (.prod Addr Addr)) .reg := RTm.op SEOp.alloc v (.new (r.ren Ren.swap))
  let K : LTyR Md Γ (.arr (.prod Addr Addr)) := .arr _ .top .none
  have ret (v : Tm sig .pure (Addr :: Addr :: Γ) (.prod Addr Addr)) :
      ValidReg .part K.wk.wk (.app .stoup v) .top .none :=
    ValidReg.app (ValidLab.stoup _ _) v
  have hl : ValidReg .part K left .top .none := new_top (alloc_top _ (ret _))
  have hr : ValidReg .part K right .top .none := alloc_top _ (new_top (ret _))
  have he := AgreeReg.newCommOp Std.equivariant Std.noInvent Heap.w1 hl hr
  intro γ
  let d := fun p : N × N => t.den ((γ, p.1), p.2)
  have hd : FunSupports (↑(supp (𝔸 := N) γ) : Set N) d :=
    funSupports_cont₂ t γ id id (fun _ _ => rfl) (fun _ _ => rfl)
  have eq₁ : Tree.bind (left.den γ) d = (RTm.new (I := Md) (.op SEOp.alloc v.wk t)).den γ := by
    unfold left
    rw [RTm.den, RTm.den, Tree.bind_assoc]
    congr 1
    funext x
    rw [RTm.den, RTm.den, Tree.bind_assoc]
    congr 1
    funext y
    rw [show r = bothNames N Γ from rfl, den_names, Tree.ret_bind]
  have eq₂ : Tree.bind (right.den γ) d = (RTm.op (I := Md) SEOp.alloc v (.new (t.ren Ren.swap))).den γ := by
    unfold right
    rw [RTm.den, RTm.den, Tree.bind_assoc]
    congr 1
    funext y
    rw [RTm.den, RTm.den, Tree.bind_assoc]
    congr 1
    funext x
    rw [RTm.den_swap, RTm.den_swap, show r = bothNames N Γ from rfl, den_names, Tree.ret_bind]
  rw [← eq₁, ← eq₂]
  have g := Machine.Agree.bind (Machine.withGhost_equivariant Std.equivariant)
    (Machine.withGhost_noInvent Std.noInvent Heap.w1) (left.supports_den γ) (right.supports_den γ)
    hd hd (K.supports_post γ) (hl γ).triple (he γ) (fun _ _ _ _ _ _ => rfl)
  exact fun w _ => g w trivial

theorem new_op {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {t : RTm Md (sig.etrg f :: Addr :: Γ) l .reg}
    (b : Interpreted (.reg .part L (.new (.op f v.wk t)) P ε))
    (c : Interpreted (.reg .part L (.op f v (.new (t.ren Ren.swap))) P δ)) :
    Interpreted (.eqReg L (.new (.op f v.wk t)) (.op f v (.new (t.ren Ren.swap))) P) := by
  intro a
  have x := b a none Keys.permit
  have y := c a none Keys.permit
  refine ⟨x.none, y.none, ?_⟩
  simp only [instrument, instrument_swap] at x y ⊢
  cases f <;> try exact AgreeReg.newCommOp Std.equivariant Std.noInvent Heap.w1 x y
  exact (fresh_agree a t _).trans (log_agree (alloc_comm v _))

end Proofs

end SSA.BasePreservation.InlineModel
