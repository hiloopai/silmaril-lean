module

public import Silmaril.Proofs.SSA.StandardResetLoop.Names

/-! Relating predicate transformers to fresh nominal exit representatives. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {X : Type} [Nominal ℕ X] {z i : Bool} {c : I.T X} {w : W} {P Q : Bool → X → W → Prop}
  {D S : Finset ℕ}

theorem may_step {a : A} {k : I.sig.R a → I.T X} {B O y u} (ok : ¬ ban z a)
    (e : I.M.step a w = some O) (h : Res.mk B (y,u) ∈ O)
    (t : Supports (↑S : Set ℕ) (Tree.node a k)) (b : Disjoint B S)
    (p : Stable D P) (d : Disjoint B D) (m : May z (k y) u (flag z a i) P) :
    May z (Tree.node a k) w i P := by
  refine may_node.mpr ⟨ok,?_⟩
  intro F
  obtain ⟨C,⟨x,v⟩,eq,f⟩ := Res.exists_rep_disjoint (Res.mk B (y,u)) ((S ∪ D) ∪ F)
  obtain ⟨g,f⟩ := Finset.disjoint_union_right.mp f
  obtain ⟨π,hπ,fπ,_⟩ := Res.exists_perm_of_mk_eq eq (S ∪ D) (Finset.disjoint_union_right.mpr ⟨b,d⟩) g
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hπ
  have s : Fixes π S := fun n h => fπ n (Finset.mem_union_left _ h)
  have hk : π • k y = k (π • y) := by
    have j := Tree.smul_sub π (Tree.node a k) a y
    rw [Tree.node_sub,t π s] at j
    cases a with
    | mk l v =>
      have hv := Tree.supports_node_act t π s
      change ActSig.Act.mk (S := I.sig) l (π • v) = ⟨l,v⟩ at hv
      have hv' : π • v = v := by injection hv
      change π • k y = (Tree.node ⟨l,v⟩ k).sub ⟨l,π • v⟩ (π • y) at j
      rwa [hv',Tree.node_sub] at j
  refine ⟨C ∩ supp (π • y,π • u),π • y,π • u,O,e,?_,Finset.inter_subset_right,
    f.mono_left Finset.inter_subset_left,?_⟩
  · rwa [Res.mk_inter_supp,←eq]
  dsimp only
  rw [←hk]
  exact may_perm p (fun n h => fπ n (Finset.mem_union_right _ h)) m

/-- Select a real exit, fresh for D, that can be retested against any
D-supported predicate. The original predicate need not have support. -/
theorem select (h : May z c w i P) (s : Supports (↑S : Set ℕ) c) (D : Finset ℕ) :
    ∃ B x v j, I.M.Exits c w B x v ∧ Disjoint B D ∧ P j x v ∧
      ∀ Q, Stable D Q → Q j x v → May z c w i Q := by
  induction h generalizing S with
  | now h =>
    obtain ⟨x,rfl,p⟩ := h
    exact ⟨∅,x,_,_,.ret _ _,Finset.disjoint_empty_left _,p,fun _ _ h => may_ret.mpr h⟩
  | @node i a k w _ ok m _ ih =>
    obtain ⟨B,y,u,O,e,h,b,d,r⟩ := m (D ∪ S ∪ supp w)
    obtain ⟨f,g⟩ := Finset.disjoint_union_right.mp d
    obtain ⟨d,f⟩ := Finset.disjoint_union_right.mp f
    have st : I.M.Step (Tree.node a k) w B (k y) u := ⟨a,k,O,y,rfl,e,h,b,⟨S,s,f⟩,g,rfl⟩
    obtain ⟨T,t⟩ := st.fs s
    obtain ⟨C,x,v,j,l,jd,p,q⟩ := ih y u r t
    exact ⟨_,x,v,j,.step st l,Finset.disjoint_union_left.mpr ⟨d,jd⟩,p,
      fun Q hp u => may_step ok e h s f hp d (q Q hp u)⟩

omit [Nominal ℕ X] in
theorem raw_bit (h : May false c w i P) : May false c w i (fun j x v => j = i ∧ P j x v) := by
  induction h with
  | now h => obtain ⟨x,e,p⟩ := h; exact .now ⟨x,e,rfl,p⟩
  | node ok s _ ih => exact .node ok s ih

theorem raw_of_exit {B x v} (h : I.M.Exits c w B x v) (d : Disjoint B D)
    (p : Stable D P) (q : P i x v) : May false c w i P := by
  induction h with
  | ret => exact may_ret.mpr q
  | step t _ ih =>
    obtain ⟨a,k,O,y,rfl,e,h,_,⟨s,hs,b⟩,_,rfl⟩ := t
    obtain ⟨d,f⟩ := Finset.disjoint_union_left.mp d
    exact may_step id e h hs b p d (ih f q)

theorem transfer {t : I.T X} (s : Supports (↑S : Set ℕ) c) (p : Stable D P)
    (e : ∀ o, I.M.ExitsTo c w o → I.M.ExitsTo t w o) (h : May false c w i P) :
    May false t w i P := by
  obtain ⟨B,x,v,_,hx,b,⟨rfl,q⟩,_⟩ := select (raw_bit h) s D
  obtain ⟨_,_,_,he,eq⟩ := e _ ⟨_,_,_,hx,rfl⟩
  obtain ⟨F,y,u,hy,j,f⟩ := he.exists_rep_disjoint hE D
  obtain ⟨π,k,l,_⟩ := Res.exists_perm_of_mk_eq (eq.trans j) D b f
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
  exact raw_of_exit hy f p (p π l _ _ _ q)

/-- Finite observations reach states satisfying a typed postcondition
on the same visible frame. -/
theorem retest {J U} {T : Finset ℕ} {a g} (ht : I.M.Triple c U J) (s : Supports (↑S : Set ℕ) c)
    (t : Supports (↑T : Set ℕ) J) (ha : a ∈ U) (hw : Join a g w)
    (h : May z c w i P) (p : Stable D Q)
    (f : ∀ j x u v, (x,u) ∈ J → Join u g v → P j x v → Q j x v) : May z c w i Q := by
  obtain ⟨_,x,v,j,e,d,k,l⟩ := select h s ((supp g ∪ T) ∪ D)
  obtain ⟨u,b,m⟩ := ht.exits t ha hw e (d.mono_right Finset.subset_union_left)
  exact l Q (p.mono Finset.subset_union_right) (f j x u v m b k)

end SSA.StandardResetLoop.Proofs
