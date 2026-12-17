module

public import Silmaril.Proofs.SSA.StandardResetLoop.Productive
public import Silmaril.Proofs.SSA.StandardResetLoop.Domain
public import Silmaril.Proofs.SSA.StandardResetLoop.Select
import Silmaril.SSA.Krishnaswami.Model.GhostHeap.Thms

/-! Repeated refill on an inhabited input distinguishes the actual trees. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

private abbrev small := (triangle.wk (A := U)).fam (sample,.unit)
private abbrev big := (wide.wk (A := U)).fam (sample,.unit)
abbrev tree := loop.den sample .unit

private theorem thin_mark : Mark (inh U small) :=
  ⟨small,rfl,StandardReset.spread (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)⟩

private theorem permitted : ¬ Banned (inh U small) := by
  rintro ⟨_,F,e,w,h,p,k⟩
  cases e
  obtain ⟨_,_,_,h⟩ := h
  rcases h with rfl | rfl | rfl <;> unfold edge at k <;> simp [Heap.set_val, Heap.single_val] at k <;> grind

private theorem banned_big : Banned (inh U big) := by
  obtain ⟨F,e,h⟩ := thin_mark
  cases e
  exact ⟨⟨big,rfl,spread_mono h fun _ t => .inl t⟩,big,rfl,extra 0 1,
    .inr ⟨by decide,rfl⟩,0,by simp [extra,Heap.set_val,Heap.single_val]⟩

/-- The triangle has finite union of supports. A private name of the
opposite edge could be swapped out of that union, a contradiction. -/
private theorem names : supp (𝔸 := ℕ) (edge 1 2) ⊆ supp small := by
  let s : Finset ℕ := supp (edge 0 1) ∪ supp (edge 1 2) ∪ supp (edge 2 0)
  have hs : ∀ q ∈ small.sat .unit, supp (𝔸 := ℕ) q ⊆ s := by
    rintro q ⟨_,_,_,rfl|rfl|rfl⟩
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · exact Finset.subset_union_right
  exact GhostHeap.supp_subset_supp_fam (𝓟 := small) hs member

private theorem refill : May true (I.havocT small) whole false (fun i _ v => i = true ∧ v = whole) := by
  change May true ((Tree.op (exh U small)).bind fun _ => Tree.op (inh U small))
    whole false (fun j _ v => j = true ∧ v = whole)
  rw [←Tree.node_eq_bind,may_node]
  have h : ¬ Banned (exh U small) := by
    rintro ⟨⟨_,e,_⟩,_⟩
    cases congrArg (fun a : A => a.kind) e
  refine ⟨h,fun _ => ⟨∅,.unit,root,{Res.mk ∅ ((PUnit.unit : I.ty U),root)},?_,Set.mem_singleton _,
    Finset.empty_subset _,Finset.disjoint_empty_left _,?_⟩⟩
  · change orFault (exhaleSet small whole) = _
    rw [exhaleSet_eq (StandardReset.precise _) (e := .unit) joined member Heap.w1,orFault_singleton]
    rfl
  dsimp only
  rw [←Tree.bind_ret (Tree.op _),←Tree.node_eq_bind,may_node]
  refine ⟨permitted,fun _ => ⟨∅,.unit,whole,_,rfl,?_,Finset.empty_subset _,
    Finset.disjoint_empty_left _,may_ret.mpr ⟨ite_eq_left thin_mark,rfl⟩⟩⟩
  have nz : supp (𝔸 := ℕ) ((PUnit.unit : I.ty U),edge 1 2) \ supp small = ∅ := by
    rw [supp_prod,Std.supp_punit,Finset.empty_union,Finset.sdiff_eq_empty_iff_subset]
    exact names
  change Res.mk ∅ ((PUnit.unit : I.ty U),whole) ∈ inhaleSet small root
  exact ⟨.unit,edge 1 2,whole,member,joined,by rw [nz]; exact Finset.disjoint_empty_left _,by rw [nz]⟩

private theorem reset {k : sig.LTy} (Q : Assn I (U :: ctx)) (t : RTm I ctx k (.lab L)) :
    (hv Q t).den sample .unit = (I.havocT (Q.wk.fam (sample,.unit))).bind fun _ => t.den sample .unit := by
  change (RTm.havoc Q (.app t.wk (.var .z))).den (sample,.unit) = _
  rw [RTm.den_havoc]
  exact congrArg (fun c => Tree.bind _ fun _ => c) (congrFun (RTm.den_lam_eta t sample) .unit)

theorem not_quiet : ¬ Quiet (body.den sample .unit) whole := by
  intro h
  let test := fun i (_ : I.lab (.prod L L)) (_ : W) => i = true
  have m : May true (body.den sample .unit) whole false test := by
    unfold body
    rw [reset,may_bind]
    exact may_mono refill fun _ _ _ p => may_ret.mpr p.1
  have raw := (h.2 false ∅ test (fun _ _ _ _ _ p => p)).mp m
  obtain ⟨_,_,_,_,_,rfl,bad⟩ := scan_exists (raw_bit raw)
  exact Bool.false_ne_true bad

private theorem unfolds : tree = (I.havocT small).bind fun _ => tree := by
  change Tree.bind (Tree.dagger (body.den sample) .unit) Tree.ret = _
  unfold body
  rw [Tree.dagger_fix,Tree.bind_assoc,reset,Tree.bind_assoc]
  congr 1
  funext _
  rw [show (RTm.snd .stoup : RTm I ctx (.prod L L) (.lab L)).den sample .unit =
    Tree.ret (.inr .unit) from rfl,Tree.ret_bind]
  rfl

theorem distinguishes : Productive tree whole ∧ ¬ Productive ((hv wide loop).den sample .unit) whole := by
  constructor
  · refine ⟨fun t w => t = tree ∧ w = whole,⟨rfl,rfl⟩,?_⟩
    rintro _ _ ⟨rfl,rfl⟩
    nth_rw 2 [unfolds]
    exact may_then (may_mono refill fun _ _ _ ⟨p,q⟩ => .now ⟨p,rfl,q⟩)
  · rw [reset]
    unfold Model.havocT
    rw [Tree.bind_assoc]
    change ¬ Productive ((Tree.op (exh U big)).bind fun _ =>
      (Tree.op (inh U big)).bind fun _ => tree) whole
    rw [←Tree.node_eq_bind,productive_node]
    rintro ⟨_,s⟩
    obtain ⟨_,_,_,_,_,_,_,_,p⟩ := s ∅
    rw [←Tree.node_eq_bind,productive_node] at p
    exact p.1 banned_big

end SSA.StandardResetLoop.Proofs
