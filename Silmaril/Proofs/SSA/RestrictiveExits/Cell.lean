module

public import Silmaril.SSA.RestrictiveExits.Heap

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std Cell
open ConcurrentSyntax (BasicEq)

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg

local instance : SepAlg (LPart ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (LPart ℕ (Heap ℕ) (thr ℕ).Fml)).toSepAlg

variable {Axs : CAx (thr ℕ)} {b : Bool}

theorem live (γ : (model ℕ).env ctx) : ∃ w, w ∈ cell.sat γ := by
  refine ⟨((Heap.single ((model ℕ).val loc γ) ((model ℕ).val zero γ), emp), .none), rfl, rfl, rfl⟩

theorem disposal : Admits (specs ℕ) .unit done (dispose.emb (thr ℕ)) cell := by
  intro γ _ w hw
  refine ⟨(), (), w, emp, ⟨⟨_, hw.1⟩, hw.2⟩, ?_, join_emp w⟩
  intro x _ u hu v hj
  have he : u = emp := Prod.ext (Prod.ext hu.1 hu.2.1) hu.2.2
  exact (join_func hj (join_emp u)).trans he

theorem calculation : BasicEq expanded dispose := by
  refine .op_congr (by decide) _ (.refl _) (.trans (by decide) (.slet_beta (by decide) _ _) ?_)
  exact .app_congr (by decide) (.fst_pair (by decide) _ _) (.refl _)

theorem no_frame (F : CAssn (thr ℕ) ctx) (hin : cell.Entails (Assn.top.star F)) :
    ¬ ∀ γ e, (Assn.top.star F).sat γ ⊆ done.at γ e := by
  intro hout
  let γ : (model ℕ).env ctx := ((), 0)
  obtain ⟨w, hw⟩ := live γ
  have he : w = emp := hout γ () (hin γ hw)
  have hc : w.1.1 = Heap.single ((model ℕ).val loc γ) ((model ℕ).val zero γ) := hw.1
  have mem : (model ℕ).val loc γ ∈ w.1.1.dom := by rw [hc]; exact mem_dom_single _ _
  rw [he] at mem
  exact Finset.notMem_empty _ mem

theorem dispose_typed : TypedOn (specs ℕ) (eff ℕ) Axs CRule.NoEqEffect .part done dispose cell := by
  have h : CDerOn (specs ℕ) (eff ℕ) Axs CRule.NoEqEffect
      (.reg .part done (dispose.emb (thr ℕ))
        ((liftA (thr ℕ) (((specs ℕ).sp .free).preAt loc .unit)).star .emp)
        ((eff ℕ).seq ((eff ℕ).act .free loc) (eff ℕ).inhale)) := by
    refine CDerOn.op (Sg := specs ℕ) (𝓔 := eff ℕ) (L := done) (f := SEOp.free)
      (ε := (eff ℕ).inhale) (F := .emp) (by decide) .part loc .unit ?_
    refine .conseq (by decide) _ (.app (L := done.wk) (by decide) _
      (.stoup (by decide) _) .unit ⟨id, id, id⟩) ?_
    rintro γ w ⟨u, _, hu, rfl, hj⟩
    exact (join_func hj (join_emp u)).trans (Prod.ext (Prod.ext hu.1 hu.2.1) hu.2.2)
  exact ⟨_, .conseq (by decide) _ h fun _ w hw => ⟨w, emp, ⟨⟨_, hw.1⟩, hw.2⟩, rfl, join_emp w⟩⟩

theorem dispose_eq : CDer (specs ℕ) (eff ℕ) Axs
    (.eqReg b done (dispose.emb (thr ℕ)) (expanded.emb (thr ℕ)) cell) :=
  lift_std (.symm (by decide) calculation) dispose_typed

theorem loose_valid (f : SEOp) : (loose.sp f).Valid (loose.fresh f) := by
  cases f with
  | read =>
    intro a g w hw d h hj
    obtain ⟨o, hs, hn, hp⟩ := specs_valid .read a g w hw d h hj
    refine ⟨o, hs, hn, fun r hr => ?_⟩
    obtain ⟨A, x, u, v, he, hd, hj, _, hk, hf⟩ := hp r hr
    exact ⟨A, x, u, v, he, hd, hj, trivial, hk, hf⟩
  | write | alloc | free | ch => exact specs_valid _

private def start : LTyR (thr ℕ).parts ctx ret := .arr _ .top .one

private theorem peek_ro : CDer loose (eff ℕ) Axs (.reg .part start (peek.emb (thr ℕ)) cell Fx.one) := by
  have h : CDer loose (eff ℕ) Axs (.reg .part start (peek.emb (thr ℕ)) (cell.star .emp)
      ((eff ℕ).seq ((eff ℕ).act .read loc) (eff ℕ).one)) := by
    refine CDer.op (Sg := loose) (𝓔 := eff ℕ) (L := start) (f := SEOp.read)
      (ε := (eff ℕ).one) (F := .emp) .part loc zero ?_
    refine .conseq _ (.app (L := start.wk) _ (.stoup _) .unit ⟨id, id, id⟩) ?_
    exact fun _ _ _ => trivial
  refine .subEffectReg _ (.conseq _ h fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩) ?_
  exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

theorem peek_typed : Typed loose (eff ℕ) Axs keep peek cell := by
  have h := CDer.roInv .part (peek_ro (Axs := Axs)) trivial cell .emp (eff ℕ).one
  refine ⟨_, .narrowReg .part (.conseq .part h (fun _ w hw => ⟨w, emp, ⟨hw, hw⟩, rfl, join_emp w⟩)) ?_⟩
  refine .arr ?_ ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  rintro γ w ⟨u, e, ⟨_, hu⟩, rfl, hj⟩
  rwa [join_func hj (join_emp u)]

theorem peek_not_admitted (B : sig.Ty) : ¬ Admits loose B keep (peek.emb (thr ℕ)) cell := by
  intro h
  let γ : (model ℕ).env ctx := ((), 0)
  obtain ⟨w, hw⟩ := live γ
  obtain ⟨g, z, q, d, hp, post, hj⟩ := h γ () hw
  have hd := post g (fun hf => by cases hf) emp ⟨trivial, rfl, rfl⟩ d (join_comm (join_emp d))
  have mem₁ : (model ℕ).val loc γ ∈ q.1.1.dom := by
    have he : q.1.1 = Heap.single ((model ℕ).val loc γ) g := hp.1
    rw [he]; exact mem_dom_single _ _
  have mem₂ : (model ℕ).val loc γ ∈ d.1.1.dom := by
    have he : d.1.1 = Heap.single ((model ℕ).val loc γ) ((model ℕ).val zero γ) := hd.1
    rw [he]; exact mem_dom_single _ _
  exact Finset.disjoint_left.mp hj.1.1.1 mem₁ mem₂

theorem peek_beta : CDer loose (eff ℕ) Axs
    (.eqReg b keep ((LTm.slet .stoup peek).emb (thr ℕ)) (peek.emb (thr ℕ)) cell) := by
  have d := (peek_typed (Axs := Axs)).choose_spec
  have a : LAx (.slet .stoup peek) peek := by
    simpa only [LTm.ssubst_stoup] using LAx.slet_beta .stoup peek
  exact a.cder_reg (.sletReg _ (.stoup _) d) d

theorem peek_requires_inv {R : CRule → Prop} {μ : Mode}
    (h : TypedOn loose (eff ℕ) Axs R μ keep peek cell) : R .roInv := by
  by_contra no
  obtain ⟨B, hb⟩ := RestrictiveExits.without_inv no h
  exact peek_not_admitted B hb

end Silmaril.SSA.RestrictiveExits.Proofs
