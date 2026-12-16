module

public import Silmaril.SSA.StoupRead.Defs
import Silmaril.Proofs.SSA.StoupRead.Domain

/-! # A standard read around an imprecise unit observation -/

public section

namespace Silmaril.SSA.StoupRead.Proofs

open _root_.SSA Nom Ref SepAlg RefinedConcurrent
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Γ : Ctx Std.sig} {Ax : CAx (Std.thr 𝔸)}

private theorem impossible (v : Tm Std.sig .pure Γ (.base .loc))
    (γ : (Std.model 𝔸).env Γ) (a : 𝔸) :
    ¬ Admits ((readObserve v).ssubst (.lam (A := .unit) (readJump v.wk))) γ () {a} := by
  rintro ⟨_, b, x, h, D, ⟨z, rfl⟩, hd, hs, go⟩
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

private theorem observe_type (μ : Mode) (v : Tm Std.sig .pure Γ (.base .loc)) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg μ (.arr .unit .top Fx.one)
      (readObserve v) (owned v) Fx.one) := by
  have h : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg μ (.arr .unit .top Fx.one)
      (readObserve v) ((owned v).star .emp) (Fx.one.both (Fx.one.both Fx.one))) := by
    refine .op (𝓔 := Std.eff 𝔸) (Sg := Std.specs 𝔸) μ (f := Std.SEOp.read)
      (ε := Fx.one.both Fx.one) v (Std.numT 0) ?_
    refine .conseq _ (.observe (𝓔 := Std.eff 𝔸) μ (P := someZero) (F := .emp)
      (ε := Fx.one) .unit ?_ ?_) ?_
    · intro γ _ _ _ _ _ x y _ _ _ _
      cases x; cases y; rfl
    · exact .conseq _ (.app _ (.stoup _) .unit (Fx.one_le _)) (fun _ _ _ => trivial)
    · rintro ⟨γ, b⟩ w ⟨p, q, ⟨⟨_, hp⟩, hp'⟩, hq, j⟩
      refine ⟨p, q, ⟨⟨(Std.model 𝔸).val v γ, ?_⟩, hp'⟩, hq, j⟩
      rw [← Std.val_numT 0 γ]
      exact hp
  rw [Std.star_emp] at h
  exact .subEffectReg _ h (Fx.le_both (Fx.le_refl _) (Fx.le_both (Fx.le_refl _) (Fx.le_refl _)))

private theorem jump_type (μ : Mode) (v : Tm Std.sig .pure Γ (.base .loc)) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg μ (.arr .unit .top Fx.one)
      (readJump v) (owned v) Fx.one) := by
  have h : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg μ (.arr .unit .top Fx.one)
      (readJump v) ((owned v).star .emp) (Fx.one.both Fx.one)) := by
    refine .op (𝓔 := Std.eff 𝔸) (Sg := Std.specs 𝔸) μ (f := Std.SEOp.read) (ε := Fx.one) v (Std.numT 0) ?_
    exact .conseq _ (.app _ (.stoup _) .unit (Fx.one_le _)) (fun _ _ _ => trivial)
  rw [Std.star_emp] at h
  exact .subEffectReg _ h (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))

private theorem singleton_owned :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let Q := owned (𝔸 := 𝔸) v
    ∃ γ z, z ∈ Q.sat γ ∧ z.1.1.dom = {γ.2} := by
  intro v Q
  obtain ⟨a⟩ := (inferInstance : Nonempty 𝔸)
  let z : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸) := ((Heap.single a (.num 0), emp), emp)
  have hz : z ∈ Q.sat (PUnit.unit, a) := by
    refine ⟨?_, rfl, rfl⟩
    simp [z, v, Std.pt, Std.numT, Ref.Model.val, Ref.Model.var, Std.pop]
  exact ⟨_, z, hz, rfl⟩

/-- With valid triples and no custom equations, unrestricted (S4) fails
    even from two total typings. The result cannot be typed at any effect. -/
theorem standard_fails (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let T := Std.thr 𝔸
    let Sg := Std.specs 𝔸
    let 𝓔 := Std.eff 𝔸
    let Ax : CAx T := fun _ _ _ _ => False
    let L := LTyR.arr (I := T.parts) .unit .top Fx.one
    let r := readObserve (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    ∃ M ε, CDer Sg 𝓔 Ax (.reg .tot M r Q ε) ∧ CDer Sg 𝓔 Ax (.lab .tot L t M) ∧
      (∀ μ δ, ¬ CDer Sg 𝓔 Ax (.reg μ L (r.ssubst t) Q δ)) ∧
      (∀ b s, ¬ CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) s Q)) := by
  intro v T Sg 𝓔 Ax L r t Q
  have hr := observe_type (Ax := Ax) .tot v
  have hr' := CDer.roInv .tot hr trivial Q .emp Fx.one
  refine ⟨_, _, .conseq _ hr' ?_, ?_, ?_⟩
  · exact fun _ p hp => ⟨p, emp, ⟨hp, hp⟩, rfl, join_emp p⟩
  · have ht := jump_type (Ax := Ax) .tot (v.wk (B := .unit))
    refine .subLab .tot (.lam .tot ht) (.arr ?_ (Fx.one_le _))
    rintro ⟨γ, a⟩ z ⟨p, b, ⟨_, hp⟩, rfl, j⟩
    obtain rfl := join_func j (join_emp p)
    change z ∈ (liftA (Std.thr 𝔸) (Std.pt (.var (.s .z)) (Std.numT 0))).sat (γ, a)
    rw [← Std.pt_wk_num]
    exact hp
  · obtain ⟨γ, z, hz, hc⟩ := singleton_owned (𝔸 := 𝔸)
    have bad : ¬ RegBound (r.ssubst t) Q := by
      intro hb
      have b := hb _ z hz
      rw [hc] at b
      exact impossible v γ γ.2 b
    exact ⟨fun _ _ h => bad (necessary h), fun _ _ h => bad (necessary h).1⟩

/-- Abstracting the first region refutes the label version as well. -/
theorem label_standard_fails (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let T := Std.thr 𝔸
    let Sg := Std.specs 𝔸
    let 𝓔 := Std.eff 𝔸
    let Ax : CAx T := fun _ _ _ _ => False
    let L := LTyR.arr (I := T.parts) .unit .top Fx.one
    let r := readObserve (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    let u := CTm.lam (A := .unit) r.wk
    ∃ M φ, CDer Sg 𝓔 Ax (.lab .tot M u (.arr .unit Q.wk φ)) ∧ CDer Sg 𝓔 Ax (.lab .tot L t M) ∧
      (∀ μ ψ, ¬ CDer Sg 𝓔 Ax (.lab μ L (u.ssubst t) (.arr .unit Q.wk ψ))) ∧
      (∀ b s ψ, ¬ CDer Sg 𝓔 Ax (.eqLab b L (u.ssubst t) s (.arr .unit Q.wk ψ))) := by
  intro v T Sg 𝓔 Ax L r t Q u
  obtain ⟨M, ε, hr, ht, _⟩ := standard_fails 𝔸
  have hA : CAx.SubstClosed Ax := by intro _ _ _ _ _ _ _ _ h; exact h.elim
  have ha' : CLaw.SubstClosed 𝓔 Ax := CLaw.substClosed @hA
  have hw := CDer.wk_reg (Sg := Sg) (𝓔 := 𝓔) (Ax := Ax) @ha' hr .unit
  refine ⟨M, _, .lam .tot hw, ht, ?_⟩
  obtain ⟨γ, z, hz, hc⟩ := singleton_owned (𝔸 := 𝔸)
  have bad (φ : Fx) : ¬ LabBound (u.ssubst t) (.arr .unit Q.wk φ) := by
    intro hb
    have b := hb γ PUnit.unit z hz
    rw [hc] at b
    change Admits ((r.wk (A := .unit)).ssubst t.wk) (γ, PUnit.unit) () {γ.2} at b
    rw [← CTm.ssubst_wk] at b
    exact impossible v γ γ.2 ((admits_wk (B := .unit) (r.ssubst t) γ PUnit.unit () _).mp b)
  exact ⟨fun _ φ h => bad φ (necessary h), fun _ _ φ h => bad φ (necessary h).1⟩

end Silmaril.SSA.StoupRead.Proofs
