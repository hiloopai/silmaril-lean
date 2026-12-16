module

public import Silmaril.SSA.ContextsComparison.Reindex.Defs

/-! # Typed prefixes with a final framed call -/

public section

namespace SSA.ContextsComparison.Reindex.Proofs

open Nom Ref SepAlg Observed
open scoped ProdAlg

section Prefix

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Model A S W} {T : ThrModel I} {G : Ctx S} {B : S.Ty} {l : S.LTy}
  {K : LTyR T.parts (B :: G) l} {P : CAssn T (B :: G)} {J : LTyR T.parts G (.arr B)}
  {L : LTyR T.parts G l} {γ : I.env G} {o : Obs} {token : I.ty B → Obs}
  {D : Finset A} {c : CTm T G (.arr B) .reg}

theorem tail_holed (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 A W)
    (hg : supp γ ⊆ D) (ht : FunSupports (↑D : Set A) token) (pre : TailPre K P J L γ o token)
    {p : Part A W T.Fml} (hp : supp p ⊆ D) (hc : SafeAt J γ D (c.den γ) (p, o)) :
    Pool.Holed I.Mt T.sem (regTy K P) (tail c γ token) (fun _ => postD L γ o) (fun _ => ∅) D p := by
  refine Pool.Holed.bind (X := I.lab l) (ty := regTy K P) (sΨ := D) (Sp := fun _ => ∅)
    (Q₁ := Machine.namesPost (postD J γ o)) (Ψ := fun z r => r .unit ((γ, z), token z))
    (fun _ _ h _ e => ⟨e.1, e.2.trans h⟩) (fun _ _ _ => subset_rfl) (Finset.Subset.refl _) ?_
    (.tree (SafeAt.names hE hW hc hg hp)) ?_
  · intro s r hr π h z
    have hd := fun a ha => h a (Finset.mem_union_left s ha)
    have hs := hr .unit π (fun a ha => h a (Finset.mem_union_right D ha)) ((γ, z), token z)
    let f : I.env (B :: G) × Obs → T.Tr (I.lab l) := r .unit
    change π • f ((γ, z), token z) = f ((π • γ, π • z), π • token z) at hs
    rw [smul_eq_of_fixes_supp (fun a ha => hd a (hg ha)), ht π hd] at hs
    exact hs
  · intro E z v le hz he
    obtain ⟨x, f, j, hm, post⟩ := pre z v he.1
    have hk : supp (𝔸 := A) ((γ, z), token z) ⊆ E := by
      rw [supp_prod, Obs.supp_eq, Finset.union_empty, supp_prod]
      exact Finset.union_subset (hg.trans le) (supp_subset (Tree.supports_ret_iff.mp hz))
    have hv : supp (𝔸 := A) x ⊆ supp v := by
      rw [part_W1 hW x f v j]
      exact Finset.subset_union_left
    exact .hole j hm hk (hv.trans he.2) post

theorem tail_represents (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 A W)
    (hg : supp γ ⊆ D) (ht : FunSupports (↑D : Set A) token) (pre : TailPre K P J L γ o token)
    {F : CAssn T G} {u : W} (hu : supp u ⊆ D) (hm : ((u, emp), o) ∈ F.sat γ)
    (hc : CValidReg J c F) :
    Represents K P (.sletL (.lam .hole) c) L γ o D u (tail c γ token) := by
  have hp : supp (𝔸 := A) ((u, emp) : Part A W T.Fml) ⊆ D := by
    rwa [supp_prod, supp_emp, Finset.union_empty]
  exact ⟨tail_holed hE hW hg ht pre hp (hc γ _ hm D hg hp), fun _ _ _ _ _ _ => rfl⟩

end Prefix

open SSA.Std

local instance tailPart : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

theorem typed_cells : CCtxDer (specs ℤ) (eff ℤ) (ax ℤ) (fun _ => True) (L Δ) cells
    (.reg (L Γ) context initial) := by
  apply CCtxDer.inhale
  apply CCtxDer.narrowReg (CCtxDer.frameReg .hole initial.wk)
  exact SubD.arr (fun _ _ _ => trivial) (Fx.le_refl _)

/-- Under the contract `cells` the very same context even has an exact representative. -/
theorem exact_cells (γ : (model ℤ).env Γ) {D : Finset ℤ} (hg : supp γ ⊆ D) :
    ∃ Φ : Fill → T.Tr Unit, Pool.Holed (model ℤ).Mt T.sem (regTy (L Δ) cells) Φ
      (fun _ => postD (L Γ) γ (Obs.obs ⊤ ∅)) (fun _ => ∅) D emp ∧
      ∀ r : ContextHoles.Filling T Δ (.arr .unit), Φ r.toFill = ContextHoles.eval r.run context γ := by
  let c := CTm.inhale .unit ((cell 0).or (cell 1)) (CTm.retVar T Γ .unit)
  let J : LTyR T.parts Γ (.arr .unit) := .arr .unit (cells.star initial.wk) Fx.one
  have hc : CValidReg J c initial :=
    CValidReg.inhale equivariant Heap.w1 (CValidReg.retVar _ _)
  have guard : TailPre (L Δ) cells J (L Γ) γ (Obs.obs ⊤ ∅) (fun _ => Obs.none) := by
    rintro z p ⟨O, x, f, ⟨hx, ht, _⟩, _, hj⟩
    exact ⟨x.1, f.1, hj.1, ⟨hx, ht, rfl⟩, fun _ _ _ => ⟨∅, trivial⟩⟩
  have he : supp (emp : Heap ℤ) ⊆ D := by rw [supp_emp]; exact Finset.empty_subset _
  have rep := tail_represents (F := initial) equivariant Heap.w1 hg (fun _ _ _ => rfl) guard he ⟨rfl, rfl⟩ hc
  refine ⟨_, rep.1, fun r => ?_⟩
  have den : c.den γ = choose γ := by
    change Tree.bind (choose γ) (fun a => (CTm.retVar T Γ .unit).den (γ, a)) = _
    simp only [CTm.den_retVar, Tree.bind_ret]
  rw [tail, den]
  rfl

end SSA.ContextsComparison.Reindex.Proofs
