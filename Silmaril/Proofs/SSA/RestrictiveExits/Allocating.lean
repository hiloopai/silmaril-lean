module

public import Silmaril.Proofs.SSA.RestrictiveExits.RelatedLoop
public import Silmaril.Proofs.SSA.RestrictiveExits.Precise

/-! At each use of roInv, soundness of the subderivation supplies safety
and exact heap restoration. No condition on the abstract exit assertions. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Proofs.Allocation

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}

open _root_.SSA.Conservativity

variable {R : CRule → Prop} {μ : Mode} {p : sig.CTy} {u : LTm sig Γ l p}
  {L : LTyR (thr 𝔸).parts Γ l} {M : Refinement (thr 𝔸) Γ p}

theorem wp_read_only {r : CTm (thr 𝔸) Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ} {B : sig.Ty} {γ : (model 𝔸).env Γ} {g : Owned (thr 𝔸)}
    {Q : Family (thr 𝔸) ((model 𝔸).lab l)}
    (h : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r P ε))
    (ro : (eff 𝔸).pred .ro ε) (hp : g ∈ P.sat γ)
    (hw : g ∈ wp (specs 𝔸) B r γ Q ()) :
    g ∈ wp (specs 𝔸) B r γ (fun x => Q x ∩ {g}) () := by
  have valid := CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
    (teqEq 𝔸) sat_teqEq_inner keepsEff_teqEq h
  have safe : CValidReg L r P := by
    cases μ
    · exact valid.1
    · exact CValidRegT.forget valid.1
  let D := supp (𝔸 := 𝔸) γ ∪ supp g.1
  have hs := safe γ g hp D Finset.subset_union_left Finset.subset_union_right
  have hr := valid.2 .ro ro γ g hp D Finset.subset_union_left Finset.subset_union_right
  obtain ⟨E, hE⟩ := World.env_self Γ γ
  let w := World.initial (E ∪ supp (𝔸 := 𝔸) g.1.1)
  have init : w.Cells g.1.1 g.1.1 :=
    (World.Cells.self _).mono (World.initial_le Finset.subset_union_right)
  have env : w.env Γ γ γ := World.env_mono (World.initial_le Finset.subset_union_left) hE
  have run : Tracks g w (Tree.bind (tree r γ ()) Tree.ret) g := by
    rw [Tree.bind_ret]
    refine ⟨rfl, rfl, _, D, init, hs.conseq (fun _ => Set.subset_univ _) (fun _ => le_rfl), ?_⟩
    intro D' e v he
    obtain ⟨x, eq, _, hv⟩ := hr.ro_ends Finset.subset_union_right D' e v he
    exact ⟨x, eq, hv⟩
  refine mono r γ ?_ () (pull r env Tree.ret _ (x := ()) trivial run hw)
  rintro e v ⟨hq, u, x, m, _, rt⟩
  exact ⟨hq, rt.ret (init.mono m)⟩

private theorem by_match : Reinforce (specs 𝔸) (eff 𝔸) (ax 𝔸) R .off (fun _ => True) := by
  intro Γ l μ B r L P H ε γ g _ h ro _ hp hf hw
  refine mono r γ ?_ () (wp_read_only h.toCDer ro hp hw)
  rintro e v ⟨⟨hl, _⟩, eq⟩
  change v = g at eq
  subst v
  exact ⟨by rw [LTyR.at_and]; exact ⟨hl, hf⟩, False.elim⟩

theorem heap_on (d : TypedOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R μ L u M) :
    ∃ B, Admits (specs 𝔸) B L (u.emb (thr 𝔸)) M :=
  admitBy by_match (fun _ => id) (fun _ _ _ no => no.elim)
    (ConcurrentSyntax.within_all (fun _ => True) (fun _ => trivial) u) d

end Silmaril.SSA.RestrictiveExits.Proofs.Allocation
