module

public import Silmaril.SSA.RestrictiveExits.Divergence.Defs
public import Silmaril.SSA.RestrictiveExits.ReadOnly.Thms
public import Silmaril.SSA.RestrictiveExits.Uniform.Thms
public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Represent

/-! Operational characterization of the two domains at a fixed exclusion sort. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Divergence.Arguments
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)

variable {L : LTyR (thr N).parts Γ l} {P : CAssn (thr N) Γ} {ε : Fx}
  {r s : Reg sig Γ l} {γ : (model N).env Γ} {g : Owned (thr N)}

private def domain (B : sig.Ty) (L : LTyR (thr N).parts Γ l) (r : Reg sig Γ l) : CAssn T Γ :=
  ⟨fun γ => Terminating.twp (specs N) B (r.emb T) γ (L.at γ) (),
    fun π γ g a => Terminating.Arguments.perm π (r.emb T) γ (LTyR.at_smul_mem π L γ) () g a⟩

private theorem admitted (B : sig.Ty) : Terminating.Admitted (specs N) B L r (domain B L r) :=
  fun _ _ _ h => h

private theorem no_div (d : D (.reg .tot L (r.emb T) P ε)) (a : g ∈ P.sat γ) : ¬ MayDiverge r γ g := by
  have v := CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
    (teqEq N) sat_teqEq_inner keepsEff_teqEq d
  exact v.1.not_diverges_cut equivariant noInvent Heap.w1 a
    Finset.subset_union_left Finset.subset_union_right

theorem twp_iff (B : sig.Ty) (L : LTyR (thr N).parts Γ l) (r : Reg sig Γ l) (γ : (I).env Γ) (g : Owned T) :
    g ∈ Terminating.twp (specs N) B (r.emb T) γ (L.at γ) () ↔
      g ∈ wp (specs N) B (r.emb T) γ (L.at γ) () ∧ ¬ MayDiverge r γ g := by
  constructor
  · intro h
    have k := admitted (L := L) (r := r) B
    obtain ⟨_, d⟩ := Terminating.heap_reg_iff.mpr ⟨B, k⟩
    exact ⟨k.partial γ () h, no_div d h⟩
  · rintro ⟨h, nd⟩
    obtain ⟨_, d⟩ := type_reg (𝓔 := eff N) (Ax := ax N) (Proofs.reg_self (specs N) B L r)
    have v := CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
      (teqEq N) sat_teqEq_inner keepsEff_teqEq d
    have k := v.1 γ g h _ Finset.subset_union_left Finset.subset_union_right
    exact ReadOnly.inductive_of_no_divergence (k.not_faults_cut (Model.mt_equivariant equivariant)
      (Model.mt_noInvent noInvent Heap.w1) (join_emp _)) nd h

theorem total_reg_iff :
    D (.reg .tot L (r.emb T) P ε) ↔
      D (.reg .part L (r.emb T) P ε) ∧ ∀ γ g, g ∈ P.sat γ → ¬ MayDiverge r γ g := by
  refine ⟨fun d => ⟨.forgetReg d, fun _ _ h => no_div d h⟩, ?_⟩
  rintro ⟨d, nd⟩
  obtain ⟨B, i⟩ := Allocating.heap_admits (u := r) (L := L) (M := P) ⟨ε, d⟩
  have j : Terminating.Admitted (specs N) B L r P :=
    fun γ _ g h => (twp_iff B L r γ g).mpr ⟨i γ () h, nd γ g h⟩
  obtain ⟨_, t⟩ := Terminating.heap_reg_iff.mpr ⟨B, j⟩
  exact .eqEffectReg .tot t (.reflReg d) d

theorem agree (e : LEqv r s) (d : D (.reg .part L (r.emb T) P ε)) (i : g ∈ P.sat γ) :
    MayDiverge r γ g ↔ MayDiverge s γ g := by
  obtain ⟨B, a⟩ := Allocating.heap_admits (u := r) (L := L) (M := P) ⟨ε, d⟩
  have h := twp_iff B L r γ g
  rw [Terminating.twp_equal e, twp_iff B L s γ g, ← Uniform.wp_equal e] at h
  exact not_iff_not.mp ⟨fun nd => (h.mpr ⟨a γ () i, nd⟩).2, fun nd => (h.mp ⟨a γ () i, nd⟩).2⟩

theorem equation_reg_iff {b : Bool} (e : LEqv r s) (d : D (.reg .part L (r.emb T) P ε)) :
    D (.eqReg b L (r.emb T) (s.emb T) P) ↔ D (.eqReg b L (r.emb T) (s.emb T) (region r P)) := by
  refine ⟨fun h => .eqConseq h (fun _ _ i => i.1), fun h => ?_⟩
  obtain ⟨B, a⟩ := Allocating.heap_admits (u := r) (L := L) (M := P) ⟨ε, d⟩
  apply CDer.eqConseq (.eqOr (Terminating.heap_lift e (admitted B)) h)
  intro γ g i
  by_cases k : MayDiverge r γ g
  · exact .inr ⟨i, k⟩
  · exact .inl ((twp_iff B L r γ g).mpr ⟨a γ () i, k⟩)

end Silmaril.SSA.RestrictiveExits.Divergence.Arguments
