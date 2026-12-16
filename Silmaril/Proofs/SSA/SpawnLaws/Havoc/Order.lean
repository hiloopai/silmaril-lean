module

public import Silmaril.SSA.SpawnLaws.Havoc.Defs
import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
import Silmaril.Proofs.SSA.SpawnLaws.Havoc.Terms

public section

namespace Silmaril.SSA.SpawnLaws.Havoc.Proofs

open _root_.SSA Nom Ref Std Heap InhalePar SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {k l : 𝔸}

private theorem sound {j : Judg (model 𝔸) (observationEffects (model 𝔸))}
    (h : Der (specs 𝔸) _ j) : j.Valid :=
  h.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 specs_valid (fun _ _ _ _ h => h.elim)

theorem valid : ∃ ε, ValidReg .part (.arr .unit (alternatives 𝔸).wk Fx.one)
    (program 𝔸) (pre 𝔸) ε := by
  obtain ⟨_, h⟩ := typed (𝔸 := 𝔸)
  exact ⟨_, sound h⟩

theorem agree_freeFirst : AgreeReg (program 𝔸) (freeFirst 𝔸) (pre 𝔸) := by
  intro γ
  let I := model 𝔸
  let a := reset 𝔸
  let b := release 𝔸
  obtain ⟨_, da⟩ := reset_typed (𝔸 := 𝔸)
  obtain ⟨_, db⟩ := release_typed (𝔸 := 𝔸)
  have pa := (sound da γ).triple
  have pb := (sound db γ).triple
  have e : I.M.Equivariant := Machine.withGhost_equivariant Std.equivariant
  have i : I.M.NoInvent := Machine.withGhost_noInvent Std.noInvent Heap.w1
  have hl := local_of_noInhale (r := b) trivial release_thr γ
  have hab := I.sch.agree_inter_seq_ghost Std.equivariant Std.noInvent Heap.w1
    (fun a _ _ h => step_nonempty a h) (reset_thr γ) hl pa pb (a.supports_den γ) (b.supports_den γ)
  have hc : Tree.FinSupp 𝔸 (I.sch.inter (a.den γ) (b.den γ)) := by
    exact ⟨_, (Machine.Known.mk (a.supports_den γ) (b.supports_den γ)
      (w := emp) (by rw [NomSepAlg.supp_emp]; exact Finset.empty_subset _)).inter I.sch⟩
  have hp : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      (fun y : Unit => (a.den γ).bind fun x => Tree.ret (x, y)) := by
    intro π hπ y
    rw [Tree.smul_bind, a.supports_den γ π hπ]
    congr 1
    funext x
    rw [Tree.smul_ret, Prod.smul_mk, smul_inv_smul]
  have hs := Tree.supports_bind (b.supports_den γ) hp
  rw [Set.union_self] at hs
  obtain ⟨_, hc⟩ := hc
  have hd : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun _ : Unit × Unit => (Tree.ret () : I.T Unit)) := fun π _ _ => Tree.smul_ret π ()
  have h := Machine.Agree.prefix e i hc hs hd hab
  simp only [Tree.bind_assoc, Tree.ret_bind] at h
  rw [freeFirst, den_ordered]
  exact h

end Silmaril.SSA.SpawnLaws.Havoc.Proofs
