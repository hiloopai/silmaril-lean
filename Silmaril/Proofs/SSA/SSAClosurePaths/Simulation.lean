module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Stack
public import Silmaril.Proofs.SSA.SSAClosurePaths.Block

/-! Simulate one block: globally named destinations and payloads agree after the write. -/

public section

namespace SSA.Closure.Paths.Proofs

open SSA.Ord Registers

variable {M : Schema} (I : Runtime M) {Γ L : Ctx M.sig} {Q : Iface M.sig Γ L}
    {keep : Lab Q.N → Prop} {D : Q.KLab keep → Option (Q.KLab keep)}

theorem start_link (d : Q.Der keep D Γ Q.inpName L Q.exitName none) (γ : I.ctx Γ) :
    Link (Graph.start I d γ) (start I Q γ) :=
  .enter d () (fun _ _ => trivial) (fun _ _ => rfl) trivial trivial

theorem block_link (G : Prog Q) (r : Flow.Rooted D) {p : Graph.PC I Q keep D} {q : PC I Q}
    (h : Link p q) : Pairs Linked (Graph.machine I G p) (machine I G q) := by
  cases h with
  | @enter Δ μ K ν n d a δ t s ho hread hbefore hs =>
    cases d with
    | dom _ C ch hk hp _ _ ρ hρ κ hκ sub =>
      rw [Graph.machine, machine, (hread.ren ρ _ hρ).load]
      dsimp only
      erw [← ren_push (n.map Subtype.val) ρ a δ]
      refine (block_pairs I _ _ _).bind ?_
      rintro v _ ⟨hv, rfl⟩
      let v' := projected (n.map Subtype.val) ρ v
      have saved : Saved (s.write _ v') (t.save C ch hk sub v) := by
        refine ⟨hs.write r hbefore _, scope_read s _ ρ v μ a δ (hread.write r ho _) hv, ?_⟩
        intro A j
        have e := Flow.sanc_par (par := D) (⟨⟨A, ch j⟩, hk j⟩ : Q.KLab keep)
        rw [hp] at e
        exact ⟨ho.scope e, hbefore.trans e⟩
      apply Pairs.done
      erw [Blk.tmr_ren, target_ren]
      generalize Graph.target I _ _ = u
      cases u with
      | mk i z =>
        have ht := lookup_transfer saved (.mk (κ i) z)
        rw [transfer, hκ] at ht
        exact ht

end SSA.Closure.Paths.Proofs
