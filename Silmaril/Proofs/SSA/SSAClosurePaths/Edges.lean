module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Plan
public import Silmaril.Proofs.SSA.SSAClosurePaths.Graph

/-! A successful transition follows the numbered target of a written jump. -/

public section

namespace SSA.Closure.Paths.Proofs

open SSA.Ord Graph

variable {M : Schema} {I : Runtime M} {Γ L K Δ J : Ctx M.sig}
    {Q : Iface M.sig Γ L} {keep : Lab Q.N → Prop} {D : Q.KLab keep → Option (Q.KLab keep)}
    {w : Word I}

private theorem locals_clean (b : Blk M.sig Γ Δ J) (γ : I.ctx Γ) {δ}
    (h : (locals I b γ).Exec w δ) : none ∉ w := by
  induction b generalizing w with
  | end_ => cases h; simp
  | let_ _ _ i | letpair _ _ i | pop _ _ _ i => exact i _ h
  | eop _ _ _ i =>
    obtain ⟨_, _, rfl, hz⟩ := Plan.ask_iff.mp h
    simpa using i _ hz

private theorem address {ν} (s : Bank I Q keep D K ν) {p : PC I Q keep D}
    {A : M.sig.Ty} (i : Var K A) (v : I.val A) (h : s.lookup (.mk i v) = .inr p) :
    ∃ b, p.node = some b ∧ Q.flow.lab b = ⟨A, ν i⟩ := by
  induction s with
  | exits => cases h
  | save old C ch hk sub δ ih =>
    cases i using Var.appCases C
    · rename_i x
      rw [Bank.lookup, cat_l] at h
      cases h
      exact ⟨_, rfl, by erw [Iface.labName, Var.appCases_appL]; rfl⟩
    · rename_i x
      rw [Bank.lookup, cat_r] at h
      erw [Iface.labName, Var.appCases_appR]
      exact ih x h

theorem step_edge (G : Prog Q) {a p : PC I Q keep D} (h : (machine I G).Step a w p) :
    none ∉ w ∧ ∃ b, p.node = some b ∧ Q.flow.edge a.node b := by
  cases a with
  | enter d γ s =>
    cases d with
    | dom n C ch hk hp hi hs ρ hρ κ hκ sub =>
      rw [Machine.Step, machine] at h
      obtain ⟨δ, u, v, hloc, k, rfl⟩ := Plan.bind_iff.mp h
      obtain ⟨rfl, eq⟩ := Plan.done_iff.mp k
      rw [List.append_nil]
      refine ⟨locals_clean _ _ hloc, ?_⟩
      generalize target I _ δ = t at eq
      cases t with
      | mk j x =>
        obtain ⟨b, hb, hl⟩ := address (s.save C ch hk sub δ) (κ j) x eq.symm
        refine ⟨b, hb, ?_⟩
        unfold Flow.edge
        rw [hl, hκ]
        exact ⟨j, rfl⟩

end SSA.Closure.Paths.Proofs
