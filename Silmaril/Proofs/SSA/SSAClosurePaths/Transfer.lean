module

public import Silmaril.SSA.SSAClosurePaths.Registers.Defs
public import Silmaril.Proofs.SSA.SSAClosurePaths.Edges

/-! A register step finishes one block and follows an occurrence in its actual terminator. -/

public section

namespace SSA.Closure.Paths.Proofs

open SSA.Ord Registers

variable {M : Schema} {I : Runtime M} {Γ L Δ J : Ctx M.sig} {Q : Iface M.sig Γ L}

private theorem target_occ (t : Tmr M.sig Δ J) (δ : I.ctx Δ) {A} {i : Var J A} {v : I.val A}
    (h : Graph.target I t δ = .mk i v) : t.Occ i := by
  induction t with
  | br _ _ => cases h; exact ⟨rfl, rfl⟩
  | abort a => exact (I.model.interpP a.tm δ).elim
  | case a _ _ l r =>
    rw [Graph.target] at h
    cases e : I.model.interpP a.tm δ <;> rw [e] at h
    · exact .inl (l _ h)
    · exact .inr (r _ h)

variable (G : Prog Q) {a b : PC I Q} {w : Word I}

theorem transfer_iff :
    (machine I G).Step a w b ↔
      ∃ δ u, a.file.load (Q.use a.node) (Q.useName a.node) = some δ ∧
        (Graph.locals I (G.blk a.node) (push _ a.arg δ)).Exec w u ∧
        ∃ (A : M.sig.Ty) (i : Var (Q.jmp a.node) A) (j : Var Q.N A) (v : I.val A),
          Graph.target I (G.blk a.node).tmr u = .mk i v ∧ Q.jmpName a.node i = .blk j ∧
          b = ⟨some ⟨A, j⟩, v, a.file.write _ u⟩ := by
  obtain ⟨n, v, s⟩ := a
  simp only [Machine.Step, machine]
  constructor
  · cases e : s.load (Q.use n) (Q.useName n) with
    | none => intro h; cases h
    | some δ =>
      intro h
      obtain ⟨u, _, _, he, hf, rfl⟩ := Plan.bind_iff.mp h
      obtain ⟨rfl, eq⟩ := Plan.done_iff.mp hf
      rw [List.append_nil]
      generalize ht : Graph.target I _ u = t at eq
      cases t with
      | mk i z =>
        rw [transfer] at eq
        cases hj : Q.jmpName n i <;> rw [hj] at eq
        · exact ⟨δ, u, rfl, he, _, i, _, z, ht, hj, Sum.inr.inj eq⟩
        · cases eq
  · rintro ⟨δ, u, he, hu, A, i, j, z, ht, hj, rfl⟩
    rw [he]
    refine Plan.bind_iff.mpr ⟨u, w, [], hu, ?_, (List.append_nil _).symm⟩
    rw [ht, transfer, hj]
    exact .done _

theorem register_edge (h : (machine I G).Step a w b) :
    none ∉ w ∧ ∃ (A : M.sig.Ty) (i : Var (Q.jmp a.node) A) (j : Var Q.N A), (G.blk a.node).Occ i ∧
      Q.jmpName a.node i = .blk j ∧ b.node = some ⟨A, j⟩ ∧ Q.flow.edge a.node ⟨A, j⟩ := by
  obtain ⟨_, _, _, he, A, i, j, _, ht, hj, rfl⟩ := (transfer_iff G).mp h
  exact ⟨locals_clean _ _ he, A, i, j, target_occ _ _ ht, hj, rfl, i, hj⟩

end SSA.Closure.Paths.Proofs
