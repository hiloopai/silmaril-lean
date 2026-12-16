module

public import Silmaril.Proofs.SSA.ReplaceFailure.Necessary
public import Silmaril.Proofs.SSA.ReplaceFailure.Actual

/-! A finite closed region returning a location cannot be read-only
on the empty heap. Its result would be an unbound name. -/

@[expose] public noncomputable section
namespace SSA.ReplaceFailure.Proofs
open Nom Ref SepAlg Machine BaseStructure
variable {Γ Δ : Ctx S} {X Y : Type} [Nominal ℕ X] [Nominal ℕ Y]

theorem equiv : I.M.Equivariant := withGhost_equivariant Std.equivariant
theorem noInvent : I.M.NoInvent := withGhost_noInvent Std.noInvent Heap.w1

def Stops (c : I.T X) : Prop := ∀ w, ¬ I.M.Diverges c w

theorem Stops.ret (x : X) : Stops (.ret x) := fun _ => I.M.not_diverges_ret

theorem Stops.bind {c : I.T X} {f : X → I.T Y} {D : Finset ℕ}
    (hc : Stops c) (sc : Supports (↑D : Set ℕ) c) (hf : ∀ x, Stops (f x)) : Stops (c.bind f) := by
  intro w h
  rcases h.of_bind equiv sc ∅ with h|⟨_, x, u, _, _, h⟩
  · exact hc w h
  · exact hf x u h

theorem Stops.step {a : I.sig.Act} {d : I.sig.R a → I.T X}
    (h : ∀ x, Stops (d x)) : Stops ((Tree.op a).bind d) :=
  Stops.bind (fun _ => not_diverges_op) (Tree.supports_op (supp_supports a)) h

theorem stop_issue (γ : I.env Γ) : Stops (issue.den γ) :=
  Stops.step fun _ => Stops.step fun _ => Stops.step fun _ => Stops.step fun _ => Stops.ret _

theorem stop_arm (γ : I.env (V :: Γ)) : Stops (arm.den γ) :=
  Stops.step fun _ => Stops.step fun _ => Stops.step fun _ => Stops.ret _

theorem stop_body (γ : I.env Γ) : Stops (body.den γ) := by
  have h : Stops (trip.den γ) := (stop_issue γ).bind (issue.supports_den γ) fun x => stop_arm (γ, x)
  refine h.bind (trip.supports_den γ) fun a => ?_
  change Stops ((fresh (Γ := U :: Γ)).den ((γ, a) : I.env (U :: Γ)))
  exact Stops.step fun _ => Stops.ret _

theorem closed_guard (r : Reg [] N) (h : Stops (r.den .unit)) : Guard r .unit := by
  left
  intro ro
  obtain d|⟨x, ⟨_, _, _, ex, eq⟩, _⟩ := (ro emp rfl emp emp (join_emp _)).2
  · exact h _ d.1
  have k := ex.supp_subset noInvent (r.supports_den .unit)
  rw [←eq, Weakening.empty_support, NomSepAlg.supp_emp, Finset.union_empty, Res.supp_mk,
    Finset.sdiff_empty, supp_prod] at k
  have hx : (x : ℕ) ∈ supp (𝔸 := ℕ) x := by change x ∈ supp (𝔸 := ℕ) (show ℕ from x); rw [supp_name]; simp
  exact Finset.notMem_empty _ (k (Finset.mem_union_left _ hx))

abbrev resume : Reg Γ N := .inhale U .emp body
abbrev generate : Reg Γ N := .new resume
abbrev spec : Reg Γ N := .exhale U .emp generate

theorem resume_ren (ρ : Ren Γ Δ) : resume.ren ρ = resume := by
  change RTm.inhale U .emp (body.ren ρ.lift) = _
  rw [body_ren]

theorem generate_ren (ρ : Ren Γ Δ) : generate.ren ρ = generate := by
  change RTm.new (resume.ren ρ.lift) = _
  rw [resume_ren]

theorem spec_eq : right = spec := by
  unfold right ReplaceEndpoints.statement
  rw [body_ren, body_ren]
  rfl

private def emptyRen : Ren [] Γ := fun _ x => nomatch x

theorem body_guard (γ : I.env Γ) : Guard body γ := by
  rw [←body_ren (emptyRen (Γ := Γ))]
  exact guard_ren _ _ _ (closed_guard _ (stop_body _))

theorem resume_guard (γ : I.env Γ) : Guard resume γ := by
  rw [←resume_ren (emptyRen (Γ := Γ))]
  exact guard_ren _ _ _ (closed_guard _ (Stops.step fun _ => stop_body _))

theorem generate_guard (γ : I.env Γ) : Guard generate γ := by
  rw [←generate_ren (emptyRen (Γ := Γ))]
  exact guard_ren _ _ _ (closed_guard _ (Stops.step fun _ => Stops.step fun _ => stop_body _))

theorem spec_guard : Guard (spec (Γ := [])) .unit :=
  closed_guard _ (Stops.step fun _ => Stops.step fun _ => Stops.step fun _ => stop_body _)

end SSA.ReplaceFailure.Proofs
