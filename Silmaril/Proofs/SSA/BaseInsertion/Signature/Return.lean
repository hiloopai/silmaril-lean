module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Reorder

/-!
# Equating the reordered producer with a unit return

One-name replacement works even when the return value ignores the
witness. Both producers are total, nonblocking and restore the empty heap.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Total.Proofs

open Nom Ref SepAlg BaseStructure
open Signature.Proofs (anyExit stop stop_type watch_type empty_support)

variable {N : Type} [DecidableEq N] [Infinite N]

private abbrev unitSpec : Assn (model N) [.unit, loc] := .emp

private abbrev unitStatement (N : Type) [DecidableEq N] [Infinite N] :
    RTm (model N) [] finish .reg :=
  .exhale .unit .emp (.new (.inhale .unit .emp stop))

private theorem statement_type :
    Der (specs N) (effects N) (.reg .part anyExit
      (unitStatement N) (.star .emp .emp) (Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.one)))) := by
  refine .exhale (𝓔 := effects N) (ε := Fx.detNb.both (Fx.none.both Fx.one)) .unit ?_ ?_
  · rintro γ w w₁ p₁ w₂ p₂ a b h₁ h₂ rfl rfl
    exact ⟨rfl, join_cancel h₁ h₂⟩
  · refine .new (𝓔 := effects N) (ε := Fx.none.both Fx.one) ?_
    exact .inhale (𝓔 := effects N) (ε := Fx.one) (stop_type _)

private theorem statement_eq {c : RTm (model N) [] finish .reg} {ε : Fx}
    (d : Der (specs N) (effects N) (.reg .tot (target .emp) c .emp ε))
    (hn : ε.nb) :
    Der (specs N) (effects N) (.eqReg anyExit (wrap c) (unitStatement N) .emp) := by
  have fresh : Der (specs N) (effects N)
      (.reg .tot (.arr .unit (Assn.ex ((unitSpec.ren Ren.swap).and Assn.fresh₂)) .one) c .emp ε) := by
    refine .narrowReg d (.arr ?_ (Fx.le_refl _))
    rintro ⟨γ, u⟩ w hw
    obtain ⟨a⟩ := Infinite.nonempty N
    refine ⟨a, hw, ?_⟩
    change Disjoint _ (supp (𝔸 := N) γ)
    rw [empty_support]
    exact Finset.disjoint_empty_right _
  have full : Der (specs N) (effects N)
      (.reg .part anyExit (wrap c) (.star .emp .emp) ε) := by
    rw [Std.star_emp]
    exact .forgetReg (.sletReg relay (.narrowReg d (.arr (fun _ _ _ => trivial) (Fx.le_refl _))))
  have eq := Der.replace (F := .emp) (Q := unitSpec) stop fresh hn
    (fun _ _ ha _ hb => ha.trans hb.symm)
    ⟨fun _ _ _ _ _ h k => h.trans k.symm, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    (fun a => ⟨a, rfl⟩) full statement_type
  rw [Std.star_emp] at eq
  exact eq

theorem trip_eq :
    Der (specs N) (effects N) (.eqReg anyExit (Total.trip N) stop .emp) := by
  have h : Der (specs N) (effects N)
      (.reg .tot (target (Γ := []) .emp) stop .emp Fx.one) :=
    .conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ hw => hw)
  have a := statement_eq (reordered_type (N := N)) ⟨trivial, trivial, trivial, trivial, trivial⟩
  have b := statement_eq h trivial
  have out := stop_type (N := N) (Γ := []) (m := .part) Assn.emp
  exact .transReg trip_reorder (.transReg a (.transReg (.symmReg b)
    (.discard stop h trivial (.sletReg (.forgetLab relay) out) out)))

theorem inserted_type :
    Der (specs N) (effects N)
      (.lab .tot (boundary N) (Total.inserted N) (boundary N)) :=
  watch_type (.eqEffectReg trip_total trip_eq (stop_type _))

end SSA.BaseInsertion.Signature.Total.Proofs
