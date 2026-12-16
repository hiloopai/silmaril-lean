module

public import Silmaril.SSA.MixedSafety.CellTest.Defs
public import Silmaril.SSA.MixedSafety.Typed.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety

open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Ref SSA.Nom SSA.RAV SSA.SepAlg
open scoped ProdAlg

variable {𝔸 H F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 H] [Nominal 𝔸 F]
  {S : Sig} (I : ModelD16 𝔸 S (H × Cells 𝔸 F))

theorem cell_reads (h : H) (c : Cells 𝔸 F) :
    Reads ((needsCell I).fam ()) (h, c) () ↔ c.dom.Nonempty := by
  constructor
  · rintro ⟨r, p, hj, a, ha⟩
    have hd : c.dom = r.2.dom ∪ p.2.dom := FMap.join_dom hj.2
    exact ⟨a, hd.symm ▸ Finset.mem_union_right _ ha⟩
  · exact fun hc => ⟨emp, (h, c), join_comm (join_emp _), hc⟩

theorem cell_reply (h : H) (c : Cells 𝔸 F) :
    read ((needsCell I).fam ()) (h, c) = if c.dom.Nonempty then some () else none := by
  have hf : ((needsCell I).fam ()).Functional := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
  split
  next hc => exact read_some.mpr ⟨hf, (cell_reads I h c).mpr hc⟩
  next hc =>
    cases he : read ((needsCell I).fam ()) (h, c) with
    | none => rfl
    | some b => exact (hc ((cell_reads I h c).mp (read_some.mp he).2)).elim

variable {I} (T : ThrModelD16 I)
  {M : Type} [NomSepAlg 𝔸 M] {N : Machine 𝔸 (I.sig.withView 𝔸) M}
  {sem : RSem 𝔸 M T.Fml} {E : XFam 𝔸 I.sig M T.Fml}
  {erase : M → H × Cells 𝔸 F} {cur : RA.View 𝔸 → M → Prop}

/-- Failure of the actual unrestricted calculus field. The precondition
is inhabited and the continuation simply returns unit. -/
theorem cell_failure {V : RA.View 𝔸} {m : M} (hK : cur V m) (hc : (erase m).2.dom.Nonempty)
    (he : E (.inr (.observe .unit)) = none)
    (hf : N.step ⟨.inr (.observe .unit), ((needsCell I).fam (), V)⟩ m = none) :
    ¬ (partRel T N sem E erase cur).Observe := by
  intro h
  let P := needsCell I
  let R := partRel T N sem E erase cur
  let d : I.ty .unit → T.Tr (I.lab (.arr .unit)) := fun _ => Tree.ret ()
  let ρ : R.Rs := (V, (m, emp), Obs.none)
  let D := supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ∪ supp V ∪ supp (𝔸 := 𝔸) ρ.2.1
  have hρ : R.er ρ ∈ ((liftAD16 T (P.subst .unit)).star .emp).sat () :=
    ⟨R.er ρ, emp, ⟨hc, rfl, rfl⟩, rfl, join_emp _⟩
  have hk : R.Kn D ρ :=
    ⟨hK, Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_right⟩
  have hfun : (P.fam ()).Functional := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
  have hret : ∀ (π : FinPerm 𝔸), π • d () = d () := by
    intro π
    exact Tree.smul_ret π _
  have hs := h (l := .arr .unit) (Post := fun _ => Set.univ) (P := P) (F := .emp) .unit
    (γ := ()) (d := d) (fun _ => hfun) (fun π _ _ => hret π)
    (fun _ _ _ _ _ h' => rSafeX_ret_iff.mpr ⟨fun π _ => hret π, h'.2.1, ⟨∅, trivial⟩, h'.1⟩)
    ρ hρ D (Finset.subset_union_left.trans Finset.subset_union_left) hk
  rw [observe_node] at hs
  exact ((base_iff he).mp hs).2.2 emp m (join_emp m) |>.1 hf

end Silmaril.Proofs.SSA.MixedSafety
