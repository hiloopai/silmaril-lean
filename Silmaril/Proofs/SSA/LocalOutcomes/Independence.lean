module

public import Silmaril.SSA.LocalOutcomes.Composition.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine
open scoped Pointwise

universe u

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Exchange two prefix exits, retaining the actual values, final
state and binders. The first binders remain fresh for the second value:
use no-invention on the *unframed* second outcome. -/
private theorem swap_exits (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c : Tree S.R X} {d : Tree S.R Y} {p q w u v : W} {s B C : Finset 𝔸} {x : X} {y : Y}
    (hc : LocalAt M c p) (hd : LocalAt M d q) (hs : Supports (↑s : Set 𝔸) d)
    (j : Join p q w) (ex : M.Exits c w B x u) (ey : M.Exits d u C y v)
    (hb : Disjoint B (s ∪ supp q)) (hf : Disjoint C (supp u ∪ supp p ∪ B)) :
    Disjoint B (supp y) ∧ ∃ u', M.ExitsTo d w (Res.mk C (y, u')) ∧
      M.ExitsTo c u' (Res.mk B (x, v)) := by
  have he : M.ExitsTo c w (Res.mk B (x, u)) := ⟨_, _, _, ex, rfl⟩
  have he' : M.ExitsTo d u (Res.mk C (y, v)) := ⟨_, _, _, ey, rfl⟩
  have bq := hb.mono_right Finset.subset_union_right
  obtain ⟨p', _, ju, _⟩ := move hW hc j j he (by simpa using bq)
  rw [hW _ _ _ ju] at hf
  have cp : Disjoint C (supp p' ∪ supp p) := hf.mono_right (by
    intro a; simp only [Finset.mem_union]; tauto)
  obtain ⟨q', u', jv, ju', ey'⟩ := move hW hd (join_comm ju) (join_comm j) he' cp
  obtain ⟨q'', t, jv', jt, _, _, _, e, eq⟩ := move hW hd (join_comm ju) (join_emp q) he'
    (by simpa [NomSepAlg.supp_emp] using cp.mono_right Finset.subset_union_left)
  have et : t = q' := (join_func jt (join_emp q'')).trans (join_cancel jv' jv)
  have bound := e.supp_subset hI hs
  rw [← eq, et, Res.supp_mk, supp_prod] at bound
  have byq : Disjoint B (supp y ∪ supp q') := Finset.disjoint_left.mpr fun a ha ha' =>
    Finset.disjoint_left.mp hb ha (bound (Finset.mem_sdiff.mpr
      ⟨ha', Finset.disjoint_right.mp hf (Finset.mem_union_right _ ha)⟩))
  obtain ⟨p'', t', ju'', jv'', ex'⟩ := move hW hc j (join_comm ju') he
    (Finset.disjoint_union_right.mpr ⟨bq, byq.mono_right Finset.subset_union_right⟩)
  rw [join_cancel ju'' ju] at jv''
  exact ⟨byq.mono_right Finset.subset_union_left, u', ey', join_func jv'' (join_comm jv) ▸ ex'⟩

private theorem fault_after (hE : M.Equivariant) {c : Tree S.R X} {d : X → Tree S.R Y}
    {sd B : Finset 𝔸} {w u : W} {x : X} (hd : FunSupports (↑sd : Set 𝔸) d)
    (he : M.ExitsTo c w (Res.mk B (x, u))) (hb : Disjoint B sd) (hf : M.Faults (d x) u) :
    M.Faults (c.bind d) w := by
  obtain ⟨_, _, _, hx, eq⟩ := he
  obtain ⟨C, y, v, hy, eq', hc⟩ := hx.exists_rep_disjoint hE sd
  exact Halts.bind_right hd hy hc (Halts.transport hE hE.fault hd (eq.trans eq') hb hc hf)

private theorem order (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c : Tree S.R X} {d : Tree S.R Y} {r : X → Y → Tree S.R Z} {p q w : W}
    {s t a : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (ht : Supports (↑t : Set 𝔸) d)
    (hr : ∀ (π : FinPerm 𝔸), (∀ i ∈ a, π i = i) → ∀ x y, π • r x y = r (π • x) (π • y))
    (hc : LocalAt M c p) (hd : LocalAt M d q) (j : Join p q w)
    (hn : M.Diverges d w ∨ ∃ o, M.ExitsTo d w o) :
    let left := c.bind fun x => d.bind fun y => r x y
    let right := d.bind fun y => c.bind fun x => r x y
    (M.Faults left w → M.Faults right w) ∧
      (∀ o, M.ExitsTo left w o → M.ExitsTo right w o) ∧
      (M.Diverges left w → M.Diverges right w) := by
  have outer : FunSupports (↑(s ∪ a) : Set 𝔸) (fun y => c.bind fun x => r x y) := by
    intro π hf y
    have es := hs π fun i hi => hf i (Finset.mem_union_left _ hi)
    have ea := hr π fun i hi => hf i (Finset.mem_union_right _ hi)
    simp only [Tree.smul_bind, es, ea, smul_inv_smul]
  have inner : ∀ y, FunSupports (↑(a ∪ supp y) : Set 𝔸) (fun x => r x y) := by
    intro y π hf x
    have ey := supp_supports y π fun i hi => hf i (Finset.mem_union_right _ hi)
    exact (hr π (fun i hi => hf i (Finset.mem_union_left _ hi)) x y).trans (by rw [ey])
  let D := t ∪ supp q ∪ a
  let F := fun (u : W) (B : Finset 𝔸) => supp u ∪ supp p ∪ B ∪ (s ∪ a)
  have first : ∀ {B x u}, M.Exits c w B x u → Disjoint B D → ∃ p', Join q p' u := by
    intro B x u he hb
    obtain ⟨p', _, ju, _⟩ := move hW hc j j ⟨_, _, _, he, rfl⟩
      (hb.mono_right (by intro i; simp only [D, Finset.mem_union]; tauto))
    exact ⟨p', join_comm ju⟩
  have swap : ∀ {B x u C y v}, M.Exits c w B x u → Disjoint B D →
      M.Exits d u C y v → Disjoint C (F u B) →
      Disjoint B (a ∪ supp y) ∧ Disjoint C (s ∪ a) ∧
      ∃ u', M.ExitsTo d w (Res.mk C (y, u')) ∧ M.ExitsTo c u' (Res.mk B (x, v)) := by
    intro B x u C y v ex hb ey hf
    obtain ⟨hy, H⟩ := swap_exits hI hW hc hd ht j ex ey
      (hb.mono_right Finset.subset_union_left) (hf.mono_right Finset.subset_union_left)
    exact ⟨Finset.disjoint_union_right.mpr ⟨hb.mono_right Finset.subset_union_right, hy⟩,
      hf.mono_right Finset.subset_union_right, H⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases Halts.of_bind hE hE.fault hs h D with h | ⟨B, x, u, ex, hb, h⟩
    · exact (hc.safe j h).elim
    obtain ⟨p', ju⟩ := first ex hb
    rcases Halts.of_bind hE hE.fault ht h (F u B) with h | ⟨C, y, v, ey, hf, h⟩
    · exact (hd.safe ju h).elim
    obtain ⟨hy, hf', _, ey', ex'⟩ := swap ex hb ey hf
    exact fault_after hE outer ey' hf' (fault_after hE (inner y) ex' hy h)
  · rintro o ⟨_, _, _, he, rfl⟩
    obtain ⟨B, x, u, _, _, _, ex, he, hb, eq⟩ := he.of_bind hE hs D
    obtain ⟨C, y, v, G, z, z', ey, ez, hf, eq'⟩ := he.of_bind hE ht (F u B)
    obtain ⟨hy, hf', _, ey', ex'⟩ := swap ex (hb.mono_left Finset.subset_union_left)
      ey (hf.mono_left Finset.subset_union_left)
    have H := ey'.bind hE hI outer hf' (ex'.bind hE hI (inner y) hy ⟨G, z, z', ez, rfl⟩)
    rw [eq, ← Res.nu_mk, eq', Res.nu_mk, Finset.union_left_comm B C]
    exact H
  · intro hv
    rcases hv.of_bind hE hs D with hv | ⟨B, x, u, ex, hb, hv⟩
    · rcases hn with hn | ⟨_, _, _, _, e, _⟩
      · exact hn.bind_left hE outer
      obtain ⟨C, y, v, ey, _, hf⟩ := e.exists_rep_disjoint hE (supp p ∪ (s ∪ a))
      obtain ⟨q', _, jv, _⟩ := move hW hd (join_comm j) (join_comm j) ⟨_, _, _, ey, rfl⟩
        (by simpa using hf.mono_right Finset.subset_union_left)
      exact Diverges.bind_right outer ey (hf.mono_right Finset.subset_union_right)
        ((hc.div j (join_comm jv) hv).bind_left hE (inner y))
    obtain ⟨p', ju⟩ := first ex hb
    rcases hv.of_bind hE ht (F u B) with hv | ⟨C, y, v, ey, hf, hv⟩
    · exact (hd.div ju (join_comm j) hv).bind_left hE outer
    obtain ⟨hy, hf', _, ey', ex'⟩ := swap ex hb ey hf
    exact div_after hE outer ey' hf' (div_after hE (inner y) ex' hy hv)

/-- Semantic M8 for independently owned, local prefixes. Progress
is needed only on each owned state. The common continuation is arbitrary
(even faulting) apart from finite support. -/
theorem Proofs.commute (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c : Tree S.R X} {d : Tree S.R Y} {r : X → Y → Tree S.R Z} {P Q : Set W}
    {s t a : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (ht : Supports (↑t : Set 𝔸) d)
    (hr : FunSupports (↑a : Set 𝔸) (fun z : X × Y => r z.1 z.2))
    (hc : Local M c P) (hd : Local M d Q)
    (nc : ∀ p ∈ P, M.Diverges c p ∨ ∃ o, M.ExitsTo c p o)
    (nd : ∀ q ∈ Q, M.Diverges d q ∨ ∃ o, M.ExitsTo d q o) :
    M.Agree (c.bind fun x => d.bind fun y => r x y)
      (d.bind fun y => c.bind fun x => r x y) (star P Q) := by
  rintro _ ⟨p, q, hp, hq, j⟩ g w l
  obtain ⟨qg, jq, jp⟩ := join_assoc j l
  obtain ⟨pg, _, jq'⟩ := join_assoc (join_comm j) l
  have H := order hE hI hW hs ht (r := r) (a := a) (fun π hf x y => hr π hf (x, y))
    (hc p hp) (frame hW (hd q hq) jq) jp (by
      rcases nd q hq with hv | ⟨_, he⟩
      · exact Or.inl ((hd q hq).div (join_emp q) jq' hv)
      obtain ⟨_, _, _, _, _, _, _, _, _, he'⟩ := (hd q hq).exits (join_emp q) jq' he
      exact Or.inr ⟨_, he'⟩)
  have H' := order hE hI hW ht hs (r := fun y x => r x y) (a := a)
    (fun π hf y x => hr π hf (x, y)) (frame hW (hd q hq) jq) (hc p hp) (join_comm jp) (by
      rcases nc p hp with hv | ⟨_, he⟩
      · exact Or.inl ((hc p hp).div (join_emp p) jp hv)
      obtain ⟨_, _, _, _, _, _, _, _, _, he'⟩ := (hc p hp).exits (join_emp p) jp he
      exact Or.inr ⟨_, he'⟩)
  exact out_eq_iff.mpr ⟨⟨H.1, H'.1⟩, fun _ =>
    ⟨fun o => ⟨H.2.1 o, H'.2.1 o⟩, H.2.2, H'.2.2⟩⟩

end SSA.LocalOutcomes
