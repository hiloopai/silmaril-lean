module

public import Silmaril.SSA.ExecutionComparison.Defs
import Silmaril.Proofs.SSA.ExecutionComparison.Composition
import Silmaril.Proofs.SSA.ExecutionComparison.Rounds
import Silmaril.Proofs.SSA.ExecutionComparison.Simulation

/-! New execution lemmas for Neel Krishnaswami’s λ_lab. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ExecutionComparison

universe u

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

omit [Infinite 𝔸] in
/-- Theory §2.3(d). Canonical strength pairs a fixed input with each result. -/
theorem strength_smul (π : FinPerm 𝔸) (x : X) (t : Tree S.R Y) :
    π • t.bind (fun y => Tree.ret (x,y)) = (π • t).bind (fun y => Tree.ret (π • x,y)) := by
  simp only [Tree.smul_bind, Tree.smul_ret, Prod.smul_mk, smul_inv_smul]

section Bind

variable {c : Tree S.R X} {w : W} {Q : Set (Option (Res 𝔸 (X × W)))}

/-- An outer none overrides every other observation. -/
theorem fault_iff : M.out c w = none ↔ M.Faults c w :=
  Proofs.fault_iff

/-- When there is no fault, inner none means possible divergence. -/
theorem members (e : M.out c w = some Q) :
    (none ∈ Q ↔ M.Diverges c w) ∧ (∀ o, some o ∈ Q ↔ M.ExitsTo c w o) :=
  Proofs.members e

variable {d : X → Tree S.R Y} {C D : Finset 𝔸} (he : M.Equivariant)
  (hc : Supports (↑C : Set 𝔸) c) (hd : FunSupports (↑D : Set 𝔸) d)

include he hc hd

/-- Theory §3.4(a), including fault and blocking even if other runs exit. -/
theorem halts_bind {P : S.Act → W → Prop}
    (hp : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) :
    M.Halts P (c.bind d) w ↔ M.Halts P c w ∨
      ∃ B x v, M.ExitsTo c w (Res.mk B (x, v)) ∧ Disjoint B D ∧ M.Halts P (d x) v :=
  Proofs.halts_bind he hc hd hp

/-- The complete sequencing equation of theory §3.4(a). -/
theorem out_bind (hi : M.NoInvent) :
    M.out (c.bind d) w = seqOut D (M.out c w) (fun x v => M.out (d x) v) :=
  Proofs.out_bind he hc hd hi

end Bind

variable {c : X → Tree S.R (Y ⊕ X)} {D : Finset 𝔸}

/-- Theory §2.4. Resume after any finite number of rounds. -/
theorem resume (c : X → Tree S.R (Y ⊕ X)) (n : ℕ) (x : X) :
    (rounds c n x).bind (Sum.elim Tree.ret (Tree.dagger c)) = Tree.dagger c x :=
  Proofs.resume c n x

/-- Theory §3.8(a). At the bound the invariant still holds. -/
theorem rounds_triple (he : M.Equivariant) (hs : FunSupports (↑D : Set 𝔸) c)
    {I : Set (X × W)} {Q : Set (Y × W)} {F : Finset 𝔸}
    (hp : Supports (↑F : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I)) (n : ℕ) (x : X) :
    M.Triple (rounds c n x) {h | (x,h) ∈ I} (sumPost Q I) :=
  Proofs.rounds_triple he hs hp hc n x

/-- Theory §3.8(b). A nominal loop exit is exactly a left exit of some finite unfolding. -/
theorem exits_rounds (he : M.Equivariant) (hs : FunSupports (↑D : Set 𝔸) c)
    (x : X) (w : W) (o : Res 𝔸 (Y × W)) :
    M.ExitsTo (Tree.dagger c x) w o ↔ ∃ n B y v, M.Exits (rounds c n x) w B (.inl y) v ∧
      Disjoint B D ∧ o = Res.mk B (y,v) :=
  Proofs.exits_rounds he hs x w o

/-- Theory §3.8(b). Faults and blocked runs each have a finite round witness. -/
theorem halts_rounds (he : M.Equivariant) (hs : FunSupports (↑D : Set 𝔸) c)
    {P : S.Act → W → Prop} (hp : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) (x : X) (w : W) :
    M.Halts P (Tree.dagger c x) w ↔ ∃ n, M.Halts P (rounds c n x) w :=
  Proofs.halts_rounds he hs hp x w

/-- Theory §3.11. The choice between the two repairs may depend on the frame.
Only a common finite support for the problem data is needed. -/
theorem simulate {Z : Type u} [Nominal 𝔸 Z] (he : M.Equivariant) (hi : M.NoInvent)
    {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
    {Q : Set (Y × W)} {I : Set (X × W)} {J : Set (Z × W)} {F : Finset 𝔸}
    (cs : FunSupports (↑F : Set 𝔸) c) (ds : FunSupports (↑F : Set 𝔸) d)
    (ms : FunSupports (↑F : Set 𝔸) m) (qs : Supports (↑F : Set 𝔸) Q)
    (isup : Supports (↑F : Set 𝔸) I) (js : Supports (↑F : Set 𝔸) J)
    (hc : ∀ x, M.Triple (c x) {h | (x,h) ∈ I} (sumPost Q I))
    (hd : ∀ z, M.Triple (d z) {h | (z,h) ∈ J} (sumPost Q J))
    (hm : ∀ x, M.TripleTotal (m x) {h | (x,h) ∈ I} J)
    (square : ∀ x, M.Agree ((c x).bind (hat m)) ((m x).bind d) {h | (x,h) ∈ I})
    (repair : ∀ g, (∀ x w, M.SimGood I g x w → M.OneOut (m x) w) ∨
      ((∀ x w, M.SimGood I g x w → M.OneOut (c x) w) ∧
       (∀ z w, M.SimGood J g z w → M.Diverges (d z) w ∨ ∃ o, M.ExitsTo (d z) w o)))
    (x : X) : M.Agree (Tree.dagger c x) ((m x).bind (Tree.dagger d)) {h | (x,h) ∈ I} :=
  Proofs.simulate he hi cs ds ms qs isup js hc hd hm square repair x

end SSA.ExecutionComparison
