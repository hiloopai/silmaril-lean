module

public import Silmaril.SSA.Krishnaswami.Par.Sub.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Sub

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Sub.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace StInv

variable {𝔸 : Type*} {W : Type*} [NomSepAlg 𝔸 W] (G : StInv 𝔸 W)

variable [DecidableEq 𝔸] [Infinite 𝔸]

/-- Two outcomes are the same if they are the same in `W`. -/
theorem res_val {B : Type*} [Nominal 𝔸 B] {Bs Bs' : Finset 𝔸} {b b' : B} {x x' : G.St} :
    Res.mk Bs (b, x) = Res.mk Bs' (b', x') ↔ Res.mk Bs (b, x.1) = Res.mk Bs' (b', x'.1) :=
  proof_res_val G

end StInv

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {X : Type u} [Nominal 𝔸 X]

theorem mem_subSet {G : StInv 𝔸 W} {B : Type u} [Nominal 𝔸 B] {O : Set (Res 𝔸 (B × W))}
    {Bs : Finset 𝔸} {b : B} {x : G.St} :
    Res.mk Bs (b, x) ∈ subSet G O ↔ Res.mk Bs (b, x.1) ∈ O :=
  proof_mem_subSet

theorem smul_subSet (G : StInv 𝔸 W) {B : Type u} [Nominal 𝔸 B] (π : FinPerm 𝔸)
    (O : Set (Res 𝔸 (B × W))) :
    subSet G ((π • ·) '' O) = (π • ·) '' subSet G O :=
  proof_smul_subSet G π O

variable {M : Machine 𝔸 S W} {G : StInv 𝔸 W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem sub_step_eq {a : S.Act} {x : G.St} {O : Set (Res 𝔸 (S.Ret a.kind × G.St))}
    (h : (M.sub G).step a x = some O) : ∃ O₀, M.step a x.1 = some O₀ ∧ O = subSet G O₀ :=
  proof_sub_step_eq h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem sub_step_ne_none {a : S.Act} {x : G.St} :
    (M.sub G).step a x ≠ none ↔ M.step a x.1 ≠ none :=
  proof_sub_step_ne_none

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem sub_step_some {a : S.Act} {x : G.St} {O₀ : Set (Res 𝔸 (S.Ret a.kind × W))}
    (h : M.step a x.1 = some O₀) : (M.sub G).step a x = some (subSet G O₀) :=
  proof_sub_step_some h

/-- An action that is not blocked is not blocked on the states in the invariant. -/
theorem sub_step_ne_empty (hK : M.Keeps G) {a : S.Act} {x : G.St}
    (h : M.step a x.1 ≠ some ∅) : (M.sub G).step a x ≠ some ∅ :=
  proof_sub_step_ne_empty hK h

/-- (I8): the machine on the states in the invariant invents no name, if the machine invents
none. -/
theorem sub_noInvent (hI : M.NoInvent) : (M.sub G).NoInvent :=
  proof_sub_noInvent hI

/-- The machine on the states in the invariant is equivariant. -/
theorem sub_equivariant (hE : M.Equivariant) : (M.sub G).Equivariant :=
  proof_sub_equivariant hE

/-- An action that is local is local on the states in the invariant. -/
theorem LocalAct.sub (hW1 : NomSepAlg.W1 𝔸 W) (hK : M.Keeps G) {a : S.Act}
    (ha : M.LocalAct a) : (M.sub G).LocalAct a :=
  LocalAct.proof_sub hW1 hK ha

/-- A scheduler of the machine is one of the machine on the states in the invariant. -/
def Sched.sub (𝒮 : M.Sched) (G : StInv 𝔸 W) : (M.sub G).Sched where
  ch := 𝒮.ch
  l := 𝒮.l
  r := 𝒮.r
  ne := 𝒮.ne
  fix_ch := 𝒮.fix_ch
  fix_res := 𝒮.fix_res
  step_eq := by exact Sched.proof_sub_step 𝒮 G

/-- A step on the states in the invariant is a step of the machine. -/
theorem Step.of_sub {c c' : Tree S.R X} {x x' : G.St} {B : Finset 𝔸}
    (h : (M.sub G).Step c x B c' x') : M.Step c x.1 B c' x'.1 :=
  Step.proof_of_sub h

/-- A step of the machine from a state in the invariant is a step on the states in the
invariant, if the machine keeps it. -/
theorem Step.sub (hK : M.Keeps G) {c c' : Tree S.R X} {x : G.St} {w' : W} {B : Finset 𝔸}
    (h : M.Step c x.1 B c' w') : ∃ x' : G.St, x'.1 = w' ∧ (M.sub G).Step c x B c' x' :=
  Step.proof_sub hK h

/-! ## A triple of a local action -/

/-- A triple of a local action is a statement about its steps from the part alone. -/
theorem LocalAct.triple (hW1 : NomSepAlg.W1 𝔸 W) {a : S.Act} (ha : M.LocalAct a) {P : Set W}
    {Q : Set (S.R a × W)} {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (H : ∀ h ∈ P, M.step a h ≠ none ∧
      ∀ (O : Set (Res 𝔸 (S.Ret a.kind × W))) (B : Finset 𝔸) (b : S.Ret a.kind) (h' : W),
        M.step a h = some O → Res.mk B (b, h') ∈ O → B ⊆ supp (b, h') → Disjoint B (supp a) →
        Disjoint B (supp h) → (b, h') ∈ Q) : M.Triple (Tree.op a) P Q :=
  LocalAct.proof_triple hW1 ha hQ H

end Machine

end SSA
