module

public import Silmaril.SSA.Krishnaswami.Thread.Ends.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Ends

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Ends.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

variable {Q' : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {h : W}

/-- A safe tree whose ends are exits in `Q'` is safe for the postcondition with `Q'`. -/
theorem SafeD.of_ends {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeD sem Q Sp D c p) (he : M.EndsIn Q' D c p.1) :
    M.SafeD sem (endsPost Q Q' p.2) Sp D c p :=
  SafeD.proof_of_ends hs he

section Total

variable {tot : Prop} {lvl : Fml → ℕ}

/-- In the total mode: a safe tree whose ends are exits in `Q'` is safe for the postcondition with
`Q'`, and it ends with the lockset that it started with. -/
theorem SafeDTot.of_ends {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTot tot sem lvl Q Sp D c p m O) (he : M.EndsIn Q' D c p.1) :
    M.SafeDTot tot sem lvl (endsPostT Q Q' p.2 O) Sp D c p m O :=
  SafeDTot.proof_of_ends hs he

end Total

variable {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

/-- A `π`-safe tree whose ends are exits in `Q'` is `π`-safe for the postcondition with `Q'`. -/
theorem PiSafe.of_ends {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.PiSafe sem Ψ gen Q Sp D c p) (he : M.EndsIn Q' D c p.1) :
    M.PiSafe sem Ψ gen (endsPost Q Q' p.2) Sp D c p :=
  PiSafe.proof_of_ends hs he

/-- A `π`-safe tree, for the empty postcondition of `stop`, none of whose thread generators but
`stop` has `π`, and whose ends are at the state of the entry: every end is an exit, in the
postcondition, at the state of the entry. -/
theorem PiSafe.endsIn {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.PiSafe sem Ψ gen Q (fun _ => ∅) D c p)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop)
    (hend : ∀ D' e h', M.SegEnd D (Tree.cut c) p.1 D' e h' → h' = p.1) :
    M.EndsIn (fun D' => {y | (y.1, ((y.2, p.2) : Part 𝔸 W Fml)) ∈ Q D' ∧ y.2 = p.1}) D c p.1 :=
  PiSafe.proof_endsIn hs hgen hend

end Machine

end SSA
