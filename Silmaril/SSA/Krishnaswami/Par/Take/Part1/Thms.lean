module

public import Silmaril.SSA.Krishnaswami.Par.Take.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Take.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Take.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

section Take

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}

/-- An action of the machine, in the machine with `take`. -/
theorem persAct_lift {a : S.Act} (ha : M.PersAct a) :
    (M.withTake El).PersAct (ActSig.Act.mk (S := takeSig 𝔸 S El W) (.inl a.kind) a.arg) :=
  proof_persAct_lift ha

/-- `take` may be moved to a frame in which its result is defined. -/
theorem persAct_take {s : Srt} (𝓟 : Fam 𝔸 (El s) W) :
    (M.withTake El).PersAct (ActSig.Act.mk (S := takeSig 𝔸 S El W) (.inr s) 𝓟) :=
  proof_persAct_take 𝓟

/-- The rule `acquire` of par 8.1, for `take`: from `F` to `𝓟 ∗ F`. -/
theorem triple_take {s : Srt} (𝓟 : Fam 𝔸 (El s) W) {F : Set W} {sF : Finset 𝔸}
    (hF : Supports (↑sF : Set 𝔸) F) :
    (M.withTake El).Triple
      (Tree.op (R := (takeSig 𝔸 S El W).R) (ActSig.Act.mk (S := takeSig 𝔸 S El W) (.inr s) 𝓟))
      F (inhalePost 𝓟 F) :=
  proof_triple_take 𝓟 hF

/-! ### Triples compose in the machine with `take` -/

theorem takeSet_smul {s : Srt} (π : FinPerm 𝔸) {𝓟 : Fam 𝔸 (El s) W} {w : W}
    {o : Res 𝔸 (El s × W)} (h : o ∈ takeSet 𝓟 w) : π • o ∈ takeSet (π • 𝓟) (π • w) :=
  proof_takeSet_smul π h

/-- The machine with `take` is equivariant, if the given one is. -/
theorem withTake_equivariant (h₀ : M.Equivariant) : (M.withTake El).Equivariant :=
  proof_withTake_equivariant h₀

/-- A triple of an action of the machine holds in the machine with `take`. -/
theorem Triple.withTake {a : S.Act} {P : Set W} {Q : Set (S.Ret a.kind × W)}
    (hT : M.Triple (Tree.op a) P Q) :
    (M.withTake El).Triple
      (Tree.op (R := (takeSig 𝔸 S El W).R)
        (ActSig.Act.mk (S := takeSig 𝔸 S El W) (.inl a.kind) a.arg)) P Q :=
  Triple.proof_withTake hT

end Take

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

omit [(k : S₀.Kind) → Nominal 𝔸 (S₀.Arg k)] in
/-- `exhale 𝓟`, where it does not fault, takes a heap of the family off. -/
theorem exhale_hrel (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} (𝓟 : Fam 𝔸 (El s) W) (e : El s)
    (hdet : 𝓟.Determinate) (hone : ∀ a p, p ∈ 𝓟.sat a → a = e) (h : W)
    (h0 : (M₀.withGhost El).step
      (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.exhale s)) 𝓟) h ≠ none) :
    ∃ r h'', r ∈ 𝓟.sat e ∧ Join h'' r h ∧ ∀ b : El s, b = e →
      ∃ O, (M₀.withGhost El).step
        (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.exhale s)) 𝓟) h = some O ∧
        Res.mk ∅ (b, h'') ∈ O :=
  proof_exhale_hrel hW1 𝓟 e hdet hone h h0

theorem TAct.persAct (hW1 : NomSepAlg.W1 𝔸 W)
    {a : (takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W).Act} (h : TAct El M₀ a) :
    ((M₀.withGhost El).withTake El).PersAct a := by
  cases h with
  | base a ha => exact persAct_lift (ha.persAct hW1)
  | take 𝓟 => exact persAct_take 𝓟

theorem supports_critPost {s : Srt} (𝓟 : Fam 𝔸 (El s) W) (e : El s) {Q : Set (X × W)}
    {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) :
    Supports (↑(supp (𝔸 := 𝔸) 𝓟 ∪ supp e ∪ sQ) : Set 𝔸) (critPost 𝓟 e Q) :=
  proof_supports_critPost 𝓟 e hQ

/-- The heaps of a postcondition at one result. -/
theorem supports_slice {Q : Set (X × W)} {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (x : X) : Supports (↑(sQ ∪ supp x) : Set 𝔸) {h : W | (x, h) ∈ Q} :=
  proof_supports_slice hQ x

/-- The derived rule for a critical section, `take 𝓟 ; c ; exhale 𝓟`: if `c` goes from the
heap of the lock and `F` to the heap of the lock and `𝒬`, the section goes from `F` to `𝒬`.
The machine has `take`, so it does not satisfy (I8); the triples compose all the same. -/
theorem triple_critical (hE₀ : M₀.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt}
    (𝓟 : Fam 𝔸 (El s) W) (hdet : 𝓟.Determinate) (e : El s) {F : Set W} {sF : Finset 𝔸}
    (hF : Supports (↑sF : Set 𝔸) F)
    {c : El s → Tree (takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W).R X} {sc : Finset 𝔸}
    (hc : FunSupports (↑sc : Set 𝔸) c) {Q : Set (X × W)} {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hT : ∀ a, ((M₀.withGhost El).withTake El).Triple (c a) {h | (a, h) ∈ inhalePost 𝓟 F}
      (critPost 𝓟 e Q)) :
    ((M₀.withGhost El).withTake El).Triple
      (Tree.bind (Tree.op (R := (takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W).R)
          (ActSig.Act.mk (S := takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W) (.inr s) 𝓟))
        fun a : El s => Tree.bind (c a) fun x =>
          Tree.bind (Tree.op (R := (takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W).R)
            (ActSig.Act.mk (S := takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W)
              (.inl (.inr (.exhale s))) 𝓟))
            fun _ : El s => Tree.ret x) F Q :=
  proof_triple_critical hE₀ hW1 𝓟 hdet e hF hc hQ hT

variable {ι : Type u}

variable (M₀) in
/-- par 8.7: the locks whose `acquire i` is `take (𝓟 i)` and whose `release i` is `exhale (𝓟 i)`.
Each family is determinate and has one index `e i`.  There is no hypothesis on the names of
its heaps. -/
noncomputable def takeLocks (hW1 : NomSepAlg.W1 𝔸 W) {s : ι → Srt}
    (𝓟 : ∀ i, Fam 𝔸 (El (s i)) W) (e : ∀ i, El (s i)) (hdet : ∀ i, (𝓟 i).Determinate)
    (hone : ∀ i a p, p ∈ (𝓟 i).sat a → a = e i)
    (hinj : Function.Injective fun i => (⟨s i, 𝓟 i⟩ : Σ s, Fam 𝔸 (El s) W)) :
    ((M₀.withGhost El).withTake El).Locks ι :=
  Locks.ofFamily ((M₀.withGhost El).withTake El)
    (fun i => ActSig.Act.mk (S := takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W) (.inr (s i)) (𝓟 i))
    (fun i => ActSig.Act.mk (S := takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W)
      (.inl (.inr (.exhale (s i)))) (𝓟 i))
    (fun i b => (b : El (s i)) = e i) (fun i b => (b : El (s i)) = e i)
    (fun i => (𝓟 i).sat (e i))
    (fun i j h => by
      obtain ⟨hk, harg⟩ := ActSig.Act.mk.inj h
      exact hinj (Sigma.ext (Sum.inr.inj hk) harg))
    (fun i j h => by
      obtain ⟨hk, harg⟩ := ActSig.Act.mk.inj h
      exact hinj (Sigma.ext (GKind.exhale.inj (Sum.inr.inj (Sum.inl.inj hk))) harg))
    (fun i j h => by
      have := (ActSig.Act.mk.inj h).1
      cases this)
    (fun i b hb h r h' hr hj =>
      ⟨takeSet (A := El (s i)) (𝓟 i) h, rfl, e i, r, h', hr, hj, by
        rw [show (b : El (s i)) = e i from hb]
        rfl⟩)
    (fun i h h0 => exhale_hrel (M₀ := M₀) hW1 (𝓟 i) (e i) (hdet i) (hone i) h h0)

end Ghost

end Machine

end SSA
