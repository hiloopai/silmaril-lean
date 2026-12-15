module

public import Silmaril.SSA.Krishnaswami.Par.Joined.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Joined

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Joined.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] instNominalPUnit

/-- The conjunction rule, when nothing is shared: the part of a thread after a step is what
the frame leaves of the state. -/
theorem Safe.and₀ {D : Finset 𝔸} {c : Tree S.R X} {h : W} {Q₁ Q₂ : Finset 𝔸 → Set (X × W)}
    (s₁ : M.Safe {emp} D c h Q₁) (s₂ : M.Safe {emp} D c h Q₂) :
    M.Safe {emp} D c h (fun D => Q₁ D ∩ Q₂ D) :=
  Safe.proof_and₀ s₁ s₂

/-- A thread that has ended has no part. -/
theorem Safe.thread_ret {I : Set W} {D : Finset 𝔸} {h : W}
    (s : M.Safe I D (Tree.fs 𝔸 (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1})).1 h
      (thPost 𝔸 W)) : h = emp :=
  Safe.proof_thread_ret s

/-- A region that does not spawn has, as a tree, the triple it has as a region. -/
theorem Safe.of_lift {I : Set W} {D : Finset 𝔸} {c : Tree S.R X} {h : W}
    {Q : Finset 𝔸 → Set (X × W)} (hQ : Monotone Q)
    (s : M.Safe I D (Sched.lift 𝔸 c) h (spawnPost M I Q)) : M.Safe I D c h Q := by
  have := s.close hQ
  rwa [Sched.close_lift] at this

theorem safe_lift_iff {I : Set W} {D : Finset 𝔸} {c : Tree S.R X} {h : W}
    {Q : Finset 𝔸 → Set (X × W)} (hQ : Monotone Q) :
    M.Safe I D (Sched.lift 𝔸 c) h (spawnPost M I Q) ↔ M.Safe I D c h Q :=
  ⟨Safe.of_lift hQ, Safe.lift⟩

omit [Infinite 𝔸] in
/-- What supports `lift c` supports `c`. -/
theorem supports_of_lift {D : Finset 𝔸} {c : Tree S.R X}
    (h : Supports (↑D : Set 𝔸) (Sched.lift 𝔸 c : Tree S.R (X × Th 𝔸 S))) :
    Supports (↑D : Set 𝔸) c :=
  proof_supports_of_lift h

omit [Infinite 𝔸] in
/-- What `lift` does after its tree has no name. -/
theorem funSupports_liftRet : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) fun x : X =>
    (Tree.ret (x, Tree.fs 𝔸 (Tree.ret PUnit.unit)) : Tree S.R (X × Th 𝔸 S)) :=
  proof_funSupports_liftRet

/-- An exit of `lift c` is an exit of `c`, and its thread has ended. -/
theorem Safe.lift_inv {I : Set W} {D : Finset 𝔸} {c : Tree S.R X} {h : W}
    {Q : Finset 𝔸 → Set ((X × Th 𝔸 S) × W)} (s : M.Safe I D (Sched.lift 𝔸 c) h Q) :
    M.Safe I D c h
      (fun D => {p | ((p.1, Tree.fs 𝔸 (Tree.ret PUnit.unit)), p.2) ∈ Q D}) :=
  Safe.proof_lift_inv s

/-- For any region: if it keeps its part, the part of the result and the part of the threads
are together the part it began with. -/
theorem Safe.roInv_spawn {D : Finset 𝔸} {c : Tree S.R (X × Th 𝔸 S)} {h : W}
    {Q : Finset 𝔸 → Set (X × W)} (s : M.Safe {emp} D c h (spawnPost M {emp} Q))
    (r : M.Safe {emp} D c h (keepPost h)) :
    M.Safe {emp} D c h (fun D => {p | p ∈ spawnPost M {emp} Q D ∧ p.2 = h}) :=
  s.and₀ r

/-- `ro-inv` for a region that is joined: if it keeps its part, the part of its result is
the part it began with. -/
theorem Safe.roInv_joined {D : Finset 𝔸} {c : Tree S.R (X × Th 𝔸 S)} (hc : Sched.Joined c)
    {h : W} {Q : Finset 𝔸 → Set (X × W)} (s : M.Safe {emp} D c h (spawnPost M {emp} Q))
    (r : M.Safe {emp} D c h (keepPost h)) :
    M.Safe {emp} D c h (spawnPost M {emp} fun D => {p | p ∈ Q D ∧ p.2 = h}) :=
  Safe.proof_roInv_joined hc s r

/-- `ro-inv` with an assertion: what held of the part of a joined region that keeps its
part holds of the part of its result. -/
theorem Safe.roInv_joined' {D : Finset 𝔸} {c : Tree S.R (X × Th 𝔸 S)} (hc : Sched.Joined c)
    {h : W} {Q : Finset 𝔸 → Set (X × W)} {F : Set W} (hF : h ∈ F)
    (s : M.Safe {emp} D c h (spawnPost M {emp} Q)) (r : M.Safe {emp} D c h (keepPost h)) :
    M.Safe {emp} D c h (spawnPost M {emp} fun D => {p | p ∈ Q D ∧ p.2 ∈ F}) := by
  refine (Safe.roInv_joined hc s r).conseq fun D => ?_
  rintro p ⟨h₁, h₂, hj, ⟨hm, hk⟩, ht⟩
  exact ⟨h₁, h₂, hj, ⟨hm, by rw [show h₁ = h from hk]; exact hF⟩, ht⟩

/-! ## The counterexample 6.2 -/

/-- `spawn t` keeps its part: it has no action. -/
theorem safe_spawn_keep {I : Set W} {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}} {h : W}
    (ht : Supports (↑D : Set 𝔸) t) :
    M.Safe I D (Sched.spawnR 𝔸 t) h (keepPost h) :=
  safe_ret (fun π hπ => (Sched.smul_spawnR π t).trans (by rw [ht π hπ]; rfl)) rfl

/-- The conclusion of `ro-inv` is false of `spawn t`, unless it began with nothing: the part
of its result is `emp`. -/
theorem not_roInv_spawn {I : Set W} {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}} {h : W}
    (s : M.Safe I D (Sched.spawnR 𝔸 t) h
      (spawnPost M I fun D => {p | p ∈ thPost 𝔸 W D ∧ p.2 = h})) : h = emp := by
  obtain ⟨h₁, h₂, -, ⟨he, hk⟩, -⟩ := s.ret_mem
  exact hk.symm.trans he

/-! ## The rule of the note -/

/-- `ro-inv` of the note, for a thread as a region.  The effect of the thread is read-only
in the sense of the note. -/
theorem Holds.roInv_lift (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) {𝒜 : S.Act → Prop}
    (h𝒜 : ∀ a, 𝒜 a → M.PersAct a) {c : Tree S.R X} (hA : Acts 𝒜 c) {m : Mode} {ε : Fx}
    {D₀ : Finset 𝔸} {P F' : Set W} {Q : Set (X × W)} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F')
    (hH : M.Holds m ε D₀ c P Q) (hro : ε.ro) {D : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) c)
    (hsQ : sQ ∪ sF ⊆ D) {h : W} (hh : h ∈ P ∩ F') :
    M.Safe {emp} D (Sched.lift 𝔸 c) h
      (spawnPost M {emp} fun _ => {q | q ∈ Q ∧ q.2 ∈ F'}) :=
  Holds.proof_roInv_lift hE hW h𝒜 hA hQ hF hH hro hs hsQ hh

/-- A thread with a read-only effect, as a region, keeps its part. -/
theorem Holds.keep_lift (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) {𝒜 : S.Act → Prop}
    (h𝒜 : ∀ a, 𝒜 a → M.PersAct a) {c : Tree S.R X} (hA : Acts 𝒜 c) {m : Mode} {ε : Fx}
    {D₀ : Finset 𝔸} {P : Set W} {Q : Set (X × W)} {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hH : M.Holds m ε D₀ c P Q) (hro : ε.ro) {D : Finset 𝔸}
    (hs : Supports (↑D : Set 𝔸) c) {h : W} (hsQ : sQ ∪ supp h ⊆ D) (hh : h ∈ P) :
    M.Safe {emp} D (Sched.lift 𝔸 c) h (keepPost h) :=
  Holds.proof_keep_lift hE hW h𝒜 hA hQ hH hro hs hsQ hh

end Machine

end SSA
