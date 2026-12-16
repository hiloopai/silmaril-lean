module

public import Silmaril.SSA.KrishnaswamiDec16.Par.Flip.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Par.Flip

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Flip.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

namespace Sched

variable (𝒮 : M.Sched)

theorem fix_arg (π : FinPerm 𝔸) : π • 𝒮.ch.arg = 𝒮.ch.arg :=
  proof_fix_arg 𝒮 π

/-- The tree of `flip` has no name. -/
theorem smul_op (π : FinPerm 𝔸) :
    π • (Tree.op 𝒮.ch : Tree S.R (S.R 𝒮.ch)) = Tree.op 𝒮.ch :=
  proof_smul_op 𝒮 π

/-- The names known support `let b = flip(); k b`, if they support `k`. -/
theorem supports_bind {s : Set 𝔸} {k : S.R 𝒮.ch → Tree S.R X} (hk : FunSupports s k) :
    Supports s (Tree.bind (Tree.op 𝒮.ch) k) :=
  proof_supports_bind 𝒮 hk

/-- `flip` never faults and is never blocked. -/
theorem step_nonempty (w : W) : ∃ O, M.step 𝒮.ch w = some O ∧ O.Nonempty :=
  ⟨_, 𝒮.step_eq w, ⟨_, Or.inl rfl⟩⟩

/-- `flip` does not consult the frame, as an action that may inhale does not. -/
theorem persAct : M.PersAct 𝒮.ch :=
  𝒮.localAct.persAct

theorem smul_outcome (π : FinPerm 𝔸) (b : S.R 𝒮.ch) (w : W) :
    π • (Res.mk ∅ (b, w) : Res 𝔸 (S.R 𝒮.ch × W)) = Res.mk ∅ (b, π • w) :=
  proof_smul_outcome 𝒮 π b w

/-- The step of `flip` is equivariant. -/
theorem equivariant_at (π : FinPerm 𝔸) (w : W) :
    M.step (π • 𝒮.ch) (π • w) = (M.step 𝒮.ch w).map fun O => (π • ·) '' O :=
  proof_equivariant_at 𝒮 π w

/-- The step of `flip` invents no name. -/
theorem noInvent_at {w : W} {O : Set (Res 𝔸 (S.R 𝒮.ch × W))} (h : M.step 𝒮.ch w = some O)
    {o : Res 𝔸 (S.R 𝒮.ch × W)} (ho : o ∈ O) : supp (𝔸 := 𝔸) o ⊆ supp 𝒮.ch ∪ supp w :=
  proof_noInvent_at 𝒮 h ho

/-- Each of the two results is a step, in any state: no name, and the state as it was. -/
theorem step_op {b : S.R 𝒮.ch} (hb : b = 𝒮.l ∨ b = 𝒮.r) (w : W) :
    M.Step (Tree.op 𝒮.ch) w ∅ (Tree.ret b) w :=
  proof_step_op 𝒮 hb w

/-- A step of `flip`: no name, the state as it was, and one of the two results. -/
theorem of_step_op {w w' : W} {B : Finset 𝔸} {x : S.R 𝒮.ch}
    (hs : M.Step (Tree.op 𝒮.ch) w B (Tree.ret x) w') :
    B = ∅ ∧ w' = w ∧ (x = 𝒮.l ∨ x = 𝒮.r) :=
  proof_of_step_op 𝒮 hs

/-! ## The specification, and the predicates -/

/-- The specification of `flip` with a frame: it keeps any set of parts.  Total. -/
theorem tripleTotal {P : Set W} {sP : Finset 𝔸} (hP : Supports (↑sP : Set 𝔸) P) :
    M.TripleTotal (Tree.op 𝒮.ch) P {p | p.2 ∈ P} :=
  proof_tripleTotal 𝒮 hP

/-- The specification of `flip`: from `emp` to `emp`. -/
theorem tripleTotal_emp :
    M.TripleTotal (Tree.op 𝒮.ch) ({emp} : Set W) {p | p.2 ∈ ({emp} : Set W)} :=
  proof_tripleTotal_emp 𝒮

/-- `Ψ_nb` for `flip`. -/
theorem nb (P : Set W) (D₀ : Finset 𝔸) : M.Nb D₀ (Tree.op 𝒮.ch) P :=
  proof_nb 𝒮 P D₀

/-- The two outcomes of `flip` differ. -/
theorem outcome_ne (w : W) :
    (Res.mk ∅ (𝒮.l, w) : Res 𝔸 (S.R 𝒮.ch × W)) ≠ Res.mk ∅ (𝒮.r, w) :=
  proof_outcome_ne 𝒮 w

theorem exitsTo {b : S.R 𝒮.ch} (hb : b = 𝒮.l ∨ b = 𝒮.r) (w : W) :
    M.ExitsTo (Tree.op 𝒮.ch) w (Res.mk ∅ (b, w)) :=
  proof_exitsTo 𝒮 hb w

/-- `flip` does not have `Ψ_det`: from any state it has two outcomes. -/
theorem not_det {P : Set W} (hP : P.Nonempty) : ¬ M.Det (Tree.op 𝒮.ch) P :=
  proof_not_det 𝒮 hP

/-- `flip` does not have `Ψ_ro`, as `Run/Behave.lean` reads it: `RoOut` asks one result, and
`flip` has two.  Each of its outcomes keeps the state and makes no name. -/
theorem not_ro {P : Set W} (hP : P.Nonempty) : ¬ M.Ro (Tree.op 𝒮.ch) P :=
  proof_not_ro 𝒮 hP

theorem swap_l : 𝒮.swap 𝒮.l = 𝒮.r :=
  proof_swap_l 𝒮

theorem swap_r : 𝒮.swap 𝒮.r = 𝒮.l :=
  proof_swap_r 𝒮

theorem swap_mem {b : S.R 𝒮.ch} (hb : b = 𝒮.l ∨ b = 𝒮.r) : 𝒮.swap b = 𝒮.l ∨ 𝒮.swap b = 𝒮.r :=
  proof_swap_mem 𝒮 hb

theorem swap_swap {b : S.R 𝒮.ch} (hb : b = 𝒮.l ∨ b = 𝒮.r) : 𝒮.swap (𝒮.swap b) = b :=
  proof_swap_swap 𝒮 hb

theorem pick_l {α : Type*} (c c' : α) : 𝒮.pick c c' 𝒮.l = c :=
  proof_pick_l 𝒮 c c'

theorem pick_r {α : Type*} (c c' : α) : 𝒮.pick c c' 𝒮.r = c' :=
  proof_pick_r 𝒮 c c'

theorem funSupports_pick {α : Type*} [MulAction (FinPerm 𝔸) α] {s : Set 𝔸} {r r' : α}
    (hr : Supports s r) (hr' : Supports s r') : FunSupports s (𝒮.pick r r') :=
  proof_funSupports_pick 𝒮 hr hr'

theorem supports_oplus {s : Set 𝔸} {r r' : Tree S.R X} (hr : Supports s r)
    (hr' : Supports s r') : Supports s (𝒮.oplus r r') :=
  proof_supports_oplus 𝒮 hr hr'

/-- A function of what a result chooses is what the result chooses of its values. -/
theorem pick_map {α β : Type*} (f : α → β) (c c' : α) (b : S.R 𝒮.ch) :
    f (𝒮.pick c c' b) = 𝒮.pick (f c) (f c') b := by
  unfold pick
  split_ifs <;> rfl

theorem funSupports_swap {s : Set 𝔸} {k : S.R 𝒮.ch → Tree S.R X} (hk : FunSupports s k) :
    FunSupports s fun b => k (𝒮.swap b) :=
  proof_funSupports_swap 𝒮 hk

variable {E : Env 𝔸 W}

/-- What `let b = flip(); k b` shows: the environment shows it alone; or moves of the
environment, and what `k b` shows from there, for one of the two results, from the same part and
with the same names known. -/
theorem show_of {k : S.R 𝒮.ch → Tree S.R X} {D : Finset 𝔸} {h : W} {q : E.Q}
    {ob : AOb 𝔸 W E.Q X} (hs : M.AShow E D (Tree.bind (Tree.op 𝒮.ch) k) h q ob) :
    E.Idle h D q ob ∨ ∃ N₀ q₀ x ob', E.Moves h D q N₀ q₀ ∧ (x = 𝒮.l ∨ x = 𝒮.r) ∧
      M.AShow E (D ∪ N₀) (k x) h q₀ ob' ∧ ob = ob'.pre ∅ N₀ :=
  proof_show_of 𝒮 hs

/-- Moves of the environment to a state whose frame the part fits, and what `k b` shows from
there, for either result: `let b = flip(); k b` shows it. -/
theorem show_mk {sd : Finset 𝔸} {k : S.R 𝒮.ch → Tree S.R X}
    (hk : FunSupports (↑sd : Set 𝔸) k) {D N₀ : Finset 𝔸} {h : W} {q q₀ : E.Q} {x : S.R 𝒮.ch}
    {ob' : AOb 𝔸 W E.Q X} (m : E.Moves h D q N₀ q₀) (hf : E.Fits h q₀)
    (hx : x = 𝒮.l ∨ x = 𝒮.r) (hs : M.AShow E (D ∪ N₀) (k x) h q₀ ob') :
    M.AShow E D (Tree.bind (Tree.op 𝒮.ch) k) h q (ob'.pre ∅ N₀) :=
  proof_show_mk 𝒮 hk m hf hx hs

/-! ## `flip-discard` -/

/-- **`flip-discard`**, along frames: `let b = flip(); r = r`, at any part. -/
theorem agreeNom_discard {s : Finset 𝔸} {r : Tree S.R X} (hr : Supports (↑s : Set 𝔸) r)
    (h : W) : M.AgreeNom s (Tree.bind (Tree.op 𝒮.ch) fun _ => r) r h :=
  proof_agreeNom_discard 𝒮 hr h

/-! ## `flip-swap` -/

theorem refNom_swap_aux {s : Finset 𝔸} {k k' : S.R 𝒮.ch → Tree S.R X}
    (hk' : FunSupports (↑s : Set 𝔸) k')
    (hkk : ∀ x, x = 𝒮.l ∨ x = 𝒮.r → k x = k' (𝒮.swap x)) (h : W) :
    M.RefNom s (Tree.bind (Tree.op 𝒮.ch) k) (Tree.bind (Tree.op 𝒮.ch) k') h :=
  proof_refNom_swap_aux 𝒮 hk' hkk h

/-- **`flip-swap`**, along frames: `let b = flip(); k b = let b = flip(); k b̄`, at any part. -/
theorem agreeNom_swap {s : Finset 𝔸} {k : S.R 𝒮.ch → Tree S.R X}
    (hk : FunSupports (↑s : Set 𝔸) k) (h : W) :
    M.AgreeNom s (Tree.bind (Tree.op 𝒮.ch) k) (Tree.bind (Tree.op 𝒮.ch) fun b => k (𝒮.swap b))
      h :=
  proof_agreeNom_swap 𝒮 hk h

/-! ## `flip-assoc` -/

theorem refNom_assoc_left {s : Finset 𝔸} {r₁ r₂ r₃ : Tree S.R X}
    (h₁ : Supports (↑s : Set 𝔸) r₁) (h₂ : Supports (↑s : Set 𝔸) r₂)
    (h₃ : Supports (↑s : Set 𝔸) r₃) (h : W) :
    M.RefNom s (𝒮.oplus (𝒮.oplus r₁ r₂) r₃) (𝒮.oplus r₁ (𝒮.oplus r₂ r₃)) h :=
  proof_refNom_assoc_left 𝒮 h₁ h₂ h₃ h

theorem refNom_assoc_right {s : Finset 𝔸} {r₁ r₂ r₃ : Tree S.R X}
    (h₁ : Supports (↑s : Set 𝔸) r₁) (h₂ : Supports (↑s : Set 𝔸) r₂)
    (h₃ : Supports (↑s : Set 𝔸) r₃) (h : W) :
    M.RefNom s (𝒮.oplus r₁ (𝒮.oplus r₂ r₃)) (𝒮.oplus (𝒮.oplus r₁ r₂) r₃) h :=
  proof_refNom_assoc_right 𝒮 h₁ h₂ h₃ h

/-- **`flip-assoc`**, along frames: `(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)`, at any part. -/
theorem agreeNom_assoc {s : Finset 𝔸} {r₁ r₂ r₃ : Tree S.R X}
    (h₁ : Supports (↑s : Set 𝔸) r₁) (h₂ : Supports (↑s : Set 𝔸) r₂)
    (h₃ : Supports (↑s : Set 𝔸) r₃) (h : W) :
    M.AgreeNom s (𝒮.oplus (𝒮.oplus r₁ r₂) r₃) (𝒮.oplus r₁ (𝒮.oplus r₂ r₃)) h :=
  agreeNom_iff.2 ⟨𝒮.refNom_assoc_left h₁ h₂ h₃ h, 𝒮.refNom_assoc_right h₁ h₂ h₃ h⟩

/-! ## `flip` commutes with any action -/

section Comm

variable {b : S.Act} {k : S.R 𝒮.ch → S.R b → Tree S.R X} {s : Finset 𝔸}

theorem refNom_comm_left
    (hk : ∀ π : FinPerm 𝔸, (∀ a ∈ (↑s : Set 𝔸), π a = a) → ∀ x y, π • k x y = k (π • x) (π • y))
    (h : W) :
    M.RefNom s (Tree.bind (Tree.op 𝒮.ch) fun x => Tree.bind (Tree.op b) fun y => k x y)
      (Tree.bind (Tree.op b) fun y => Tree.bind (Tree.op 𝒮.ch) fun x => k x y) h :=
  proof_refNom_comm_left 𝒮 hk h

theorem refNom_comm_right
    (hk : ∀ π : FinPerm 𝔸, (∀ a ∈ (↑s : Set 𝔸), π a = a) → ∀ x y, π • k x y = k (π • x) (π • y))
    (hb : Supports (↑s : Set 𝔸) (Tree.op b : Tree S.R (S.R b))) (h : W) :
    M.RefNom s (Tree.bind (Tree.op b) fun y => Tree.bind (Tree.op 𝒮.ch) fun x => k x y)
      (Tree.bind (Tree.op 𝒮.ch) fun x => Tree.bind (Tree.op b) fun y => k x y) h :=
  proof_refNom_comm_right 𝒮 hk hb h

/-- **`flip` commutes with any action**, along frames, at any part:
`let x = flip(); let y = b; k x y = let y = b; let x = flip(); k x y`.  Nothing is asked of `b`
but that the names known support its tree, as they do if they have its names
(`Tree.supports_op`). -/
theorem agreeNom_comm
    (hk : ∀ π : FinPerm 𝔸, (∀ a ∈ (↑s : Set 𝔸), π a = a) → ∀ x y, π • k x y = k (π • x) (π • y))
    (hb : Supports (↑s : Set 𝔸) (Tree.op b : Tree S.R (S.R b))) (h : W) :
    M.AgreeNom s (Tree.bind (Tree.op 𝒮.ch) fun x => Tree.bind (Tree.op b) fun y => k x y)
      (Tree.bind (Tree.op b) fun y => Tree.bind (Tree.op 𝒮.ch) fun x => k x y) h :=
  agreeNom_iff.2 ⟨𝒮.refNom_comm_left hk h, 𝒮.refNom_comm_right hk hb h⟩

/-- `agreeNom_comm` for the trees of `commute`: the two steps, and then a function of the two
results. -/
theorem agreeNom_comm_two {Z : Type u} [Nominal 𝔸 Z] {f : S.R 𝒮.ch → S.R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y))
    (hb : Supports (↑s : Set 𝔸) (Tree.op b : Tree S.R (S.R b))) (h : W) :
    M.AgreeNom s (two 𝒮.ch b f) (two b 𝒮.ch fun y x => f x y) h :=
  𝒮.agreeNom_comm (k := fun x y => (Tree.ret (f x y) : Tree S.R Z))
    (fun π _ x y => by rw [Tree.smul_ret, hf]) hb h

end Comm

/-! ## `duplicate` is false of `flip` -/

/-- Each of the two results is an exit, in any state. -/
theorem exits_op {b : S.R 𝒮.ch} (hb : b = 𝒮.l ∨ b = 𝒮.r) (w : W) :
    M.Exits (Tree.op 𝒮.ch) w ∅ b w :=
  proof_exits_op 𝒮 hb w

/-- **`duplicate` is false of `flip`**: `let x = flip(); let y = flip(); (x, y)` has the exit
`(l, r)`, and `let x = flip(); (x, x)` does not.  So no reading of `ro` has both `flip` and the
rule `duplicate`. -/
theorem not_duplicate (s : Finset 𝔸) (h : W) :
    ¬ M.AgreeNom s
      (Tree.bind (Tree.op 𝒮.ch) fun x => Tree.bind (Tree.op 𝒮.ch) fun y =>
        (Tree.ret (x, y) : Tree S.R (S.R 𝒮.ch × S.R 𝒮.ch)))
      (Tree.bind (Tree.op 𝒮.ch) fun x => Tree.ret (x, x)) h :=
  proof_not_duplicate 𝒮 s h

end Sched

end Machine

end SSA
