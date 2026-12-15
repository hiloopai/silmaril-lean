module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongComm.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.GhostAlongComm

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongComm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

section General

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Z : Type u} [Nominal 𝔸 Z]

/-- An action of `𝒜` that keeps the frame in `M` keeps it in `M.only 𝒜`. -/
theorem only_persAct_of {𝒜 : S.Act → Prop} {a : S.Act} (ha : 𝒜 a) (h : M.PersAct a) :
    (M.only 𝒜).PersAct a :=
  proof_only_persAct_of ha h

variable {a b : S.Act} {f : S.R a → S.R b → Z}

/-- The two steps in the other order, in a frame, with the part between them. -/
theorem CommAt.parts (hI : M.NoInvent) (hPb : M.PersAct b) {h : W}
    (h0 : M.step b h ≠ none) {D : Finset 𝔸} {g w w₁ w₂ : W} {B B' : Finset 𝔸} {x : S.R a}
    {y : S.R b} (hc : M.CommAt a b D w) (hj : Join h g w)
    (hs : M.Step (Tree.op a) w B (Tree.ret x) w₁)
    (hs' : M.Step (Tree.op b) w₁ B' (Tree.ret y) w₂) (hb : supp b ⊆ D)
    (hBD : Disjoint B D) (hB'D : Disjoint B' (D ∪ B ∪ supp x ∪ supp w)) :
    ∃ v h_b, M.Step (Tree.op b) w B' (Tree.ret y) v ∧ Join h_b g v ∧
      M.Step (Tree.op a) v B (Tree.ret x) w₂ ∧ Disjoint B (supp y) :=
  CommAt.proof_parts hI hPb h0 hc hj hs hs' hb hBD hB'D

variable {E : Env 𝔸 W}

/-- Moves of the environment, the two steps in one frame, and what `ret (f x y)` shows after
them: `two a b f` shows it. -/
theorem AShow.both (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y))
    {D N : Finset 𝔸} {h h₁ h₂ w w₁ w₂ : W} {q q₁ : E.Q} {B B' : Finset 𝔸} {x : S.R a}
    {y : S.R b} (m : E.Moves h D q N q₁) (hj : Join h (E.frame q₁) w)
    (hs : M.Step (Tree.op a) w B (Tree.ret x) w₁) (hj₁ : Join h₁ (E.frame q₁) w₁)
    (hs' : M.Step (Tree.op b) w₁ B' (Tree.ret y) w₂) (hj₂ : Join h₂ (E.frame q₁) w₂)
    (hB : Disjoint B (D ∪ N)) (hB' : Disjoint B' (D ∪ N ∪ B)) (hBb : Disjoint B (supp b))
    (hB'x : Disjoint B' (supp x)) {ob : AOb 𝔸 W E.Q Z}
    (hs₂ : M.AShow E (D ∪ N ∪ B ∪ B') (Tree.ret (f x y) : Tree S.R Z) h₂ q₁ ob) :
    M.AShow E D (two a b f) h q (ob.pre (B ∪ B') N) :=
  AShow.proof_both hf m hj hs hj₁ hs' hj₂ hB hB' hBb hB'x hs₂

/-- What `two a b f` shows: the environment shows it alone, before the first step or between the
two; or the two steps are done, and `ret (f x y)` shows it. -/
theorem AShow.of_two {D : Finset 𝔸} {h : W} {q : E.Q} {ob : AOb 𝔸 W E.Q Z}
    (hs : M.AShow E D (two a b f) h q ob) :
    E.Idle h D q ob ∨ ∃ N₀ q₀ w₀ w₀' B₁ x h₁, E.Moves h D q N₀ q₀ ∧ Join h (E.frame q₀) w₀ ∧
      M.Step (Tree.op a) w₀ B₁ (Tree.ret x) w₀' ∧ Join h₁ (E.frame q₀) w₀' ∧
      Disjoint B₁ (D ∪ N₀) ∧
      (E.Idle h₁ (D ∪ N₀ ∪ B₁) q₀ ob ∨
        ∃ N₁ q₁ w₁ w₁' B₂ y h₂ ob₂, E.Moves h₁ (D ∪ N₀ ∪ B₁) q₀ N₁ q₁ ∧
          Join h₁ (E.frame q₁) w₁ ∧ M.Step (Tree.op b) w₁ B₂ (Tree.ret y) w₁' ∧
          Join h₂ (E.frame q₁) w₁' ∧ Disjoint B₂ (D ∪ N₀ ∪ B₁ ∪ N₁) ∧
          M.AShow E (D ∪ N₀ ∪ B₁ ∪ N₁ ∪ B₂) (Tree.ret (f x y) : Tree S.R Z) h₂ q₁ ob₂ ∧
          ob = ob₂.pre (B₁ ∪ B₂) (N₀ ∪ N₁)) :=
  AShow.proof_of_two hs

/-- The room shrinks at `a`: the moves between the two steps are moves before both, and both
steps are taken in the frame of the second. -/
theorem refNom_two_delay (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {s : Finset 𝔸} {h : W}
    (hsa : supp a ⊆ s) (hsb : supp b ⊆ s) (hh : supp h ⊆ s) (hPa : M.PersAct a)
    (hPb : M.PersAct b) (h0a : M.step a h ≠ none) (h0b : M.step b h ≠ none)
    (hcomm : ∀ g w, Join h g w → M.CommAt a b s w)
    (hroom : ∀ g w B x w' h', Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' →
      Join h' g w' → ∀ g', (∃ w₁, Join h' g' w₁) → ∃ w₁, Join h g' w₁) :
    M.RefNom s (two a b f) (two b a fun y x => f x y) h :=
  proof_refNom_two_delay hI hW hf hsa hsb hh hPa hPb h0a h0b hcomm hroom

/-- For `refNom_two_advance`: the step of `b`, in the frame of the step of `a`, and the two in
the other order. -/
theorem two_advance_key (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {s : Finset 𝔸} {h : W}
    (hsa : supp a ⊆ s) (hsb : supp b ⊆ s) (hh : supp h ⊆ s) (hPb : M.PersAct b)
    (h0b : M.step b h ≠ none) (hcomm : ∀ g w, Join h g w → M.CommAt a b s w)
    (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (hsD : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) {N₀ : Finset 𝔸} {q₀ : E.Q}
    {w₀ w₀' h₁ w h₂ : W} {B₁ B₂ : Finset 𝔸} {x : S.R a} {y : S.R b}
    (m₀ : E.Moves h D q N₀ q₀) (hj₀ : Join h (E.frame q₀) w₀)
    (hs₀ : M.Step (Tree.op a) w₀ B₁ (Tree.ret x) w₀') (hj₀' : Join h₁ (E.frame q₀) w₀')
    (hB₁ : Disjoint B₁ (D ∪ N₀)) (hs₁ : M.Step (Tree.op b) w₀' B₂ (Tree.ret y) w)
    (hj₁ : Join h₂ (E.frame q₀) w) (hB₂ : Disjoint B₂ (D ∪ N₀ ∪ B₁)) :
    supp h₂ ⊆ D ∪ N₀ ∪ B₁ ∪ B₂ ∧ ∃ v h_b, M.Step (Tree.op b) w₀ B₂ (Tree.ret y) v ∧
      Join h_b (E.frame q₀) v ∧ M.Step (Tree.op a) v B₁ (Tree.ret x) w ∧
      Disjoint B₁ (supp y) :=
  proof_two_advance_key hI hW hsa hsb hh hPb h0b hcomm E D q hsD hN hq m₀ hj₀ hs₀ hj₀' hB₁ hs₁ hj₁ hB₂

/-- The room grows at `b`, which can be done where `a` was: both steps are taken in the frame of
the first, and the moves between them are moves after both.  The room is asked to grow beside
the frames that do not have the names that the step of `b` makes. -/
theorem refNom_two_advance (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {s : Finset 𝔸} {h : W}
    (hsa : supp a ⊆ s) (hsb : supp b ⊆ s) (hh : supp h ⊆ s) (hPb : M.PersAct b)
    (h0b : M.step b h ≠ none) (hcomm : ∀ g w, Join h g w → M.CommAt a b s w)
    (hnext : ∀ g w B x w' h', Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' →
      Join h' g w' → M.step b h' ≠ none ∧ (∃ O, M.step b w' = some O ∧ O.Nonempty) ∧
        ∀ g₁ w₁ B' y w₁' h'', Join h' g₁ w₁ → M.Step (Tree.op b) w₁ B' (Tree.ret y) w₁' →
          Join h'' g₁ w₁' → ∀ g', Disjoint B' (supp g') → (∃ w₂, Join h' g' w₂) →
            ∃ w₂, Join h'' g' w₂) :
    M.RefNom s (two a b f) (two b a fun y x => f x y) h :=
  proof_refNom_two_advance hE hI hW hf hsa hsb hh hPb h0b hcomm hnext

end General

/-! ## The ghost steps -/

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

/-! ### The ghost actions keep the frame -/

theorem withGhostT_persAct_new (hW1 : NomSepAlg.W1 𝔸 W) :
    (M₀.withGhostT El).PersAct (newA 𝔸 S₀ El W) :=
  proof_withGhostT_persAct_new hW1

theorem withGhostT_persAct_inhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} (𝓟 : Fam 𝔸 (El s) W) :
    (M₀.withGhostT El).PersAct (inhA S₀ s 𝓟) :=
  proof_withGhostT_persAct_inhale hW1 𝓟

theorem withGhostT_persAct_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) : (M₀.withGhostT El).PersAct (exhA S₀ s 𝓟) :=
  proof_withGhostT_persAct_exhale hW1 hd

theorem withGhostT_persAct_observe (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hf : 𝓟.Functional) : (M₀.withGhostT El).PersAct (obsA S₀ s 𝓟) :=
  proof_withGhostT_persAct_observe hW1 hf

theorem withGhostT_persAct_act {a : S₀.Act} (ha : M₀.LocalAct a) :
    (M₀.withGhostT El).PersAct (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inl a.kind) a.arg) :=
  proof_withGhostT_persAct_act ha

/-! ### What a ghost step does to the part -/

/-- A step of `inhale`, in a frame: the part after it is the part before and a member of the
family. -/
theorem inhale_step_part (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    {h g w w' h' : W} {B : Finset 𝔸} {x : El s} (hj : Join h g w)
    (hs : (M₀.withGhostT El).Step (Tree.op (inhA S₀ s 𝓟)) w B (Tree.ret x) w')
    (hj' : Join h' g w') : ∃ p, p ∈ 𝓟.sat x ∧ Join h p h' ∧ B = supp (𝔸 := 𝔸) (x, p) \ supp 𝓟 :=
  proof_inhale_step_part hW1 hj hs hj'

/-- A step of `exhale` of a determinate family, in a frame: the part before it is the part
after and a member of the family. -/
theorem exhale_step_part (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) {h g w w' h' : W} {B : Finset 𝔸} {x : El s} (hj : Join h g w)
    (hs : (M₀.withGhostT El).Step (Tree.op (exhA S₀ s 𝓟)) w B (Tree.ret x) w')
    (hj' : Join h' g w') : ∃ p, p ∈ 𝓟.sat x ∧ Join h' p h ∧ B = ∅ :=
  proof_exhale_step_part hW1 hd hj hs hj'

/-- A step of `new`, in a frame: the part is the same. -/
theorem new_step_part {h g w w' h' : W} {B : Finset 𝔸} {x : 𝔸} (hj : Join h g w)
    (hs : (M₀.withGhostT El).Step (Tree.op (newA 𝔸 S₀ El W)) w B (Tree.ret x) w')
    (hj' : Join h' g w') : h' = h :=
  proof_new_step_part hj hs hj'

/-! ### The two orders, in one frame -/

/-- Two inhales, in one state. -/
theorem commAt_inhale_inhale (hW1 : NomSepAlg.W1 𝔸 W) {s t : Srt} (𝓟 : Fam 𝔸 (El s) W)
    (𝓠 : Fam 𝔸 (El t) W) {n : Finset 𝔸} (hP : supp 𝓟 ⊆ n) (hQ : supp 𝓠 ⊆ n) (w : W) :
    (M₀.withGhostT El).CommAt (inhA S₀ s 𝓟) (inhA S₀ t 𝓠) n w :=
  proof_commAt_inhale_inhale hW1 𝓟 𝓠 hP hQ w

/-- Two exhales of determinate families, in one state. -/
theorem commAt_exhale_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s t : Srt} {𝓟 : Fam 𝔸 (El s) W}
    {𝓠 : Fam 𝔸 (El t) W} (hdP : 𝓟.Determinate) (hdQ : 𝓠.Determinate) (n : Finset 𝔸) (w : W) :
    (M₀.withGhostT El).CommAt (exhA S₀ s 𝓟) (exhA S₀ t 𝓠) n w :=
  proof_commAt_exhale_exhale hW1 hdP hdQ n w

/-- `new` and then any action, in one state. -/
theorem commAt_new_left (hN : (M₀.withGhostT El).NoInvent) (b : (ghostSig 𝔸 S₀ El W).Act)
    {n : Finset 𝔸} (hb : supp b ⊆ n) (w : W) :
    (M₀.withGhostT El).CommAt (newA 𝔸 S₀ El W) b n w :=
  proof_commAt_new_left hN b hb w

/-- Any action and then `new`, in one state. -/
theorem commAt_new_right (b : (ghostSig 𝔸 S₀ El W).Act) (n : Finset 𝔸) (w : W) :
    (M₀.withGhostT El).CommAt b (newA 𝔸 S₀ El W) n w :=
  proof_commAt_new_right b n w

/-! ### The laws -/

section Laws

variable {Z : Type u} [Nominal 𝔸 Z]

/-- Two inhales: one order is refined by the other. -/
theorem refNom_inhale_inhale (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {s t : Srt}
    (𝓟 : Fam 𝔸 (El s) W) (𝓠 : Fam 𝔸 (El t) W)
    {f : El s → El t → Z} (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y))
    {n : Finset 𝔸} {h : W} (hP : supp 𝓟 ⊆ n) (hQ : supp 𝓠 ⊆ n) (hh : supp h ⊆ n) :
    (M₀.withGhostT El).RefNom n (two (inhA S₀ s 𝓟) (inhA S₀ t 𝓠) f)
      (two (inhA S₀ t 𝓠) (inhA S₀ s 𝓟) fun y x => f x y) h :=
  proof_refNom_inhale_inhale hI hW1 𝓟 𝓠 hf hP hQ hh

/-- `inhale-inhale` (`equations.md` 4.8), along frames. -/
theorem agreeNom_inhale_inhale (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {s t : Srt}
    {𝓟 : Fam 𝔸 (El s) W} {𝓠 : Fam 𝔸 (El t) W}
    {n : Finset 𝔸} {h : W} (hP : supp 𝓟 ⊆ n) (hQ : supp 𝓠 ⊆ n) (hh : supp h ⊆ n) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (inhaleT S₀ s 𝓟) fun x => Tree.bind (inhaleT S₀ t 𝓠) fun y => Tree.ret (x, y))
      (Tree.bind (inhaleT S₀ t 𝓠) fun y => Tree.bind (inhaleT S₀ s 𝓟) fun x => Tree.ret (x, y))
      h :=
  agreeNom_iff.2 ⟨refNom_inhale_inhale hI hW1 𝓟 𝓠 (f := Prod.mk) (fun _ _ _ => rfl) hP hQ hh,
    refNom_inhale_inhale hI hW1 𝓠 𝓟 (f := fun y x => (x, y)) (fun _ _ _ => rfl) hQ hP hh⟩

variable (hE : M₀.Equivariant) (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- Two exhales of determinate families, from a part that has both: one order is refined by
the other. -/
theorem refNom_exhale_exhale {s t : Srt} {𝓟 : Fam 𝔸 (El s) W} {𝓠 : Fam 𝔸 (El t) W}
    (hdP : 𝓟.Determinate) (hdQ : 𝓠.Determinate) {f : El s → El t → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {n : Finset 𝔸}
    {h p q r qr : W} {e : El s} {e' : El t} (hP : supp 𝓟 ⊆ n) (hQ : supp 𝓠 ⊆ n)
    (hh : supp h ⊆ n) (hp : p ∈ 𝓟.sat e) (hq : q ∈ 𝓠.sat e') (hqr : Join q r qr)
    (hpqr : Join p qr h) :
    (M₀.withGhostT El).RefNom n (two (exhA S₀ s 𝓟) (exhA S₀ t 𝓠) f)
      (two (exhA S₀ t 𝓠) (exhA S₀ s 𝓟) fun y x => f x y) h :=
  proof_refNom_exhale_exhale hE hI hW1 hdP hdQ hf hP hQ hh hp hq hqr hpqr

/-- `exhale-exhale` (`equations.md` 4.8), along frames, from a part that has both of what is
exhaled.  Without that, the law is false along frames: see the head of the file. -/
theorem agreeNom_exhale_exhale {s t : Srt} {𝓟 : Fam 𝔸 (El s) W} {𝓠 : Fam 𝔸 (El t) W}
    (hdP : 𝓟.Determinate) (hdQ : 𝓠.Determinate) {n : Finset 𝔸} {h : W} {e : El s} {e' : El t}
    (hP : supp 𝓟 ⊆ n) (hQ : supp 𝓠 ⊆ n) (hh : supp h ⊆ n)
    (hpre : h ∈ star (𝓟.sat e) (star (𝓠.sat e') Set.univ)) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (exhaleT S₀ s 𝓟) fun x => Tree.bind (exhaleT S₀ t 𝓠) fun y => Tree.ret (x, y))
      (Tree.bind (exhaleT S₀ t 𝓠) fun y => Tree.bind (exhaleT S₀ s 𝓟) fun x => Tree.ret (x, y))
      h :=
  proof_agreeNom_exhale_exhale hE hI hW1 hdP hdQ hP hQ hh hpre

/-- `new-commute` (`equations.md` 4.8), along frames: `new` and an action that keeps the frame
and does not fault from the part alone. -/
theorem agreeNom_new_comm {b : (ghostSig 𝔸 S₀ El W).Act}
    {f : 𝔸 → (ghostSig 𝔸 S₀ El W).R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {n : Finset 𝔸} {h : W}
    (hb : supp b ⊆ n) (hh : supp h ⊆ n) (hPb : (M₀.withGhostT El).PersAct b)
    (h0b : (M₀.withGhostT El).step b h ≠ none) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.bind (Tree.op b) fun y => Tree.ret (f x y))
      (Tree.bind (Tree.op b) fun y => Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.ret (f x y)) h :=
  proof_agreeNom_new_comm hE hI hW1 hf hb hh hPb h0b

/-- `new-commute`, for an action of the machine that is local and does not fault from the
part. -/
theorem agreeNom_new_comm_act {a : S₀.Act} (ha : M₀.LocalAct a) {n : Finset 𝔸} {h : W}
    (hn : supp a ⊆ n) (hh : supp h ⊆ n) (h0 : M₀.step a h ≠ none) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.bind (actT (El := El) a) fun y => Tree.ret (x, y))
      (Tree.bind (actT (El := El) a) fun y => Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.ret (x, y))
      h :=
  proof_agreeNom_new_comm_act hE hI hW1 ha hn hh h0

/-- `new-commute`, for `inhale`. -/
theorem agreeNom_new_comm_inhale {s : Srt} {𝓟 : Fam 𝔸 (El s) W} {n : Finset 𝔸} {h : W}
    (hP : supp 𝓟 ⊆ n) (hh : supp h ⊆ n) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.bind (inhaleT S₀ s 𝓟) fun y => Tree.ret (x, y))
      (Tree.bind (inhaleT S₀ s 𝓟) fun y => Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.ret (x, y))
      h :=
  proof_agreeNom_new_comm_inhale hE hI hW1 hP hh

/-- `new-commute`, for `exhale` of a determinate family, from a part that has what is
exhaled. -/
theorem agreeNom_new_comm_exhale {s : Srt} {𝓟 : Fam 𝔸 (El s) W} (hd : 𝓟.Determinate)
    {n : Finset 𝔸} {h : W} {e : El s} (hP : supp 𝓟 ⊆ n) (hh : supp h ⊆ n)
    (hpre : h ∈ star (𝓟.sat e) Set.univ) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.bind (exhaleT S₀ s 𝓟) fun y => Tree.ret (x, y))
      (Tree.bind (exhaleT S₀ s 𝓟) fun y => Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.ret (x, y))
      h :=
  proof_agreeNom_new_comm_exhale hE hI hW1 hd hP hh hpre

/-- `new-commute`, for `observe` of a functional family, from a part that has what is
observed. -/
theorem agreeNom_new_comm_observe {s : Srt} {𝓟 : Fam 𝔸 (El s) W} (hfun : 𝓟.Functional)
    {n : Finset 𝔸} {h : W} {e : El s} (hP : supp 𝓟 ⊆ n) (hh : supp h ⊆ n)
    (hpre : h ∈ star (𝓟.sat e) Set.univ) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.bind (observeT S₀ s 𝓟) fun y => Tree.ret (x, y))
      (Tree.bind (observeT S₀ s 𝓟) fun y => Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.ret (x, y))
      h :=
  proof_agreeNom_new_comm_observe hE hI hW1 hfun hP hh hpre

/-- `new-commute`, for `new`. -/
theorem agreeNom_new_comm_new {n : Finset 𝔸} {h : W} (hh : supp h ⊆ n) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun x =>
        Tree.bind (newT 𝔸 S₀ El W) fun y => Tree.ret ((x, y) : 𝔸 × 𝔸))
      (Tree.bind (newT 𝔸 S₀ El W) fun y =>
        Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.ret ((x, y) : 𝔸 × 𝔸)) h :=
  proof_agreeNom_new_comm_new hE hI hW1 hh

end Laws

end Ghost

end Machine

end SSA
