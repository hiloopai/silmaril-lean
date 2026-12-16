module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Flip.Defs
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.Atomic.Flip

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Flip.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## The token: fractions and precision -/

/-- Two cells at one location that compose, as parts. -/
theorem acell_join {l : 𝔸} {c₁ c₂ c : ACell Fam} (h : Cell.cjoin c₁ c₂ c) :
    Join (acell Fml l c₁) (acell Fml l c₂) (acell Fml l c) :=
  proof_acell_join h

/-- `at_{q₁+q₂}(l, Q) ⊢ at_{q₁}(l, Q) ∗ at_{q₂}(l, Q)`: the two pieces have the first timestamp
of the whole. -/
theorem atTok_split {q₁ q₂ : ℚ} (h₁ : 0 < q₁) (h₂ : 0 < q₂) {l : 𝔸} {Q : Fam} {V : RA.View 𝔸} :
    atTok Fml (q₁ + q₂) l Q V ⊆ vstar (atTok Fml q₁ l Q) (atTok Fml q₂ l Q) V :=
  proof_atTok_split h₁ h₂

/-- `at_{q₁}(l, Q) ∗ at_{q₂}(l, Q) ⊢ at_{q₁+q₂}(l, Q)`, with no condition: the parts of the
product are those of two cells that compose, and these have one first timestamp. -/
theorem atTok_join {q₁ q₂ : ℚ} {l : 𝔸} {Q : Fam} {V : RA.View 𝔸} :
    vstar (atTok Fml q₁ l Q) (atTok Fml q₂ l Q) V ⊆ atTok Fml (q₁ + q₂) l Q V :=
  proof_atTok_join

/-- **The token is precise.**  A part has at most one cell at `l`, and a cell that is a piece of
it has its family and its first timestamp. -/
theorem atTok_precise {q : ℚ} {l : 𝔸} {Q : Fam} {V : RA.View 𝔸} {z p p' : APart 𝔸 Fam Fml}
    (hp : p ∈ atTok Fml q l Q V) (hp' : p' ∈ atTok Fml q l Q V) (hs : Sub p z) (hs' : Sub p' z) :
    p = p' :=
  proof_atTok_precise hp hp' hs hs'

/-! ## One history at a location -/

/-- Two histories at one location do not compose. -/
theorem ptsTo_excl {c : 𝔸} {v w : Val 𝔸} {V V' : RA.View 𝔸} {a b p : APart 𝔸 Fam Fml}
    (ha : a ∈ ptsTo Fam Fml c v V) (hb : b ∈ ptsTo Fam Fml c w V') : ¬ Join a b p :=
  proof_ptsTo_excl ha hb

/-- A part has at most one sub-part that is a history at `c`. -/
theorem ptsTo_precise {c : 𝔸} {v w : Val 𝔸} {V V' : RA.View 𝔸} {z p p' : APart 𝔸 Fam Fml}
    (hp : p ∈ ptsTo Fam Fml c v V) (hp' : p' ∈ ptsTo Fam Fml c w V') (hs : Sub p z)
    (hs' : Sub p' z) : p = p' :=
  proof_ptsTo_precise hp hp' hs hs'

theorem bitAt_mono (c : 𝔸) : (bitAt Fam Fml c).Mono :=
  fun V V' h _ ⟨b, hb, hp⟩ => ⟨b, hb, ptsTo_mono c b V V' h hp⟩

/-- `J ∗ J ⊢ ⊥`. -/
theorem bitAt_excl {c : 𝔸} {V V' : RA.View 𝔸} {a b p : APart 𝔸 Fam Fml}
    (ha : a ∈ bitAt Fam Fml c V) (hb : b ∈ bitAt Fam Fml c V') : ¬ Join a b p :=
  proof_bitAt_excl ha hb

theorem bitAt_precise {c : 𝔸} {V : RA.View 𝔸} {z p p' : APart 𝔸 Fam Fml}
    (hp : p ∈ bitAt Fam Fml c V) (hp' : p' ∈ bitAt Fam Fml c V) (hs : Sub p z)
    (hs' : Sub p' z) : p = p' :=
  proof_bitAt_precise hp hp' hs hs'

namespace FlipSem

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} (S : FlipSem semR app)

include S in
/-- The formula of the half token is precise. -/
theorem tok_precise (k c : 𝔸) : RPrecise semR (S.tok k c) :=
  proof_tok_precise S k c

include S in
/-- Each formula of the family is precise. -/
theorem fam_precise (c : 𝔸) (u : Val 𝔸) : RPrecise semR (app (S.fam c) u) :=
  proof_fam_precise S c u

end FlipSem

/-! ## The pieces are equivariant -/

section Smul

variable {tok : 𝔸 → 𝔸 → Fml}

omit [Infinite 𝔸] in
/-- `lock_at` is equivariant. -/
theorem smul_lockAt (π : FinPerm 𝔸) (k : 𝔸) : π • lockAt Fml k = lockAt Fml (π k) :=
  proof_smul_lockAt π k

omit [Infinite 𝔸] in
theorem supports_lockAt {k : 𝔸} {D : Finset 𝔸} (hk : k ∈ D) :
    Supports (↑D : Set 𝔸) (lockAt Fml k) := fun π hπ => by
  rw [smul_lockAt, hπ k hk]

omit [Infinite 𝔸] in
theorem smul_childBody (π : FinPerm 𝔸) (k c : 𝔸) (v : Val 𝔸) :
    π • childBody Fml k c v = childBody Fml (π k) (π c) (π • v) :=
  proof_smul_childBody π k c v

omit [Infinite 𝔸] in
theorem smul_child (π : FinPerm 𝔸) (k c : 𝔸) (v : Val 𝔸) :
    π • child Fml k c v = child Fml (π k) (π c) (π • v) :=
  proof_smul_child π k c v

omit [Infinite 𝔸] in
theorem smul_flipEnd (π : FinPerm 𝔸) (k c : 𝔸) (r : Val 𝔸) :
    π • flipEnd Fml k c r = flipEnd Fml (π k) (π c) (π • r) :=
  proof_smul_flipEnd π k c r

omit [Infinite 𝔸] in
theorem smul_flipTail (π : FinPerm 𝔸) (k c : 𝔸) :
    π • flipTail Fml k c = flipTail Fml (π k) (π c) :=
  proof_smul_flipTail π k c

omit [Infinite 𝔸] in
theorem smul_flipJoin (π : FinPerm 𝔸) (k c a b : 𝔸) :
    π • flipJoin Fml k c a b = flipJoin Fml (π k) (π c) (π a) (π b) :=
  proof_smul_flipJoin π k c a b

omit [Infinite 𝔸] in
theorem smul_flipFork2 (htok : ∀ (π : FinPerm 𝔸) (k c : 𝔸), π • tok k c = tok (π k) (π c))
    (π : FinPerm 𝔸) (k c a : 𝔸) :
    π • flipFork2 Fml tok k c a = flipFork2 Fml tok (π k) (π c) (π a) :=
  proof_smul_flipFork2 htok π k c a

omit [Infinite 𝔸] in
theorem smul_flipFork1 (htok : ∀ (π : FinPerm 𝔸) (k c : 𝔸), π • tok k c = tok (π k) (π c))
    (π : FinPerm 𝔸) (k c : 𝔸) :
    π • flipFork1 Fml tok k c = flipFork1 Fml tok (π k) (π c) :=
  proof_smul_flipFork1 htok π k c

omit [Infinite 𝔸] in
theorem smul_flipLock (htok : ∀ (π : FinPerm 𝔸) (k c : 𝔸), π • tok k c = tok (π k) (π c))
    (π : FinPerm 𝔸) (c : 𝔸) : π • flipLock Fml tok c = flipLock Fml tok (π c) :=
  proof_smul_flipLock htok π c

omit [Infinite 𝔸] in
theorem flipEnd_funSupports {k c : 𝔸} {D : Finset 𝔸} (hk : k ∈ D) (hc : c ∈ D) :
    FunSupports (↑D : Set 𝔸) (flipEnd Fml k c) :=
  proof_flipEnd_funSupports hk hc

end Smul

/-! ## The triples -/

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {s : Finset 𝔸}

/-- `write(c, v)` of a bit keeps `∃b ∈ {0, 1}. c ↦ b`. -/
theorem bitAt_write {c : 𝔸} {v : Val 𝔸} (hv : v = Val.num 0 ∨ v = Val.num 1) (hc : c ∈ s) :
    Protocols.ATriple semR app s (bitAt Fam Fml c) (opA Fml (.inl SEOpD16.write) (c, v)) fun _ =>
      bitAt Fam Fml c :=
  proof_bitAt_write hv hc

/-- `read(c)` beside a frame: the value read is a bit, and it is the value of `c`. -/
theorem bitAt_read {c : 𝔸} {F : VAssn 𝔸 Fam Fml} (hF : F.Mono) (hc : c ∈ s) :
    Protocols.ATriple semR app s (vstar F (bitAt Fam Fml c)) (opA Fml (.inl SEOpD16.read) c) fun x V =>
      {p | (x = Val.num 0 ∨ x = Val.num 1) ∧ p ∈ vstar F (ptsTo Fam Fml c x) V} :=
  proof_bitAt_read hF hc

namespace FlipSem

variable (S : FlipSem semR app)

/-- **The body of a child.**
`{ at_q(k, Q_c) } lock_at(k); write(c, v); unlock_at(k) { at_q(k, Q_c) }`, for a bit `v`. -/
theorem childBody_triple {q : ℚ} {k c : 𝔸} {v : Val 𝔸} (hv : v = Val.num 0 ∨ v = Val.num 1)
    (hk : k ∈ s) (hc : c ∈ s) :
    Protocols.ATriple semR app s (atTok Fml q k (S.fam c)) (childBody Fml k c v) fun _ =>
      atTok Fml q k (S.fam c) :=
  proof_childBody_triple S hv hk hc

/-- **A child**, from the half token to the half token. -/
theorem child_thread {k c : 𝔸} {v : Val 𝔸} (hv : v = Val.num 0 ∨ v = Val.num 1) (hk : k ∈ s)
    (hc : c ∈ s) : AThread semR app s (semR (S.tok k c)) (child Fml k c v) (S.tok k c) :=
  proof_child_thread S hv hk hc

/-- `{ at₁(k, Q_c) ∗ c ↦ r } let x = unshare(k); free(k); free(c); ret r { x. emp ∧ x = r }`:
the lock is held, since `c ↦ r` is in hand. -/
theorem flipEnd_triple {k c : 𝔸} {r : Val 𝔸} (hk : k ∈ s) (hc : c ∈ s)
    (hr : supp (𝔸 := 𝔸) r ⊆ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml 1 k (S.fam c)) (ptsTo Fam Fml c r)) (flipEnd Fml k c r)
      fun x => vpure 𝔸 Fam Fml (x = r) :=
  proof_flipEnd_triple S hk hc hr

/-- **The tail.**  `{ at₁(k, Q_c) } lock_at(k); let r = read(c); let x = unshare(k); free(k);
free(c); ret r { r. emp ∧ (r = 0 ∨ r = 1) }`. -/
theorem flipTail_triple {k c : 𝔸} (hk : k ∈ s) (hc : c ∈ s) :
    Protocols.ATriple semR app s (atTok Fml 1 k (S.fam c)) (flipTail Fml k c) fun r =>
      vpure 𝔸 Fam Fml (r = Val.num 0 ∨ r = Val.num 1) :=
  proof_flipTail_triple S hk hc

/-- `{ handle(a, at_½) ∗ handle(b, at_½) } join a; join b; … { r. emp ∧ (r = 0 ∨ r = 1) }`. -/
theorem flipJoin_triple {k c a b : 𝔸} (hk : k ∈ s) (hc : c ∈ s) (ha : a ∈ s) (hb : b ∈ s) :
    Protocols.ATriple semR app s (vstar (hdlA Fam a (S.tok k c)) (hdlA Fam b (S.tok k c)))
      (flipJoin Fml k c a b) fun r => vpure 𝔸 Fam Fml (r = Val.num 0 ∨ r = Val.num 1) :=
  proof_flipJoin_triple S hk hc ha hb

/-- The second `fork`, from a half token and the handle of the first child. -/
theorem flipFork2_triple {k c a : 𝔸} (hk : k ∈ s) (hc : c ∈ s) (ha : a ∈ s) :
    Protocols.ATriple semR app s (vstar (semR (S.tok k c)) (hdlA Fam a (S.tok k c)))
      (flipFork2 Fml S.tok k c a) fun r => vpure 𝔸 Fam Fml (r = Val.num 0 ∨ r = Val.num 1) :=
  proof_flipFork2_triple S hk hc ha

/-- The first `fork`, from the two half tokens. -/
theorem flipFork1_triple {k c : 𝔸} (hk : k ∈ s) (hc : c ∈ s) :
    Protocols.ATriple semR app s (vstar (semR (S.tok k c)) (semR (S.tok k c)))
      (flipFork1 Fml S.tok k c) fun r => vpure 𝔸 Fam Fml (r = Val.num 0 ∨ r = Val.num 1) :=
  proof_flipFork1_triple S hk hc

/-- From `∃b ∈ {0, 1}. c ↦ b`: the lock is made, and its token is cut in two. -/
theorem flipLock_triple {c : 𝔸} (hc : c ∈ s) :
    Protocols.ATriple semR app s (bitAt Fam Fml c) (flipLock Fml S.tok c) fun r =>
      vpure 𝔸 Fam Fml (r = Val.num 0 ∨ r = Val.num 1) :=
  proof_flipLock_triple S hc

/-- **`flip_at`.**  `{ emp } flip_at() { r. emp ∧ (r = 0 ∨ r = 1) }`: the program is RA-safe from
the empty part, it ends with the empty part, and its result is a bit. -/
theorem flipAt_triple :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True) (flipAt Fml S.tok) fun r =>
      vpure 𝔸 Fam Fml (r = Val.num 0 ∨ r = Val.num 1) :=
  proof_flipAt_triple S

end FlipSem

end Atomic

end RAV

end SSA
