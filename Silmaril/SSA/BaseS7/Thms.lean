module

public import Silmaril.SSA.BaseS7.Defs
public import Silmaril.SSA.BasePreservation.Expansion.Value.Thms
import Silmaril.Proofs.SSA.BaseS7.Control
import Silmaril.Proofs.SSA.BaseS7.Observe
import Silmaril.Proofs.SSA.BaseS7.Move
import Silmaril.Proofs.SSA.BaseS7.Obstruction
import Silmaril.Proofs.SSA.BaseS7.Ghost
import Silmaril.Proofs.SSA.BaseS7.Cancel
import Silmaril.Proofs.SSA.BaseS7.Loop
import Silmaril.Proofs.SSA.BaseS7.Diagonal
import Silmaril.Proofs.SSA.BaseS7.Value

/-! One-sided typing in Neel Krishnaswami's *ssa-v2*, base assertion calculus.
New Silmaril proofs for S7. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseS7

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard RuleCorrespondence SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}

local notation "E" => HeapTypicality.effects N
local notation "G" => baseSpecs N

section Control

variable {T : Specs (model N)} {A : sig.Ty} {M : LTyR (model N) Γ k}

/-- An unused label admits some entry type under any stoup. -/
theorem unused (t : RTm (model N) Γ l (.lab k)) :
    ∃ K, On T E Regular (.lab m L t K) :=
  Proofs.unused t

/-- Any region has the requested grade in an impossible value context. -/
theorem zero (v : Tm sig .pure Γ .zero) (r : RTm (model N) Γ l .reg) :
    On T E Regular (.reg m L r P ε) :=
  Proofs.zero v r

/-- Arrow eta expansion preserves a regular typing in both modes. -/
theorem arrow_expand {t : RTm (model N) Γ l (.lab (.arr A))} {Q : Assn (model N) (A :: Γ)}
    (h : On T E Regular (.lab m L t (.arr A Q ε))) :
    On T E Regular (.lab m L (.lam (.app t.wk (.var .z))) (.arr A Q ε)) :=
  Proofs.arrow_expand h

end Control

section Observe

variable {T : Specs (model N)} {A : sig.Ty} {Q : Assn (model N) (A :: Γ)}
  {r : RTm (model N) (A :: Γ) l .reg}

/-- Discharge the substituted endpoint of observeLaw, retaining every effect guarantee. -/
theorem observe (w : Tm sig .pure Γ A) (hf : ∀ γ, (Q.fam γ).Functional)
    (hp : P.Entails ((Q.subst w).star .top))
    (h : On T E NoInv (.reg m L (.observe A Q r) P ε)) :
    Der T E (.reg m L (r.subst₁ w) P ε) ∧ Der T E (.eqReg L (.observe A Q r) (r.subst₁ w) P) :=
  Proofs.observe w hf hp h

variable (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
  (b : RTm (model N) (.base .val :: Γ) l .reg)

variable {u t : RTm (model N) Γ l .reg}

/-- The two read contracts coincide even before equation-based effect recovery. -/
theorem read_observe :
    On G E Regular (.reg m L (.op SEOp.read a b) P ε) ↔
    On G E Regular (.reg m L (.observe (.base .val) (pt a.wk (.var .z)) b) P ε) :=
  Proofs.read_observe a b

/-- Eliminate a read known from the input heap, independently of the typing witness. -/
theorem read (hp : P.Entails ((pt a v).star .top))
    (h : On G E NoInv (.reg m L (.op SEOp.read a b) P ε)) :
    Der G E (.reg m L (b.subst₁ v) P ε) ∧ Der G E (.eqReg L (.op SEOp.read a b) (b.subst₁ v) P) :=
  Proofs.read a v b hp h

end Observe

section Move

variable (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
  {u t : RTm (model N) Γ l .reg}

/-- All four action-to-ghost representations allow every base rule, including
active read-only invariance. The mode, stoup, input assertion and grade are unchanged. -/
theorem action {f : sig.EOp} {w : Tm sig .pure Γ (sig.esrc f)} {r : RTm (model N) (sig.etrg f :: Γ) l .reg}
    (z : Move m (.op f w r) t) (h : Der G E (.reg m L (.op f w r) P ε)) :
    Der G E (.reg m L t P ε) ∧ Der G E (.eqReg L (.op f w r) t P) :=
  Proofs.action z h

/-- Transfer any directed §4.8 representation in Move at the original mode and effect. -/
theorem move (z : Move m u t) (h : On G E NoInv (.reg m L u P ε)) :
    Der G E (.reg m L t P ε) ∧ Der G E (.eqReg L u t P) :=
  Proofs.move z h

/-- Drop a write of the known contents. -/
theorem write_same (hp : P.Entails ((pt a v).star .top))
    (h : On G E NoInv (.reg m L (.op SEOp.write (.pair a v) t.wk) P ε)) :
    Der G E (.reg m L t P ε) ∧ Der G E (.eqReg L (.op SEOp.write (.pair a v) t.wk) t P) :=
  Proofs.write_same a v hp h

/-- Insert a write of the known contents, even from an unrestricted derivation. -/
theorem insert_write (hp : P.Entails ((pt a v).star .top)) (h : Der G E (.reg m L t P ε)) :
    Der G E (.reg m L (.op SEOp.write (.pair a v) t.wk) P ε) ∧
    Der G E (.eqReg L (.op SEOp.write (.pair a v) t.wk) t P) :=
  Proofs.insert_write a v hp h

end Move

section Obstruction

variable (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))

/-- An inhabited regular total refill. Compare no_free_refill at the same address. -/
theorem adjacent_refill (γ : (model N).env Γ) :
    (∃ w, w ∈ (ptAny a).sat γ) ∧
    On G E Regular (.reg .tot (.arr .unit .top .one)
      (.exhale .unit (ptAny a).wk (.inhale .unit (pt a v).wk.wk (.app .stoup .unit)))
      (ptAny a) (Fx.detNb.both (Fx.none.both Fx.one))) :=
  Proofs.adjacent_refill a v γ

/-- No BASE derivation can type the free followed by this standalone inhale totally. -/
theorem no_free_refill {D : EffAlg (model N)} {δ : D.E Γ}
    (r : RTm (model N) (.unit :: .unit :: Γ) l .reg) (hne : ∃ γ w, w ∈ P.sat γ) :
    ¬ Der G D (.reg .tot L (.op SEOp.free a (.inhale .unit (pt a v).wk.wk r)) P δ) :=
  Proofs.no_free_refill a v r hne

end Obstruction

section Ghost

variable {T : Specs (model N)} {u t : RTm (model N) Γ l .reg}

/-- Remove exact havoc at the original grade. -/
theorem havoc (Q F : Assn (model N) Γ) (he : ∀ γ, (Q.sat γ).Subsingleton)
    (h : On T E NoInv (.reg m L (RTm.havoc Q t) (Q.star F) ε)) :
    Der T E (.reg m L t (Q.star F) ε) ∧ Der T E (.eqReg L (RTm.havoc Q t) t (Q.star F)) :=
  Proofs.havoc Q F he h

/-- Insert exact havoc without restricting the input derivation. -/
theorem insert_havoc (Q F : Assn (model N) Γ) (he : ∀ γ, (Q.sat γ).Subsingleton)
    (h : Der T E (.reg m L t (Q.star F) ε)) :
    Der T E (.reg m L (RTm.havoc Q t) (Q.star F) ε) ∧ Der T E (.eqReg L (RTm.havoc Q t) t (Q.star F)) :=
  Proofs.insert_havoc Q F he h

/-- Removing havoc preserves typing without exactness if the grade is forgotten. No equation. -/
theorem strip_havoc (Q : Assn (model N) Γ) (h : On T E NoInv (.reg m L (RTm.havoc Q t) P ε)) :
    Der T E (.reg m L t P Fx.none) :=
  Proofs.strip_havoc Q h

/-- Remove an absorbed havoc. Take identical assertions for idempotence. -/
theorem absorb (Q U : Assn (model N) Γ) (he : Q.Entails U)
    (hd : ∀ γ, ((U.wk (A := .unit)).fam γ).Determinate)
    (h : On T E NoInv (.reg m L (RTm.havoc Q (RTm.havoc U t)) P ε)) :
    Der T E (.reg m L (RTm.havoc U t) P ε) ∧
    Der T E (.eqReg L (RTm.havoc Q (RTm.havoc U t)) (RTm.havoc U t) P) :=
  Proofs.absorb Q U he hd h

/-- Contract havocFree or havocWrite with just the left typing. -/
theorem strip_cell (Q : Assn (model N) Γ) (rule : HeapRule P (RTm.havoc Q t) t)
    (h : On G E NoInv (.reg m L (RTm.havoc Q t) P ε)) :
    Der G E (.reg m L t P ε) ∧ Der G E (.eqReg L (RTm.havoc Q t) t P) :=
  Proofs.strip_cell Q rule h

end Ghost

section Cancel

variable {T : Specs (model N)} {u t : RTm (model N) Γ l .reg} {A : sig.Ty}

variable (Q : Assn (model N) (A :: Γ)) (ha : Q.Avail)
  (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)

include ha hd in
/-- Cancel a matched inhale and exhale, even when the tail starts with another inhale. -/
theorem cancel (h : On T E NoInv (.reg m L (.inhale A Q (.exhale .unit Q.wk t.wk.wk)) P ε)) :
    Der T E (.reg m L t P ε) ∧ Der T E (.eqReg L (.inhale A Q (.exhale .unit Q.wk t.wk.wk)) t P) :=
  Proofs.cancel Q ha hd h

include ha hd in
/-- Expand by an available, determinate pair with the same mode and effect. -/
theorem insert (h : On T E NoInv (.reg m L t P ε)) :
    Der T E (.reg m L (.inhale A Q (.exhale .unit Q.wk t.wk.wk)) P ε) ∧
    Der T E (.eqReg L (.inhale A Q (.exhale .unit Q.wk t.wk.wk)) t P) :=
  Proofs.insert Q ha hd h

end Cancel

section Loop

variable {T : Specs (model N)} {i j : sig.LTy} {M : LTyR (model N) Γ k}
  {b : RTm (model N) Γ l (.lab k)}

variable (x : RTm (model N) Γ l (.lab j)) (u : RTm (model N) Γ j (.lab i))
  (t : RTm (model N) Γ (.prod i k) (.lab k))

/-- Move the parameter map inside the loop. Even the total rule reuses its order. -/
theorem naturality (h : On T E NoInv (.lab m L (.fix (u.ssubst x) t) M)) :
    Der T E (.lab m L (.fix x (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) ∧
    Der T E (.eqLab L (.fix (u.ssubst x) t) (.fix x (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) :=
  Proofs.naturality x u t h

end Loop

section Diagonal

variable {T : Specs (model N)} {i : sig.LTy} {M : LTyR (model N) Γ k}

variable (x : RTm (model N) Γ l (.lab i)) (t : RTm (model N) Γ (.prod (.prod i k) k) (.lab k))

/-- Contract nested recursion at the full entry type in partial mode. -/
theorem diagonal (h : On T E NoInv (.lab m L (.fix x (.fix .stoup t)) M)) :
    Der T E (.lab .part L (.fix x (t.ssubst (.pair .stoup (.snd .stoup)))) M) ∧
    Der T E (.eqLab L (.fix x (.fix .stoup t)) (.fix x (t.ssubst (.pair .stoup (.snd .stoup)))) M) :=
  Proofs.diagonal x t h

/-- Expand diagonal recursion at the full entry type in partial mode. -/
theorem expand_diagonal (h : On T E NoInv (.lab m L (.fix x (t.ssubst (.pair .stoup (.snd .stoup)))) M)) :
    Der T E (.lab .part L (.fix x (.fix .stoup t)) M) ∧
    Der T E (.eqLab L (.fix x (.fix .stoup t)) (.fix x (t.ssubst (.pair .stoup (.snd .stoup)))) M) :=
  Proofs.expand_diagonal x t h

variable {j : sig.LTy} (u : RTm (model N) Γ i (.lab j)) (b : RTm (model N) Γ (.prod j k) (.lab k))

/-- Move the parameter map out of the loop. Close its type over the total variant. -/
theorem expand_naturality
    (h : On T E NoInv (.lab m L (.fix x (b.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M)) :
    Der T E (.lab m L (.fix (u.ssubst x) b) M) ∧
    Der T E (.eqLab L (.fix (u.ssubst x) b) (.fix x (b.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) :=
  Proofs.expand_naturality x u b h

end Diagonal

section Value

open BasePreservation.Expansion.Value

/-- Reverse root value β fails in both modes at every grade even from regular total typing. -/
theorem let_reverse (N : Type) [DecidableEq N] [Infinite N] :
    ∃ (v : Tm sig .pure [.unit] bit) (r : RTm (model N) [bit, .unit] (.arr .unit) .reg)
      (L : LTyR (model N) [.unit] (.arr .unit)),
      On (specs N) (HeapTypicality.effects N) Regular (.reg .tot L (r.subst₁ v) .emp Fx.one) ∧
      ∀ μ δ, ¬ Der (specs N) (HeapTypicality.effects N) (.reg μ L (.let_ v r) .emp δ) :=
  Proofs.let_reverse N

end Value

end SSA.BaseS7
