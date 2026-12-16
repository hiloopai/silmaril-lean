module

public import Silmaril.SSA.SSAOrdinary.Paper.Defs
import Silmaril.Proofs.SSA.SSAOrdinary.Adjust
import Silmaril.Proofs.SSA.SSAOrdinary.Atomic
import Silmaril.Proofs.SSA.SSAOrdinary.Collect
import Silmaril.Proofs.SSA.SSAOrdinary.Total
import Silmaril.Proofs.SSA.SSAOrdinary.Normalize

/-! # ANF and strict typing for Ghalayini and Krishnaswami's algorithms -/

public section

namespace SSA.Ord.Paper

variable {S : Sig} {Γ Δ L N : Ctx S} {ε : Eff} {A : S.Ty}

/-- Equation 20 gives priority to a single binding for an atomic operand. -/
theorem anfLet_atomic (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) L) (h : atomic a) :
    anfLet a r = .let_ a r := by
  rw [anfLet, Proofs.name_atom _ _ _ h, Tm.ren_id]

/-- Lemma 4.4 applies even when the continuation is outside ANF. -/
theorem anfLet_eqv (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) L) :
    Rgn.Eqv (anfLet a r) (.let_ a r) :=
  Proofs.anfLet_eqv a r

theorem anfLet_normal (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) L) (h : Normal r) :
    Normal (anfLet a r) :=
  Proofs.name_normal a _ r h

theorem anf_normal (r : Rgn S Γ L) : Normal (anf r) :=
  Proofs.anf_normal r

theorem anf_eqv (r : Rgn S Γ L) : Rgn.Eqv (anf r) r :=
  Proofs.anf_eqv r

theorem anf_port (r : Rgn S Γ L) : Rgn.Eqv (anf r) r.ANF.rgn :=
  (anf_eqv r).trans r.ANF_eqv.symm

/-- Repeated ANF on Figure 24 syntax adds no cases or groups. -/
theorem controls_anf (r : Rgn S Γ L) (h : Normal r) : controls (anf r) = controls r :=
  Proofs.controls_anf r h

-- Inlining here leaks an inaccessible compiler-generated helper to downstream modules.
/-- Execute equation 28, returning the output together with its derivation.
When both case rules apply, `keepCases` gives the terminator rule priority. -/
@[noinline] def collect (r : Rgn S Γ (N ++ L)) (h : Normal r) (W : Blocks S Γ L N)
    (keepCases := true) : {s // Collect S N r W s} :=
  Proofs.run keepCases r h W

/-- Lemma 4.5 for an arbitrary accumulator (equation 28). -/
theorem collect_exists (r : Rgn S Γ (N ++ L)) (h : Normal r) (W : Blocks S Γ L N) :
    ∃ s, Collect S N r W s :=
  ⟨_, (collect r h W).2⟩

theorem Collect.basic {r : Rgn S Γ (N ++ L)} {W : Blocks S Γ L N} {s : Rgn S Γ L}
    (c : Collect S N r W s) (h : Normal r) (g : ∀ ⦃B⦄ i, Basic (W (A := B) i)) : Basic s :=
  Proofs.collect_basic c h g

theorem Collect.eqv {r : Rgn S Γ (N ++ L)} {W : Blocks S Γ L N} {s : Rgn S Γ L}
    (c : Collect S N r W s) : Rgn.Eqv s (.wh N r W) :=
  Proofs.collect_eqv c

/-- Top-down collection agrees with the port's bottom-up collection,
including on nonempty groups of mutually recursive blocks. -/
theorem Collect.port {r : ARgn S Γ (N ++ L)}
    {W : ∀ ⦃B⦄, Var N B → SRgn S (B :: Γ) (N ++ L)} {s : Rgn S Γ L}
    (c : Collect S N r.rgn (fun _ i => (W i).rgn) s) :
    Rgn.Eqv s (r.ssa.whS N W).rgn :=
  c.eqv.trans ((SRgn.whS_eqv N _ _).trans
    (Rgn.Eqv.wh_congr r.ssa_eqv (fun _ _ => .refl _))).symm

theorem compiles_exists (r : Rgn S Γ L) : ∃ s, Compiles r s :=
  collect_exists (N := []) (anf r) (anf_normal r) empty

theorem Compiles.basic {r s : Rgn S Γ L} (c : Compiles r s) : Basic s :=
  Collect.basic c (anf_normal r) fun _ i => nomatch i

theorem Compiles.eqv {r s : Rgn S Γ L} (c : Compiles r s) : Rgn.Eqv s r :=
  (Collect.eqv c).trans ((Rgn.wh_nil _ _).trans (anf_eqv r))

/-- The common equality is the inherited lexical theory. -/
theorem Compiles.port {r s : Rgn S Γ L} (c : Compiles r s) : Rgn.Eqv s r.strict.rgn :=
  (Compiles.eqv c).trans r.strict_eqv.symm

/-- §4.2(d) changes an instruction in Figure 26 to a terminator in §3.1. -/
theorem adjust_abort (x : Var Γ .zero) (r : Rgn S (A :: Γ) L) :
    Rgn.Eqv (.let_ (.abort (ε := ε) (.var x)) r)
      (SRgn.tmr [] (.abort (.var x)) (fun _ i => nomatch i)).rgn :=
  Rgn.initial x _ _

/-- The named binary RHS invariant needed by the ordinary block grammar. -/
theorem Compiles.named {r s : Rgn S Γ L} (c : Compiles r s) : BasicForm true s :=
  Proofs.collect_basic c (Proofs.anf_normal r) fun _ i => nomatch i

/-- Ordinary SSA preserves the result, including under every recursive group. -/
theorem adjust_eqv (s : Rgn S Γ L) (h : BasicForm true s) : Rgn.Eqv (adjust s h).rgn s :=
  Proofs.adjust_eqv s h

/-- (R2) for the printed algorithm followed by the abort adjustment. -/
theorem Compiles.strict {r s : Rgn S Γ L} (c : Compiles r s) :
    Rgn.Eqv (adjust s c.named).rgn r :=
  (adjust_eqv s c.named).trans c.eqv

/-- Execute the whole §4.2 translation, including the abort adjustment. -/
def strict (r : Rgn S Γ L) (keepCases := true) : SRgn S Γ L :=
  let out := collect (N := []) (anf r) (anf_normal r) empty keepCases
  adjust out.1 (Compiles.named out.2)

theorem strict_eqv (r : Rgn S Γ L) (keepCases := true) :
    Rgn.Eqv (strict r keepCases).rgn r :=
  Compiles.strict (collect (N := []) (anf r) (anf_normal r) empty keepCases).2

end SSA.Ord.Paper
