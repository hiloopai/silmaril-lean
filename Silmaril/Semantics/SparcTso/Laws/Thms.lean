module

public import Silmaril.Semantics.SparcTso.Laws.Defs
import Silmaril.Proofs.Semantics.SparcTso.Laws.Cmd
import Silmaril.Proofs.Semantics.SparcTso.Laws.Skip
import Silmaril.Proofs.Semantics.SparcTso.Laws.While

/-!
# SPARC TSO: laws of parallel programming (§3.3.1)

Kavanagh–Brookes (arXiv:1711.00931v4) §3.3.1. The laws below need only the
identification of pomsets up to isomorphism (`CmdEquiv`):

* `(c₁;c₂);c₃ ≡ c₁;(c₂;c₃)` (`CmdEquiv.seq_assoc`),
* `c₁ ∥ c₂ ≡ c₂ ∥ c₁` (`CmdEquiv.par_comm`),
* `(c₁ ∥ c₂) ∥ c₃ ≡ c₁ ∥ (c₂ ∥ c₃)` (`CmdEquiv.par_assoc`),
* `(if b then c₁ else c₂);c₃ ≡ if b then c₁;c₃ else c₂;c₃` (`CmdEquiv.ite_seq`).

They rest on `P_T(c₁;c₂) ≈ P_T(c₁) ⊳ P_T(c₂)` (`pt_seq`): flushing twice is flushing
once up to isomorphism.

The unit laws `skip;c ≡ c ≡ c;skip` need `δ`-identification as well
(`CmdEquivSkip.skip_seq`, `CmdEquivSkip.seq_skip`): `P_B_L(skip) = {({δ}, L)}` adds an
event. They fail up to isomorphism alone: `skip;skip` has a two-event pomset from
the empty buffer and `skip` only one-event ones (`not_cmdEquiv_skip_skip`). Every
`P_T` pomset of a command is non-empty (`Cmd.pt_nonempty`), as `δ`-identification
requires.

The `while` unfolding `while b do c ≡ if b then (c; while b do c) else skip` also
holds up to `δ`-identification (`CmdEquivSkip.while_unfold`). Peeling one iteration
off the infinite unrolling `I^ω` uses `Pomset.omegaSeqUnfold`; the `δ` of the
`else skip` branch is deleted. The isomorphism-level unfolding of `P_B` itself is
`Cmd.pt_while_kequiv`. Up to isomorphism alone the unfolding fails, already for
`while false do c` (`not_cmdEquiv_while_false`): the unfolded `else skip` branch
adds a `δ`.

`skip ∥ c ≢ c`, as the paper notes, already for `c = (x := v)` and even up to
`δ`-identification: `x := v` can end with its write still buffered, while every
parallel composition ends with an empty buffer (`not_cmdEquiv_skip_par`,
`not_cmdEquivSkip_skip_par`). Proofs are in
`Silmaril.Proofs.Semantics.SparcTso.Laws`.
-/

public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

/-- `P_T(c₁;c₂)` and `P_T(c₁) ⊳ P_T(c₂)` agree up to isomorphism. -/
theorem Cmd.pt_seq_kequiv (c₁ c₂ : Cmd Loc Val) :
    KEquiv (Cmd.seq c₁ c₂).pt (kcomp c₁.pt c₂.pt) :=
  Proofs.Semantics.SparcTso.Laws.pt_seq c₁ c₂

theorem CmdEquiv.seq_assoc (c₁ c₂ c₃ : Cmd Loc Val) :
    CmdEquiv (Cmd.seq (Cmd.seq c₁ c₂) c₃) (Cmd.seq c₁ (Cmd.seq c₂ c₃)) :=
  Proofs.Semantics.SparcTso.Laws.seq_assoc c₁ c₂ c₃

theorem CmdEquiv.par_comm (c₁ c₂ : Cmd Loc Val) : CmdEquiv (Cmd.par c₁ c₂) (Cmd.par c₂ c₁) :=
  Proofs.Semantics.SparcTso.Laws.par_comm c₁ c₂

theorem CmdEquiv.par_assoc (c₁ c₂ c₃ : Cmd Loc Val) :
    CmdEquiv (Cmd.par (Cmd.par c₁ c₂) c₃) (Cmd.par c₁ (Cmd.par c₂ c₃)) :=
  Proofs.Semantics.SparcTso.Laws.par_assoc c₁ c₂ c₃

theorem CmdEquiv.ite_seq (b : BExp Loc Val) (c₁ c₂ c₃ : Cmd Loc Val) :
    CmdEquiv (Cmd.seq (Cmd.ite b c₁ c₂) c₃) (Cmd.ite b (Cmd.seq c₁ c₃) (Cmd.seq c₂ c₃)) :=
  Proofs.Semantics.SparcTso.Laws.ite_seq b c₁ c₂ c₃

theorem CmdEquiv.refl (c : Cmd Loc Val) : CmdEquiv c c :=
  Proofs.Semantics.SparcTso.Laws.kequiv_refl c.pt

theorem CmdEquiv.symm {c c' : Cmd Loc Val} (h : CmdEquiv c c') : CmdEquiv c' c :=
  Proofs.Semantics.SparcTso.Laws.kequiv_symm h

theorem CmdEquiv.trans {c c' c'' : Cmd Loc Val} (h₁ : CmdEquiv c c') (h₂ : CmdEquiv c' c'') :
    CmdEquiv c c'' :=
  Proofs.Semantics.SparcTso.Laws.kequiv_trans h₁ h₂

/-- Every `P_T` triple of `c₁ ∥ c₂` ends with an empty buffer. -/
theorem Cmd.pt_par_buf {c₁ c₂ : Cmd Loc Val} {L : Buf Loc Val}
    {q : TPomset Loc Val × Buf Loc Val} (h : q ∈ (Cmd.par c₁ c₂).pt L) : q.2 = [] :=
  Proofs.Semantics.SparcTso.Laws.pt_par_buf h

/-- `skip ∥ (x := v) ≢ x := v`. -/
theorem not_cmdEquiv_skip_par (x : Loc) (v : Val) :
    ¬ CmdEquiv (Cmd.par .skip (Cmd.assign x (.val v))) (Cmd.assign x (.val v)) := fun h =>
  Proofs.Semantics.SparcTso.Laws.not_setSim_skip_par x v (h []).2

/-- `skip ∥ (x := v) ≢ x := v`, even up to `δ`-identification. -/
theorem not_cmdEquivSkip_skip_par (x : Loc) (v : Val) :
    ¬ CmdEquivSkip (Cmd.par .skip (Cmd.assign x (.val v))) (Cmd.assign x (.val v)) := fun h =>
  Proofs.Semantics.SparcTso.Laws.not_setSimSkip_skip_par x v (h []).2

/-- Every `P_T` pomset of a command has an event. -/
theorem Cmd.pt_nonempty (c : Cmd Loc Val) {L : Buf Loc Val} {q : TPomset Loc Val × Buf Loc Val}
    (h : q ∈ c.pt L) : Nonempty q.1.E :=
  Proofs.Semantics.SparcTso.Laws.cmd_pt_nonempty c h

/-- `skip;c ≡ c` up to `δ`-identification. -/
theorem CmdEquivSkip.skip_seq (c : Cmd Loc Val) : CmdEquivSkip (Cmd.seq .skip c) c := fun L =>
  ⟨Proofs.Semantics.SparcTso.Laws.skip_seq_sim c L, Proofs.Semantics.SparcTso.Laws.sim_skip_seq c L⟩

/-- `c;skip ≡ c` up to `δ`-identification. -/
theorem CmdEquivSkip.seq_skip (c : Cmd Loc Val) : CmdEquivSkip (Cmd.seq c .skip) c := fun L =>
  ⟨Proofs.Semantics.SparcTso.Laws.seq_skip_sim c L, Proofs.Semantics.SparcTso.Laws.sim_seq_skip c L⟩

/-- `skip;skip ≢ skip` up to isomorphism alone, so the unit laws need `δ`-identification. -/
theorem not_cmdEquiv_skip_skip :
    ¬ CmdEquiv (Cmd.seq .skip .skip : Cmd Loc Val) (Cmd.skip : Cmd Loc Val) := fun h =>
  Proofs.Semantics.SparcTso.Laws.not_setSim_skip_skip (h []).1

/-- `P_T(while b do c) ≈ P_T_{·,false}(b) ∪ P_T_{·,true}(b) ⊳ P_T(c; while b do c)` up
to isomorphism. -/
theorem Cmd.pt_while_kequiv (b : BExp Loc Val) (c : Cmd Loc Val) :
    KEquiv (Cmd.whileDo b c).pt
      (fun L => b.ptAt false L ∪ kcomp (b.ptAt true) (Cmd.seq c (Cmd.whileDo b c)).pt L) :=
  Proofs.Semantics.SparcTso.Laws.pt_while_kequiv b c

/-- `while b do c ≡ if b then (c; while b do c) else skip`, up to `δ`-identification. -/
theorem CmdEquivSkip.while_unfold (b : BExp Loc Val) (c : Cmd Loc Val) :
    CmdEquivSkip (Cmd.whileDo b c) (Cmd.ite b (Cmd.seq c (Cmd.whileDo b c)) .skip) :=
  Proofs.Semantics.SparcTso.Laws.while_unfold b c

/-- `while false do c ≢ if false then (c; while false do c) else skip` up to isomorphism
alone. -/
theorem not_cmdEquiv_while_false (c : Cmd Loc Val) :
    ¬ CmdEquiv (Cmd.whileDo (.lit false) c)
      (Cmd.ite (.lit false) (Cmd.seq c (Cmd.whileDo (.lit false) c)) .skip) := fun h =>
  Proofs.Semantics.SparcTso.Laws.not_setSim_while_false c (h []).2

end Silmaril.Semantics.SparcTso
