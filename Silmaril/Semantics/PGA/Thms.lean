module

public import Silmaril.Semantics.PGA.Defs
public import Silmaril.Semantics.ITree.Thms
public import Mathlib.Logic.Small.Basic
import Silmaril.Proofs.Semantics.PGA.Laws
import Silmaril.Proofs.Semantics.PGA.Small

@[expose] public section

namespace Silmaril.Semantics.PGA

open Silmaril.Elgot.ITree (vis diverge)

variable {A : Type}
instance (A B : Type) : Small.{0} (Silmaril.Elgot.ITree.Tree (BoolEvent A) B) :=
  Proofs.Semantics.PGA.smallTree A B

/-- The four program-algebra equations hold already on instruction streams,
hence under thread extraction. Empty repetition is a silent loop. -/
theorem pga1 (x y z : Seq A) : (x.seq y).seq z = x.seq (y.seq z) :=
  Proofs.Semantics.PGA.seq_assoc x y z

theorem pga2 (x : Seq A) (n : Nat) (hn : 0 < n) : (x.power n).rep = x.rep :=
  Proofs.Semantics.PGA.power_rep x n hn

theorem pga3 (x y : Seq A) : x.rep.seq y = x.rep :=
  Proofs.Semantics.PGA.rep_seq x y

theorem pga4 (x y : Seq A) : (x.seq y).rep = x.seq (y.seq x).rep :=
  Proofs.Semantics.PGA.seq_rep_rotate x y

theorem extract_halt (prog : Seq A) (pc : Nat) (h : prog.at pc = .halt) :
    extractAt prog pc = pure () :=
  Proofs.Semantics.PGA.extract_halt prog pc h

theorem extract_zero (prog : Seq A) (pc : Nat) (h : prog.at pc = .jump 0) :
    extractAt prog pc = diverge :=
  Proofs.Semantics.PGA.extract_zero prog pc h

theorem extract_jump (prog : Seq A) (pc k : Nat) (h : prog.at pc = .jump (k + 1)) :
    extractAt prog pc = extractAt prog (pc + (k + 1)) :=
  Proofs.Semantics.PGA.extract_jump prog pc k h

theorem extract_basic (prog : Seq A) (pc : Nat) (a : A) (h : prog.at pc = .basic a) :
    extractAt prog pc = vis (.action a) (fun _ => extractAt prog (pc + 1)) :=
  Proofs.Semantics.PGA.extract_basic prog pc a h

theorem extract_pos (prog : Seq A) (pc : Nat) (a : A) (h : prog.at pc = .posTest a) :
    extractAt prog pc = vis (.action a) (fun b => extractAt prog (pc + if b then 1 else 2)) :=
  Proofs.Semantics.PGA.extract_pos prog pc a h

theorem extract_neg (prog : Seq A) (pc : Nat) (a : A) (h : prog.at pc = .negTest a) :
    extractAt prog pc = vis (.action a) (fun b => extractAt prog (pc + if b then 2 else 1)) :=
  Proofs.Semantics.PGA.extract_neg prog pc a h

end Silmaril.Semantics.PGA
