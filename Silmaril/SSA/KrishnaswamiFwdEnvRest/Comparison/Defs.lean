module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Defs
public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdEnvLem.Thms

/-! Independent formalization of Neel Krishnaswami's fork example at aadc952f
against the historical forward relation at f0941925. See
`docs/ssa/ssa-v2/krishnaswami-fwd-env-rest.md` and `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Vf0941925.SC.Pool.OldMake

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

noncomputable section

/-- The heap has one element. The thread token algebra remains unchanged. -/
local instance unitWorld : NomSepAlg ℕ Unit where
  toNominal := Nominal.discrete ℕ Unit
  Join _ _ _ := True
  emp := ()
  join_comm _ := trivial
  join_assoc _ _ := ⟨(), trivial, trivial⟩
  join_emp _ := trivial
  join_func _ _ := Subsingleton.elim _ _
  join_cancel _ _ := Subsingleton.elim _ _
  join_smul _ {_ _ _} _ := trivial

local instance unitSep : SepAlg Unit := unitWorld.toSepAlg

/-- No primitive actions are needed. Fork belongs to the extended thread signature. -/
abbrev S : ActSig := ⟨Empty, fun _ => Unit, fun _ => Unit⟩

abbrev M : Machine ℕ S Unit := ⟨fun a => nomatch a.kind⟩

abbrev P := Part ℕ Unit Unit

local instance partSep : SepAlg P := (inferInstance : NomSepAlg ℕ P).toSepAlg

local instance tokSep : SepAlg (Tok ℕ Unit) := (inferInstance : NomSepAlg ℕ (Tok ℕ Unit)).toSepAlg

abbrev C := Cfg ℕ S Unit Unit Unit

abbrev T := Tree (thrSigF ℕ Unit S).R Unit

abbrev E := Env.quiet ℕ Unit Unit Unit

abbrev sem : Unit → Set P := fun _ => {emp}

abbrev own : Unit → Finset ℕ := fun _ => ∅

abbrev F : E.Q → Prop := fun _ => True

abbrev d : Unit → T := fun _ => ⊥

abbrev Rs : Unit → P → T → Prop := fun _ _ u => u = ⊥

abbrev Jr : Unit → P → Prop := fun _ _ => True

abbrev D : Finset ℕ := {0, 1}

abbrev tree : T := Tree.node ⟨.inr .fork, ((), ())⟩ fun _ => ⊥

abbrev one (t : ℕ) (c : T) : C := Cfg.one Tbl.nil t c emp none

/-- The round thread at 1 has no run token. -/
abbrev rd : C := one 1 ⊥

/-- The old parent at 0 is ready to fork. -/
abbrev before : C := one 0 tree

/-- The child and parent keep separate thread slots. The child has a run token. -/
abbrev after (a : ℕ) : C :=
  ((((before.setThr a ⊥ emp).withTbl (Tbl.nil.thIns a ((), .running))).setThr 0
    ⊥ (hdl Unit a ())).setTok a ())

abbrev L := LibSt ℕ S Unit Unit Unit E.Q

abbrev old : L := ⟨before, emp, (emp : P), {1}, ∅⟩

/-- The product after the fork contains the handle and run token. -/
abbrev whole (a : ℕ) : P :=
  ((emp : P).1, (emp : P).2.1.insert a ⟨()⟩, (emp : P).2.2.1, (emp : P).2.2.2.insert a ⟨()⟩)

/-- A made key leaves the free set and enters the private table. -/
abbrev newOld (a : ℕ) : L := ⟨after a, whole a, (emp : P), {1} \ {a}, ∅ ∪ {a}⟩

abbrev lazyEnv := Env.lazyOf M sem E ∅ Rs F

abbrev rest : C := cfg0 S Unit

abbrev realEnv := Env.goOn M sem E F d

abbrev q (o : L) : realEnv.Q := (rest, emp, o)

abbrev start (o : L) := LzSt.start S Unit (emp : P) o D

abbrev lazyStart : Finset ℕ × C × lazyEnv.Q := (D, rd, Sum.inl (start old))

end
end SSA.Vf0941925.SC.Pool.OldMake
