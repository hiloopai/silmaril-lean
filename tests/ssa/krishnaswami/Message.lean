module

import Silmaril.SSA.KrishnaswamiMessage.RA.Thms

/-! Silmaril clients of Neel Krishnaswami’s message-passing proof at `a2ebf544`. -/

open SSA RAV RAV.Atomic
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

-- The RA layer includes both a renamed SC signature and its RA adequacy theorem.
example : SSA.SC.Std.sig = SSA.Std.sigD16 := rfl

#check SSA.SC.CValidReg.run_triple_ra

-- Two SC topics declare this lemma. The RA layer imports only one of them.
#check SSA.SC.Pool.Cfg.stopPost_congr

-- The two transfer formulas and every case of the message family are precise.
example (x y : 𝔸) (v : Val 𝔸) :
    RPrecise CASUse.isem (msgSem.pre x y) ∧ RPrecise CASUse.isem (msgSem.tok x y) ∧
    RPrecise CASUse.isem (CASUse.iapp (CASUse.IFam.msg x) v) :=
  ⟨msgSem.pre_precise x y, msgSem.tok_precise x y, msgSem.fam_precise x v⟩

-- Only the flag address must be known to the receive loop.
example (x y : 𝔸) :
    Protocols.ATriple CASUse.isem CASUse.iapp {y}
      (atTok (CASUse.IFml 𝔸) (1 / 2) y (CASUse.IFam.msg x)) (recv (CASUse.IFml 𝔸) y)
      (fun _ => vstar (atTok (CASUse.IFml 𝔸) (1 / 2) y (CASUse.IFam.msg x))
        (ptsTo (CASUse.IFam 𝔸) (CASUse.IFml 𝔸) x (Val.num 37))) :=
  msgSem.recv_triple (Finset.mem_singleton_self y)

-- The closed triple describes the owned part, including the data cell.
example :
    Protocols.ATriple CASUse.isem CASUse.iapp ∅
      (vpure 𝔸 (CASUse.IFam 𝔸) (CASUse.IFml 𝔸) True)
      (msgPass (CASUse.IFml 𝔸) msgSem.pre msgSem.tok)
      (fun r V => {p | r = Val.num 37 ∧ ∃ x, p ∈ ptsTo (CASUse.IFam 𝔸) (CASUse.IFml 𝔸) x (.num 37) V}) :=
  msgSem.msgPass_triple

example (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (Atomic.mach 𝔸)
      (St.init (Tree.forget (msgPass (CASUse.IFml 𝔸) msgSem.pre msgSem.tok)), Views.init V) m :=
  msgPass_not_faults m V

-- Even though the parent reads before joining, no exit can return the initial 0.
example {m m' : Mem 𝔸} {V V' : RA.View 𝔸} {N : Finset 𝔸} :
    ¬ RPoolExitsV (Atomic.mach 𝔸)
      (St.init (Tree.forget (msgPass (CASUse.IFml 𝔸) msgSem.pre msgSem.tok)), Views.init V)
      m N (Val.num 0) V' m' := by
  intro h
  have impossible := Val.num.inj (msgPass_exits h)
  omega
