module

public import Silmaril.Cerberus.Bmc.Cat.Program.Defs

/-! AST transcription of `runtime/bmc/rc11.cat` at Cerberus
`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`. See `docs/projects/compilers/cerberus-bmc-cat.md`. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.Cat.RC11

local notation "S" => SetExpr.base
local notation "[s|" s "|]" => SimpleExpr.identity s
local notation "P" => SimpleExpr.prim
local notation "N" => (fun s => SimpleExpr.ref (Name.ordinary s))
local infixr:70 " &ᵣ " => SimpleExpr.inter
local infixr:65 " ∖ᵣ " => SimpleExpr.diff
local infixr:60 " ;ᵣ " => SimpleExpr.seq
local infixr:55 " |ᵣ " => SimpleExpr.union
local infixr:70 " &ₛ " => SetExpr.inter
local infixr:55 " |ₛ " => SetExpr.union
local infix:75 " ×ᵣ " => SimpleExpr.prod

/-- Source order, before loader preparation. `as racy` is discarded upstream;
the UB observation is named `race`. The `psc` constraint's clock label is `sc`. -/
def program : Program :=
  { bindings := [
      ⟨.ordinary "sb", .simple (P .po |ᵣ S .i ×ᵣ SetExpr.diff (S .m) (S .i))⟩,
      ⟨.ordinary "rfstar", .star (P .rf)⟩,
      ⟨.ordinary "rs_prime", .simple ([s| S .w |] ;ᵣ
        .optional (N "sb" &ᵣ P .loc) ;ᵣ [s| S .w &ₛ .compl (S .na) |])⟩,
      ⟨.ordinary "rs", .simple (N "rs_prime" ;ᵣ N "rfstar")⟩,
      ⟨.ordinary "sw_prime", .simple ([s| S .rel |ₛ S .acqRel |ₛ S .sc |] ;ᵣ
        N "rs" ;ᵣ P .rf ;ᵣ [s| S .r &ₛ .compl (S .na) &ₛ (S .acq |ₛ S .acqRel |ₛ S .sc) |])⟩,
      ⟨.ordinary "sw", .simple (N "sw_prime" |ᵣ P .asw)⟩,
      ⟨.ordinary "hb", .plus (N "sb" |ᵣ N "sw")⟩,
      ⟨.ordinary "mo", .simple (P .co)⟩,
      ⟨.ordinary "fr", .simple ((P .rfInv ;ᵣ N "mo") ∖ᵣ P .id)⟩,
      ⟨.ordinary "eco", .simple (P .rf |ᵣ N "mo" |ᵣ N "fr" |ᵣ N "mo" ;ᵣ P .rf |ᵣ N "fr" ;ᵣ P .rf)⟩,
      ⟨.ordinary "fhb", .simple ([s| S .f &ₛ S .sc |] ;ᵣ .optional (N "hb"))⟩,
      ⟨.ordinary "hbf", .simple (.optional (N "hb") ;ᵣ [s| S .f &ₛ S .sc |])⟩,
      ⟨.ordinary "sb_neq_loc", .simple (N "sb" ∖ᵣ P .loc)⟩,
      ⟨.ordinary "scb", .simple (N "sb" |ᵣ N "sb_neq_loc" ;ᵣ N "hb" ;ᵣ N "sb_neq_loc" |ᵣ
        N "hb" &ᵣ P .loc |ᵣ N "mo" |ᵣ N "fr")⟩,
      ⟨.ordinary "psc_base", .simple (([s| S .sc |] |ᵣ N "fhb") ;ᵣ N "scb" ;ᵣ
        ([s| S .sc |] |ᵣ N "hbf"))⟩,
      ⟨.ordinary "psc_f", .simple ([s| S .f &ₛ S .sc |] ;ᵣ
        (N "hb" |ᵣ N "hb" ;ᵣ N "eco" ;ᵣ N "hb") ;ᵣ [s| S .f &ₛ S .sc |])⟩,
      ⟨.ordinary "psc", .simple (N "psc_base" |ᵣ N "psc_f")⟩,
      ⟨.ordinary "conflict", .simple ((S .w ×ᵣ S .u |ᵣ S .u ×ᵣ S .w) &ᵣ P .loc)⟩,
      ⟨.ordinary "race", .simple (P .ext &ᵣ (((N "conflict" ∖ᵣ N "hb") ∖ᵣ .inv (N "hb")) ∖ᵣ
        (S .a ×ᵣ S .a)))⟩,
      ⟨.hb, .simple (N "hb")⟩],
    constraints := [
      ⟨.irreflexive, some "coh", N "hb" ;ᵣ N "eco"⟩,
      ⟨.irreflexive, some "atomic1", N "eco"⟩,
      ⟨.irreflexive, some "atomic2", N "fr" ;ᵣ N "mo"⟩,
      ⟨.acyclic, some "sc", N "psc"⟩,
      ⟨.acyclic, some "sb_rf", N "sb" |ᵣ P .rf⟩],
    undefinedUnlessEmpty := ["race"],
    outputs := [.prim .addr, .prim .data] }

variable {n : Nat}

/-- Look up a named matrix in the actual pinned evaluator. The default only
makes this projection total; the proof of `readChecks` resolves its names
against `program` itself. -/
def matrix (η : Env n) (name : String) : Matrix n :=
  (((program.evalBindings η).toOption.bind fun b => b.lookup (.ordinary name))).getD (fun _ _ => false)

/-- Resolved ordinary ECO expression before the outer endpoint restriction. -/
def ecoBody (η : Env n) : SimpleExpr (Matrix n) :=
  let rf : SimpleExpr (Matrix n) := .prim .rf
  let mo := SimpleExpr.ref (matrix η "mo")
  let fr := SimpleExpr.ref (matrix η "fr")
  .union rf (.union mo (.union fr (.union (.seq mo rf) (.seq fr rf))))

/-- The distinguished export binding, not the ordinary CAT name `hb`. -/
def exportedHb (η : Env n) : Matrix n :=
  ((program.evalBindings η).toOption.bind fun b => b.lookup .hb).getD (fun _ _ => false)

def coherence (η : Env n) : Matrix n :=
  ((SimpleExpr.seq (.ref (matrix η "hb")) (.ref (matrix η "eco"))).eval η id).guard η.active

def sbRf (η : Env n) : Matrix n :=
  ((SimpleExpr.union (.ref (matrix η "sb")) (.prim .rf)).eval η id).guard η.active

structure ReadChecks (η : Env n) : Prop where
  coh : ∀ a, ¬ (coherence η).Holds a a
  noThinAir : ∀ a, ¬ Relation.TransGen (sbRf η).Holds a a

end Silmaril.Cerberus.Bmc.Cat.RC11
