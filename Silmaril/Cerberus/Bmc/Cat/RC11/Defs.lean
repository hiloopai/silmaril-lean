module

public import Silmaril.Cerberus.Bmc.Cat.Program.Defs

/-! AST transcription of `runtime/bmc/rc11.cat` at Cerberus
`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`. See `docs/projects/cerberus-bmc-cat.md`. -/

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

end Silmaril.Cerberus.Bmc.Cat.RC11
