module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Defs

/-! Transcription of the remaining printed definitions, in the same
interpretation as the relation grids. The executable packet compares
the complete syntax at the original indices, including unused cases. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete
open Silmaril.Logic.Smt Packet Event

def spec (v : String) := un "specified_Int" (.atom v)
def unspec := un "unspecified_Int" (un "basic_ty" (un "integer_bty" (un "signed_ity" (.atom "int_ibty"))))
def wrap (v : SE) := un "loaded_ty_base" (un "base_loaded_int" v)
def choose (p x y : SE) := app "ite" [p,x,y]

/-- In installed order. The first coordinate is the *display* position. -/
def limits : List (Nat × String × SE) := [
  (43,"|ivmin(\"(basic_ty (integer_bty (signed_ity ichar_ibty)))\")!6|",neg "128"),
  (28,"|ivmin(\"(basic_ty (integer_bty (signed_ity short_ibty)))\")!7|",neg "32768"),
  (75,"|ivmin(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!8|",neg "2147483648"),
  (82,"|ivmin(\"(basic_ty (integer_bty (signed_ity long_ibty)))\")!9|",neg "9223372036854775808"),
  (2,"|ivmin(\"(basic_ty (integer_bty (signed_ity long_long_ibty)))\")!10|",neg "9223372036854775808"),
  (32,"|ivmin(\"(basic_ty (integer_bty (signed_ity intptr_t_ibty)))\")!11|",neg "9223372036854775808"),
  (5,"|ivmin(\"(basic_ty (integer_bty (unsigned_ity ichar_ibty)))\")!12|",.atom "0"),
  (63,"|ivmin(\"(basic_ty (integer_bty (unsigned_ity short_ibty)))\")!13|",.atom "0"),
  (71,"|ivmin(\"(basic_ty (integer_bty (unsigned_ity int_ibty)))\")!14|",.atom "0"),
  (69,"|ivmin(\"(basic_ty (integer_bty (unsigned_ity long_ibty)))\")!15|",.atom "0"),
  (23,"|ivmin(\"(basic_ty (integer_bty (unsigned_ity long_long_ibty)))\")!16|",.atom "0"),
  (73,"|ivmin(\"(basic_ty (integer_bty (unsigned_ity intptr_t_ibty)))\")!17|",.atom "0"),
  (56,"|ivmin(\"(basic_ty (integer_bty char_ity))\")!18|",neg "128"),
  (79,"|ivmin(\"(basic_ty (integer_bty bool_ity))\")!19|",.atom "0"),
  (18,"|ivmin(\"(basic_ty (integer_bty size_t_ity))\")!20|",.atom "0"),
  (65,"|ivmin(\"(basic_ty (integer_bty ptrdiff_t_ity))\")!21|",neg "9223372036854775808"),
  (46,"|ivmax(\"(basic_ty (integer_bty (signed_ity ichar_ibty)))\")!22|",.atom "127"),
  (21,"|ivmax(\"(basic_ty (integer_bty (signed_ity short_ibty)))\")!23|",.atom "32767"),
  (10,"|ivmax(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!24|",.atom "2147483647"),
  (83,"|ivmax(\"(basic_ty (integer_bty (signed_ity long_ibty)))\")!25|",.atom "9223372036854775807"),
  (86,"|ivmax(\"(basic_ty (integer_bty (signed_ity long_long_ibty)))\")!26|",.atom "9223372036854775807"),
  (16,"|ivmax(\"(basic_ty (integer_bty (signed_ity intptr_t_ibty)))\")!27|",.atom "9223372036854775807"),
  (66,"|ivmax(\"(basic_ty (integer_bty (unsigned_ity ichar_ibty)))\")!28|",.atom "255"),
  (70,"|ivmax(\"(basic_ty (integer_bty (unsigned_ity short_ibty)))\")!29|",.atom "65535"),
  (24,"|ivmax(\"(basic_ty (integer_bty (unsigned_ity int_ibty)))\")!30|",.atom "4294967295"),
  (59,"|ivmax(\"(basic_ty (integer_bty (unsigned_ity long_ibty)))\")!31|",.atom "18446744073709551615"),
  (68,"|ivmax(\"(basic_ty (integer_bty (unsigned_ity long_long_ibty)))\")!32|",.atom "18446744073709551615"),
  (1,"|ivmax(\"(basic_ty (integer_bty (unsigned_ity intptr_t_ibty)))\")!33|",.atom "18446744073709551615"),
  (29,"|ivmax(\"(basic_ty (integer_bty char_ity))\")!34|",.atom "127"),
  (30,"|ivmax(\"(basic_ty (integer_bty bool_ity))\")!35|",.atom "255"),
  (41,"|ivmax(\"(basic_ty (integer_bty size_t_ity))\")!36|",.atom "18446744073709551615"),
  (67,"|ivmax(\"(basic_ty (integer_bty ptrdiff_t_ity))\")!37|",.atom "9223372036854775807"),
  (12,"|sizeof(\"(basic_ty (integer_bty (signed_ity ichar_ibty)))\")!38|",.atom "1"),
  (60,"|sizeof(\"(basic_ty (integer_bty (signed_ity short_ibty)))\")!39|",.atom "2"),
  (42,"|sizeof(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!40|",.atom "4"),
  (90,"|sizeof(\"(basic_ty (integer_bty (signed_ity long_ibty)))\")!41|",.atom "8"),
  (54,"|sizeof(\"(basic_ty (integer_bty (signed_ity long_long_ibty)))\")!42|",.atom "8"),
  (72,"|sizeof(\"(basic_ty (integer_bty (signed_ity intptr_t_ibty)))\")!43|",.atom "8"),
  (47,"|sizeof(\"(basic_ty (integer_bty (unsigned_ity ichar_ibty)))\")!44|",.atom "1"),
  (50,"|sizeof(\"(basic_ty (integer_bty (unsigned_ity short_ibty)))\")!45|",.atom "2"),
  (25,"|sizeof(\"(basic_ty (integer_bty (unsigned_ity int_ibty)))\")!46|",.atom "4"),
  (87,"|sizeof(\"(basic_ty (integer_bty (unsigned_ity long_ibty)))\")!47|",.atom "8"),
  (3,"|sizeof(\"(basic_ty (integer_bty (unsigned_ity long_long_ibty)))\")!48|",.atom "8"),
  (35,"|sizeof(\"(basic_ty (integer_bty (unsigned_ity intptr_t_ibty)))\")!49|",.atom "8"),
  (84,"|sizeof(\"(basic_ty (integer_bty char_ity))\")!50|",.atom "1"),
  (6,"|sizeof(\"(basic_ty (integer_bty bool_ity))\")!51|",.atom "1"),
  (89,"|sizeof(\"(basic_ty (integer_bty size_t_ity))\")!52|",.atom "8"),
  (20,"|sizeof(\"(basic_ty (integer_bty ptrdiff_t_ity))\")!53|",.atom "8"),
  (17,"|is_unsigned(\"(basic_ty (integer_bty (signed_ity ichar_ibty)))\")!54|",.atom "false"),
  (77,"|is_unsigned(\"(basic_ty (integer_bty (signed_ity short_ibty)))\")!55|",.atom "false"),
  (64,"|is_unsigned(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!56|",.atom "false"),
  (39,"|is_unsigned(\"(basic_ty (integer_bty (signed_ity long_ibty)))\")!57|",.atom "false"),
  (45,"|is_unsigned(\"(basic_ty (integer_bty (signed_ity long_long_ibty)))\")!58|",.atom "false"),
  (51,"|is_unsigned(\"(basic_ty (integer_bty (signed_ity intptr_t_ibty)))\")!59|",.atom "false"),
  (52,"|is_unsigned(\"(basic_ty (integer_bty (unsigned_ity ichar_ibty)))\")!60|",.atom "true"),
  (44,"|is_unsigned(\"(basic_ty (integer_bty (unsigned_ity short_ibty)))\")!61|",.atom "true"),
  (19,"|is_unsigned(\"(basic_ty (integer_bty (unsigned_ity int_ibty)))\")!62|",.atom "true"),
  (11,"|is_unsigned(\"(basic_ty (integer_bty (unsigned_ity long_ibty)))\")!63|",.atom "true"),
  (22,"|is_unsigned(\"(basic_ty (integer_bty (unsigned_ity long_long_ibty)))\")!64|",.atom "true"),
  (15,"|is_unsigned(\"(basic_ty (integer_bty (unsigned_ity intptr_t_ibty)))\")!65|",.atom "true")]

def limitRows : Rows := limits.map fun (i,k,v) =>
  (i,decl k [] (if v == .atom "true" || v == .atom "false" then "Bool" else "Int") v)

def powerName := "__bmc_builtin_bin_exp!0"
/-- Reducible decimal transcription. The largest token is 2^32. -/
def decimal : Nat → Nat → String
  | 0, _ => ""
  | fuel+1, k =>
    let d := match k % 10 with
      | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4"
      | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | _ => "9"
    if k < 10 then d else decimal fuel (k/10) ++ d

def number (k : Nat) := SE.atom (decimal 10 k)

def powers := (List.range' 1 32).foldr (fun k rest =>
  choose (eqn (.atom "x!0") (number k)) (number (2^k)) rest) (number 1)

def constants : Rows := [
  (0,decl "n_457_572!133" [] "Int" (.atom "31")),
  (9,decl "load__506_570!142" [] "Loaded_Int" (spec "31")),
  (13,decl "n_457_565!126" [] "Int" (.atom "31")),
  (14,decl "_489_543!104" [] "Loaded_Int" (spec "1")),
  (26,decl "_499_522!83" [] "Int" (.atom "17")),
  (27,decl "_491_531!92" [] "Loaded_Int" (spec "0")),
  (31,decl "r_396_552!113" [] "Int" (neg "2147483650")),
  (33,decl "_507_571!132" [] "Loaded_Int" (spec "31")),
  (36,decl "_496_519!80" [] "Loaded_Int" (spec "18")),
  (48,decl "_490_544!105" [] "Int" (.atom "1")),
  (49,decl "_492_532!93" [] "Loaded_Int" (spec "0")),
  (55,decl "_505_559!120" [] "Loaded_Int" (spec "31")),
  (57,decl "n_457_513!74" [] "Int" (.atom "17")),
  (58,decl "_510_512!73" [] "Loaded_Int" (spec "17")),
  (61,decl "_497_520!81" [] "Loaded_Int" (spec "17")),
  (62,decl "_503_547!108" [] "Loaded_Int" (spec "71")),
  (74,decl "n_457_560!121" [] "Int" (.atom "31")),
  (76,decl "|ret_read_g_484{104}!144|" [] "Loaded_Int" (spec "31")),
  (78,decl "load__501_518!139" [] "Loaded_Int" (spec "18")),
  (80,decl "_494_534!95" [] "Int" (.atom "0")),
  (85,decl "_498_521!82" [] "Int" (.atom "18")),
  (88,decl "_493_533!94" [] "Int" (.atom "0")),
  (91,decl "n_457_553!114" [] "Int" (.atom "24226")),
  (92,decl "n_457_548!109" [] "Int" (neg "2147483651"))]

def functions : Rows :=
  let x := un "x!0" (.atom "Int")
  let y := un "x!1" (.atom "Int")
  let fallback := bind1 unspec (wrap a1)
  [(99,onEvent "rval!157" "Loaded_ty" (cases1 [(e6,wrap (spec "31"))] (wrap (spec "18")))),
   (100,decl "mod0" [x,y] "Int" (.atom "0")),
   (106,decl powerName [x] "Int" powers),
   (107,decl "is_dynamic_alloc!5" [x] "Bool" (bit false)),
   (109,decl "is_atomic!3" [un "x!0" (.atom "Addr_PNVI")] "Bool" (bit false)),
   (115,decl "__alloc_max!2" [x] "Int" (.atom "67492")),
   (117,onEvent "wval!156" "Loaded_ty" (cases1 [(e1,wrap (spec "17")),(e2,wrap (spec "18")),
     (e4,wrap (un "specified_Int" (neg "2147483650"))),(e5,wrap (spec "31"))] fallback)),
   (135,decl "__alloc_min!1" [x] "Int" (.atom "67488"))]

def displayRows := (limitRows ++ constants ++ functions).foldr Relations.insertRow Relations.bodies

/-- Explicit witness for precisely the absent arithmetic and sequence
constants. In particular r_396_552!113 is printed and is not here. -/
def missingInts : List String := [
  "dlt_395_514!75", "dlt_395_516!77", "dlt_395_523!84", "dlt_395_525!86", "dlt_395_527!88",
  "dlt_395_529!90", "dlt_395_535!96", "dlt_395_537!98", "dlt_395_539!100", "dlt_395_541!102",
  "dlt_395_549!110", "dlt_395_551!112", "dlt_395_554!115", "dlt_395_556!117", "dlt_395_561!122",
  "dlt_395_563!124", "dlt_395_566!127", "dlt_395_568!129", "dlt_395_573!134", "dlt_395_575!136",
  "r_396_515!76", "r_396_517!78", "r_396_524!85", "r_396_526!87", "r_396_528!89", "r_396_530!91",
  "r_396_536!97", "r_396_538!99", "r_396_540!101", "r_396_542!103", "r_396_550!111",
  "r_396_555!116", "r_396_557!118", "r_396_562!123", "r_396_564!125", "r_396_567!128",
  "r_396_569!130", "r_396_574!135", "r_396_576!137"]

def defaults : Table :=
  (missingInts.map fun k => (k,⟨.zero,⟨.int,.lit 0⟩⟩)) ++
  ["seq_0!140","seq_1!141"].map fun k => (k,⟨.zero,⟨.bool,.lit false⟩⟩)

/-- Keep individual entries lazy during reduction. Successful interpretation
identifies the entire list, excluding the fallback by proof. -/
def entries (ds : Rows) := ds.map fun d => (definition d.2).getD scDecl
def printed := scDecl :: entries displayRows
def model := printed ++ defaults

/-- Reverse character lists to compare discriminating suffixes first.
Strip the bars of quoted identifiers before checking uniqueness. -/
def key (n : String) : List Char :=
  match n.toList with
  | '|' :: cs => cs.reverse.tail
  | cs => cs.reverse

def inventoryOK (fs : Table) : Bool :=
  decide (fs.map (fun p => key p.1)).Nodup &&
  fs.all fun p => (numeral (.atom p.1)).isNone &&
    ![key "get_Int",key "|get_(Array Int _base_Loaded_ty)|"].contains (key p.1)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete
