Theory WordLaws
Ancestors
  lem_word lem_machine_word lem_list integer integer_word words
Libs
  wordsLib intLib intReduce

Theorem accumulator_fold:
  !bs a. integerFromBoolListAux a bs =
    FOLDL (\i b. i * 2 + (if b then 1 else 0)) a bs
Proof
  Induct >> simp[integerFromBoolListAux_def] >> Cases >> simp[integerFromBoolListAux_def]
QED

Definition digits_def:
  digits n = if n = 0 then [] else (n MOD 2 = 1) :: digits (n DIV 2)
End

Theorem digit_accumulator:
  !a n. boolListFromNatural a n = REVERSE a ++ digits n
Proof
  ho_match_mp_tac boolListFromNatural_ind >> rpt strip_tac >>
  once_rewrite_tac [boolListFromNatural_def, digits_def] >>
  Cases_on `n = 0` >> fs[]
QED

Theorem resize_zero:
  !x. resizeBitSeq (SOME 0) x = cleanBitSeq x
Proof
  gen_tac >> Cases_on `cleanBitSeq x` >>
  simp[resizeBitSeq_def, dest_init_def] >> BasicProvers.EVERY_CASE_TAC >> fs[dest_init_def]
QED

Theorem complement_involution:
  !x. bitSeqNot (bitSeqNot x) = x
Proof
  Cases >> simp[bitSeqNot_def, listTheory.MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem constructor_empty:
  !bs. bitSeqFromBoolList bs = NONE <=> bs = []
Proof
  Cases >> simp[bitSeqFromBoolList_def, dest_init_def] >> BasicProvers.EVERY_CASE_TAC >> fs[]
QED

Theorem signed_division:
  !a b:'a word. word_quot a b =
    if b = 0w then 0w else i2w (w2i a quot w2i b)
Proof
  rpt gen_tac >> Cases_on `b = 0w`
  >- simp[word_quot_def, word_div_def, arithmeticTheory.DIV_0]
  >> simp[integer_wordTheory.word_quot]
QED

Theorem bit_field:
  bit$BIT j (bit$BITS hi lo a) <=> lo + j <= hi /\ bit$BIT (lo+j) a
Proof
  Cases_on `lo+j <= hi` >> simp[bitTheory.BIT_OF_BITS_THM,bitTheory.BIT_OF_BITS_THM2]
QED

Theorem extract_bit:
  word_bit j (word_extract hi lo (x:'a word) : 'b word) <=>
    j < dimindex (:'b) /\ lo+j <= hi /\ word_bit (lo+j) x
Proof
  Cases_on `x` >> simp[word_extract_n2w] >>
  rw[word_bit_n2w,bit_field,arithmeticTheory.MIN_DEF] >>
  Cases_on `bit$BIT (j+lo) n` >> fs[] >> `0 < dimindex (:'b)` by simp[] >> decide_tac
QED

Theorem update_bit:
  j < dimindex (:'a) ==>
  (word_bit j (bit_field_insert hi lo (y:'b word) (x:'a word)) <=>
    if lo <= j /\ j <= hi then y ' (j-lo) else word_bit j x)
Proof
  strip_tac >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ ARITH_ss)
    [word_bit_def, bit_field_insert_def, word_modify_def]
QED

(* Testing the selected coordinate against the zero word shows it is visible. *)
Theorem index_representative:
  !k. ?j. j < dimindex (:'b) /\
    (finite_index k : 'b finite_image) = finite_index j
Proof
  gen_tac >> CCONTR_TAC >> fs[] >>
  `(mk_cart (\i. finite_index k = i) : 'b word) = mk_cart (\i. F)` by
    (once_rewrite_tac [fcpTheory.CART_EQ] >> rw [fcpTheory.fcp_index, SIMP_RULE std_ss [] fcpTheory.cart_tybij] >>
     metis_tac[]) >>
  pop_assum (mp_tac o AP_TERM “\x:'b word. x ' k”) >>
  simp[fcpTheory.fcp_index, SIMP_RULE std_ss [] fcpTheory.cart_tybij]
QED

Theorem coordinate:
  !k. ?j. j < dimindex (:'b) /\ !(y:'b word). y ' k = word_bit j y
Proof
  gen_tac >> mp_tac (Q.SPEC `k` index_representative) >>
  strip_tac >> qexists_tac `j` >> simp[word_bit_def, fcpTheory.fcp_index]
QED

Theorem narrow_update:
  bit_field_insert 1 0 (255w : word8) (0w : word8) = 3w
Proof
  EVAL_TAC
QED

Theorem casts:
  (w2w (x:'a word) : 'b word) = n2w (w2n x) /\
  (sw2sw x : 'b word) = i2w (w2i x)
Proof
  simp[w2w_def] >> Cases_on `dimindex (:'a) <= dimindex (:'b)`
  >- metis_tac[sw2sw_i2w,w2i_ge,w2i_le,i2w_w2i] >>
  `(sw2sw x : 'b word) = w2w (x : 'a word)` by
    simp[sw2sw_w2w] >>
  metis_tac[w2w_i2w,i2w_w2i,arithmeticTheory.LESS_EQ_CASES]
QED

Theorem cast_agreement:
  (sw2sw (x:'a word) : 'b word) = w2w x <=>
    dimindex (:'b) <= dimindex (:'a) \/ ~word_msb x
Proof
  Cases_on `dimindex (:'b) <= dimindex (:'a)`
  >- (simp[] >> once_rewrite_tac [fcpTheory.CART_EQ] >> rw[sw2sw,w2w]) >>
  `dimindex (:'a) < dimindex (:'b)` by decide_tac >>
  simp[] >> eq_tac
  >- (disch_then (mp_tac o AP_TERM “\w:'b word. w ' (dimindex (:'a))”) >>
      simp[sw2sw, w2w]) >>
  strip_tac >> once_rewrite_tac [fcpTheory.CART_EQ] >>
  rw[sw2sw, w2w]
QED

Theorem resize_byte:
  (i2w (integerFromBitSeq (resizeBitSeq (SOME 8)
    (bitSeqFromInteger (SOME 4) (w2i (15w : 4 word))))) : word8) = 255w /\
  (sw2sw (15w : 4 word) : word8) = 255w /\
  (w2w (15w : 4 word) : word8) = 15w
Proof
  EVAL_TAC
QED

Theorem narrow_field:
  (word_extract 1 0 (255w : word8) : word8) = 3w
Proof
  EVAL_TAC
QED

Definition unsigned_def:
  unsigned bs = integerFromBoolListAux 0 (REVERSE bs)
End

Theorem unsigned_cons:
  unsigned (b :: bs) = unsigned bs * 2 + (if b then 1 else 0)
Proof
  simp[unsigned_def, accumulator_fold, rich_listTheory.FOLDL_APPEND]
QED

Theorem unsigned_digits:
  !n. unsigned (digits n) = &n
Proof
  ho_match_mp_tac digits_ind >> rpt strip_tac >>
  once_rewrite_tac [digits_def] >> Cases_on `n = 0`
  >- simp[unsigned_def, integerFromBoolListAux_def] >>
  `n = (n DIV 2) * 2 + (n MOD 2) /\ n MOD 2 < 2` by
    metis_tac[arithmeticTheory.DIVISION,DECIDE ``0 < (2:num)``] >>
  fs[unsigned_cons] >> rw[]
  >- (`n = 2 * (n DIV 2) + 1` by metis_tac[] >>
      qpat_x_assum `n = _ + 1` (fn th => CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV th)))) >>
      simp[integerTheory.INT_ADD]) >>
  Cases_on `EVEN n` >> fs[arithmeticTheory.MOD_2]
QED

Theorem signed_list:
  integerFromBoolList (s,bs) =
    if s then ~(unsigned (MAP (\b. ~b) bs) + 1) else unsigned bs
Proof
  simp[unsigned_def, integerFromBoolList_def]
QED

Theorem signed_roundtrip:
  !i. integerFromBoolList (boolListFromInteger i) = i
Proof
  gen_tac >> Cases_on `i < 0` >>
  simp[boolListFromInteger_def, signed_list, digit_accumulator,
       listTheory.MAP_MAP_o, combinTheory.o_DEF, unsigned_digits] >>
  intLib.ARITH_TAC
QED

Theorem split_tail:
  !xs a. SND (splitWhile_tr p xs a) = list$dropWhile p xs
Proof
  Induct >> simp[splitWhile_tr_def] >> rw[]
QED

Theorem drop_while:
  lem_list$dropWhile p xs = list$dropWhile p xs
Proof
  simp[lem_listTheory.dropWhile_def, splitWhile_def, split_tail]
QED

Theorem trim_signed:
  !xs. integerFromBoolList (s,REVERSE (list$dropWhile ((<=>) s) xs)) =
       integerFromBoolList (s,REVERSE xs)
Proof
  Cases_on `s` >> Induct >> simp[] >> Cases >>
  fs[signed_list,unsigned_def,accumulator_fold,listTheory.MAP_REVERSE,listTheory.REVERSE_APPEND]
QED

Theorem unbounded:
  !i. integerFromBitSeq (bitSeqFromInteger NONE i) = i
Proof
  gen_tac >> Cases_on `boolListFromInteger i` >>
  simp[integerFromBitSeq_def,bitSeqFromInteger_def,resizeBitSeq_def,cleanBitSeq_def,
       drop_while,trim_signed] >> metis_tac[signed_roundtrip]
QED

Theorem write_zero:
  !i. bitSeqFromInteger (SOME 0) i = bitSeqFromInteger NONE i
Proof
  gen_tac >> Cases_on `boolListFromInteger i` >>
  simp[bitSeqFromInteger_def,resizeBitSeq_def,cleanBitSeq_def,dest_init_def]
QED

Theorem split_last_aux:
  !xs b a. dest_init_aux a b xs = (REVERSE a ++ FRONT (b::xs), LAST (b::xs))
Proof
  Induct >> simp[dest_init_aux_def]
QED

Theorem split_last:
  !bs. dest_init bs = if bs = [] then NONE else SOME (FRONT bs, LAST bs)
Proof
  Cases >> simp[dest_init_def,split_last_aux]
QED

Theorem from_list:
  !bs. bitSeqFromBoolList bs =
    if bs = [] then NONE else SOME (BitSeq (SOME (LENGTH bs)) (LAST bs) (FRONT bs))
Proof
  Cases >> simp[bitSeqFromBoolList_def,split_last]
QED

Definition trimmed_def:
  trimmed len s bs =
    REVERSE (list$dropWhile ((<=>) s)
      (REVERSE (case len of NONE => bs | SOME n => TAKE (n - 1) bs)))
End

Theorem clean_sequence:
  cleanBitSeq (BitSeq len s bs) = BitSeq len s (trimmed len s bs)
Proof
  Cases_on `len` >> simp[cleanBitSeq_def,trimmed_def,drop_while]
QED

Theorem shift_sequence:
  bitSeqArithmeticShiftRight (BitSeq len s bs) n =
    BitSeq len s (trimmed len s (DROP n (trimmed len s bs)))
Proof
  simp[bitSeqArithmeticShiftRight_def,clean_sequence]
QED

Theorem left_sequence:
  bitSeqShiftLeft (BitSeq len s bs) n =
    BitSeq len s (trimmed len s (REPLICATE n F ++ bs))
Proof
  simp[bitSeqShiftLeft_def,clean_sequence]
QED

Theorem logical_sequence:
  bitSeqLogicalShiftRight (BitSeq len s bs) n =
    if n = 0 then BitSeq len s (trimmed len s bs)
    else case len of
           NONE => bitSeqArithmeticShiftRight (BitSeq len s bs) n
         | SOME k => BitSeq len F (trimmed len F (DROP n (trimmed len s bs) ++ REPLICATE k s))
Proof
  Cases_on `len` >> simp[bitSeqLogicalShiftRight_def,clean_sequence,shift_sequence]
QED

Theorem logical_difference:
  integerFromBitSeq (bitSeqLogicalShiftRight (BitSeq (SOME 4) T []) 2) = 7 /\
  word_lsr (15w : 4 word) 2 = 3w
Proof
  EVAL_TAC
QED

Theorem complement:
  bitSeqNot (BitSeq len s bs) = BitSeq len (~s) (MAP (\b. ~b) bs)
Proof
  simp[bitSeqNot_def]
QED

Theorem resize_sequence:
  resizeBitSeq dst (BitSeq len s bs) =
    let xs = trimmed len s bs in
    case dst of NONE => BitSeq dst s xs
    | SOME n =>
        if (case len of NONE => F | SOME m => m <= n) then BitSeq dst s xs
        else let ys = TAKE n (xs ++ [s]) in
             if ys = [] then BitSeq len s xs else
               BitSeq dst (LAST ys) (trimmed dst (LAST ys) (FRONT ys))
Proof
  Cases_on `dst` >> Cases_on `len` >>
  simp[resizeBitSeq_def,clean_sequence,split_last,GSYM arithmeticTheory.NOT_LESS] >> rw[] >> simp[]
QED

Theorem signed_digits:
  boolListFromInteger i =
    if i < 0 then (T,MAP (\b. ~b) (digits (Num (~(i+1)))))
    else (F,digits (Num i))
Proof
  Cases_on `i < 0` >> simp[boolListFromInteger_def,digit_accumulator]
  >- (`ABS (i+1) = ~(i+1)` by intLib.ARITH_TAC >> simp[]) >>
  `ABS i = i` by intLib.ARITH_TAC >> simp[]
QED

Theorem read_sequence:
  integerFromBitSeq (BitSeq len s bs) = integerFromBoolList (s,trimmed len s bs)
Proof
  simp[integerFromBitSeq_def,clean_sequence]
QED

Theorem write_sequence:
  bitSeqFromInteger len i =
    if i < 0 then resizeBitSeq len (BitSeq NONE T (MAP (\b. ~b) (digits (Num (~(i+1))))))
    else resizeBitSeq len (BitSeq NONE F (digits (Num i)))
Proof
  Cases_on `i < 0` >> simp[bitSeqFromInteger_def,signed_digits]
QED

Theorem bits_aux:
  !n bs. boolListFrombitSeqAux n s bs =
    TAKE n bs ++ REPLICATE (n - LENGTH bs) s
Proof
  Induct >> Cases >> simp[Once boolListFrombitSeqAux_def]
QED

Theorem padded_list:
  boolListFrombitSeq n (BitSeq len s bs) = TAKE n bs ++ REPLICATE (n - LENGTH bs) s
Proof
  simp[boolListFrombitSeq_def,bits_aux]
QED

Theorem bits_length:
  !n bs. LENGTH (boolListFrombitSeq n bs) = n
Proof
  gen_tac >> Cases >> simp[boolListFrombitSeq_def,bits_aux,listTheory.LENGTH_TAKE_EQ] >> rw[]
QED

Definition magnitude_def:
  magnitude [] = 0n /\
  magnitude (b::bs) = 2 * magnitude bs + (if b then 1 else 0)
End

Theorem unsigned_magnitude:
  !bs. unsigned bs = &(magnitude bs)
Proof
  Induct >- simp[unsigned_def,integerFromBoolListAux_def,magnitude_def] >>
  Cases >> simp[unsigned_cons,magnitude_def,integerTheory.INT_ADD]
QED

Theorem drop_last:
  !xs. list$dropWhile p (xs ++ [b]) =
    if list$dropWhile p xs = [] /\ p b then [] else list$dropWhile p xs ++ [b]
Proof
  Induct >> simp[] >> rw[] >> fs[]
QED

Theorem trim_cons:
  trimmed NONE s (b::bs) =
    if trimmed NONE s bs = [] /\ b = s then [] else b :: trimmed NONE s bs
Proof
  simp[trimmed_def,drop_last] >> rw[] >> fs[listTheory.REVERSE_APPEND]
QED

Theorem trim_nil:
  trimmed NONE s [] = []
Proof
  simp[trimmed_def]
QED

Theorem digits_nil:
  digits n = [] <=> n = 0
Proof
  simp[Once digits_def] >> rw[]
QED

Theorem digits_magnitude:
  !bs. digits (magnitude bs) = trimmed NONE F bs
Proof
  Induct >- simp[magnitude_def,Once digits_def,trim_nil] >>
  Cases >> simp[trim_cons,magnitude_def] >> once_rewrite_tac [digits_def] >>
  fs[GSYM digits_nil] >> rw[] >> fs[digits_nil]
QED

Theorem trim_flip:
  !bs. MAP (\b. ~b) (trimmed NONE F (MAP (\b. ~b) bs)) = trimmed NONE T bs
Proof
  Induct >> simp[trim_nil,trim_cons] >> rw[] >> fs[]
QED

Theorem list_roundtrip:
  !s bs. boolListFromInteger (integerFromBoolList (s,bs)) = (s,trimmed NONE s bs)
Proof
  Cases >> simp[signed_digits,signed_list,unsigned_magnitude,digits_magnitude,trim_flip,
    intLib.ARITH_PROVE ``0 < (&n : int) + 1``,
    intLib.ARITH_PROVE ``~(~(i + 1) + 1) = (i : int)``]
QED

val laws = [accumulator_fold, digit_accumulator, resize_zero, complement_involution,
  from_list, clean_sequence, shift_sequence, complement, resize_sequence,
  signed_digits, read_sequence, write_sequence, constructor_empty, signed_list,
  signed_roundtrip, unbounded, write_zero, signed_division, narrow_field,
  left_sequence, logical_sequence, logical_difference, padded_list, bits_aux,
  bits_length, list_roundtrip, extract_bit, casts, cast_agreement, resize_byte, update_bit, coordinate, narrow_update]

val _ = if List.all (fn th => null (hyp th) andalso
          List.all (fn t => t = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))) laws
        then () else raise Fail "open assumption or oracle in Word laws"
