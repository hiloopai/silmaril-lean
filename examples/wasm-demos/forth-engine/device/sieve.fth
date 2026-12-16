\ Count primes through 20000. Cell k holds 0 for a prime and 1 otherwise.
: limit 20001 ;

: clear-marks ( -- )
  1 0 !  1 1 !
  2 begin dup limit < while
    0 over !  1 +
  repeat drop ;

: strike ( p -- )
  dup dup *                      \ p k, starting at p squared
  begin dup limit < while
    1 over !  over +
  repeat 2drop ;

: sieve ( -- count )
  clear-marks
  0 2                            \ count candidate
  begin dup limit < while
    dup @ 0= if
      swap 1 + swap
      dup strike
    then
    1 +
  repeat drop ;

sieve
