: gcd ( a b -- g )
  begin dup while
    swap over /mod drop
  repeat drop ;

: sum-to ( n -- sum )
  dup if dup 1 - recurse + then ;

: fill begin 42 again ;
: tick calls ;
: check-flag assert ;
: highest word-max ;

gcd
