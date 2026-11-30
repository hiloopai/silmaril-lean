struct Cell {
  signed char lead;
  int payload;
  signed char tail;
};

union Choice {
  int number;
  signed char raw[5];
};

enum Mode { off = -1, on = 1 };

struct Packet {
  unsigned char lead;
  struct Cell cells[2];
  union Choice choice;
  enum Mode mode;
  unsigned char tail;
};

_Static_assert(__CHAR_BIT__ == 8, "8-bit bytes");
_Static_assert(sizeof(long) == EXPECT_LONG && _Alignof(long) == EXPECT_LONG,
               "long shape");
_Static_assert(sizeof(struct Cell) == 12 && _Alignof(struct Cell) == 4,
               "Cell shape");
_Static_assert(__builtin_offsetof(struct Cell, lead) == 0 &&
                   __builtin_offsetof(struct Cell, payload) == 4 &&
                   __builtin_offsetof(struct Cell, tail) == 8,
               "Cell offsets");
_Static_assert(sizeof(struct Cell[2]) == 24 && _Alignof(struct Cell[2]) == 4,
               "array shape");
_Static_assert(sizeof(union Choice) == 8 && _Alignof(union Choice) == 4,
               "Choice shape");
_Static_assert(__builtin_offsetof(union Choice, number) == 0 &&
                   __builtin_offsetof(union Choice, raw) == 0,
               "Choice offsets");
_Static_assert(sizeof(enum Mode) == 4 && _Alignof(enum Mode) == 4, "Mode shape");
_Static_assert(sizeof(struct Packet) == 44 && _Alignof(struct Packet) == 4,
               "Packet shape");
_Static_assert(__builtin_offsetof(struct Packet, lead) == 0 &&
                   __builtin_offsetof(struct Packet, cells) == 4 &&
                   __builtin_offsetof(struct Packet, choice) == 28 &&
                   __builtin_offsetof(struct Packet, mode) == 36 &&
                   __builtin_offsetof(struct Packet, tail) == 40,
               "Packet offsets");
_Static_assert(__builtin_offsetof(struct Packet, cells[1].payload) == 20,
               "nested offset");
