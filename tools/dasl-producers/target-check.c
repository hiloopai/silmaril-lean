#include "packet.c"

#if !defined(__x86_64__) || !defined(__linux__) || !defined(__ELF__) || \
    !defined(__LP64__) || __CHAR_BIT__ != 8 || \
    __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error Expected little-endian x86-64 Linux ELF with LP64 and 8-bit bytes
#endif

_Static_assert(sizeof(struct Packet) == 40, "Packet size");
_Static_assert(_Alignof(struct Packet) == 8, "Packet alignment");
_Static_assert(__builtin_offsetof(struct Packet, header.sequence) == 4, "nested header");
_Static_assert(__builtin_offsetof(struct Packet, payload) == 12, "payload");
_Static_assert(__builtin_offsetof(struct Packet, data) == 16, "data pointer");
_Static_assert(__builtin_offsetof(struct Packet, stamp) == 24, "LP64 stamp");
_Static_assert(__builtin_offsetof(struct Packet, samples[2]) == 36, "array element");
