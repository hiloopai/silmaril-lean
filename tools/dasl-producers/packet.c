typedef unsigned short Sample;

struct PacketHeader {
    unsigned char tag;
    unsigned int sequence;
};

union PacketPayload {
    unsigned int word;
    Sample samples[2];
};

struct Packet {
    struct PacketHeader header;
    unsigned int mode : 3;
    unsigned int urgent : 1;
    unsigned int : 2;
    unsigned int code : 9;
    unsigned int : 0;
    union PacketPayload payload;
    const unsigned char *data;
    long stamp;
    Sample samples[3];
};

int packet_score(const struct Packet *packet, unsigned int count);

int packet_score(const struct Packet *packet, unsigned int count) {
    int score = (int)(packet->header.sequence & 255u) + (int)packet->mode;
    for (unsigned int i = 0; i < count && i < 3; ++i) {
        score += packet->samples[i];
    }
    if (packet->urgent && packet->data) {
        score += packet->data[0];
    }
    return score;
}
