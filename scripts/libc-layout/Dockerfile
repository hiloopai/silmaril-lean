FROM debian:trixie-20261027-slim@sha256:f6b08b09a05725f9431502d3b5714f5c4576e82c1a84fa1debe0c24a7e0c3ec4

# Retain Debian signature verification for the archived package indexes.
RUN rm /etc/apt/sources.list.d/debian.sources && \
    echo 'deb [check-valid-until=no] http://snapshot.debian.org/archive/debian/20261104T212339Z trixie main' > /etc/apt/sources.list && \
    apt-get update && apt-get install -y --no-install-recommends \
      gcc-14=14.2.0-19 clang-19=1:19.1.7-3+b1 libc6-dev=2.41-12+deb13u4 linux-libc-dev=6.12.107-1 && \
    rm -rf /var/lib/apt/lists/*
