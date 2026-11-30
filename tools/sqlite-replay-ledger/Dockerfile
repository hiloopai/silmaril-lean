FROM debian:trixie-20261104@sha256:bfc36aecdece0387418759dba474aa856c026ca8087da3606b41b90ab0509c99

RUN rm /etc/apt/sources.list.d/debian.sources \
    && printf '%s\n' \
        'deb [check-valid-until=no] http://snapshot.debian.org/archive/debian/20261104T212339Z trixie main' \
        'deb [check-valid-until=no] http://snapshot.debian.org/archive/debian-security/20261104T212339Z trixie-security main' \
        > /etc/apt/sources.list \
    && apt-get -o Acquire::Retries=3 -o Acquire::http::Timeout=30 update \
    && apt-get -o Acquire::Retries=3 -o Acquire::http::Timeout=30 install -y --no-install-recommends \
        binutils=2.44-3 gcc=4:14.2.0-1 gcc-14=14.2.0-19 \
        clang-19=1:19.1.7-3+b1 llvm-19=1:19.1.7-3+b1 \
        libc6=2.41-12+deb13u4 libc6-dev=2.41-12+deb13u4 linux-libc-dev=6.12.115-2 \
        ca-certificates curl elan git jq make python3 ripgrep xz-utils \
    && rm -r /var/lib/apt/lists
