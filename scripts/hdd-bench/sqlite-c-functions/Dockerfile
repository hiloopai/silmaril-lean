FROM debian:trixie-20261104@sha256:bfc36aecdece0387418759dba474aa856c026ca8087da3606b41b90ab0509c99

RUN rm /etc/apt/sources.list.d/debian.sources \
    && printf '%s\n' \
        'deb [check-valid-until=no] http://snapshot.debian.org/archive/debian/20261104T212339Z trixie main' \
        'deb [check-valid-until=no] http://snapshot.debian.org/archive/debian-security/20261104T212339Z trixie-security main' \
        > /etc/apt/sources.list \
    && apt-get -o Acquire::Retries=3 -o Acquire::http::Timeout=30 update \
    && apt-get -o Acquire::Retries=3 -o Acquire::http::Timeout=30 install -y --no-install-recommends \
        clang-19=1:19.1.7-3+b1 libclang-common-19-dev=1:19.1.7-3+b1 \
        libclang-cpp19=1:19.1.7-3+b1 libllvm19=1:19.1.7-3+b1 python3=3.13.5-1 \
    && rm -r /var/lib/apt/lists/*
