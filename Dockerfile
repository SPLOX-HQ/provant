# provant: one static binary with the proved core linked in (cgo), FROM scratch, built from source.
#
#   core   elan with the toolchain pinned by core/lean-toolchain builds core/app and
#          core/lib/libprovantcore.a from core/ (scripts/build-core.sh)
#   go     the Go build: dist/provant (static, the core inside) and dist/mockupstream
#   final  FROM scratch: the two binaries, the exec core with the glibc files it links, CA bundle,
#          and the licences under /licenses (LICENSE, NOTICE, THIRD_PARTY_LICENSES, LICENSING.md)
#
# The exec core (PROVANT_CORE=exec) ships as /usr/local/bin/provant-core; the default lib core
# needs nothing but the provant binary.

FROM debian:trixie AS core
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git binutils \
    && rm -rf /var/lib/apt/lists/*
COPY core/lean-toolchain /src/core/lean-toolchain
COPY scripts/install-elan.sh /src/scripts/install-elan.sh
RUN /src/scripts/install-elan.sh
ENV PATH=/root/.elan/bin:$PATH
COPY core /src/core
COPY corelib /src/corelib
COPY scripts/build-core.sh /src/scripts/build-core.sh
RUN cd /src && PROVANT_NO_SCOPE=1 ./scripts/build-core.sh \
    && echo '{"kind":"calendar_day","now":0}' | /src/core/app window_of
# The glibc files the exec core links, as a root tree for the final stage.
RUN set -e; \
    for f in $(ldd /src/core/app | grep -o '/[^ ]*'); do mkdir -p "/rootfs$(dirname "$f")"; cp -L "$f" "/rootfs$f"; done; \
    mkdir -p /rootfs/data /rootfs/tmp /rootfs/etc/ssl/certs; chown 65532:65532 /rootfs/data; chmod 1777 /rootfs/tmp; \
    cp /etc/ssl/certs/ca-certificates.crt /rootfs/etc/ssl/certs/ca-certificates.crt

FROM golang:1.26.12 AS go
WORKDIR /src
COPY go.mod go.sum ./
RUN go mod download
COPY cmd ./cmd
COPY internal ./internal
COPY test ./test
COPY scripts/build.sh ./scripts/build.sh
COPY --from=core /src/core/lib ./core/lib
RUN PROVANT_NO_CA=1 ./scripts/build.sh

FROM scratch
COPY --from=core /rootfs/ /
COPY --from=go /src/dist/provant /src/dist/mockupstream /usr/local/bin/
COPY --from=core /src/core/app /usr/local/bin/provant-core
COPY LICENSE NOTICE THIRD_PARTY_LICENSES /licenses/
COPY docs/LICENSING.md /licenses/LICENSING.md
ENV PROVANT_CORE=lib \
    PROVANT_CORE_BIN=/usr/local/bin/provant-core \
    PROVANT_CONFIG=/etc/provant/provant.json \
    PROVANT_DB=sqlite:/data/provant.db \
    PROVANT_LISTEN=:8096
EXPOSE 8096
USER 65532:65532
ENTRYPOINT ["/usr/local/bin/provant"]
