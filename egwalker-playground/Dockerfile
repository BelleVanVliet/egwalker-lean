# Eg-walker playground: Python web server + compiled, verified Lean merge engine.
# Build from the REPOSITORY ROOT (the engine needs ../EgWalker):
#   docker build -f egwalker-playground/Dockerfile -t egwalker-playground .
#   docker run --rm -p 8000:10000 egwalker-playground   # then open http://localhost:8000

# --- Stage 1: build the Lean engine with the pinned toolchain ---------------
FROM debian:bookworm-slim AS lean-build

RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git \
 && rm -rf /var/lib/apt/lists/*

ENV ELAN_HOME=/opt/elan
ENV PATH=/opt/elan/bin:$PATH

# Install exactly the toolchain named in EgWalker/lean-toolchain (Lean 4.35.0).
COPY EgWalker/lean-toolchain /tmp/lean-toolchain
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh \
 && sh /tmp/elan-init.sh -y --no-modify-path --default-toolchain "$(cat /tmp/lean-toolchain)" \
 && rm /tmp/elan-init.sh \
 && lean --version

WORKDIR /src
COPY EgWalker/ EgWalker/
COPY egwalker-playground/lean-engine/ egwalker-playground/lean-engine/
# Builds only the executable modules the engine imports (not the proofs).
RUN cd egwalker-playground/lean-engine \
 && lake build playground-engine \
 && ./.lake/build/bin/playground-engine < /dev/null \
 && lake build live-session \
 && ./.lake/build/bin/live-session < /dev/null

# Build the live document and canvas engines.
RUN cd /src/EgWalker && lake build egwalker-validate

COPY egwalker-playground/canvas-engine/ /src/egwalker-playground/canvas-engine/
RUN cd /src/egwalker-playground/canvas-engine && lake build canvas-merge

# --- Stage 2: runtime ------------------------------------------------------
FROM python:3.12-slim-bookworm

WORKDIR /app
COPY --from=lean-build /src/egwalker-playground/lean-engine/.lake/build/bin/playground-engine \
     /app/lean-engine/.lake/build/bin/playground-engine
COPY --from=lean-build /src/egwalker-playground/lean-engine/.lake/build/bin/live-session \
     /app/lean-engine/.lake/build/bin/live-session
COPY --from=lean-build /src/EgWalker/.lake/build/bin/egwalker-validate /app/bin/egwalker-validate
COPY --from=lean-build /src/egwalker-playground/canvas-engine/.lake/build/bin/canvas-merge /app/canvas-engine/.lake/build/bin/canvas-merge
COPY egwalker-playground/*.py /app/

ENV EGWALKER_BINARY=/app/bin/egwalker-validate
COPY egwalker-playground/static/ /app/static/

ENV HOST=0.0.0.0 \
    PORT=10000 \
    PYTHONUNBUFFERED=1 \
    LEAN_TIMEOUT_SECONDS=10 \
    PLAYGROUND_MAX_EVENTS=600 \
    PLAYGROUND_TRACE_LIMIT=300 \
    PLAYGROUND_MAX_SESSIONS=200

USER nobody
EXPOSE 10000
CMD ["python3", "live_server.py"]
