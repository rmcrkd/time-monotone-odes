# As Mathlib's dev container, plus uv (pinned, as uv's Docker guide recommends) for the figures and checks.
FROM mcr.microsoft.com/devcontainers/base:ubuntu
COPY --from=ghcr.io/astral-sh/uv:0.13.13 /uv /uvx /bin/

USER vscode
WORKDIR /home/vscode

# elan installs the toolchain named in lean/lean-toolchain on first use, as in CI.
RUN curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
ENV PATH="/home/vscode/.elan/bin:${PATH}"
