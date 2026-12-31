# A fixed environment for reproduce.sh: every tool the checks need, nothing to install by hand.
#
#   docker build -t lfa .          once; needs the network (Ubuntu packages, Python packages, TLA+ tools)
#   docker run --rm lfa            the quick level
#   docker run --rm lfa all        every test and proof, every measurement again, numbers against the paper
#   docker run --rm -e NPROC=8 lfa all
#
# Ubuntu 24.04 brings Python 3.12, Coq 8.18, Java 21 and gcc; the Python packages are those pinned in
# requirements.txt.
ARG BASE=ubuntu:24.04
FROM ${BASE}
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
      python3 python3-venv coq default-jre-headless gcc libc6-dev curl ca-certificates \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /lfa
COPY . /lfa
RUN bash reproduce.sh setup && test -f fv/tla/tla2tools.jar
ENTRYPOINT ["bash", "/lfa/reproduce.sh"]
CMD ["quick"]
