# Thin wrappers around reproduce.sh; see its header.  `make all` reproduces everything.
.PHONY: quick full all bench setup docker
quick:
	bash reproduce.sh
full:
	bash reproduce.sh full
all:
	bash reproduce.sh all
bench:
	bash reproduce.sh bench
setup:
	bash reproduce.sh setup
docker:
	docker build -t lfa . && docker run --rm lfa all
