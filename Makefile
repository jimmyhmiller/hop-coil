COIL_JS ?= ../coil-js
.PHONY: all js-aot test
all: js-aot build/hop-optimize

js-aot: build/read-hop
	$(MAKE) -C "$(COIL_JS)" js-aot

test: all
	tests/hop-coil.sh
	tests/hop-fast.sh

build/hop-optimize: src/hopc/optimize.scm
	mkdir -p build
	cp $< build/hop-optimize.scm
	bigloo -O3 build/hop-optimize.scm -o $@

build/read-hop: src/hopc/coil/read-hop.scm
	mkdir -p build
	cp $< build/read-hop.scm
	bigloo -O3 build/read-hop.scm -o $@
