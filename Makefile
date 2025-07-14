TOOL=inf-tool
# upcoming version
VERSION=0.1

all:
	cabal build
	cp `cabal list-bin $(TOOL)` .

clean:
	cabal clean
	rm -f $(TOOL)

archive:
	git archive --format=tar --prefix=$(TOOL)/ HEAD | gzip > $(TOOL)-$(VERSION).tgz

static:
	docker build --output type=local,dest=. -t inf-tool-static .
