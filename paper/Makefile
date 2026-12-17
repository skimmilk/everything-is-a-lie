MAIN := everything-is-a-lie
TEX := $(MAIN).tex
PDF := $(MAIN).pdf
PYTHON ?= python3

.PHONY: all check pdf clean

all: check pdf

check:
	$(PYTHON) ../scripts/check_paper_citations.py

pdf: check
	$(PYTHON) ../scripts/build_paper_pdf.py

clean:
	rm -f $(MAIN).aux $(MAIN).log $(MAIN).out $(MAIN).toc $(MAIN).fls $(MAIN).fdb_latexmk
