PDFLATEX = pdflatex -halt-on-error -file-line-error

.PHONY: pdf check snapshot arxiv clean

pdf:
	# Resolve citations, then stabilize page numbers before the checked pass.
	cd paper && for pass in 1 2; do \
		$(PDFLATEX) -interaction=batchmode -draftmode main.tex || { cat main.log; exit 1; }; \
	done
	cd paper && $(PDFLATEX) -interaction=nonstopmode main.tex

check: pdf
	@LC_ALL=C awk 'tolower($$0) ~ /warning[ :-]|overfull|underfull|missing character|undefined (reference|citation)/ \
		{ print; bad = 1 } END { exit bad }' paper/main.log

snapshot: check
	cp paper/main.pdf speyer-g-positivity.pdf

arxiv: check
	tar -czf arxiv.tar.gz -C paper main.tex

clean:
	rm -f arxiv.tar.gz $(addprefix paper/main.,aux bbl blg log out pdf toc fls fdb_latexmk synctex.gz)
