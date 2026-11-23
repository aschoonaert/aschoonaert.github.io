# aschoonaert.github.io

Personal academic website of Antoine Schoonaert, published at https://aschoonaert.github.io.

Built with the [AcademicPages](https://github.com/academicpages/academicpages.github.io) Jekyll template, a fork of [Minimal Mistakes](https://mademistakes.com/work/minimal-mistakes-jekyll-theme/) (MIT License, see `LICENSE`).

## Where things live

- `_config.yml`: site settings and the sidebar profile
- `_data/navigation.yml`: top menu links
- `_pages/`: standalone pages (`about.md` is the home page, `cv.md` the CV)
- `_publications/`, `_talks/`, `_teaching/`: one Markdown file per item (create the folder when adding the first one, then re-enable its link in `_data/navigation.yml`)
- `files/`: PDFs and other downloads, served at `/files/<name>`
- `markdown_generator/`: scripts that generate publication/talk files from a TSV or BibTeX file

## Running locally

```bash
bundle install
bundle exec jekyll serve -l -H localhost
```

Or with Docker:

```bash
docker build -t jekyll-site .
docker run -p 4000:4000 --rm -v $(pwd):/usr/src/app jekyll-site
```

The site is then available at http://localhost:4000.
