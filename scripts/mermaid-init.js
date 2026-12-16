// Draw ```mermaid code blocks as diagrams on the documentation site.
// GitHub renders these blocks natively; mdBook shows them as code, so this script replaces each
// block by a diagram, using Mermaid loaded from a CDN when a page actually contains one.
(async () => {
  const blocks = document.querySelectorAll('pre > code.language-mermaid');
  if (blocks.length === 0) return;
  const { default: mermaid } =
    await import('https://cdn.jsdelivr.net/npm/mermaid@11/dist/mermaid.esm.min.mjs');
  for (const code of blocks) {
    const div = document.createElement('div');
    div.className = 'mermaid';
    div.textContent = code.textContent;
    code.parentElement.replaceWith(div);
  }
  const dark = ['coal', 'navy', 'ayu'].some(t => document.documentElement.classList.contains(t));
  mermaid.initialize({ startOnLoad: false, theme: dark ? 'dark' : 'default' });
  await mermaid.run({ querySelector: '.mermaid' });
})();
