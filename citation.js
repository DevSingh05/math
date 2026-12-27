// The full reference and download also work without scripting.
(() => {
  const panel = document.getElementById('cite');
  const status = panel.querySelector('[role=status]');
  for (const button of panel.querySelectorAll('[data-copy]')) {
    button.hidden = false;
    button.addEventListener('click', async () => {
      const target = document.getElementById(button.dataset.copy);
      status.textContent = '';
      try {
        await navigator.clipboard.writeText(target.textContent);
        status.textContent = target.id === 'bibtex' ? 'BibTeX copied.' : 'Citation copied.';
      } catch {
        const range = document.createRange();
        range.selectNodeContents(target);
        const selection = window.getSelection();
        selection.removeAllRanges();
        selection.addRange(range);
        status.textContent = 'Text selected. Use your device’s Copy command.';
      }
    });
  }
  function reveal() {
    const target = document.getElementById(location.hash.slice(1));
    if (target && target.matches('details')) {
      target.open = true;
      target.scrollIntoView();
    }
  }
  window.addEventListener('hashchange', reveal);
  reveal();
})();
