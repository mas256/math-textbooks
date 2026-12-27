// MATHJAX_DIR を指定すると、CDN の代わりに手元の MathJax（package/ と font/）を読み込ませる。
const fs = require('node:fs');

exports.localMathJax = async context => {
  const dir = process.env.MATHJAX_DIR;
  if (!dir) return;
  await context.route(/^https:\/\/fonts\.(googleapis|gstatic)\.com\//, route => route.fulfill({body: '', contentType: 'text/css'}));
  await context.route(/^https:\/\/cdn\.jsdelivr\.net\//, route => {
    const url = route.request().url();
    let match, file;
    if ((match = url.match(/npm\/mathjax@4[^/]*\/([^?]*)/))) file = dir + '/package/' + match[1];
    else if ((match = url.match(/mathjax-newcm-font(?:@[^/]*)?\/([^?]*)/))) {
      file = dir + (fs.existsSync(dir + '/font/package') ? '/font/package/' : '/font/') + match[1];
    }
    return file && fs.existsSync(file)
      ? route.fulfill({path: file, headers: {'Access-Control-Allow-Origin': '*'}})
      : route.abort();
  });
};
