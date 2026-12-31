/**
 * How a page learns that the server it asks has another web build than the one it was loaded from. A build is named by the
 * SHA-256 of its `index.html` as built, in hex, which changes with every file of it, since `index.html` names them by their
 * content. The served page carries the name in a `<meta>` tag and every answer under `/api` in a header. An answer or a page
 * without it says nothing either way.
 */
export const webBuildHeaderName = "Bpmn-Web-Build";

export const webBuildMetaName = "bpmn-web-build";
