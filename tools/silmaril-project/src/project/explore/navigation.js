// The shell (explore-app nav.ts) draws the navigation from its groups, the views registered here
// (one with a `nav` position and no group there is listed under More), the open database and the
// published manifest (data/bootstrap.json). The runtime tells it when the database or its tables
// change.
function renderNav() { window.ExploreApp.navChanged(); }
