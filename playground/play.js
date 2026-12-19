"use strict";

const $ = (id) => document.getElementById(id);
const board = $("board");
const unit = 100000;
// Keep even edited coordinates within ten units so squared distances stay
// exact in Number: 2 * (20 * unit)^2 is well below Number.MAX_SAFE_INTEGER.
const limit = 10 * unit;
let rimCenters;
const distance2 = ([x, y], [a, b]) => (x - a) ** 2 + (y - b) ** 2;
const pair = (p) => Array.isArray(p) && p.length === 2 &&
  p.every((x) => Number.isInteger(x) && Math.abs(x) <= limit);

let original, omissions, points, disks;
let witness, omitted, selected, closed, zoom, scale, drag;
let request = 0;

async function load(n, rim = false) {
  const ticket = ++request;
  $("workspace").hidden = true;
  $("message").hidden = false;
  $("message").textContent = "Loading construction…";
  for (const button of $("sets").children) {
    button.setAttribute("aria-pressed", Number(button.textContent) === n);
  }
  try {
    const path = `../constructions/${n}/`;
    const [input, covers] = await Promise.all([
      fetch(path + "points.txt"), fetch(path + "witnesses.json"),
    ]);
    if (!input.ok || !covers.ok) throw new Error("Missing construction files");
    const [text, data] = await Promise.all([input.text(), covers.json()]);
    if (ticket !== request) return;
    const [count, ...lines] = text.trim().split(/\r?\n/);
    original = lines.map((line) => line.trim().split(/\s+/).map(Number));
    omissions = data.omissions;
    rimCenters = data.rim;
    if (Number(count) !== n || original.length !== n || !original.every(pair) ||
        (rim && (!rimCenters?.length || !rimCenters.every(pair))) ||
        data.unit !== unit || omissions.length !== n ||
        !omissions.every((centers) => centers.length && centers.every(pair))) {
      throw new Error("Unexpected point or witness format");
    }
    $("omission").replaceChildren(new Option("All points", -1));
    original.forEach((_, i) => $("omission").add(new Option(`Omit point ${i + 1}`, i)));
    $("message").hidden = true;
    $("workspace").hidden = false;
    zoom = false;
    closed = rim;
    witness = omitted = rim ? -1 : 0;
    reset();
  } catch (error) {
    if (ticket === request) {
      $("message").textContent = `Could not load ${n} points. Serve the repository root over HTTP and open /playground/. ${error.message}`;
    }
  }
}

function reset() {
  drag = null;
  points = structuredClone(original);
  disks = structuredClone(witness === -1 ? rimCenters : omissions[witness]);
  refreshObjects(points.length);
}

function omit(index) {
  omitted = index;
  if (index === -1) refreshObjects(selected);
  else {
    witness = index;
    reset();
  }
}

// Stable point IDs use file indices; disk IDs follow the points.
function refreshObjects(id) {
  const menu = $("object");
  menu.replaceChildren();
  disks.forEach((_, i) => menu.add(new Option(`Disk ${i + 1}`, points.length + i)));
  points.forEach((_, i) => {
    if (i !== omitted) menu.add(new Option(`Point ${i + 1}`, i));
  });
  select(id === omitted ? Number(menu.value) : id);
}

function position(id) {
  return id < points.length ? points[id] : disks[id - points.length];
}

function select(id) {
  selected = id;
  $("object").value = id;
  $("remove").disabled = id < points.length;
  const [x, y] = position(id);
  $("x").value = x / unit;
  $("y").value = y / unit;
  draw();
}

function draw() {
  if ($("workspace").hidden) return;
  const width = board.clientWidth, height = board.clientHeight;
  scale = Math.min(width / (zoom ? 2.4 : 6.2), height / (zoom ? 1.6 : 5.3)) / unit;
  const bad = new Set();
  let overlaps = 0, covered = 0, rims = 0;
  const shapes = [];
  function circle([x, y], radius, fill, stroke, thickness, id, dash = "") {
    const hit = id == null ? 'pointer-events="none"' : `data-id="${id}"`;
    shapes.push(`<circle cx="${width / 2 + x * scale}" cy="${height / 2 - y * scale}"
      r="${radius}" fill="${fill}" stroke="${stroke}" stroke-width="${thickness}"
      stroke-dasharray="${dash || "none"}" ${hit}/>`);
  }
  for (let i = 0; i < disks.length; i++) {
    for (let j = 0; j < i; j++) {
      if (distance2(disks[i], disks[j]) < (2 * unit) ** 2) {
        overlaps++;
        bad.add(i).add(j);
      }
    }
  }
  disks.forEach((center, i) => {
    const id = points.length + i;
    const color = bad.has(i) ? "#bf3924" : "#268b85";
    circle(center, unit * scale, color + "18", color, id === selected ? 3 : 1.5, id);
    circle(center, 3, color, "white", 1, id);
  });
  const radius = Math.min(6, Math.max(3, scale * unit * 0.049));
  points.forEach((p, i) => {
    if (i === omitted) {
      circle(p, radius + 1, "white", "#18323b", 1.6, null, "3 2");
      return;
    }
    const nearest = Math.min(...disks.map((c) => distance2(c, p)));
    const rim = nearest === unit ** 2;
    const inside = nearest < unit ** 2 || (closed && rim);
    if (inside) covered++;
    if (rim) {
      rims++;
      circle(p, radius + 3, "none", "#bd7500", 2);
    }
    circle(p, radius, inside ? "#006c63" : "#bf3924", "white", 1.2, i);
    circle(p, Math.max(7, radius), "transparent", "none", 0, i);
  });
  // A center can coincide with a point (notably in the rim example).
  // Highlight the disk by its outline; the point keeps its own drag target.
  if (selected < points.length) circle(position(selected), radius + 5, "none", "#18323b", 1.5);
  board.innerHTML = shapes.join("");

  const total = points.length - Number(omitted >= 0);
  const valid = covered === total && !overlaps;
  $("result").textContent = valid ? "Valid cover" : "Not a cover";
  $("result").classList.toggle("invalid", !valid);
  $("count").textContent = `${covered} / ${total} covered`;
  $("overlaps").textContent = `${overlaps} overlap${overlaps === 1 ? "" : "s"}`;
  $("open").setAttribute("aria-pressed", !closed);
  $("closed").setAttribute("aria-pressed", closed);
  $("zoom").setAttribute("aria-pressed", zoom);
  $("zoom").textContent = zoom ? "Zoom out" : "Zoom to points";
  $("omission").value = omitted;
  $("restore").disabled = omitted === -1;
  $("rule").textContent = (closed ? "Rims count." : "Rims do not count.") +
    (rims ? ` ${rims} point${rims === 1 ? " lies" : "s lie"} exactly on a rim (gold ring).` : " Centers must stay at least 2 apart.");
}

board.onpointerdown = (event) => {
  if (drag || event.button !== 0 || !event.target.hasAttribute("data-id")) return;
  board.setPointerCapture(event.pointerId);
  select(Number(event.target.dataset.id));
  drag = { pointer: event.pointerId, x: event.clientX, y: event.clientY, start: position(selected).slice() };
};
board.onpointermove = (event) => {
  if (drag?.pointer !== event.pointerId) return;
  const clamp = (x) => Math.max(-limit, Math.min(limit, Math.round(x)));
  const p = position(selected);
  p[0] = clamp(drag.start[0] + (event.clientX - drag.x) / scale);
  p[1] = clamp(drag.start[1] - (event.clientY - drag.y) / scale);
  select(selected);
};
board.onlostpointercapture = () => { drag = null; };

for (const button of $("sets").children) button.onclick = () => load(Number(button.textContent));
$("rim").onclick = () => load(41, true);
$("omission").onchange = (event) => omit(Number(event.target.value));
$("prev").onclick = () => omit((Math.max(0, omitted) + points.length - 1) % points.length);
$("next").onclick = () => omit((omitted + 1) % points.length);
$("restore").onclick = () => omit(-1);
$("open").onclick = () => { closed = false; draw(); };
$("closed").onclick = () => { closed = true; draw(); };
$("zoom").onclick = () => { zoom = !zoom; draw(); };
$("object").onchange = (event) => select(Number(event.target.value));
["x", "y"].forEach((axis, i) => {
  $(axis).oninput = (event) => {
    if (!event.target.validity.valid || !Number.isFinite(event.target.valueAsNumber)) return;
    position(selected)[i] = Math.round(event.target.valueAsNumber * unit);
    draw();
  };
  $(axis).onblur = () => select(selected);
});
$("add").onclick = () => {
  disks.push([0, 0]);
  refreshObjects(points.length + disks.length - 1);
};
$("remove").onclick = () => {
  disks.splice(selected - points.length, 1);
  refreshObjects(disks.length ? points.length : (omitted === 0 ? 1 : 0));
};
$("reset").onclick = reset;
new ResizeObserver(draw).observe(board);
load(38);
