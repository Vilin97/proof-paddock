// Original SVG artwork for Proof Paddock. Every sprite is drawn in a 40×40 box.

export const S = 40;

export const horse = () => `
  <g class="horse-sprite">
    <ellipse cx="21" cy="36.5" rx="11" ry="2.2" fill="#000" opacity=".15"/>
    <path d="M11 37 C9 27 11 17 17.5 10.5 L18.5 4.5 L22.5 9.2 C27.5 10.2 32.5 15 34.6 21.2
             C35.6 24.4 33.8 27 30.6 26.2 L26.4 24.6 C24.4 28.2 23.4 32.4 24 37 Z"
          fill="#a86a3d" stroke="#5b3416" stroke-width="1.4" stroke-linejoin="round"/>
    <path d="M11 37 C8.6 26.6 10.4 15.6 17.4 9.4 L16.2 15.6 C13.8 20.4 13.8 28.4 15 37 Z"
          fill="#3d2212"/>
    <path d="M30.6 26.2 C33.8 27 35.6 24.4 34.6 21.2 C33 22.6 31 23.2 28.4 22.8 Z" fill="#e8c9a3"/>
    <circle cx="25.6" cy="15.2" r="1.7" fill="#1d0f06"/>
    <circle cx="26.1" cy="14.7" r=".55" fill="#fff"/>
    <circle cx="32.2" cy="23.2" r=".8" fill="#3d2212"/>
  </g>`;

export const cherry = () => `
  <g>
    <path d="M15 27 C16 19 19 13 25 9 M26 29 C25 21 24 14 25 9" stroke="#3f7a2c" stroke-width="1.6" fill="none" stroke-linecap="round"/>
    <path d="M25 9 C28 6 33 7 34 10 C31 12 27 11.5 25 9 Z" fill="#5fa83b"/>
    <circle cx="14.5" cy="29" r="5.6" fill="#d7263d" stroke="#7d0d1d" stroke-width="1.2"/>
    <circle cx="26" cy="30.5" r="5.6" fill="#e03045" stroke="#7d0d1d" stroke-width="1.2"/>
    <circle cx="12.8" cy="27.2" r="1.4" fill="#fff" opacity=".7"/>
    <circle cx="24.3" cy="28.7" r="1.4" fill="#fff" opacity=".7"/>
  </g>`;

export const apple = () => `
  <g>
    <path d="M20 13 C20 10 21 8 23 6.5" stroke="#6b4423" stroke-width="2" fill="none" stroke-linecap="round"/>
    <path d="M21.5 11 C24 7.5 29 7.5 30.5 9.5 C27.5 12 24 12.5 21.5 11 Z" fill="#5fa83b"/>
    <path d="M20 14 C14 10.5 8 14 8.5 21.5 C9 29 14 34.5 20 33 C26 34.5 31 29 31.5 21.5 C32 14 26 10.5 20 14 Z"
          fill="#f3c623" stroke="#9a6d00" stroke-width="1.3"/>
    <path d="M13 18 C12 21 12.4 24 13.6 26" stroke="#fff6c8" stroke-width="2.2" fill="none" stroke-linecap="round" opacity=".85"/>
  </g>`;

export const bee = () => `
  <g>
    <ellipse cx="16" cy="13.5" rx="5.5" ry="7" fill="#dff3ff" stroke="#7fb6d6" stroke-width="1" opacity=".95" transform="rotate(-20 16 13.5)"/>
    <ellipse cx="24.5" cy="13" rx="5.5" ry="7" fill="#dff3ff" stroke="#7fb6d6" stroke-width="1" opacity=".95" transform="rotate(20 24.5 13)"/>
    <ellipse cx="20" cy="24" rx="10" ry="7.5" fill="#ffc928" stroke="#3a2a00" stroke-width="1.3"/>
    <path d="M16 17.4 C14.6 21 14.6 27 16 30.6 M22 16.6 C20.6 21 20.6 27 22 31.4" stroke="#2b1f00" stroke-width="3" fill="none"/>
    <path d="M30 24 L33.5 24" stroke="#2b1f00" stroke-width="2" stroke-linecap="round"/>
    <circle cx="11.6" cy="22.6" r="1.2" fill="#2b1f00"/>
  </g>`;

export function portal(label) {
  const text = label < 10 ? String(label) : String.fromCharCode(87 + label);
  return `
  <g>
    <circle cx="20" cy="20" r="13.5" fill="#6d4bd8" opacity=".25"/>
    <circle cx="20" cy="20" r="11" fill="#2a1760" stroke="#a98bff" stroke-width="3"/>
    <circle cx="20" cy="20" r="6.5" fill="none" stroke="#d6c8ff" stroke-width="1.4" stroke-dasharray="3 2.5"/>
    <text x="20" y="24.3" text-anchor="middle" font-size="11.5" font-weight="700" fill="#fff"
          font-family="ui-sans-serif,system-ui,sans-serif">${text}</text>
  </g>`;
}

/** A wooden fence crate. */
export const wall = () => `
  <g class="wall-sprite">
    <rect x="3.5" y="5" width="33" height="31" rx="4" fill="#000" opacity=".18"/>
    <rect x="3" y="3" width="34" height="31" rx="4" fill="#b9814c" stroke="#5e3a17" stroke-width="1.6"/>
    <path d="M3.8 13.3 H36.2 M3.8 23.6 H36.2" stroke="#5e3a17" stroke-width="1.3"/>
    <path d="M6 6.5 L34 31" stroke="#8a5a2b" stroke-width="3" stroke-linecap="round"/>
    <circle cx="7.4" cy="8.2" r="1.1" fill="#3b220c"/><circle cx="32.6" cy="8.2" r="1.1" fill="#3b220c"/>
    <circle cx="7.4" cy="29" r="1.1" fill="#3b220c"/><circle cx="32.6" cy="29" r="1.1" fill="#3b220c"/>
  </g>`;

/** Faint fence for hovering and for showing the optimal answer. */
export const ghostWall = (cls = "ghost") => `
  <g class="${cls}">
    <rect x="4" y="4" width="32" height="32" rx="4" fill="currentColor" opacity=".28"
          stroke="currentColor" stroke-width="2" stroke-dasharray="4 3"/>
  </g>`;

export const tuft = (seed) => {
  const x = 8 + (seed * 13) % 22, y = 10 + (seed * 7) % 20;
  return `<path d="M${x} ${y + 4} l1.5 -4 l1.5 4 l1.5 -3 l1 3" stroke="#3f8f3a" stroke-width="1.1"
           fill="none" stroke-linecap="round" stroke-linejoin="round" opacity=".55"/>`;
};
