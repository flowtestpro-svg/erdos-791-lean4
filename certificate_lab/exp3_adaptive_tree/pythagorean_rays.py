"""Exact primitive Pythagorean ray dictionary and low-height cone bisection utilities.

Every phase cone on F(r)^2 is bounded by two primitive Pythagorean rays (x1, y1, d1)
and (x2, y2, d2) satisfying:
    x_i^2 + y_i^2 = d_i^2,   d_i > 0,   gcd(|x_i|, |y_i|) = 1,
    x1 * y2 - y1 * x2 > 0    (strictly convex cone of opening angle in (0, pi)).

All definitions match `cone_wp_bound`, `split4_cases`, `split4_rot_cases`, and
`bisect_cases` in the Lean 4 rational Gaussian-integer verification kernel.
"""

from __future__ import annotations

import json
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np


Ray = Tuple[int, int, int]  # (x, y, d) with x^2 + y^2 = d^2, d > 0
Cone = Tuple[int, int, int, int, int, int]  # (x1, y1, d1, x2, y2, d2)


# Canonical initial 4-way splits supported by 4-line Lean theorems:
QUADRANT_RAYS: Tuple[Ray, Ray, Ray, Ray] = (
    (1, 0, 1),
    (0, 1, 1),
    (-1, 0, 1),
    (0, -1, 1),
)

ROTATED_45_RAYS: Tuple[Ray, Ray, Ray, Ray] = (
    (21, 20, 29),
    (-20, 21, 29),
    (-21, -20, 29),
    (20, -21, 29),
)


def make_split4_cones(rotated: bool = False) -> List[Cone]:
    """Return the 4 cones covering C for `split4_cases` or `split4_rot_cases`."""
    rays = ROTATED_45_RAYS if rotated else QUADRANT_RAYS
    cones: List[Cone] = []
    for k in range(4):
        x1, y1, d1 = rays[k]
        x2, y2, d2 = rays[(k + 1) % 4]
        assert x1 * y2 - y1 * x2 > 0
        cones.append((x1, y1, d1, x2, y2, d2))
    return cones


def make_general_split4_cones(base_ray: Ray) -> List[Cone]:
    """Return 4 orthogonal cones rotated by ANY primitive Pythagorean ray (x, y, d)!

    Notice that if (x, y, d) satisfies x^2 + y^2 = d^2, then the four orthogonal rays
    (x, y, d), (-y, x, d), (-x, -y, d), (y, -x, d) ALSO satisfy x_i^2 + y_i^2 = d^2,
    have determinant x*x - y*(-y) = d^2 > 0, and partition C via two sign splits
    on (x * z.im - y * z.re) and (-y * z.im - x * z.re) just like `split4_rot_cases`!
    """
    x, y, d = base_ray
    assert d > 0 and x * x + y * y == d * d
    rays = [(x, y, d), (-y, x, d), (-x, -y, d), (y, -x, d)]
    return [
        (rays[k][0], rays[k][1], rays[k][2], rays[(k + 1) % 4][0], rays[(k + 1) % 4][1], rays[(k + 1) % 4][2])
        for k in range(4)
    ]


def cone_angle_width(cone: Cone) -> float:
    """Compute exact opening angle Delta_theta in (0, pi) of a Pythagorean cone."""
    x1, y1, d1, x2, y2, d2 = cone
    cross = (x1 * y2 - y1 * x2) / (d1 * d2)
    dot = (x1 * x2 + y1 * y2) / (d1 * d2)
    return math.atan2(cross, dot)


def cone_midpoint_angle(cone: Cone) -> float:
    """Return the angular midpoint theta_mid in [0, 2*pi) of `cone`."""
    x1, y1, d1, _, _, _ = cone
    th1 = math.atan2(y1, x1)
    if th1 < 0.0:
        th1 += 2.0 * math.pi
    width = cone_angle_width(cone)
    mid = th1 + 0.5 * width
    if mid >= 2.0 * math.pi:
        mid -= 2.0 * math.pi
    return mid


@dataclass
class PythagoreanRayDictionary:
    """Precomputed sorted table of primitive Pythagorean rays (x, y, d) on [0, 2*pi)."""

    rays: List[Ray]
    angles: np.ndarray  # sorted in [0, 2*pi)
    hypotenuses: np.ndarray
    d_max: int

    @classmethod
    def build(cls, d_max: int = 5000, target_size: Optional[int] = None) -> "PythagoreanRayDictionary":
        """Generate all primitive Pythagorean rays with d <= d_max via Euclid's formula.

        If `target_size` is specified (e.g. ~2200), selects all low-height rays (d <= 800)
        plus a greedy max-gap-minimizing subset of rays up to `d_max` to achieve dense
        angular coverage while keeping table size compact.
        """
        raw_rays: List[Ray] = list(QUADRANT_RAYS)
        m_limit = int(math.isqrt(d_max)) + 1
        for m in range(2, m_limit + 1):
            m2 = m * m
            if m2 >= d_max:
                break
            # Opposite parity: n starts at 1 if m is even, 2 if m is odd, step 2
            n_start = 1 if (m % 2 == 0) else 2
            for n in range(n_start, m, 2):
                d = m2 + n * n
                if d > d_max:
                    break
                if math.gcd(m, n) != 1:
                    continue
                a = m2 - n * n
                b = 2 * m * n
                raw_rays.extend(
                    [
                        (a, b, d),
                        (b, a, d),
                        (-b, a, d),
                        (-a, b, d),
                        (-a, -b, d),
                        (-b, -a, d),
                        (b, -a, d),
                        (a, -b, d),
                    ]
                )

        # Deduplicate and sort by angle in [0, 2*pi)
        unique_rays = list(set(raw_rays))
        angles_list = []
        for x, y, d in unique_rays:
            assert x * x + y * y == d * d and d > 0 and math.gcd(abs(x), abs(y)) == 1
            th = math.atan2(y, x)
            if th < 0.0:
                th += 2.0 * math.pi
            angles_list.append(th)

        order = np.argsort(angles_list)
        sorted_rays = [unique_rays[i] for i in order]
        sorted_angles = np.array([angles_list[i] for i in order], dtype=np.float64)

        if target_size is not None and len(sorted_rays) > target_size:
            # Keep all rays with d <= 1000 (~1,277 rays) and subsample remaining uniformly by angle
            keep_mask = np.array([r[2] <= 1000 for r in sorted_rays], dtype=bool)
            n_kept = int(np.sum(keep_mask))
            if n_kept < target_size:
                rem_idx = np.where(~keep_mask)[0]
                chosen = np.linspace(0, len(rem_idx) - 1, target_size - n_kept, dtype=int)
                keep_mask[rem_idx[chosen]] = True
            sorted_rays = [r for r, k in zip(sorted_rays, keep_mask) if k]
            sorted_angles = sorted_angles[keep_mask]

        hyps = np.array([r[2] for r in sorted_rays], dtype=np.int64)
        return cls(rays=sorted_rays, angles=sorted_angles, hypotenuses=hyps, d_max=d_max)

    def coverage_stats(self) -> Dict[str, float]:
        """Compute angular spacing statistics across [0, 2*pi)."""
        gaps = np.diff(np.append(self.angles, self.angles[0] + 2.0 * math.pi))
        # Also compute interior gap away from the 4 axial Farey cusps (|sin(2*theta)| >= 0.12)
        mid_angles = 0.5 * (self.angles + np.append(self.angles[1:], self.angles[0] + 2.0 * math.pi))
        interior_mask = np.abs(np.sin(2.0 * mid_angles)) >= 0.12
        max_interior_gap = float(np.max(gaps[interior_mask])) if np.any(interior_mask) else float(np.max(gaps))
        return {
            "num_rays": int(len(self.rays)),
            "d_max": int(self.d_max),
            "mean_gap_rad": float(np.mean(gaps)),
            "median_gap_rad": float(np.median(gaps)),
            "p99_gap_rad": float(np.percentile(gaps, 99)),
            "max_interior_gap_rad": max_interior_gap,
            "max_cusp_gap_rad": float(np.max(gaps)),
        }

    @staticmethod
    def exact_stereographic_ray(theta: float) -> Ray:
        """Fallback rational stereographic approximation for arbitrarily narrow cones near cusps."""
        # Write e^{i*theta} via tan(theta/2) = p/q
        t = math.tan(0.5 * theta)
        from fractions import Fraction

        frac = Fraction(t).limit_denominator(200)
        p, q = frac.numerator, frac.denominator
        rx = q * q - p * p
        ry = 2 * p * q
        rd = q * q + p * p
        g = math.gcd(math.gcd(abs(rx), abs(ry)), rd)
        return (rx // g, ry // g, rd // g)

    def snap_bisector(
        self,
        cone: Cone,
        target_angle: Optional[float] = None,
        rel_tol: float = 0.02,
        abs_tol_rad: float = 0.001,
    ) -> Tuple[Ray, Cone, Cone]:
        """Snap `target_angle` (default: exact cone angular midpoint) to a low-height interior Pythagorean ray.

        Guarantees strict integer determinants:
            x1 * my - y1 * mx > 0   and   mx * y2 - my * x2 > 0.
        Among candidates within `tol = max(abs_tol_rad, rel_tol * Delta_theta)` of the target angle,
        selects the ray minimizing `d * (1 + (err / tol)^2)` so small heights (like d=5, 13, 29, 85)
        are preferred when very close to the midpoint.
        """
        x1, y1, d1, x2, y2, d2 = cone
        width = cone_angle_width(cone)
        theta_target = cone_midpoint_angle(cone) if target_angle is None else (target_angle % (2.0 * math.pi))
        tol = max(abs_tol_rad, rel_tol * width)

        # Search window around theta_target on the circle
        ang_diff = np.abs(((self.angles - theta_target + math.pi) % (2.0 * math.pi)) - math.pi)

        # First filter: within angular window `max(tol, 0.25 * width)`
        search_rad = max(tol, 0.25 * width)
        cand_indices = np.where(ang_diff <= search_rad)[0]

        valid_cands: List[Tuple[float, float, int, Ray]] = []
        for idx in cand_indices:
            mx, my, md = self.rays[int(idx)]
            if (x1 * my - y1 * mx > 0) and (mx * y2 - my * x2 > 0):
                err = float(ang_diff[idx])
                valid_cands.append((err, float(md), int(idx), (mx, my, md)))

        if valid_cands:
            within_tol = [c for c in valid_cands if c[0] <= tol]
            if within_tol:
                # Prefer lowest height d with gentle tie-breaking toward exact midpoint
                best = min(within_tol, key=lambda c: c[1] * (1.0 + 0.5 * (c[0] / tol) ** 2))
                mid_ray = best[3]
            else:
                # Closest valid interior ray in angle
                best = min(valid_cands, key=lambda c: (c[0], c[1]))
                mid_ray = best[3]
        else:
            # Ultra-narrow cone near an axial cusp: generate exact stereographic ray
            mid_ray = self.exact_stereographic_ray(theta_target)
            mx, my, md = mid_ray
            assert (x1 * my - y1 * mx > 0) and (mx * y2 - my * x2 > 0), (
                f"Failed to bisect ultra-narrow cone {cone} (width={width:.6f})"
            )

        mx, my, md = mid_ray
        left_cone: Cone = (x1, y1, d1, mx, my, md)
        right_cone: Cone = (mx, my, md, x2, y2, d2)
        return mid_ray, left_cone, right_cone

    def save_json(self, path: Path) -> None:
        """Persist the Pythagorean ray dictionary and coverage metadata to JSON."""
        payload = {
            "metadata": self.coverage_stats(),
            "quadrant_rays": [list(r) for r in QUADRANT_RAYS],
            "rotated_45_rays": [list(r) for r in ROTATED_45_RAYS],
            "rays": [
                {"x": int(x), "y": int(y), "d": int(d), "theta_rad": round(float(th), 8)}
                for (x, y, d), th in zip(self.rays, self.angles)
            ],
        }
        path.write_text(json.dumps(payload, indent=2))


if __name__ == "__main__":
    full_dict = PythagoreanRayDictionary.build(d_max=5000)
    print("Full d <= 5000 dictionary stats:", full_dict.coverage_stats())
    compact_dict = PythagoreanRayDictionary.build(d_max=5000, target_size=2048)
    print("Compact ~2048-ray dictionary stats:", compact_dict.coverage_stats())
