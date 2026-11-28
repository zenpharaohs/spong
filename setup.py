import os
from pathlib import Path

from setuptools import Extension, setup


gmp_prefixes = [
    Path(os.environ["SPONG_GMP_PREFIX"])
    for _ in (0,) if os.environ.get("SPONG_GMP_PREFIX")
]
gmp_prefixes += [Path("/opt/homebrew"), Path("/usr/local")]
gmp_include_dirs = [
    str(prefix / "include") for prefix in gmp_prefixes
    if (prefix / "include" / "gmp.h").exists()
]
gmp_library_dirs = [
    str(prefix / "lib") for prefix in gmp_prefixes
    if any((prefix / "lib").glob("libgmp.*"))
]


setup(
    ext_modules=[
        Extension(
            "spong._native",
            ["src/spong/_native.c", "src/c/spong_resolution.c",
             "src/c/spong_exact_gmp.c", "src/c/spong_topology.c",
             "src/c/spong_geometry.c", "src/c/spong_geometry_gmp.c", "src/c/spong_local.c",
             "src/c/spong_local_gmp.c",
             "src/c/spong_local_certificate_gmp.c",
             "src/c/spong_smale_gmp.c",
             "src/c/spong_continue.c", "src/c/spong_gauss2.c",
             "src/c/spong_potential.c", "src/c/spong_jet.c",
             "src/c/spong_precision_bridge.c", "src/c/spong_arrival.c", "src/c/spong_analytic_arrival.c", "src/c/spong_rheostat_gmp.c", "src/c/spong_section.c",
             "src/c/spong_fence_gmp.c", "src/c/spong_ladder.c", "src/c/spong_wall_bracket_gmp.c"],
            depends=["src/spong/_native_precision_bridge.inc", "include/spong/spong_precision_bridge.h", "src/spong/_native_analytic_arrival.inc", "include/spong/spong_analytic_arrival.h", "src/spong/_native_rheostat.inc", "src/c/spong_rheostat_pair.inc", "include/spong/spong_rheostat.h", "include/spong/spong_rheostat_pair.h", "include/spong/spong_section.h",
                     "src/spong/_native_fence.inc", "include/spong/spong_fence.h",
                     "include/spong/spong_ladder.h", "src/spong/_native_wall_bracket.inc",
                     "include/spong/spong_wall_bracket.h"],
            include_dirs=["include", *gmp_include_dirs],
            library_dirs=gmp_library_dirs,
            libraries=["gmp"],
            extra_compile_args=["-O3"],
        )
    ],
)
