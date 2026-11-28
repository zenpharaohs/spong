cmake_minimum_required(VERSION 3.16)
project(spong_core VERSION 0.0.1 LANGUAGES C)

option(SPONG_BUILD_SHARED "Build spong_core as a shared library" OFF)
option(SPONG_BUILD_C_TESTS "Build frontend-independent C tests" ON)

set(SPONG_LIBRARY_TYPE STATIC)
if(SPONG_BUILD_SHARED)
    set(SPONG_LIBRARY_TYPE SHARED)
endif()

add_library(spong_core ${SPONG_LIBRARY_TYPE}
    src/c/spong_resolution.c
    src/c/spong_exact_gmp.c
    src/c/spong_topology.c
    src/c/spong_geometry.c
    src/c/spong_geometry_gmp.c
    src/c/spong_local.c
    src/c/spong_local_gmp.c
    src/c/spong_local_certificate_gmp.c
    src/c/spong_smale_gmp.c
    src/c/spong_continue.c
    src/c/spong_gauss2.c
    src/c/spong_potential.c
    src/c/spong_jet.c
    src/c/spong_precision_bridge.c
    src/c/spong_arrival.c
    src/c/spong_analytic_arrival.c
    src/c/spong_rheostat_gmp.c
    src/c/spong_section.c
    src/c/spong_fence_gmp.c
    src/c/spong_ladder.c
    src/c/spong_wall_bracket_gmp.c
)
add_library(spong::core ALIAS spong_core)
target_include_directories(spong_core
    PUBLIC
        $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
        $<INSTALL_INTERFACE:include>
)
target_compile_features(spong_core PUBLIC c_std_99)
find_path(GMP_INCLUDE_DIR gmp.h)
find_library(GMP_LIBRARY gmp)
if(NOT GMP_INCLUDE_DIR OR NOT GMP_LIBRARY)
    message(FATAL_ERROR
        "GMP is required for certified exact arithmetic; set "
        "GMP_INCLUDE_DIR and GMP_LIBRARY for cross builds")
endif()
target_include_directories(spong_core PRIVATE ${GMP_INCLUDE_DIR})
target_link_libraries(spong_core PUBLIC ${GMP_LIBRARY})
set_target_properties(spong_core PROPERTIES
    C_VISIBILITY_PRESET hidden
    VISIBILITY_INLINES_HIDDEN YES
    PUBLIC_HEADER
        "include/spong/spong_trace.h;include/spong/spong_resolution.h;include/spong/spong_exact.h;include/spong/spong_topology.h;include/spong/spong_geometry.h;include/spong/spong_local.h;include/spong/spong_smale.h;include/spong/spong_continue.h;include/spong/spong_gauss2.h;include/spong/spong_potential.h;include/spong/spong_jet.h;include/spong/spong_arrival.h;include/spong/spong_precision_bridge.h;include/spong/spong_analytic_arrival.h;include/spong/spong_rheostat.h;include/spong/spong_rheostat_pair.h;include/spong/spong_section.h;include/spong/spong_fence.h;include/spong/spong_ladder.h;include/spong/spong_wall_bracket.h"
)
if(SPONG_BUILD_SHARED)
    target_compile_definitions(spong_core
        PUBLIC SPONG_BUILD_SHARED
        PRIVATE SPONG_BUILDING_LIBRARY
    )
endif()

if(NOT MSVC)
    target_link_libraries(spong_core PUBLIC m)
endif()

if(SPONG_BUILD_C_TESTS)
    enable_testing()
    add_executable(test_spong_analytic_arrival tests/c/test_spong_analytic_arrival.c)
    target_link_libraries(test_spong_analytic_arrival PRIVATE spong_core)
    add_test(NAME spong_analytic_arrival_c_abi COMMAND test_spong_analytic_arrival)
    add_executable(test_spong_section tests/c/test_spong_section.c)
    target_link_libraries(test_spong_section PRIVATE spong::core)
    add_test(NAME spong_section_c_abi COMMAND test_spong_section)
    add_executable(test_spong_rheostat_pair tests/c/test_spong_rheostat_pair.c)
    target_link_libraries(test_spong_rheostat_pair PRIVATE spong::core)
    add_test(NAME spong_rheostat_pair_c_abi COMMAND test_spong_rheostat_pair)
    add_executable(test_spong_rheostat tests/c/test_spong_rheostat.c)
    target_link_libraries(test_spong_rheostat PRIVATE spong::core)
    add_test(NAME spong_rheostat_c_abi COMMAND test_spong_rheostat)
    add_executable(test_spong_rheostat_arithmetic tests/c/test_spong_rheostat_arithmetic.c)
    target_include_directories(test_spong_rheostat_arithmetic PRIVATE ${GMP_INCLUDE_DIR})
    target_link_libraries(test_spong_rheostat_arithmetic PRIVATE spong::core)
    add_test(NAME spong_rheostat_arithmetic COMMAND test_spong_rheostat_arithmetic)
    add_executable(test_spong_resolution tests/c/test_spong_resolution.c)
    target_link_libraries(test_spong_resolution PRIVATE spong::core)
    add_test(NAME spong_resolution_c_abi COMMAND test_spong_resolution)
    add_executable(test_spong_exact tests/c/test_spong_exact.c)
    target_link_libraries(test_spong_exact PRIVATE spong::core)
    add_test(NAME spong_exact_c_abi COMMAND test_spong_exact)
    add_executable(test_spong_fence tests/c/test_spong_fence.c)
    target_link_libraries(test_spong_fence PRIVATE spong::core m)
    add_test(NAME spong_fence_c_abi COMMAND test_spong_fence)
    add_executable(test_spong_ladder tests/c/test_spong_ladder.c)
    target_link_libraries(test_spong_ladder PRIVATE spong::core m)
    add_test(NAME spong_ladder_c_abi COMMAND test_spong_ladder)
    add_executable(test_spong_topology tests/c/test_spong_topology.c)
    target_link_libraries(test_spong_topology PRIVATE spong::core)
    add_test(NAME spong_topology_c_abi COMMAND test_spong_topology)
    add_executable(test_spong_geometry tests/c/test_spong_geometry.c)
    target_link_libraries(test_spong_geometry PRIVATE spong::core)
    add_test(NAME spong_geometry_c_abi COMMAND test_spong_geometry)
    add_executable(test_spong_local tests/c/test_spong_local.c)
    target_link_libraries(test_spong_local PRIVATE spong::core)
    add_test(NAME spong_local_c_abi COMMAND test_spong_local)
    add_executable(test_spong_smale tests/c/test_spong_smale.c)
    target_link_libraries(test_spong_smale PRIVATE spong::core)
    add_test(NAME spong_smale_c_abi COMMAND test_spong_smale)
    add_executable(test_spong_precision_bridge tests/c/test_spong_precision_bridge.c)
    target_include_directories(test_spong_precision_bridge PRIVATE ${GMP_INCLUDE_DIR})
    target_link_libraries(test_spong_precision_bridge PRIVATE spong::core m)
    add_test(NAME spong_precision_bridge_c_abi COMMAND test_spong_precision_bridge)
    add_executable(test_spong_arrival_bridge tests/c/test_spong_arrival_bridge.c)
    target_link_libraries(test_spong_arrival_bridge PRIVATE spong::core m)
    add_test(NAME spong_arrival_bridge_c_abi COMMAND test_spong_arrival_bridge)
    add_executable(test_spong_gauss2 tests/c/test_spong_gauss2.c)
    target_link_libraries(test_spong_gauss2 PRIVATE spong::core m)
    add_test(NAME spong_gauss2_c_abi COMMAND test_spong_gauss2)
endif()

include(GNUInstallDirs)
install(TARGETS spong_core
    EXPORT spongCoreTargets
    ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR}
    LIBRARY DESTINATION ${CMAKE_INSTALL_LIBDIR}
    RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR}
    PUBLIC_HEADER DESTINATION ${CMAKE_INSTALL_INCLUDEDIR}/spong
)
install(EXPORT spongCoreTargets
    NAMESPACE spong::
    DESTINATION ${CMAKE_INSTALL_LIBDIR}/cmake/spong
)
