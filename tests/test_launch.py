"""Regression tests for retrying a whole, independently checked saddle exit."""

from dataclasses import replace
from fractions import Fraction
from types import SimpleNamespace
from unittest import TestCase, skipUnless
from unittest.mock import Mock, patch

from spong import close_trace, launch, mixed_trace, model, residual_trace, sturm, wall_shoot, zoo


@skipUnless(hasattr(launch._native, "FencePlan"), "the native exact checker is required")
class TestLaunchRetry(TestCase):
    @classmethod
    def setUpClass(cls):
        case = zoo.get("quadratic-stiff")
        cls.model = model.build(case.f, case.g, zoo.moments_for(case, 5))
        cls.enumeration = sturm.enumerate_critical_points(cls.model)
        cls.saddle = cls.enumeration.saddles[0]

    def test_retry_checks_a_new_block_and_preserves_the_branch(self):
        attempted = []
        evidence = object()

        def first_fence(rung):
            attempted.append(rung)
            return evidence if len(attempted) > 1 else None

        chosen, returned = launch.first_fence_with_launch_retry(
            self.model, self.enumeration, self.saddle, 1, first_fence)

        self.assertIs(returned, evidence)
        self.assertTrue(chosen.narrowed)
        self.assertEqual(attempted[1], chosen.rung)
        self.assertNotEqual(attempted[0], attempted[1])
        self.assertLess(abs(chosen.rung[1][1] - chosen.rung[0][1]),
                        abs(attempted[0][1][1] - attempted[0][0][1]))

        native = launch._field(self.model).plan
        verdict = native.launch_block(
            [float(x) for point in chosen.corners for x in point],
            *chosen.stable_axis, float(chosen.kappa), float(chosen.cone_bound),
            *chosen.saddle_interval,
        )
        self.assertTrue(verdict["orientation"] and verdict["saddle_inside"] and verdict["cone"])
        self.assertTrue(all(verdict["side"]) and all(verdict["exit"]))
        self.assertGreater(sum(b for _, b in chosen.rung) / 2, chosen.saddle_interval[1])

    def test_accepted_first_fence_prevents_later_launch_retry(self):
        entrance = ({"x": 0, "h": 1}, ())
        later = residual_trace.TraceRefused("later continuation refusal")
        with (
            patch.object(residual_trace, "_fence", return_value=entrance) as first,
            patch.object(residual_trace, "_sign", return_value=1),
            patch.object(residual_trace, "_patch_candidate", side_effect=later),
        ):
            with self.assertRaises(residual_trace.TraceRefused) as caught:
                residual_trace.trace_saddle_connection(
                    self.model, self.enumeration, self.saddle, 1)
        self.assertIs(caught.exception, later)
        first.assert_called_once()

    def test_explicit_rung_refusal_does_not_substitute_a_launch(self):
        rung = ((1, 0), (2, 0))
        refusal = residual_trace.TraceRefused("first fence refusal")
        with patch.object(residual_trace, "_fence", side_effect=refusal) as first:
            with self.assertRaises(residual_trace.TraceRefused) as caught:
                residual_trace.trace_connection(self.model, self.enumeration, rung, 1)
        self.assertIs(caught.exception, refusal)
        first.assert_called_once()
        self.assertEqual(first.call_args.args[2], rung)

    def test_launch_retry_refuses_a_different_original_rung(self):
        first = Mock(return_value=True)
        with self.assertRaisesRegex(launch.LaunchRefused, "differs from the supplied rung"):
            launch.first_fence_with_launch_retry(
                self.model, self.enumeration, self.saddle, 1, first,
                expected_rung=((0, 0), (0, 1)))
        first.assert_not_called()

    def test_hybrid_first_shares_the_deadline_and_exact_original_rung(self):
        rung = (("1/8", "1/3"), ("1/4", "1/3"))
        exact = tuple(tuple(map(Fraction, point)) for point in rung)
        hybrid_result = object()
        fallback_result = object()
        shared_tree = object()
        clock = 10.

        def hybrid_refuses(deadline):
            nonlocal clock
            self.assertEqual(deadline, 12.)
            clock = 10.75
            return None

        with (patch.object(close_trace, "perf_counter", side_effect=lambda: clock),
              patch.object(close_trace, "trace_with_fallback",
                           return_value=fallback_result) as fallback):
            def run(hybrid, **options):
                return close_trace.trace_hybrid_first(
                    self.model, self.enumeration, self.saddle, 1, rung, hybrid,
                    tree=shared_tree, **options)

            hybrid = Mock(return_value=hybrid_result)
            self.assertIs(run(hybrid), hybrid_result)
            hybrid.assert_called_once_with(12.)
            fallback.assert_not_called()

            self.assertIs(run(hybrid_refuses), fallback_result)
            fallback.assert_called_once_with(self.model, self.enumeration, self.saddle, 1,
                                             on_fallback=None, deadline=12.,
                                             expected_rung=exact, tree=shared_tree)

            def late_capture(*args, **kwargs):
                nonlocal clock
                clock = 12.
                return fallback_result

            clock = 10.
            fallback.side_effect = late_capture
            with self.assertRaisesRegex(mixed_trace.TraceRefused, "shared continuation deadline"):
                run(hybrid_refuses)

            clock = 10.
            fallback.side_effect = mixed_trace.TraceRefused("mixed entrance refused")
            hybrid.reset_mock()
            self.assertIs(run(hybrid, mixed_first=True, mixed_reserve=.5), hybrid_result)
            hybrid.assert_called_once_with(12.)

    def test_entrance_limits_reset_per_subsegment_and_preserve_total(self):
        budget = close_trace._PhaseBudget(late=False)
        bounds = (0, 1, 0, 1)
        accepted = object()
        check = Mock(return_value=accepted)
        for _ in range(1024):
            self.assertIs(budget.check_box(check, *bounds), accepted)
        with self.assertRaisesRegex(close_trace._WorkLimitReached, "unsplit rung oblique box cap"):
            budget.check_box(check, *bounds)
        self.assertEqual(check.call_count, 1024)

        budget.proposals = 1024
        with self.assertRaisesRegex(close_trace._WorkLimitReached, "unsplit rung proposal cap"):
            budget.check_proposal_limit()
        budget.start_subsegment()
        self.assertEqual(budget.limit, 1280)
        for _ in range(256):
            self.assertIs(budget.check_box(check, *bounds), accepted)
        with self.assertRaisesRegex(close_trace._WorkLimitReached, "subsegment oblique box cap"):
            budget.check_box(check, *bounds)
        self.assertEqual(check.call_count, 1280)

        budget.proposals = 1280
        with self.assertRaisesRegex(close_trace._WorkLimitReached, "subsegment proposal cap"):
            budget.check_proposal_limit()
        budget.proposals = 2600
        budget.start_subsegment()
        self.assertEqual(budget.limit, 2637)
        self.assertIs(budget.check_box(check, *bounds), accepted)

    def test_late_limits_start_a_fresh_axis_allowance_after_oblique_entrance(self):
        budget = close_trace._PhaseBudget(late=True)
        self.assertEqual(budget.limit, 128)
        self.assertEqual(budget.boxes_remaining, 128)
        budget.proposals = 128
        with self.assertRaisesRegex(close_trace._WorkLimitReached, "narrow oblique entrance proposal cap"):
            budget.start_whole_axis()

        budget = close_trace._PhaseBudget(late=True)
        budget.proposals = 83
        budget.start_whole_axis()
        self.assertEqual(budget.limit, 2387)
        budget.proposals = 2387
        with self.assertRaisesRegex(close_trace._WorkLimitReached, "narrow whole-axis proposal cap"):
            budget.check_proposal_limit()
        budget.proposals = 3400
        budget.start_subsegment()
        self.assertEqual(budget.limit, 3500)
        self.assertEqual(budget.boxes_remaining, 256)

    def test_close_pass_keeps_the_selected_launch_and_checks_every_subsegment(self):
        family = SimpleNamespace(base_case="quadratic-stiff")
        cases = ((Fraction(9347, 10000), 1., True),
                 (Fraction(9349, 10000), -.05824698004469786, False))
        for scale, destination, partitioned in cases:
            with self.subTest(scale=scale):
                m = wall_shoot.rational_rheostat_model(family, scale)
                enumeration = sturm.enumerate_critical_points(m)
                saddle = enumeration.saddles[0]
                field = mixed_trace._Field(m)
                checks = mixed_trace._Checks(m, enumeration)
                budget = mixed_trace._Budget(10, 3500)
                expected, _ = launch.first_fence_with_launch_retry(
                    m, enumeration, saddle, 1,
                    lambda rung: mixed_trace._axis_step(rung, None, field, checks, budget))

                original, _ = launch.first_fence_with_launch_retry(
                    m, enumeration, saddle, 1, lambda rung: True)
                with self.assertRaisesRegex(mixed_trace.TraceRefused, "reached different minima"):
                    close_trace.trace(m, enumeration, saddle, 1, seconds=10, proposals=512,
                                      launch_witness=original)

                connection = close_trace.trace(m, enumeration, saddle, 1, seconds=10)
                self.assertEqual(connection.launch, expected)
                self.assertTrue(connection.launch.narrowed)
                self.assertEqual(isinstance(connection, close_trace.PartitionedConnection), partitioned)
                captured = close_trace.replay(m, enumeration, saddle, 1, connection)
                self.assertAlmostEqual(captured.b, destination, places=12)

                if partitioned:
                    missing_tail = replace(connection, tails=connection.tails[:-1])
                    with self.assertRaisesRegex(mixed_trace.TraceRefused, "whole split rung"):
                        close_trace.replay(m, enumeration, saddle, 1, missing_tail)
