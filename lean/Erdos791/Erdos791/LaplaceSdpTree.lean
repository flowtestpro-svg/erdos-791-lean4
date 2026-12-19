/-
  Erdős Problem #791 — Complete Phase-Cone Partition Tree & Large-n Theorem
  =========================================================================

  This module assembles all 748 certified phase-cone partition leaves from
  `Erdos791.CertLeaves.Chunk00` .. `Erdos791.CertLeaves.Chunk29` into the
  inductive Pythagorean partition tree `masterTree`, verifies complete root-to-leaf
  coverage of `(ℚ(i))^{72}` via `masterTree_shape` and `masterTree_valid`, and
  establishes the master finite-`n` Laplace-Fourier-SDP bound for nonnegative
  additive 2-bases (`basis_laplace_sdp_large_n`).

  ------------------------------------------------------------------------
  Attribution & License Notice for Adapted Algebraic / Fejér-Riesz SOS Primitives:

  Portions of the certificate verification data structures and Fejér-Riesz-Lukács
  arc SOS schemas are adapted and generalized from the open-source Lean 4
  formalization by Micael Zaretsky under the MIT License:

  MIT License

  Copyright (c) 2026 Micael Zaretsky

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the "Software"), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.
  ------------------------------------------------------------------------
-/

import Erdos791.Basic
import Erdos791.LaplaceSdpCore
import Erdos791.CertLeaves.Chunk00
import Erdos791.CertLeaves.Chunk01
import Erdos791.CertLeaves.Chunk02
import Erdos791.CertLeaves.Chunk03
import Erdos791.CertLeaves.Chunk04
import Erdos791.CertLeaves.Chunk05
import Erdos791.CertLeaves.Chunk06
import Erdos791.CertLeaves.Chunk07
import Erdos791.CertLeaves.Chunk08
import Erdos791.CertLeaves.Chunk09
import Erdos791.CertLeaves.Chunk10
import Erdos791.CertLeaves.Chunk11
import Erdos791.CertLeaves.Chunk12
import Erdos791.CertLeaves.Chunk13
import Erdos791.CertLeaves.Chunk14
import Erdos791.CertLeaves.Chunk15
import Erdos791.CertLeaves.Chunk16
import Erdos791.CertLeaves.Chunk17
import Erdos791.CertLeaves.Chunk18
import Erdos791.CertLeaves.Chunk19
import Erdos791.CertLeaves.Chunk20
import Erdos791.CertLeaves.Chunk21
import Erdos791.CertLeaves.Chunk22
import Erdos791.CertLeaves.Chunk23
import Erdos791.CertLeaves.Chunk24
import Erdos791.CertLeaves.Chunk25
import Erdos791.CertLeaves.Chunk26
import Erdos791.CertLeaves.Chunk27
import Erdos791.CertLeaves.Chunk28
import Erdos791.CertLeaves.Chunk29

namespace Erdos791.LaplaceSdp

/-- Large-`n` asymptotic threshold `N_0 = 10,000,000` for the Laplace-Fourier-SDP regime. -/
abbrev N0_cutoff : ℕ := 10000000

/-- Rational denominator `1,000,000` of the certified upper bound constant `c_new = 422,777 / 1,000,000`. -/
abbrev DEN_new : ℕ := 1000000

/-- Rational numerator `422,777` of the certified upper bound constant `c_new = 422,777 / 1,000,000`. -/
abbrev NUM_new : ℕ := 422777

/-- Scaled linear finite-`n` coefficient `DEN_new * d_large = 1,000,000 * (489 / 50) = 9,780,000`. -/
abbrev D_large_scaled : ℕ := 9780000

/-- Complete 748-leaf Pythagorean phase-cone partition tree over horizon `R = 72`. -/
def masterTree : ConeTree :=
  ConeTree.split4 4
    (
      ConeTree.bisect 4 21 20 29
        (
          ConeTree.leaf leaf_0_cones
        )
        (
          ConeTree.bisect 4 5 12 13
            (
              ConeTree.split4Rot 11
                (
                  ConeTree.bisect 11 0 1 1
                    (
                      ConeTree.split4 17
                        (
                          ConeTree.leaf leaf_1_cones
                        )
                        (
                          ConeTree.leaf leaf_2_cones
                        )
                        (
                          ConeTree.leaf leaf_3_cones
                        )
                        (
                          ConeTree.leaf leaf_4_cones
                        )
                    )
                    (
                      ConeTree.leaf leaf_5_cones
                    )
                )
                (
                  ConeTree.leaf leaf_6_cones
                )
                (
                  ConeTree.leaf leaf_7_cones
                )
                (
                  ConeTree.leaf leaf_8_cones
                )
            )
            (
              ConeTree.split4 11
                (
                  ConeTree.bisect 11 21 20 29
                    (
                      ConeTree.leaf leaf_9_cones
                    )
                    (
                      ConeTree.bisect 4 20 99 101
                        (
                          ConeTree.split4 17
                            (
                              ConeTree.bisect 11 5 12 13
                                (
                                  ConeTree.split4 23
                                    (
                                      ConeTree.bisect 17 21 20 29
                                        (
                                          ConeTree.leaf leaf_10_cones
                                        )
                                        (
                                          ConeTree.bisect 23 21 20 29
                                            (
                                              ConeTree.leaf leaf_11_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_12_cones
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.leaf leaf_13_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_14_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_15_cones
                                    )
                                )
                                (
                                  ConeTree.split4 23
                                    (
                                      ConeTree.bisect 17 21 20 29
                                        (
                                          ConeTree.leaf leaf_16_cones
                                        )
                                        (
                                          ConeTree.split4Rot 29
                                            (
                                              ConeTree.bisect 29 0 1 1
                                                (
                                                  ConeTree.leaf leaf_17_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_18_cones
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_19_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_20_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_21_cones
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.split4Rot 29
                                        (
                                          ConeTree.bisect 23 (-20) 21 29
                                            (
                                              ConeTree.bisect 17 21 20 29
                                                (
                                                  ConeTree.leaf leaf_22_cones
                                                )
                                                (
                                                  ConeTree.bisect 11 20 99 101
                                                    (
                                                      ConeTree.leaf leaf_23_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_24_cones
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_25_cones
                                            )
                                        )
                                        (
                                          ConeTree.bisect 23 (-20) 21 29
                                            (
                                              ConeTree.leaf leaf_26_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_27_cones
                                            )
                                        )
                                        (
                                          ConeTree.leaf leaf_28_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_29_cones
                                        )
                                    )
                                    (
                                      ConeTree.leaf leaf_30_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_31_cones
                                    )
                                )
                            )
                            (
                              ConeTree.bisect 17 (-20) 21 29
                                (
                                  ConeTree.split4Rot 23
                                    (
                                      ConeTree.bisect 11 5 12 13
                                        (
                                          ConeTree.leaf leaf_32_cones
                                        )
                                        (
                                          ConeTree.split4Rot 29
                                            (
                                              ConeTree.bisect 23 0 1 1
                                                (
                                                  ConeTree.leaf leaf_33_cones
                                                )
                                                (
                                                  ConeTree.bisect 11 20 99 101
                                                    (
                                                      ConeTree.leaf leaf_34_cones
                                                    )
                                                    (
                                                      ConeTree.split4 35
                                                        (
                                                          ConeTree.leaf leaf_35_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_36_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_37_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_38_cones
                                                        )
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.bisect 29 (-1) 0 1
                                                (
                                                  ConeTree.bisect 23 0 1 1
                                                    (
                                                      ConeTree.leaf leaf_39_cones
                                                    )
                                                    (
                                                      ConeTree.split4Rot 35
                                                        (
                                                          ConeTree.leaf leaf_40_cones
                                                        )
                                                        (
                                                          ConeTree.bisect 35 (-1) 0 1
                                                            (
                                                              ConeTree.leaf leaf_41_cones
                                                            )
                                                            (
                                                              ConeTree.bisect 17 (-5) 12 13
                                                                (
                                                                  ConeTree.leaf leaf_42_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_43_cones
                                                                )
                                                            )
                                                        )
                                                        (
                                                          ConeTree.bisect 17 (-5) 12 13
                                                            (
                                                              ConeTree.bisect 35 0 (-1) 1
                                                                (
                                                                  ConeTree.leaf leaf_44_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_45_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_46_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_47_cones
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.bisect 17 (-5) 12 13
                                                    (
                                                      ConeTree.split4 35
                                                        (
                                                          ConeTree.leaf leaf_48_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_49_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_50_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_51_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_52_cones
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_53_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_54_cones
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.split4Rot 29
                                        (
                                          ConeTree.leaf leaf_55_cones
                                        )
                                        (
                                          ConeTree.bisect 29 (-1) 0 1
                                            (
                                              ConeTree.bisect 11 5 12 13
                                                (
                                                  ConeTree.leaf leaf_56_cones
                                                )
                                                (
                                                  ConeTree.bisect 17 (-5) 12 13
                                                    (
                                                      ConeTree.split4Rot 36
                                                        (
                                                          ConeTree.leaf leaf_57_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_58_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_59_cones
                                                        )
                                                        (
                                                          ConeTree.bisect 23 (-1) 0 1
                                                            (
                                                              ConeTree.bisect 36 1 0 1
                                                                (
                                                                  ConeTree.leaf leaf_60_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_61_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_62_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.bisect 23 (-1) 0 1
                                                        (
                                                          ConeTree.bisect 23 (-12) 5 13
                                                            (
                                                              ConeTree.leaf leaf_63_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_64_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_65_cones
                                                        )
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.bisect 23 (-1) 0 1
                                                (
                                                  ConeTree.bisect 17 (-5) 12 13
                                                    (
                                                      ConeTree.split4 35
                                                        (
                                                          ConeTree.leaf leaf_66_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_67_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_68_cones
                                                        )
                                                        (
                                                          ConeTree.bisect 29 (-12) (-5) 13
                                                            (
                                                              ConeTree.leaf leaf_69_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_70_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.bisect 29 (-12) (-5) 13
                                                        (
                                                          ConeTree.split4 35
                                                            (
                                                              ConeTree.leaf leaf_71_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_72_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_73_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_74_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_75_cones
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_76_cones
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.bisect 23 (-1) 0 1
                                            (
                                              ConeTree.bisect 29 0 (-1) 1
                                                (
                                                  ConeTree.bisect 23 (-12) 5 13
                                                    (
                                                      ConeTree.leaf leaf_77_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_78_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_79_cones
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_80_cones
                                            )
                                        )
                                        (
                                          ConeTree.leaf leaf_81_cones
                                        )
                                    )
                                    (
                                      ConeTree.leaf leaf_82_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_83_cones
                                    )
                                )
                                (
                                  ConeTree.split4 23
                                    (
                                      ConeTree.leaf leaf_84_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_85_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_86_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_87_cones
                                    )
                                )
                            )
                            (
                              ConeTree.leaf leaf_88_cones
                            )
                            (
                              ConeTree.leaf leaf_89_cones
                            )
                        )
                        (
                          ConeTree.split4 17
                            (
                              ConeTree.split4 23
                                (
                                  ConeTree.bisect 11 5 12 13
                                    (
                                      ConeTree.leaf leaf_90_cones
                                    )
                                    (
                                      ConeTree.split4 30
                                        (
                                          ConeTree.bisect 17 21 20 29
                                            (
                                              ConeTree.leaf leaf_91_cones
                                            )
                                            (
                                              ConeTree.bisect 11 20 99 101
                                                (
                                                  ConeTree.split4Rot 36
                                                    (
                                                      ConeTree.leaf leaf_92_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_93_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_94_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_95_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.split4 36
                                                    (
                                                      ConeTree.leaf leaf_96_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_97_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_98_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_99_cones
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.bisect 17 21 20 29
                                            (
                                              ConeTree.leaf leaf_100_cones
                                            )
                                            (
                                              ConeTree.bisect 4 40 399 401
                                                (
                                                  ConeTree.split4 35
                                                    (
                                                      ConeTree.leaf leaf_101_cones
                                                    )
                                                    (
                                                      ConeTree.bisect 35 (-20) 21 29
                                                        (
                                                          ConeTree.leaf leaf_102_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_103_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_104_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_105_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.split4 36
                                                    (
                                                      ConeTree.leaf leaf_106_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_107_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_108_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_109_cones
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.leaf leaf_110_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_111_cones
                                        )
                                    )
                                )
                                (
                                  ConeTree.bisect 23 (-20) 21 29
                                    (
                                      ConeTree.bisect 11 5 12 13
                                        (
                                          ConeTree.leaf leaf_112_cones
                                        )
                                        (
                                          ConeTree.split4Rot 29
                                            (
                                              ConeTree.split4Rot 35
                                                (
                                                  ConeTree.bisect 29 0 1 1
                                                    (
                                                      ConeTree.bisect 35 0 1 1
                                                        (
                                                          ConeTree.leaf leaf_113_cones
                                                        )
                                                        (
                                                          ConeTree.split4 42
                                                            (
                                                              ConeTree.leaf leaf_114_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_115_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_116_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_117_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.split4 42
                                                        (
                                                          ConeTree.leaf leaf_118_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_119_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_120_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_121_cones
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.bisect 35 (-1) 0 1
                                                    (
                                                      ConeTree.bisect 29 0 1 1
                                                        (
                                                          ConeTree.leaf leaf_122_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_123_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_124_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_125_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_126_cones
                                                )
                                            )
                                            (
                                              ConeTree.split4Rot 35
                                                (
                                                  ConeTree.leaf leaf_127_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_128_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_129_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_130_cones
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_131_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_132_cones
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.split4Rot 29
                                        (
                                          ConeTree.leaf leaf_133_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_134_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_135_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_136_cones
                                        )
                                    )
                                )
                                (
                                  ConeTree.leaf leaf_137_cones
                                )
                                (
                                  ConeTree.leaf leaf_138_cones
                                )
                            )
                            (
                              ConeTree.bisect 17 (-20) 21 29
                                (
                                  ConeTree.split4Rot 23
                                    (
                                      ConeTree.split4Rot 29
                                        (
                                          ConeTree.bisect 23 0 1 1
                                            (
                                              ConeTree.bisect 11 5 12 13
                                                (
                                                  ConeTree.leaf leaf_139_cones
                                                )
                                                (
                                                  ConeTree.split4Rot 35
                                                    (
                                                      ConeTree.bisect 4 40 399 401
                                                        (
                                                          ConeTree.bisect 29 0 1 1
                                                            (
                                                              ConeTree.leaf leaf_140_cones
                                                            )
                                                            (
                                                              ConeTree.split4 41
                                                                (
                                                                  ConeTree.leaf leaf_141_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_142_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_143_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_144_cones
                                                                )
                                                            )
                                                        )
                                                        (
                                                          ConeTree.bisect 29 0 1 1
                                                            (
                                                              ConeTree.leaf leaf_145_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_146_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.split4Rot 41
                                                        (
                                                          ConeTree.leaf leaf_147_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_148_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_149_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_150_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_151_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_152_cones
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.bisect 11 5 12 13
                                                (
                                                  ConeTree.leaf leaf_153_cones
                                                )
                                                (
                                                  ConeTree.split4Rot 35
                                                    (
                                                      ConeTree.bisect 29 0 1 1
                                                        (
                                                          ConeTree.bisect 35 0 1 1
                                                            (
                                                              ConeTree.leaf leaf_154_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_155_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.bisect 4 40 399 401
                                                            (
                                                              ConeTree.split4 42
                                                                (
                                                                  ConeTree.leaf leaf_156_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_157_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_158_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_159_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_160_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.bisect 35 (-1) 0 1
                                                        (
                                                          ConeTree.split4 41
                                                            (
                                                              ConeTree.leaf leaf_161_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_162_cones
                                                            )
                                                            (
                                                              ConeTree.bisect 41 (-21) (-20) 29
                                                                (
                                                                  ConeTree.leaf leaf_163_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_164_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_165_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.split4 31
                                                            (
                                                              ConeTree.leaf leaf_166_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_167_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_168_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_169_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_170_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_171_cones
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.bisect 29 (-1) 0 1
                                            (
                                              ConeTree.bisect 11 5 12 13
                                                (
                                                  ConeTree.leaf leaf_172_cones
                                                )
                                                (
                                                  ConeTree.split4 35
                                                    (
                                                      ConeTree.leaf leaf_173_cones
                                                    )
                                                    (
                                                      ConeTree.bisect 23 0 1 1
                                                        (
                                                          ConeTree.leaf leaf_174_cones
                                                        )
                                                        (
                                                          ConeTree.bisect 35 (-20) 21 29
                                                            (
                                                              ConeTree.leaf leaf_175_cones
                                                            )
                                                            (
                                                              ConeTree.bisect 11 20 99 101
                                                                (
                                                                  ConeTree.leaf leaf_176_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_177_cones
                                                                )
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.bisect 35 (-21) (-20) 29
                                                        (
                                                          ConeTree.bisect 23 0 1 1
                                                            (
                                                              ConeTree.leaf leaf_178_cones
                                                            )
                                                            (
                                                              ConeTree.bisect 17 (-5) 12 13
                                                                (
                                                                  ConeTree.leaf leaf_179_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_180_cones
                                                                )
                                                            )
                                                        )
                                                        (
                                                          ConeTree.bisect 17 (-5) 12 13
                                                            (
                                                              ConeTree.leaf leaf_181_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_182_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_183_cones
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.split4Rot 35
                                                (
                                                  ConeTree.leaf leaf_184_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_185_cones
                                                )
                                                (
                                                  ConeTree.bisect 35 0 (-1) 1
                                                    (
                                                      ConeTree.leaf leaf_186_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_187_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_188_cones
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.leaf leaf_189_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_190_cones
                                        )
                                    )
                                    (
                                      ConeTree.split4 29
                                        (
                                          ConeTree.leaf leaf_191_cones
                                        )
                                        (
                                          ConeTree.bisect 17 (-5) 12 13
                                            (
                                              ConeTree.split4Rot 35
                                                (
                                                  ConeTree.leaf leaf_192_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_193_cones
                                                )
                                                (
                                                  ConeTree.bisect 29 (-20) 21 29
                                                    (
                                                      ConeTree.leaf leaf_194_cones
                                                    )
                                                    (
                                                      ConeTree.bisect 35 0 (-1) 1
                                                        (
                                                          ConeTree.leaf leaf_195_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_196_cones
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_197_cones
                                                )
                                            )
                                            (
                                              ConeTree.split4 35
                                                (
                                                  ConeTree.leaf leaf_198_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_199_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_200_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_201_cones
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.bisect 29 (-21) (-20) 29
                                            (
                                              ConeTree.bisect 23 (-1) 0 1
                                                (
                                                  ConeTree.bisect 17 (-5) 12 13
                                                    (
                                                      ConeTree.split4Rot 35
                                                        (
                                                          ConeTree.leaf leaf_202_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_203_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_204_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_205_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.split4Rot 35
                                                        (
                                                          ConeTree.leaf leaf_206_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_207_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_208_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_209_cones
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_210_cones
                                                )
                                            )
                                            (
                                              ConeTree.split4Rot 25
                                                (
                                                  ConeTree.leaf leaf_211_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_212_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_213_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_214_cones
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.bisect 23 (-1) 0 1
                                            (
                                              ConeTree.leaf leaf_215_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_216_cones
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.leaf leaf_217_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_218_cones
                                    )
                                )
                                (
                                  ConeTree.split4Rot 23
                                    (
                                      ConeTree.leaf leaf_219_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_220_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_221_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_222_cones
                                    )
                                )
                            )
                            (
                              ConeTree.leaf leaf_223_cones
                            )
                            (
                              ConeTree.leaf leaf_224_cones
                            )
                        )
                    )
                )
                (
                  ConeTree.bisect 11 (-20) 21 29
                    (
                      ConeTree.split4 18
                        (
                          ConeTree.bisect 18 21 20 29
                            (
                              ConeTree.bisect 4 20 99 101
                                (
                                  ConeTree.split4Rot 23
                                    (
                                      ConeTree.leaf leaf_225_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_226_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_227_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_228_cones
                                    )
                                )
                                (
                                  ConeTree.bisect 11 (-5) 12 13
                                    (
                                      ConeTree.bisect 4 40 399 401
                                        (
                                          ConeTree.split4Rot 29
                                            (
                                              ConeTree.bisect 29 0 1 1
                                                (
                                                  ConeTree.split4 23
                                                    (
                                                      ConeTree.leaf leaf_229_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_230_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_231_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_232_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.split4Rot 23
                                                    (
                                                      ConeTree.bisect 23 0 1 1
                                                        (
                                                          ConeTree.leaf leaf_233_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_234_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_235_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_236_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_237_cones
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_238_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_239_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_240_cones
                                            )
                                        )
                                        (
                                          ConeTree.split4 23
                                            (
                                              ConeTree.bisect 23 21 20 29
                                                (
                                                  ConeTree.leaf leaf_241_cones
                                                )
                                                (
                                                  ConeTree.split4 29
                                                    (
                                                      ConeTree.leaf leaf_242_cones
                                                    )
                                                    (
                                                      ConeTree.bisect 29 (-20) 21 29
                                                        (
                                                          ConeTree.leaf leaf_243_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_244_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_245_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_246_cones
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_247_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_248_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_249_cones
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.bisect 4 40 399 401
                                        (
                                          ConeTree.bisect 18 12 5 13
                                            (
                                              ConeTree.leaf leaf_250_cones
                                            )
                                            (
                                              ConeTree.split4 23
                                                (
                                                  ConeTree.bisect 23 21 20 29
                                                    (
                                                      ConeTree.leaf leaf_251_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_252_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_253_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_254_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_255_cones
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.bisect 18 12 5 13
                                            (
                                              ConeTree.leaf leaf_256_cones
                                            )
                                            (
                                              ConeTree.split4 29
                                                (
                                                  ConeTree.leaf leaf_257_cones
                                                )
                                                (
                                                  ConeTree.bisect 29 (-20) 21 29
                                                    (
                                                      ConeTree.leaf leaf_258_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_259_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_260_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_261_cones
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                            (
                              ConeTree.bisect 4 20 99 101
                                (
                                  ConeTree.split4Rot 23
                                    (
                                      ConeTree.split4Rot 29
                                        (
                                          ConeTree.leaf leaf_262_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_263_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_264_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_265_cones
                                        )
                                    )
                                    (
                                      ConeTree.leaf leaf_266_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_267_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_268_cones
                                    )
                                )
                                (
                                  ConeTree.split4 24
                                    (
                                      ConeTree.bisect 18 5 12 13
                                        (
                                          ConeTree.bisect 11 (-5) 12 13
                                            (
                                              ConeTree.bisect 4 40 399 401
                                                (
                                                  ConeTree.split4 31
                                                    (
                                                      ConeTree.bisect 24 21 20 29
                                                        (
                                                          ConeTree.leaf leaf_269_cones
                                                        )
                                                        (
                                                          ConeTree.split4 35
                                                            (
                                                              ConeTree.leaf leaf_270_cones
                                                            )
                                                            (
                                                              ConeTree.split4Rot 42
                                                                (
                                                                  ConeTree.leaf leaf_271_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_272_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_273_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_274_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_275_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_276_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.split4Rot 36
                                                        (
                                                          ConeTree.bisect 24 21 20 29
                                                            (
                                                              ConeTree.leaf leaf_277_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_278_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.bisect 24 21 20 29
                                                            (
                                                              ConeTree.leaf leaf_279_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_280_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_281_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_282_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_283_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_284_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.split4 31
                                                    (
                                                      ConeTree.leaf leaf_285_cones
                                                    )
                                                    (
                                                      ConeTree.split4Rot 36
                                                        (
                                                          ConeTree.bisect 24 21 20 29
                                                            (
                                                              ConeTree.leaf leaf_286_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_287_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.bisect 24 21 20 29
                                                            (
                                                              ConeTree.leaf leaf_288_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_289_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_290_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_291_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_292_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_293_cones
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_294_cones
                                            )
                                        )
                                        (
                                          ConeTree.bisect 4 40 399 401
                                            (
                                              ConeTree.bisect 24 21 20 29
                                                (
                                                  ConeTree.leaf leaf_295_cones
                                                )
                                                (
                                                  ConeTree.split4 35
                                                    (
                                                      ConeTree.split4Rot 29
                                                        (
                                                          ConeTree.leaf leaf_296_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_297_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_298_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_299_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.bisect 35 (-20) 21 29
                                                        (
                                                          ConeTree.split4Rot 29
                                                            (
                                                              ConeTree.bisect 29 0 1 1
                                                                (
                                                                  ConeTree.leaf leaf_300_cones
                                                                )
                                                                (
                                                                  ConeTree.split4Rot 41
                                                                    (
                                                                      ConeTree.leaf leaf_301_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_302_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_303_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_304_cones
                                                                    )
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_305_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_306_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_307_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.split4 31
                                                            (
                                                              ConeTree.leaf leaf_308_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_309_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_310_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_311_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.split4Rot 31
                                                        (
                                                          ConeTree.leaf leaf_312_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_313_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_314_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_315_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_316_cones
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.split4 35
                                                (
                                                  ConeTree.split4 29
                                                    (
                                                      ConeTree.leaf leaf_317_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_318_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_319_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_320_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.bisect 24 21 20 29
                                                    (
                                                      ConeTree.leaf leaf_321_cones
                                                    )
                                                    (
                                                      ConeTree.bisect 35 (-20) 21 29
                                                        (
                                                          ConeTree.split4 29
                                                            (
                                                              ConeTree.leaf leaf_322_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_323_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_324_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_325_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.bisect 11 (-5) 12 13
                                                            (
                                                              ConeTree.split4 29
                                                                (
                                                                  ConeTree.leaf leaf_326_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_327_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_328_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_329_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_330_cones
                                                            )
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.split4Rot 31
                                                    (
                                                      ConeTree.leaf leaf_331_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_332_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_333_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_334_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_335_cones
                                                )
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.bisect 18 5 12 13
                                        (
                                          ConeTree.bisect 24 (-20) 21 29
                                            (
                                              ConeTree.bisect 4 40 399 401
                                                (
                                                  ConeTree.split4 36
                                                    (
                                                      ConeTree.split4 30
                                                        (
                                                          ConeTree.leaf leaf_336_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_337_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_338_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_339_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.split4 29
                                                        (
                                                          ConeTree.leaf leaf_340_cones
                                                        )
                                                        (
                                                          ConeTree.bisect 29 (-20) 21 29
                                                            (
                                                              ConeTree.leaf leaf_341_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_342_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_343_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_344_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.bisect 11 (-5) 12 13
                                                        (
                                                          ConeTree.leaf leaf_345_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_346_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.split4 31
                                                        (
                                                          ConeTree.leaf leaf_347_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_348_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_349_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_350_cones
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.split4Rot 36
                                                    (
                                                      ConeTree.split4 30
                                                        (
                                                          ConeTree.leaf leaf_351_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_352_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_353_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_354_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_355_cones
                                                    )
                                                    (
                                                      ConeTree.split4Rot 31
                                                        (
                                                          ConeTree.leaf leaf_356_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_357_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_358_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_359_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.split4 29
                                                        (
                                                          ConeTree.leaf leaf_360_cones
                                                        )
                                                        (
                                                          ConeTree.split4Rot 31
                                                            (
                                                              ConeTree.leaf leaf_361_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_362_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_363_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_364_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_365_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_366_cones
                                                        )
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.split4 30
                                                (
                                                  ConeTree.leaf leaf_367_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_368_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_369_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_370_cones
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.split4 30
                                            (
                                              ConeTree.split4Rot 35
                                                (
                                                  ConeTree.bisect 35 0 1 1
                                                    (
                                                      ConeTree.leaf leaf_371_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_372_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_373_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_374_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_375_cones
                                                )
                                            )
                                            (
                                              ConeTree.split4Rot 36
                                                (
                                                  ConeTree.bisect 4 40 399 401
                                                    (
                                                      ConeTree.leaf leaf_376_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_377_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_378_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_379_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_380_cones
                                                )
                                            )
                                            (
                                              ConeTree.bisect 24 (-20) 21 29
                                                (
                                                  ConeTree.bisect 11 (-5) 12 13
                                                    (
                                                      ConeTree.leaf leaf_381_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_382_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_383_cones
                                                )
                                            )
                                            (
                                              ConeTree.bisect 30 20 (-21) 29
                                                (
                                                  ConeTree.leaf leaf_384_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_385_cones
                                                )
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.leaf leaf_386_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_387_cones
                                    )
                                )
                            )
                        )
                        (
                          ConeTree.bisect 4 20 99 101
                            (
                              ConeTree.bisect 18 (-20) 21 29
                                (
                                  ConeTree.split4 23
                                    (
                                      ConeTree.leaf leaf_388_cones
                                    )
                                    (
                                      ConeTree.bisect 23 (-20) 21 29
                                        (
                                          ConeTree.split4 29
                                            (
                                              ConeTree.leaf leaf_389_cones
                                            )
                                            (
                                              ConeTree.bisect 18 (-5) 12 13
                                                (
                                                  ConeTree.leaf leaf_390_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_391_cones
                                                )
                                            )
                                            (
                                              ConeTree.bisect 29 (-21) (-20) 29
                                                (
                                                  ConeTree.bisect 18 (-5) 12 13
                                                    (
                                                      ConeTree.leaf leaf_392_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_393_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_394_cones
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_395_cones
                                            )
                                        )
                                        (
                                          ConeTree.bisect 18 (-5) 12 13
                                            (
                                              ConeTree.split4Rot 29
                                                (
                                                  ConeTree.leaf leaf_396_cones
                                                )
                                                (
                                                  ConeTree.bisect 29 (-1) 0 1
                                                    (
                                                      ConeTree.bisect 23 (-12) 5 13
                                                        (
                                                          ConeTree.leaf leaf_397_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_398_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.bisect 23 (-12) 5 13
                                                        (
                                                          ConeTree.bisect 29 (-12) (-5) 13
                                                            (
                                                              ConeTree.split4Rot 35
                                                                (
                                                                  ConeTree.leaf leaf_399_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_400_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_401_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_402_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_403_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_404_cones
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.bisect 29 0 (-1) 1
                                                    (
                                                      ConeTree.bisect 23 (-12) 5 13
                                                        (
                                                          ConeTree.leaf leaf_405_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_406_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_407_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_408_cones
                                                )
                                            )
                                            (
                                              ConeTree.bisect 11 (-5) 12 13
                                                (
                                                  ConeTree.split4Rot 29
                                                    (
                                                      ConeTree.leaf leaf_409_cones
                                                    )
                                                    (
                                                      ConeTree.bisect 29 (-1) 0 1
                                                        (
                                                          ConeTree.leaf leaf_410_cones
                                                        )
                                                        (
                                                          ConeTree.bisect 29 (-12) (-5) 13
                                                            (
                                                              ConeTree.bisect 23 (-12) 5 13
                                                                (
                                                                  ConeTree.leaf leaf_411_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_412_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.bisect 23 (-12) 5 13
                                                                (
                                                                  ConeTree.leaf leaf_413_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_414_cones
                                                                )
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.bisect 29 0 (-1) 1
                                                        (
                                                          ConeTree.bisect 29 (-5) (-12) 13
                                                            (
                                                              ConeTree.split4 25
                                                                (
                                                                  ConeTree.leaf leaf_415_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_416_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_417_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_418_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.split4Rot 33
                                                                (
                                                                  ConeTree.leaf leaf_419_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_420_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_421_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_422_cones
                                                                )
                                                            )
                                                        )
                                                        (
                                                          ConeTree.split4 33
                                                            (
                                                              ConeTree.leaf leaf_423_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_424_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_425_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_426_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_427_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_428_cones
                                                )
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.bisect 11 (-5) 12 13
                                        (
                                          ConeTree.bisect 23 (-21) (-20) 29
                                            (
                                              ConeTree.bisect 11 (-20) 99 101
                                                (
                                                  ConeTree.split4Rot 39
                                                    (
                                                      ConeTree.split4Rot 30
                                                        (
                                                          ConeTree.leaf leaf_429_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_430_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_431_cones
                                                        )
                                                        (
                                                          ConeTree.bisect 30 1 0 1
                                                            (
                                                              ConeTree.bisect 39 0 1 1
                                                                (
                                                                  ConeTree.split4 46
                                                                    (
                                                                      ConeTree.leaf leaf_432_cones
                                                                    )
                                                                    (
                                                                      ConeTree.split4Rot 52
                                                                        (
                                                                          ConeTree.leaf leaf_433_cones
                                                                        )
                                                                        (
                                                                          ConeTree.leaf leaf_434_cones
                                                                        )
                                                                        (
                                                                          ConeTree.leaf leaf_435_cones
                                                                        )
                                                                        (
                                                                          ConeTree.leaf leaf_436_cones
                                                                        )
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_437_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_438_cones
                                                                    )
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_439_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_440_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_441_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_442_cones
                                                    )
                                                    (
                                                      ConeTree.split4Rot 30
                                                        (
                                                          ConeTree.leaf leaf_443_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_444_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_445_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_446_cones
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_447_cones
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_448_cones
                                            )
                                        )
                                        (
                                          ConeTree.leaf leaf_449_cones
                                        )
                                    )
                                    (
                                      ConeTree.leaf leaf_450_cones
                                    )
                                )
                                (
                                  ConeTree.split4Rot 23
                                    (
                                      ConeTree.leaf leaf_451_cones
                                    )
                                    (
                                      ConeTree.bisect 23 (-1) 0 1
                                        (
                                          ConeTree.bisect 11 (-5) 12 13
                                            (
                                              ConeTree.bisect 11 (-20) 99 101
                                                (
                                                  ConeTree.split4Rot 39
                                                    (
                                                      ConeTree.split4Rot 33
                                                        (
                                                          ConeTree.bisect 39 0 1 1
                                                            (
                                                              ConeTree.leaf leaf_452_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_453_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_454_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_455_cones
                                                        )
                                                        (
                                                          ConeTree.bisect 39 0 1 1
                                                            (
                                                              ConeTree.leaf leaf_456_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_457_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_458_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_459_cones
                                                    )
                                                    (
                                                      ConeTree.split4Rot 33
                                                        (
                                                          ConeTree.leaf leaf_460_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_461_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_462_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_463_cones
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_464_cones
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_465_cones
                                            )
                                        )
                                        (
                                          ConeTree.bisect 11 (-5) 12 13
                                            (
                                              ConeTree.bisect 11 (-20) 99 101
                                                (
                                                  ConeTree.split4Rot 39
                                                    (
                                                      ConeTree.split4Rot 32
                                                        (
                                                          ConeTree.bisect 39 0 1 1
                                                            (
                                                              ConeTree.bisect 32 0 1 1
                                                                (
                                                                  ConeTree.split4Rot 45
                                                                    (
                                                                      ConeTree.bisect 45 0 1 1
                                                                        (
                                                                          ConeTree.leaf leaf_466_cones
                                                                        )
                                                                        (
                                                                          ConeTree.leaf leaf_467_cones
                                                                        )
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_468_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_469_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_470_cones
                                                                    )
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_471_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_472_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_473_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_474_cones
                                                        )
                                                        (
                                                          ConeTree.bisect 39 0 1 1
                                                            (
                                                              ConeTree.bisect 23 (-12) (-5) 13
                                                                (
                                                                  ConeTree.split4 46
                                                                    (
                                                                      ConeTree.leaf leaf_475_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_476_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_477_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_478_cones
                                                                    )
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_479_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_480_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_481_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_482_cones
                                                    )
                                                    (
                                                      ConeTree.split4Rot 32
                                                        (
                                                          ConeTree.leaf leaf_483_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_484_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_485_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_486_cones
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.bisect 23 (-12) (-5) 13
                                                    (
                                                      ConeTree.bisect 18 (-12) 5 13
                                                        (
                                                          ConeTree.split4Rot 39
                                                            (
                                                              ConeTree.split4Rot 33
                                                                (
                                                                  ConeTree.leaf leaf_487_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_488_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_489_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_490_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_491_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_492_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_493_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_494_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.bisect 18 (-12) 5 13
                                                        (
                                                          ConeTree.leaf leaf_495_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_496_cones
                                                        )
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_497_cones
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.bisect 11 (-5) 12 13
                                        (
                                          ConeTree.bisect 23 0 (-1) 1
                                            (
                                              ConeTree.leaf leaf_498_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_499_cones
                                            )
                                        )
                                        (
                                          ConeTree.leaf leaf_500_cones
                                        )
                                    )
                                    (
                                      ConeTree.leaf leaf_501_cones
                                    )
                                )
                            )
                            (
                              ConeTree.split4 24
                                (
                                  ConeTree.split4 30
                                    (
                                      ConeTree.bisect 24 21 20 29
                                        (
                                          ConeTree.bisect 11 (-5) 12 13
                                            (
                                              ConeTree.leaf leaf_502_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_503_cones
                                            )
                                        )
                                        (
                                          ConeTree.bisect 18 (-20) 21 29
                                            (
                                              ConeTree.bisect 4 40 399 401
                                                (
                                                  ConeTree.leaf leaf_504_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_505_cones
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_506_cones
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.bisect 24 21 20 29
                                        (
                                          ConeTree.leaf leaf_507_cones
                                        )
                                        (
                                          ConeTree.split4Rot 36
                                            (
                                              ConeTree.leaf leaf_508_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_509_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_510_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_511_cones
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.leaf leaf_512_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_513_cones
                                    )
                                )
                                (
                                  ConeTree.bisect 18 (-20) 21 29
                                    (
                                      ConeTree.split4Rot 30
                                        (
                                          ConeTree.split4Rot 36
                                            (
                                              ConeTree.leaf leaf_514_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_515_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_516_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_517_cones
                                            )
                                        )
                                        (
                                          ConeTree.split4Rot 35
                                            (
                                              ConeTree.leaf leaf_518_cones
                                            )
                                            (
                                              ConeTree.bisect 35 (-1) 0 1
                                                (
                                                  ConeTree.leaf leaf_519_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_520_cones
                                                )
                                            )
                                            (
                                              ConeTree.bisect 24 (-20) 21 29
                                                (
                                                  ConeTree.leaf leaf_521_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_522_cones
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_523_cones
                                            )
                                        )
                                        (
                                          ConeTree.bisect 30 0 (-1) 1
                                            (
                                              ConeTree.bisect 18 (-5) 12 13
                                                (
                                                  ConeTree.bisect 24 (-20) 21 29
                                                    (
                                                      ConeTree.leaf leaf_524_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_525_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.bisect 24 (-20) 21 29
                                                    (
                                                      ConeTree.leaf leaf_526_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_527_cones
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.split4 34
                                                (
                                                  ConeTree.leaf leaf_528_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_529_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_530_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_531_cones
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.bisect 30 1 0 1
                                            (
                                              ConeTree.leaf leaf_532_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_533_cones
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.leaf leaf_534_cones
                                    )
                                )
                                (
                                  ConeTree.bisect 18 (-20) 21 29
                                    (
                                      ConeTree.split4 29
                                        (
                                          ConeTree.leaf leaf_535_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_536_cones
                                        )
                                        (
                                          ConeTree.bisect 24 (-21) (-20) 29
                                            (
                                              ConeTree.bisect 29 (-21) (-20) 29
                                                (
                                                  ConeTree.leaf leaf_537_cones
                                                )
                                                (
                                                  ConeTree.bisect 11 (-5) 12 13
                                                    (
                                                      ConeTree.leaf leaf_538_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_539_cones
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_540_cones
                                            )
                                        )
                                        (
                                          ConeTree.bisect 24 (-21) (-20) 29
                                            (
                                              ConeTree.bisect 11 (-5) 12 13
                                                (
                                                  ConeTree.leaf leaf_541_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_542_cones
                                                )
                                            )
                                            (
                                              ConeTree.bisect 11 (-5) 12 13
                                                (
                                                  ConeTree.bisect 29 20 (-21) 29
                                                    (
                                                      ConeTree.leaf leaf_543_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_544_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_545_cones
                                                )
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.bisect 11 (-5) 12 13
                                        (
                                          ConeTree.bisect 24 (-21) (-20) 29
                                            (
                                              ConeTree.split4 30
                                                (
                                                  ConeTree.leaf leaf_546_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_547_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_548_cones
                                                )
                                                (
                                                  ConeTree.bisect 30 20 (-21) 29
                                                    (
                                                      ConeTree.leaf leaf_549_cones
                                                    )
                                                    (
                                                      ConeTree.bisect 11 (-20) 99 101
                                                        (
                                                          ConeTree.leaf leaf_550_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_551_cones
                                                        )
                                                    )
                                                )
                                            )
                                            (
                                              ConeTree.bisect 24 (-5) (-12) 13
                                                (
                                                  ConeTree.bisect 11 (-20) 99 101
                                                    (
                                                      ConeTree.split4 30
                                                        (
                                                          ConeTree.leaf leaf_552_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_553_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_554_cones
                                                        )
                                                        (
                                                          ConeTree.bisect 30 20 (-21) 29
                                                            (
                                                              ConeTree.leaf leaf_555_cones
                                                            )
                                                            (
                                                              ConeTree.bisect 18 (-12) 5 13
                                                                (
                                                                  ConeTree.bisect 30 12 (-5) 13
                                                                    (
                                                                      ConeTree.leaf leaf_556_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_557_cones
                                                                    )
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_558_cones
                                                                )
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.split4Rot 28
                                                        (
                                                          ConeTree.leaf leaf_559_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_560_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_561_cones
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_562_cones
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.split4Rot 28
                                                    (
                                                      ConeTree.leaf leaf_563_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_564_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_565_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_566_cones
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.leaf leaf_567_cones
                                        )
                                    )
                                )
                                (
                                  ConeTree.bisect 24 20 (-21) 29
                                    (
                                      ConeTree.bisect 11 (-5) 12 13
                                        (
                                          ConeTree.bisect 18 (-20) 21 29
                                            (
                                              ConeTree.leaf leaf_568_cones
                                            )
                                            (
                                              ConeTree.split4 28
                                                (
                                                  ConeTree.leaf leaf_569_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_570_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_571_cones
                                                )
                                                (
                                                  ConeTree.bisect 24 5 (-12) 13
                                                    (
                                                      ConeTree.leaf leaf_572_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_573_cones
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.split4 28
                                            (
                                              ConeTree.leaf leaf_574_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_575_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_576_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_577_cones
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.bisect 11 (-5) 12 13
                                        (
                                          ConeTree.split4Rot 28
                                            (
                                              ConeTree.leaf leaf_578_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_579_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_580_cones
                                            )
                                            (
                                              ConeTree.bisect 24 12 (-5) 13
                                                (
                                                  ConeTree.bisect 28 1 0 1
                                                    (
                                                      ConeTree.leaf leaf_581_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_582_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.bisect 18 (-20) 21 29
                                                    (
                                                      ConeTree.leaf leaf_583_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_584_cones
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.split4Rot 28
                                            (
                                              ConeTree.leaf leaf_585_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_586_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_587_cones
                                            )
                                            (
                                              ConeTree.bisect 24 12 (-5) 13
                                                (
                                                  ConeTree.leaf leaf_588_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_589_cones
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                        (
                          ConeTree.bisect 4 20 99 101
                            (
                              ConeTree.bisect 11 (-5) 12 13
                                (
                                  ConeTree.split4 24
                                    (
                                      ConeTree.leaf leaf_590_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_591_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_592_cones
                                    )
                                    (
                                      ConeTree.bisect 24 20 (-21) 29
                                        (
                                          ConeTree.leaf leaf_593_cones
                                        )
                                        (
                                          ConeTree.bisect 18 (-21) (-20) 29
                                            (
                                              ConeTree.leaf leaf_594_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_595_cones
                                            )
                                        )
                                    )
                                )
                                (
                                  ConeTree.bisect 18 (-21) (-20) 29
                                    (
                                      ConeTree.leaf leaf_596_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_597_cones
                                    )
                                )
                            )
                            (
                              ConeTree.bisect 11 (-5) 12 13
                                (
                                  ConeTree.split4 23
                                    (
                                      ConeTree.leaf leaf_598_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_599_cones
                                    )
                                    (
                                      ConeTree.split4 27
                                        (
                                          ConeTree.leaf leaf_600_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_601_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_602_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_603_cones
                                        )
                                    )
                                    (
                                      ConeTree.bisect 18 (-21) (-20) 29
                                        (
                                          ConeTree.bisect 23 20 (-21) 29
                                            (
                                              ConeTree.leaf leaf_604_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_605_cones
                                            )
                                        )
                                        (
                                          ConeTree.leaf leaf_606_cones
                                        )
                                    )
                                )
                                (
                                  ConeTree.split4 22
                                    (
                                      ConeTree.leaf leaf_607_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_608_cones
                                    )
                                    (
                                      ConeTree.bisect 18 (-21) (-20) 29
                                        (
                                          ConeTree.bisect 22 (-21) (-20) 29
                                            (
                                              ConeTree.leaf leaf_609_cones
                                            )
                                            (
                                              ConeTree.bisect 22 (-5) (-12) 13
                                                (
                                                  ConeTree.split4 27
                                                    (
                                                      ConeTree.leaf leaf_610_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_611_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_612_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_613_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.bisect 11 (-60) 91 109
                                                    (
                                                      ConeTree.leaf leaf_614_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_615_cones
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          ConeTree.bisect 22 (-21) (-20) 29
                                            (
                                              ConeTree.leaf leaf_616_cones
                                            )
                                            (
                                              ConeTree.bisect 4 40 399 401
                                                (
                                                  ConeTree.bisect 18 (-5) (-12) 13
                                                    (
                                                      ConeTree.bisect 11 (-60) 91 109
                                                        (
                                                          ConeTree.bisect 18 (-104) (-153) 185
                                                            (
                                                              ConeTree.split4 32
                                                                (
                                                                  ConeTree.bisect 32 21 20 29
                                                                    (
                                                                      ConeTree.leaf leaf_617_cones
                                                                    )
                                                                    (
                                                                      ConeTree.split4 39
                                                                        (
                                                                          ConeTree.leaf leaf_618_cones
                                                                        )
                                                                        (
                                                                          ConeTree.bisect 39 (-20) 21 29
                                                                            (
                                                                              ConeTree.bisect 4 108 725 733
                                                                                (
                                                                                  ConeTree.leaf leaf_619_cones
                                                                                )
                                                                                (
                                                                                  ConeTree.leaf leaf_620_cones
                                                                                )
                                                                            )
                                                                            (
                                                                              ConeTree.leaf leaf_621_cones
                                                                            )
                                                                        )
                                                                        (
                                                                          ConeTree.leaf leaf_622_cones
                                                                        )
                                                                        (
                                                                          ConeTree.leaf leaf_623_cones
                                                                        )
                                                                    )
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_624_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_625_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_626_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.bisect 22 (-5) (-12) 13
                                                                (
                                                                  ConeTree.leaf leaf_627_cones
                                                                )
                                                                (
                                                                  ConeTree.split4 33
                                                                    (
                                                                      ConeTree.bisect 33 21 20 29
                                                                        (
                                                                          ConeTree.leaf leaf_628_cones
                                                                        )
                                                                        (
                                                                          ConeTree.split4Rot 39
                                                                            (
                                                                              ConeTree.leaf leaf_629_cones
                                                                            )
                                                                            (
                                                                              ConeTree.leaf leaf_630_cones
                                                                            )
                                                                            (
                                                                              ConeTree.leaf leaf_631_cones
                                                                            )
                                                                            (
                                                                              ConeTree.leaf leaf_632_cones
                                                                            )
                                                                        )
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_633_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_634_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_635_cones
                                                                    )
                                                                )
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_636_cones
                                                        )
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_637_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_638_cones
                                                )
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.bisect 18 (-21) (-20) 29
                                        (
                                          ConeTree.bisect 11 (-60) 91 109
                                            (
                                              ConeTree.bisect 4 40 399 401
                                                (
                                                  ConeTree.leaf leaf_639_cones
                                                )
                                                (
                                                  ConeTree.leaf leaf_640_cones
                                                )
                                            )
                                            (
                                              ConeTree.leaf leaf_641_cones
                                            )
                                        )
                                        (
                                          ConeTree.bisect 18 (-5) (-12) 13
                                            (
                                              ConeTree.bisect 4 40 399 401
                                                (
                                                  ConeTree.bisect 11 (-60) 91 109
                                                    (
                                                      ConeTree.bisect 18 (-104) (-153) 185
                                                        (
                                                          ConeTree.bisect 4 108 725 733
                                                            (
                                                              ConeTree.split4Rot 34
                                                                (
                                                                  ConeTree.bisect 34 0 1 1
                                                                    (
                                                                      ConeTree.leaf leaf_642_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_643_cones
                                                                    )
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_644_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_645_cones
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_646_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_647_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.bisect 4 108 725 733
                                                            (
                                                              ConeTree.bisect 22 20 (-21) 29
                                                                (
                                                                  ConeTree.split4Rot 33
                                                                    (
                                                                      ConeTree.bisect 33 0 1 1
                                                                        (
                                                                          ConeTree.split4 39
                                                                            (
                                                                              ConeTree.leaf leaf_648_cones
                                                                            )
                                                                            (
                                                                              ConeTree.bisect 39 (-20) 21 29
                                                                                (
                                                                                  ConeTree.leaf leaf_649_cones
                                                                                )
                                                                                (
                                                                                  ConeTree.leaf leaf_650_cones
                                                                                )
                                                                            )
                                                                            (
                                                                              ConeTree.leaf leaf_651_cones
                                                                            )
                                                                            (
                                                                              ConeTree.leaf leaf_652_cones
                                                                            )
                                                                        )
                                                                        (
                                                                          ConeTree.leaf leaf_653_cones
                                                                        )
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_654_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_655_cones
                                                                    )
                                                                    (
                                                                      ConeTree.leaf leaf_656_cones
                                                                    )
                                                                )
                                                                (
                                                                  ConeTree.leaf leaf_657_cones
                                                                )
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_658_cones
                                                            )
                                                        )
                                                    )
                                                    (
                                                      ConeTree.bisect 22 20 (-21) 29
                                                        (
                                                          ConeTree.bisect 18 (-104) (-153) 185
                                                            (
                                                              ConeTree.leaf leaf_659_cones
                                                            )
                                                            (
                                                              ConeTree.leaf leaf_660_cones
                                                            )
                                                        )
                                                        (
                                                          ConeTree.leaf leaf_661_cones
                                                        )
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_662_cones
                                                )
                                            )
                                            (
                                              ConeTree.bisect 4 40 399 401
                                                (
                                                  ConeTree.bisect 11 (-60) 91 109
                                                    (
                                                      ConeTree.leaf leaf_663_cones
                                                    )
                                                    (
                                                      ConeTree.leaf leaf_664_cones
                                                    )
                                                )
                                                (
                                                  ConeTree.leaf leaf_665_cones
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                        (
                          ConeTree.bisect 18 20 (-21) 29
                            (
                              ConeTree.split4Rot 21
                                (
                                  ConeTree.leaf leaf_666_cones
                                )
                                (
                                  ConeTree.leaf leaf_667_cones
                                )
                                (
                                  ConeTree.bisect 4 20 99 101
                                    (
                                      ConeTree.leaf leaf_668_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_669_cones
                                    )
                                )
                                (
                                  ConeTree.leaf leaf_670_cones
                                )
                            )
                            (
                              ConeTree.bisect 4 20 99 101
                                (
                                  ConeTree.leaf leaf_671_cones
                                )
                                (
                                  ConeTree.bisect 18 12 (-5) 13
                                    (
                                      ConeTree.split4 23
                                        (
                                          ConeTree.bisect 23 21 20 29
                                            (
                                              ConeTree.leaf leaf_672_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_673_cones
                                            )
                                        )
                                        (
                                          ConeTree.leaf leaf_674_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_675_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_676_cones
                                        )
                                    )
                                    (
                                      ConeTree.split4 23
                                        (
                                          ConeTree.bisect 23 21 20 29
                                            (
                                              ConeTree.leaf leaf_677_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_678_cones
                                            )
                                        )
                                        (
                                          ConeTree.leaf leaf_679_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_680_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_681_cones
                                        )
                                    )
                                )
                            )
                        )
                    )
                    (
                      ConeTree.split4Rot 17
                        (
                          ConeTree.leaf leaf_682_cones
                        )
                        (
                          ConeTree.leaf leaf_683_cones
                        )
                        (
                          ConeTree.bisect 17 0 (-1) 1
                            (
                              ConeTree.bisect 4 20 99 101
                                (
                                  ConeTree.leaf leaf_684_cones
                                )
                                (
                                  ConeTree.leaf leaf_685_cones
                                )
                            )
                            (
                              ConeTree.bisect 11 (-12) 5 13
                                (
                                  ConeTree.leaf leaf_686_cones
                                )
                                (
                                  ConeTree.leaf leaf_687_cones
                                )
                            )
                        )
                        (
                          ConeTree.bisect 17 1 0 1
                            (
                              ConeTree.bisect 11 (-12) 5 13
                                (
                                  ConeTree.leaf leaf_688_cones
                                )
                                (
                                  ConeTree.bisect 17 12 (-5) 13
                                    (
                                      ConeTree.bisect 4 20 99 101
                                        (
                                          ConeTree.leaf leaf_689_cones
                                        )
                                        (
                                          ConeTree.bisect 11 (-99) 20 101
                                            (
                                              ConeTree.leaf leaf_690_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_691_cones
                                            )
                                        )
                                    )
                                    (
                                      ConeTree.bisect 4 20 99 101
                                        (
                                          ConeTree.leaf leaf_692_cones
                                        )
                                        (
                                          ConeTree.bisect 11 (-99) 20 101
                                            (
                                              ConeTree.leaf leaf_693_cones
                                            )
                                            (
                                              ConeTree.leaf leaf_694_cones
                                            )
                                        )
                                    )
                                )
                            )
                            (
                              ConeTree.leaf leaf_695_cones
                            )
                        )
                    )
                )
                (
                  ConeTree.bisect 11 (-21) (-20) 29
                    (
                      ConeTree.split4Rot 19
                        (
                          ConeTree.leaf leaf_696_cones
                        )
                        (
                          ConeTree.leaf leaf_697_cones
                        )
                        (
                          ConeTree.leaf leaf_698_cones
                        )
                        (
                          ConeTree.leaf leaf_699_cones
                        )
                    )
                    (
                      ConeTree.leaf leaf_700_cones
                    )
                )
                (
                  ConeTree.leaf leaf_701_cones
                )
            )
        )
    )
    (
      ConeTree.bisect 4 (-20) 21 29
        (
          ConeTree.bisect 4 (-5) 12 13
            (
              ConeTree.split4 11
                (
                  ConeTree.bisect 11 21 20 29
                    (
                      ConeTree.leaf leaf_702_cones
                    )
                    (
                      ConeTree.split4 17
                        (
                          ConeTree.bisect 11 5 12 13
                            (
                              ConeTree.leaf leaf_703_cones
                            )
                            (
                              ConeTree.split4 23
                                (
                                  ConeTree.leaf leaf_704_cones
                                )
                                (
                                  ConeTree.bisect 23 (-20) 21 29
                                    (
                                      ConeTree.leaf leaf_705_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_706_cones
                                    )
                                )
                                (
                                  ConeTree.leaf leaf_707_cones
                                )
                                (
                                  ConeTree.leaf leaf_708_cones
                                )
                            )
                        )
                        (
                          ConeTree.bisect 17 (-20) 21 29
                            (
                              ConeTree.split4 23
                                (
                                  ConeTree.bisect 11 5 12 13
                                    (
                                      ConeTree.leaf leaf_709_cones
                                    )
                                    (
                                      ConeTree.bisect 23 21 20 29
                                        (
                                          ConeTree.leaf leaf_710_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_711_cones
                                        )
                                    )
                                )
                                (
                                  ConeTree.split4Rot 29
                                    (
                                      ConeTree.leaf leaf_712_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_713_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_714_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_715_cones
                                    )
                                )
                                (
                                  ConeTree.leaf leaf_716_cones
                                )
                                (
                                  ConeTree.leaf leaf_717_cones
                                )
                            )
                            (
                              ConeTree.bisect 11 5 12 13
                                (
                                  ConeTree.bisect 4 (-20) 99 101
                                    (
                                      ConeTree.split4 23
                                        (
                                          ConeTree.leaf leaf_718_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_719_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_720_cones
                                        )
                                        (
                                          ConeTree.leaf leaf_721_cones
                                        )
                                    )
                                    (
                                      ConeTree.leaf leaf_722_cones
                                    )
                                )
                                (
                                  ConeTree.split4Rot 23
                                    (
                                      ConeTree.leaf leaf_723_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_724_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_725_cones
                                    )
                                    (
                                      ConeTree.leaf leaf_726_cones
                                    )
                                )
                            )
                        )
                        (
                          ConeTree.leaf leaf_727_cones
                        )
                        (
                          ConeTree.leaf leaf_728_cones
                        )
                    )
                )
                (
                  ConeTree.bisect 11 (-20) 21 29
                    (
                      ConeTree.split4 17
                        (
                          ConeTree.bisect 17 21 20 29
                            (
                              ConeTree.leaf leaf_729_cones
                            )
                            (
                              ConeTree.leaf leaf_730_cones
                            )
                        )
                        (
                          ConeTree.split4Rot 23
                            (
                              ConeTree.leaf leaf_731_cones
                            )
                            (
                              ConeTree.leaf leaf_732_cones
                            )
                            (
                              ConeTree.leaf leaf_733_cones
                            )
                            (
                              ConeTree.leaf leaf_734_cones
                            )
                        )
                        (
                          ConeTree.leaf leaf_735_cones
                        )
                        (
                          ConeTree.leaf leaf_736_cones
                        )
                    )
                    (
                      ConeTree.split4Rot 16
                        (
                          ConeTree.leaf leaf_737_cones
                        )
                        (
                          ConeTree.leaf leaf_738_cones
                        )
                        (
                          ConeTree.leaf leaf_739_cones
                        )
                        (
                          ConeTree.leaf leaf_740_cones
                        )
                    )
                )
                (
                  ConeTree.bisect 11 (-21) (-20) 29
                    (
                      ConeTree.leaf leaf_741_cones
                    )
                    (
                      ConeTree.leaf leaf_742_cones
                    )
                )
                (
                  ConeTree.leaf leaf_743_cones
                )
            )
            (
              ConeTree.leaf leaf_744_cones
            )
        )
        (
          ConeTree.leaf leaf_745_cones
        )
    )
    (
      ConeTree.leaf leaf_746_cones
    )
    (
      ConeTree.leaf leaf_747_cones
    )

/-- Kernel verification that `masterTree` partitions `(ℚ(i))^{72}` consistently from `[none]^{72}`. -/
theorem masterTree_shape :
    checkTreeShape masterTree (List.replicate R_max_nat none) = true := by
  decide +kernel

/-- Constructive conjunction of all 748 certified leaf proofs across `Chunk00` .. `Chunk29`. -/
theorem masterTree_valid : allLeavesValid masterTree :=
  (And.intro
    (And.intro
      leaf_0_valid
      (And.intro
        (And.intro
          (And.intro
            (And.intro
              leaf_1_valid
              (And.intro
                leaf_2_valid
                (And.intro
                  leaf_3_valid
                  leaf_4_valid)))
            leaf_5_valid)
          (And.intro
            leaf_6_valid
            (And.intro
              leaf_7_valid
              leaf_8_valid)))
        (And.intro
          (And.intro
            leaf_9_valid
            (And.intro
              (And.intro
                (And.intro
                  (And.intro
                    (And.intro
                      leaf_10_valid
                      (And.intro
                        leaf_11_valid
                        leaf_12_valid))
                    (And.intro
                      leaf_13_valid
                      (And.intro
                        leaf_14_valid
                        leaf_15_valid)))
                  (And.intro
                    (And.intro
                      leaf_16_valid
                      (And.intro
                        (And.intro
                          leaf_17_valid
                          leaf_18_valid)
                        (And.intro
                          leaf_19_valid
                          (And.intro
                            leaf_20_valid
                            leaf_21_valid))))
                    (And.intro
                      (And.intro
                        (And.intro
                          (And.intro
                            leaf_22_valid
                            (And.intro
                              leaf_23_valid
                              leaf_24_valid))
                          leaf_25_valid)
                        (And.intro
                          (And.intro
                            leaf_26_valid
                            leaf_27_valid)
                          (And.intro
                            leaf_28_valid
                            leaf_29_valid)))
                      (And.intro
                        leaf_30_valid
                        leaf_31_valid))))
                (And.intro
                  (And.intro
                    (And.intro
                      (And.intro
                        leaf_32_valid
                        (And.intro
                          (And.intro
                            leaf_33_valid
                            (And.intro
                              leaf_34_valid
                              (And.intro
                                leaf_35_valid
                                (And.intro
                                  leaf_36_valid
                                  (And.intro
                                    leaf_37_valid
                                    leaf_38_valid)))))
                          (And.intro
                            (And.intro
                              (And.intro
                                leaf_39_valid
                                (And.intro
                                  leaf_40_valid
                                  (And.intro
                                    (And.intro
                                      leaf_41_valid
                                      (And.intro
                                        leaf_42_valid
                                        leaf_43_valid))
                                    (And.intro
                                      (And.intro
                                        (And.intro
                                          leaf_44_valid
                                          leaf_45_valid)
                                        leaf_46_valid)
                                      leaf_47_valid))))
                              (And.intro
                                (And.intro
                                  leaf_48_valid
                                  (And.intro
                                    leaf_49_valid
                                    (And.intro
                                      leaf_50_valid
                                      leaf_51_valid)))
                                leaf_52_valid))
                            (And.intro
                              leaf_53_valid
                              leaf_54_valid))))
                      (And.intro
                        (And.intro
                          leaf_55_valid
                          (And.intro
                            (And.intro
                              (And.intro
                                leaf_56_valid
                                (And.intro
                                  (And.intro
                                    leaf_57_valid
                                    (And.intro
                                      leaf_58_valid
                                      (And.intro
                                        leaf_59_valid
                                        (And.intro
                                          (And.intro
                                            leaf_60_valid
                                            leaf_61_valid)
                                          leaf_62_valid))))
                                  (And.intro
                                    (And.intro
                                      leaf_63_valid
                                      leaf_64_valid)
                                    leaf_65_valid)))
                              (And.intro
                                (And.intro
                                  (And.intro
                                    leaf_66_valid
                                    (And.intro
                                      leaf_67_valid
                                      (And.intro
                                        leaf_68_valid
                                        (And.intro
                                          leaf_69_valid
                                          leaf_70_valid))))
                                  (And.intro
                                    (And.intro
                                      leaf_71_valid
                                      (And.intro
                                        leaf_72_valid
                                        (And.intro
                                          leaf_73_valid
                                          leaf_74_valid)))
                                    leaf_75_valid))
                                leaf_76_valid))
                            (And.intro
                              (And.intro
                                (And.intro
                                  (And.intro
                                    leaf_77_valid
                                    leaf_78_valid)
                                  leaf_79_valid)
                                leaf_80_valid)
                              leaf_81_valid)))
                        (And.intro
                          leaf_82_valid
                          leaf_83_valid)))
                    (And.intro
                      leaf_84_valid
                      (And.intro
                        leaf_85_valid
                        (And.intro
                          leaf_86_valid
                          leaf_87_valid))))
                  (And.intro
                    leaf_88_valid
                    leaf_89_valid)))
              (And.intro
                (And.intro
                  (And.intro
                    leaf_90_valid
                    (And.intro
                      (And.intro
                        leaf_91_valid
                        (And.intro
                          (And.intro
                            leaf_92_valid
                            (And.intro
                              leaf_93_valid
                              (And.intro
                                leaf_94_valid
                                leaf_95_valid)))
                          (And.intro
                            leaf_96_valid
                            (And.intro
                              leaf_97_valid
                              (And.intro
                                leaf_98_valid
                                leaf_99_valid)))))
                      (And.intro
                        (And.intro
                          leaf_100_valid
                          (And.intro
                            (And.intro
                              leaf_101_valid
                              (And.intro
                                (And.intro
                                  leaf_102_valid
                                  leaf_103_valid)
                                (And.intro
                                  leaf_104_valid
                                  leaf_105_valid)))
                            (And.intro
                              leaf_106_valid
                              (And.intro
                                leaf_107_valid
                                (And.intro
                                  leaf_108_valid
                                  leaf_109_valid)))))
                        (And.intro
                          leaf_110_valid
                          leaf_111_valid))))
                  (And.intro
                    (And.intro
                      (And.intro
                        leaf_112_valid
                        (And.intro
                          (And.intro
                            (And.intro
                              (And.intro
                                leaf_113_valid
                                (And.intro
                                  leaf_114_valid
                                  (And.intro
                                    leaf_115_valid
                                    (And.intro
                                      leaf_116_valid
                                      leaf_117_valid))))
                              (And.intro
                                leaf_118_valid
                                (And.intro
                                  leaf_119_valid
                                  (And.intro
                                    leaf_120_valid
                                    leaf_121_valid))))
                            (And.intro
                              (And.intro
                                (And.intro
                                  leaf_122_valid
                                  leaf_123_valid)
                                leaf_124_valid)
                              (And.intro
                                leaf_125_valid
                                leaf_126_valid)))
                          (And.intro
                            (And.intro
                              leaf_127_valid
                              (And.intro
                                leaf_128_valid
                                (And.intro
                                  leaf_129_valid
                                  leaf_130_valid)))
                            (And.intro
                              leaf_131_valid
                              leaf_132_valid))))
                      (And.intro
                        leaf_133_valid
                        (And.intro
                          leaf_134_valid
                          (And.intro
                            leaf_135_valid
                            leaf_136_valid))))
                    (And.intro
                      leaf_137_valid
                      leaf_138_valid)))
                (And.intro
                  (And.intro
                    (And.intro
                      (And.intro
                        (And.intro
                          (And.intro
                            leaf_139_valid
                            (And.intro
                              (And.intro
                                (And.intro
                                  leaf_140_valid
                                  (And.intro
                                    leaf_141_valid
                                    (And.intro
                                      leaf_142_valid
                                      (And.intro
                                        leaf_143_valid
                                        leaf_144_valid))))
                                (And.intro
                                  leaf_145_valid
                                  leaf_146_valid))
                              (And.intro
                                (And.intro
                                  leaf_147_valid
                                  (And.intro
                                    leaf_148_valid
                                    (And.intro
                                      leaf_149_valid
                                      leaf_150_valid)))
                                (And.intro
                                  leaf_151_valid
                                  leaf_152_valid))))
                          (And.intro
                            leaf_153_valid
                            (And.intro
                              (And.intro
                                (And.intro
                                  leaf_154_valid
                                  leaf_155_valid)
                                (And.intro
                                  (And.intro
                                    leaf_156_valid
                                    (And.intro
                                      leaf_157_valid
                                      (And.intro
                                        leaf_158_valid
                                        leaf_159_valid)))
                                  leaf_160_valid))
                              (And.intro
                                (And.intro
                                  (And.intro
                                    leaf_161_valid
                                    (And.intro
                                      leaf_162_valid
                                      (And.intro
                                        (And.intro
                                          leaf_163_valid
                                          leaf_164_valid)
                                        leaf_165_valid)))
                                  (And.intro
                                    leaf_166_valid
                                    (And.intro
                                      leaf_167_valid
                                      (And.intro
                                        leaf_168_valid
                                        leaf_169_valid))))
                                (And.intro
                                  leaf_170_valid
                                  leaf_171_valid)))))
                        (And.intro
                          (And.intro
                            (And.intro
                              leaf_172_valid
                              (And.intro
                                leaf_173_valid
                                (And.intro
                                  (And.intro
                                    leaf_174_valid
                                    (And.intro
                                      leaf_175_valid
                                      (And.intro
                                        leaf_176_valid
                                        leaf_177_valid)))
                                  (And.intro
                                    (And.intro
                                      (And.intro
                                        leaf_178_valid
                                        (And.intro
                                          leaf_179_valid
                                          leaf_180_valid))
                                      (And.intro
                                        leaf_181_valid
                                        leaf_182_valid))
                                    leaf_183_valid))))
                            (And.intro
                              leaf_184_valid
                              (And.intro
                                leaf_185_valid
                                (And.intro
                                  (And.intro
                                    leaf_186_valid
                                    leaf_187_valid)
                                  leaf_188_valid))))
                          (And.intro
                            leaf_189_valid
                            leaf_190_valid)))
                      (And.intro
                        (And.intro
                          leaf_191_valid
                          (And.intro
                            (And.intro
                              (And.intro
                                leaf_192_valid
                                (And.intro
                                  leaf_193_valid
                                  (And.intro
                                    (And.intro
                                      leaf_194_valid
                                      (And.intro
                                        leaf_195_valid
                                        leaf_196_valid))
                                    leaf_197_valid)))
                              (And.intro
                                leaf_198_valid
                                (And.intro
                                  leaf_199_valid
                                  (And.intro
                                    leaf_200_valid
                                    leaf_201_valid))))
                            (And.intro
                              (And.intro
                                (And.intro
                                  (And.intro
                                    (And.intro
                                      leaf_202_valid
                                      (And.intro
                                        leaf_203_valid
                                        (And.intro
                                          leaf_204_valid
                                          leaf_205_valid)))
                                    (And.intro
                                      leaf_206_valid
                                      (And.intro
                                        leaf_207_valid
                                        (And.intro
                                          leaf_208_valid
                                          leaf_209_valid))))
                                  leaf_210_valid)
                                (And.intro
                                  leaf_211_valid
                                  (And.intro
                                    leaf_212_valid
                                    (And.intro
                                      leaf_213_valid
                                      leaf_214_valid))))
                              (And.intro
                                leaf_215_valid
                                leaf_216_valid))))
                        (And.intro
                          leaf_217_valid
                          leaf_218_valid)))
                    (And.intro
                      leaf_219_valid
                      (And.intro
                        leaf_220_valid
                        (And.intro
                          leaf_221_valid
                          leaf_222_valid))))
                  (And.intro
                    leaf_223_valid
                    leaf_224_valid)))))
          (And.intro
            (And.intro
              (And.intro
                (And.intro
                  (And.intro
                    (And.intro
                      leaf_225_valid
                      (And.intro
                        leaf_226_valid
                        (And.intro
                          leaf_227_valid
                          leaf_228_valid)))
                    (And.intro
                      (And.intro
                        (And.intro
                          (And.intro
                            (And.intro
                              leaf_229_valid
                              (And.intro
                                leaf_230_valid
                                (And.intro
                                  leaf_231_valid
                                  leaf_232_valid)))
                            (And.intro
                              (And.intro
                                leaf_233_valid
                                leaf_234_valid)
                              (And.intro
                                leaf_235_valid
                                (And.intro
                                  leaf_236_valid
                                  leaf_237_valid))))
                          (And.intro
                            leaf_238_valid
                            (And.intro
                              leaf_239_valid
                              leaf_240_valid)))
                        (And.intro
                          (And.intro
                            leaf_241_valid
                            (And.intro
                              leaf_242_valid
                              (And.intro
                                (And.intro
                                  leaf_243_valid
                                  leaf_244_valid)
                                (And.intro
                                  leaf_245_valid
                                  leaf_246_valid))))
                          (And.intro
                            leaf_247_valid
                            (And.intro
                              leaf_248_valid
                              leaf_249_valid))))
                      (And.intro
                        (And.intro
                          leaf_250_valid
                          (And.intro
                            (And.intro
                              leaf_251_valid
                              leaf_252_valid)
                            (And.intro
                              leaf_253_valid
                              (And.intro
                                leaf_254_valid
                                leaf_255_valid))))
                        (And.intro
                          leaf_256_valid
                          (And.intro
                            leaf_257_valid
                            (And.intro
                              (And.intro
                                leaf_258_valid
                                leaf_259_valid)
                              (And.intro
                                leaf_260_valid
                                leaf_261_valid)))))))
                  (And.intro
                    (And.intro
                      (And.intro
                        leaf_262_valid
                        (And.intro
                          leaf_263_valid
                          (And.intro
                            leaf_264_valid
                            leaf_265_valid)))
                      (And.intro
                        leaf_266_valid
                        (And.intro
                          leaf_267_valid
                          leaf_268_valid)))
                    (And.intro
                      (And.intro
                        (And.intro
                          (And.intro
                            (And.intro
                              (And.intro
                                leaf_269_valid
                                (And.intro
                                  leaf_270_valid
                                  (And.intro
                                    (And.intro
                                      leaf_271_valid
                                      (And.intro
                                        leaf_272_valid
                                        (And.intro
                                          leaf_273_valid
                                          leaf_274_valid)))
                                    (And.intro
                                      leaf_275_valid
                                      leaf_276_valid))))
                              (And.intro
                                (And.intro
                                  (And.intro
                                    leaf_277_valid
                                    leaf_278_valid)
                                  (And.intro
                                    (And.intro
                                      leaf_279_valid
                                      leaf_280_valid)
                                    (And.intro
                                      leaf_281_valid
                                      leaf_282_valid)))
                                (And.intro
                                  leaf_283_valid
                                  leaf_284_valid)))
                            (And.intro
                              leaf_285_valid
                              (And.intro
                                (And.intro
                                  (And.intro
                                    leaf_286_valid
                                    leaf_287_valid)
                                  (And.intro
                                    (And.intro
                                      leaf_288_valid
                                      leaf_289_valid)
                                    (And.intro
                                      leaf_290_valid
                                      leaf_291_valid)))
                                (And.intro
                                  leaf_292_valid
                                  leaf_293_valid))))
                          leaf_294_valid)
                        (And.intro
                          (And.intro
                            leaf_295_valid
                            (And.intro
                              (And.intro
                                leaf_296_valid
                                (And.intro
                                  leaf_297_valid
                                  (And.intro
                                    leaf_298_valid
                                    leaf_299_valid)))
                              (And.intro
                                (And.intro
                                  (And.intro
                                    (And.intro
                                      leaf_300_valid
                                      (And.intro
                                        leaf_301_valid
                                        (And.intro
                                          leaf_302_valid
                                          (And.intro
                                            leaf_303_valid
                                            leaf_304_valid))))
                                    (And.intro
                                      leaf_305_valid
                                      (And.intro
                                        leaf_306_valid
                                        leaf_307_valid)))
                                  (And.intro
                                    leaf_308_valid
                                    (And.intro
                                      leaf_309_valid
                                      (And.intro
                                        leaf_310_valid
                                        leaf_311_valid))))
                                (And.intro
                                  (And.intro
                                    leaf_312_valid
                                    (And.intro
                                      leaf_313_valid
                                      (And.intro
                                        leaf_314_valid
                                        leaf_315_valid)))
                                  leaf_316_valid))))
                          (And.intro
                            (And.intro
                              leaf_317_valid
                              (And.intro
                                leaf_318_valid
                                (And.intro
                                  leaf_319_valid
                                  leaf_320_valid)))
                            (And.intro
                              (And.intro
                                leaf_321_valid
                                (And.intro
                                  (And.intro
                                    leaf_322_valid
                                    (And.intro
                                      leaf_323_valid
                                      (And.intro
                                        leaf_324_valid
                                        leaf_325_valid)))
                                  (And.intro
                                    (And.intro
                                      leaf_326_valid
                                      (And.intro
                                        leaf_327_valid
                                        (And.intro
                                          leaf_328_valid
                                          leaf_329_valid)))
                                    leaf_330_valid)))
                              (And.intro
                                (And.intro
                                  leaf_331_valid
                                  (And.intro
                                    leaf_332_valid
                                    (And.intro
                                      leaf_333_valid
                                      leaf_334_valid)))
                                leaf_335_valid)))))
                      (And.intro
                        (And.intro
                          (And.intro
                            (And.intro
                              (And.intro
                                (And.intro
                                  leaf_336_valid
                                  (And.intro
                                    leaf_337_valid
                                    (And.intro
                                      leaf_338_valid
                                      leaf_339_valid)))
                                (And.intro
                                  (And.intro
                                    leaf_340_valid
                                    (And.intro
                                      (And.intro
                                        leaf_341_valid
                                        leaf_342_valid)
                                      (And.intro
                                        leaf_343_valid
                                        leaf_344_valid)))
                                  (And.intro
                                    (And.intro
                                      leaf_345_valid
                                      leaf_346_valid)
                                    (And.intro
                                      leaf_347_valid
                                      (And.intro
                                        leaf_348_valid
                                        (And.intro
                                          leaf_349_valid
                                          leaf_350_valid))))))
                              (And.intro
                                (And.intro
                                  leaf_351_valid
                                  (And.intro
                                    leaf_352_valid
                                    (And.intro
                                      leaf_353_valid
                                      leaf_354_valid)))
                                (And.intro
                                  leaf_355_valid
                                  (And.intro
                                    (And.intro
                                      leaf_356_valid
                                      (And.intro
                                        leaf_357_valid
                                        (And.intro
                                          leaf_358_valid
                                          leaf_359_valid)))
                                    (And.intro
                                      leaf_360_valid
                                      (And.intro
                                        (And.intro
                                          leaf_361_valid
                                          (And.intro
                                            leaf_362_valid
                                            (And.intro
                                              leaf_363_valid
                                              leaf_364_valid)))
                                        (And.intro
                                          leaf_365_valid
                                          leaf_366_valid)))))))
                            (And.intro
                              leaf_367_valid
                              (And.intro
                                leaf_368_valid
                                (And.intro
                                  leaf_369_valid
                                  leaf_370_valid))))
                          (And.intro
                            (And.intro
                              (And.intro
                                leaf_371_valid
                                leaf_372_valid)
                              (And.intro
                                leaf_373_valid
                                (And.intro
                                  leaf_374_valid
                                  leaf_375_valid)))
                            (And.intro
                              (And.intro
                                (And.intro
                                  leaf_376_valid
                                  leaf_377_valid)
                                (And.intro
                                  leaf_378_valid
                                  (And.intro
                                    leaf_379_valid
                                    leaf_380_valid)))
                              (And.intro
                                (And.intro
                                  (And.intro
                                    leaf_381_valid
                                    leaf_382_valid)
                                  leaf_383_valid)
                                (And.intro
                                  leaf_384_valid
                                  leaf_385_valid)))))
                        (And.intro
                          leaf_386_valid
                          leaf_387_valid)))))
                (And.intro
                  (And.intro
                    (And.intro
                      (And.intro
                        leaf_388_valid
                        (And.intro
                          (And.intro
                            (And.intro
                              leaf_389_valid
                              (And.intro
                                (And.intro
                                  leaf_390_valid
                                  leaf_391_valid)
                                (And.intro
                                  (And.intro
                                    (And.intro
                                      leaf_392_valid
                                      leaf_393_valid)
                                    leaf_394_valid)
                                  leaf_395_valid)))
                            (And.intro
                              (And.intro
                                leaf_396_valid
                                (And.intro
                                  (And.intro
                                    (And.intro
                                      leaf_397_valid
                                      leaf_398_valid)
                                    (And.intro
                                      (And.intro
                                        (And.intro
                                          leaf_399_valid
                                          (And.intro
                                            leaf_400_valid
                                            (And.intro
                                              leaf_401_valid
                                              leaf_402_valid)))
                                        leaf_403_valid)
                                      leaf_404_valid))
                                  (And.intro
                                    (And.intro
                                      (And.intro
                                        leaf_405_valid
                                        leaf_406_valid)
                                      leaf_407_valid)
                                    leaf_408_valid)))
                              (And.intro
                                (And.intro
                                  leaf_409_valid
                                  (And.intro
                                    (And.intro
                                      leaf_410_valid
                                      (And.intro
                                        (And.intro
                                          leaf_411_valid
                                          leaf_412_valid)
                                        (And.intro
                                          leaf_413_valid
                                          leaf_414_valid)))
                                    (And.intro
                                      (And.intro
                                        (And.intro
                                          (And.intro
                                            leaf_415_valid
                                            (And.intro
                                              leaf_416_valid
                                              (And.intro
                                                leaf_417_valid
                                                leaf_418_valid)))
                                          (And.intro
                                            leaf_419_valid
                                            (And.intro
                                              leaf_420_valid
                                              (And.intro
                                                leaf_421_valid
                                                leaf_422_valid))))
                                        (And.intro
                                          leaf_423_valid
                                          (And.intro
                                            leaf_424_valid
                                            (And.intro
                                              leaf_425_valid
                                              leaf_426_valid))))
                                      leaf_427_valid)))
                                leaf_428_valid)))
                          (And.intro
                            (And.intro
                              (And.intro
                                (And.intro
                                  (And.intro
                                    (And.intro
                                      leaf_429_valid
                                      (And.intro
                                        leaf_430_valid
                                        (And.intro
                                          leaf_431_valid
                                          (And.intro
                                            (And.intro
                                              (And.intro
                                                leaf_432_valid
                                                (And.intro
                                                  (And.intro
                                                    leaf_433_valid
                                                    (And.intro
                                                      leaf_434_valid
                                                      (And.intro
                                                        leaf_435_valid
                                                        leaf_436_valid)))
                                                  (And.intro
                                                    leaf_437_valid
                                                    leaf_438_valid)))
                                              leaf_439_valid)
                                            leaf_440_valid))))
                                    (And.intro
                                      leaf_441_valid
                                      (And.intro
                                        leaf_442_valid
                                        (And.intro
                                          leaf_443_valid
                                          (And.intro
                                            leaf_444_valid
                                            (And.intro
                                              leaf_445_valid
                                              leaf_446_valid))))))
                                  leaf_447_valid)
                                leaf_448_valid)
                              leaf_449_valid)
                            leaf_450_valid)))
                      (And.intro
                        leaf_451_valid
                        (And.intro
                          (And.intro
                            (And.intro
                              (And.intro
                                (And.intro
                                  (And.intro
                                    (And.intro
                                      leaf_452_valid
                                      leaf_453_valid)
                                    (And.intro
                                      leaf_454_valid
                                      (And.intro
                                        leaf_455_valid
                                        (And.intro
                                          leaf_456_valid
                                          leaf_457_valid))))
                                  (And.intro
                                    leaf_458_valid
                                    (And.intro
                                      leaf_459_valid
                                      (And.intro
                                        leaf_460_valid
                                        (And.intro
                                          leaf_461_valid
                                          (And.intro
                                            leaf_462_valid
                                            leaf_463_valid))))))
                                leaf_464_valid)
                              leaf_465_valid)
                            (And.intro
                              (And.intro
                                (And.intro
                                  (And.intro
                                    (And.intro
                                      (And.intro
                                        (And.intro
                                          (And.intro
                                            leaf_466_valid
                                            leaf_467_valid)
                                          (And.intro
                                            leaf_468_valid
                                            (And.intro
                                              leaf_469_valid
                                              leaf_470_valid)))
                                        leaf_471_valid)
                                      leaf_472_valid)
                                    (And.intro
                                      leaf_473_valid
                                      (And.intro
                                        leaf_474_valid
                                        (And.intro
                                          (And.intro
                                            (And.intro
                                              leaf_475_valid
                                              (And.intro
                                                leaf_476_valid
                                                (And.intro
                                                  leaf_477_valid
                                                  leaf_478_valid)))
                                            leaf_479_valid)
                                          leaf_480_valid))))
                                  (And.intro
                                    leaf_481_valid
                                    (And.intro
                                      leaf_482_valid
                                      (And.intro
                                        leaf_483_valid
                                        (And.intro
                                          leaf_484_valid
                                          (And.intro
                                            leaf_485_valid
                                            leaf_486_valid))))))
                                (And.intro
                                  (And.intro
                                    (And.intro
                                      (And.intro
                                        leaf_487_valid
                                        (And.intro
                                          leaf_488_valid
                                          (And.intro
                                            leaf_489_valid
                                            leaf_490_valid)))
                                      (And.intro
                                        leaf_491_valid
                                        (And.intro
                                          leaf_492_valid
                                          leaf_493_valid)))
                                    leaf_494_valid)
                                  (And.intro
                                    leaf_495_valid
                                    leaf_496_valid)))
                              leaf_497_valid))
                          (And.intro
                            (And.intro
                              (And.intro
                                leaf_498_valid
                                leaf_499_valid)
                              leaf_500_valid)
                            leaf_501_valid))))
                    (And.intro
                      (And.intro
                        (And.intro
                          (And.intro
                            leaf_502_valid
                            leaf_503_valid)
                          (And.intro
                            (And.intro
                              leaf_504_valid
                              leaf_505_valid)
                            leaf_506_valid))
                        (And.intro
                          (And.intro
                            leaf_507_valid
                            (And.intro
                              leaf_508_valid
                              (And.intro
                                leaf_509_valid
                                (And.intro
                                  leaf_510_valid
                                  leaf_511_valid))))
                          (And.intro
                            leaf_512_valid
                            leaf_513_valid)))
                      (And.intro
                        (And.intro
                          (And.intro
                            (And.intro
                              leaf_514_valid
                              (And.intro
                                leaf_515_valid
                                (And.intro
                                  leaf_516_valid
                                  leaf_517_valid)))
                            (And.intro
                              (And.intro
                                leaf_518_valid
                                (And.intro
                                  (And.intro
                                    leaf_519_valid
                                    leaf_520_valid)
                                  (And.intro
                                    (And.intro
                                      leaf_521_valid
                                      leaf_522_valid)
                                    leaf_523_valid)))
                              (And.intro
                                (And.intro
                                  (And.intro
                                    (And.intro
                                      leaf_524_valid
                                      leaf_525_valid)
                                    (And.intro
                                      leaf_526_valid
                                      leaf_527_valid))
                                  (And.intro
                                    leaf_528_valid
                                    (And.intro
                                      leaf_529_valid
                                      (And.intro
                                        leaf_530_valid
                                        leaf_531_valid))))
                                (And.intro
                                  leaf_532_valid
                                  leaf_533_valid))))
                          leaf_534_valid)
                        (And.intro
                          (And.intro
                            (And.intro
                              leaf_535_valid
                              (And.intro
                                leaf_536_valid
                                (And.intro
                                  (And.intro
                                    (And.intro
                                      leaf_537_valid
                                      (And.intro
                                        leaf_538_valid
                                        leaf_539_valid))
                                    leaf_540_valid)
                                  (And.intro
                                    (And.intro
                                      leaf_541_valid
                                      leaf_542_valid)
                                    (And.intro
                                      (And.intro
                                        leaf_543_valid
                                        leaf_544_valid)
                                      leaf_545_valid)))))
                            (And.intro
                              (And.intro
                                (And.intro
                                  leaf_546_valid
                                  (And.intro
                                    leaf_547_valid
                                    (And.intro
                                      leaf_548_valid
                                      (And.intro
                                        leaf_549_valid
                                        (And.intro
                                          leaf_550_valid
                                          leaf_551_valid)))))
                                (And.intro
                                  (And.intro
                                    (And.intro
                                      leaf_552_valid
                                      (And.intro
                                        leaf_553_valid
                                        (And.intro
                                          leaf_554_valid
                                          (And.intro
                                            leaf_555_valid
                                            (And.intro
                                              (And.intro
                                                leaf_556_valid
                                                leaf_557_valid)
                                              leaf_558_valid)))))
                                    (And.intro
                                      leaf_559_valid
                                      (And.intro
                                        leaf_560_valid
                                        (And.intro
                                          leaf_561_valid
                                          leaf_562_valid))))
                                  (And.intro
                                    leaf_563_valid
                                    (And.intro
                                      leaf_564_valid
                                      (And.intro
                                        leaf_565_valid
                                        leaf_566_valid)))))
                              leaf_567_valid))
                          (And.intro
                            (And.intro
                              (And.intro
                                leaf_568_valid
                                (And.intro
                                  leaf_569_valid
                                  (And.intro
                                    leaf_570_valid
                                    (And.intro
                                      leaf_571_valid
                                      (And.intro
                                        leaf_572_valid
                                        leaf_573_valid)))))
                              (And.intro
                                leaf_574_valid
                                (And.intro
                                  leaf_575_valid
                                  (And.intro
                                    leaf_576_valid
                                    leaf_577_valid))))
                            (And.intro
                              (And.intro
                                leaf_578_valid
                                (And.intro
                                  leaf_579_valid
                                  (And.intro
                                    leaf_580_valid
                                    (And.intro
                                      (And.intro
                                        leaf_581_valid
                                        leaf_582_valid)
                                      (And.intro
                                        leaf_583_valid
                                        leaf_584_valid)))))
                              (And.intro
                                leaf_585_valid
                                (And.intro
                                  leaf_586_valid
                                  (And.intro
                                    leaf_587_valid
                                    (And.intro
                                      leaf_588_valid
                                      leaf_589_valid))))))))))
                  (And.intro
                    (And.intro
                      (And.intro
                        (And.intro
                          leaf_590_valid
                          (And.intro
                            leaf_591_valid
                            (And.intro
                              leaf_592_valid
                              (And.intro
                                leaf_593_valid
                                (And.intro
                                  leaf_594_valid
                                  leaf_595_valid)))))
                        (And.intro
                          leaf_596_valid
                          leaf_597_valid))
                      (And.intro
                        (And.intro
                          leaf_598_valid
                          (And.intro
                            leaf_599_valid
                            (And.intro
                              (And.intro
                                leaf_600_valid
                                (And.intro
                                  leaf_601_valid
                                  (And.intro
                                    leaf_602_valid
                                    leaf_603_valid)))
                              (And.intro
                                (And.intro
                                  leaf_604_valid
                                  leaf_605_valid)
                                leaf_606_valid))))
                        (And.intro
                          leaf_607_valid
                          (And.intro
                            leaf_608_valid
                            (And.intro
                              (And.intro
                                (And.intro
                                  leaf_609_valid
                                  (And.intro
                                    (And.intro
                                      leaf_610_valid
                                      (And.intro
                                        leaf_611_valid
                                        (And.intro
                                          leaf_612_valid
                                          leaf_613_valid)))
                                    (And.intro
                                      leaf_614_valid
                                      leaf_615_valid)))
                                (And.intro
                                  leaf_616_valid
                                  (And.intro
                                    (And.intro
                                      (And.intro
                                        (And.intro
                                          (And.intro
                                            (And.intro
                                              leaf_617_valid
                                              (And.intro
                                                leaf_618_valid
                                                (And.intro
                                                  (And.intro
                                                    (And.intro
                                                      leaf_619_valid
                                                      leaf_620_valid)
                                                    leaf_621_valid)
                                                  (And.intro
                                                    leaf_622_valid
                                                    leaf_623_valid))))
                                            (And.intro
                                              leaf_624_valid
                                              (And.intro
                                                leaf_625_valid
                                                leaf_626_valid)))
                                          (And.intro
                                            leaf_627_valid
                                            (And.intro
                                              (And.intro
                                                leaf_628_valid
                                                (And.intro
                                                  leaf_629_valid
                                                  (And.intro
                                                    leaf_630_valid
                                                    (And.intro
                                                      leaf_631_valid
                                                      leaf_632_valid))))
                                              (And.intro
                                                leaf_633_valid
                                                (And.intro
                                                  leaf_634_valid
                                                  leaf_635_valid)))))
                                        leaf_636_valid)
                                      leaf_637_valid)
                                    leaf_638_valid)))
                              (And.intro
                                (And.intro
                                  (And.intro
                                    leaf_639_valid
                                    leaf_640_valid)
                                  leaf_641_valid)
                                (And.intro
                                  (And.intro
                                    (And.intro
                                      (And.intro
                                        (And.intro
                                          (And.intro
                                            (And.intro
                                              leaf_642_valid
                                              leaf_643_valid)
                                            (And.intro
                                              leaf_644_valid
                                              (And.intro
                                                leaf_645_valid
                                                leaf_646_valid)))
                                          leaf_647_valid)
                                        (And.intro
                                          (And.intro
                                            (And.intro
                                              (And.intro
                                                (And.intro
                                                  leaf_648_valid
                                                  (And.intro
                                                    (And.intro
                                                      leaf_649_valid
                                                      leaf_650_valid)
                                                    (And.intro
                                                      leaf_651_valid
                                                      leaf_652_valid)))
                                                leaf_653_valid)
                                              (And.intro
                                                leaf_654_valid
                                                (And.intro
                                                  leaf_655_valid
                                                  leaf_656_valid)))
                                            leaf_657_valid)
                                          leaf_658_valid))
                                      (And.intro
                                        (And.intro
                                          leaf_659_valid
                                          leaf_660_valid)
                                        leaf_661_valid))
                                    leaf_662_valid)
                                  (And.intro
                                    (And.intro
                                      leaf_663_valid
                                      leaf_664_valid)
                                    leaf_665_valid))))))))
                    (And.intro
                      (And.intro
                        leaf_666_valid
                        (And.intro
                          leaf_667_valid
                          (And.intro
                            (And.intro
                              leaf_668_valid
                              leaf_669_valid)
                            leaf_670_valid)))
                      (And.intro
                        leaf_671_valid
                        (And.intro
                          (And.intro
                            (And.intro
                              leaf_672_valid
                              leaf_673_valid)
                            (And.intro
                              leaf_674_valid
                              (And.intro
                                leaf_675_valid
                                leaf_676_valid)))
                          (And.intro
                            (And.intro
                              leaf_677_valid
                              leaf_678_valid)
                            (And.intro
                              leaf_679_valid
                              (And.intro
                                leaf_680_valid
                                leaf_681_valid)))))))))
              (And.intro
                leaf_682_valid
                (And.intro
                  leaf_683_valid
                  (And.intro
                    (And.intro
                      (And.intro
                        leaf_684_valid
                        leaf_685_valid)
                      (And.intro
                        leaf_686_valid
                        leaf_687_valid))
                    (And.intro
                      (And.intro
                        leaf_688_valid
                        (And.intro
                          (And.intro
                            leaf_689_valid
                            (And.intro
                              leaf_690_valid
                              leaf_691_valid))
                          (And.intro
                            leaf_692_valid
                            (And.intro
                              leaf_693_valid
                              leaf_694_valid))))
                      leaf_695_valid)))))
            (And.intro
              (And.intro
                (And.intro
                  leaf_696_valid
                  (And.intro
                    leaf_697_valid
                    (And.intro
                      leaf_698_valid
                      leaf_699_valid)))
                leaf_700_valid)
              leaf_701_valid)))))
    (And.intro
      (And.intro
        (And.intro
          (And.intro
            (And.intro
              leaf_702_valid
              (And.intro
                (And.intro
                  leaf_703_valid
                  (And.intro
                    leaf_704_valid
                    (And.intro
                      (And.intro
                        leaf_705_valid
                        leaf_706_valid)
                      (And.intro
                        leaf_707_valid
                        leaf_708_valid))))
                (And.intro
                  (And.intro
                    (And.intro
                      (And.intro
                        leaf_709_valid
                        (And.intro
                          leaf_710_valid
                          leaf_711_valid))
                      (And.intro
                        (And.intro
                          leaf_712_valid
                          (And.intro
                            leaf_713_valid
                            (And.intro
                              leaf_714_valid
                              leaf_715_valid)))
                        (And.intro
                          leaf_716_valid
                          leaf_717_valid)))
                    (And.intro
                      (And.intro
                        (And.intro
                          leaf_718_valid
                          (And.intro
                            leaf_719_valid
                            (And.intro
                              leaf_720_valid
                              leaf_721_valid)))
                        leaf_722_valid)
                      (And.intro
                        leaf_723_valid
                        (And.intro
                          leaf_724_valid
                          (And.intro
                            leaf_725_valid
                            leaf_726_valid)))))
                  (And.intro
                    leaf_727_valid
                    leaf_728_valid))))
            (And.intro
              (And.intro
                (And.intro
                  (And.intro
                    leaf_729_valid
                    leaf_730_valid)
                  (And.intro
                    (And.intro
                      leaf_731_valid
                      (And.intro
                        leaf_732_valid
                        (And.intro
                          leaf_733_valid
                          leaf_734_valid)))
                    (And.intro
                      leaf_735_valid
                      leaf_736_valid)))
                (And.intro
                  leaf_737_valid
                  (And.intro
                    leaf_738_valid
                    (And.intro
                      leaf_739_valid
                      leaf_740_valid))))
              (And.intro
                (And.intro
                  leaf_741_valid
                  leaf_742_valid)
                leaf_743_valid)))
          leaf_744_valid)
        leaf_745_valid)
      (And.intro
        leaf_746_valid
        leaf_747_valid)))

/-- Master finite-`n` Laplace-Fourier-SDP upper bound for additive 2-bases supported on `{0, ..., n}`:
for every `n ≥ 10,000,000` and every `A : Finset ℕ` satisfying `isAdd2Basis A n`,
`1,000,000 * n ≤ 422,777 * A.card ^ 2 + 9,780,000 * A.card`. -/
theorem basis_laplace_sdp_large_n {A : Finset ℕ} {n : ℕ}
    (hn : N0_cutoff ≤ n) (h : isAdd2Basis A n) :
    DEN_new * n ≤ NUM_new * A.card ^ 2 + D_large_scaled * A.card := by
  let L : List ℕ := A.toList
  have hnd : L.Nodup := A.nodup_toList
  have hlen : L.length = A.card := A.length_toList
  have hcov : ∀ m : ℕ, m ≤ n → ∃ a ∈ L, ∃ b ∈ L, a + b = m := by
    intro m hm
    rcases h.2 m hm with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, A.mem_toList.mpr ha, b, A.mem_toList.mpr hb, hab⟩
  have hlist := erdos791_laplace_sdp_list masterTree masterTree_shape masterTree_valid hn L hnd hcov
  rw [hlen, ← Nat.pow_two] at hlist
  exact hlist

end Erdos791.LaplaceSdp

namespace Erdos791

export LaplaceSdp (N0_cutoff DEN_new NUM_new D_large_scaled basis_laplace_sdp_large_n)

end Erdos791
