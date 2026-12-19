import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209281 : CertTree := (.conflictDup 4 7 8 11)
theorem t209281_ok : checkTreeNode 12 85 16 [1,6,4,0,3,15,5,8,9,12,2] [] [] t209281 = true := by
  decide +kernel
def t209280 : CertTree := (.conflictDup 0 5 7 10)
theorem t209280_ok : checkTreeNode 12 85 16 [1,6,4,15,3,0,5,8,9,12,2] [] [] t209280 = true := by
  decide +kernel
def t209279 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209279_ok : checkTreeNode 12 85 16 [1,6,4,0,3,0,5,8,9,12,2] [15] [] t209279 = true := by
  decide +kernel
def t205240 : CertTree := (.branch false t209279 [(3,t209280),(5,t209281)])
theorem t205240_ok : checkTreeNode 12 85 15 [1,6,4,0,3,0,5,8,9,12,2] [] [] t205240 = true := by
  dsimp only [t205240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209279_ok,t209280_ok,t209281_ok]
  decide +kernel
def t194553 : CertTree := (.advance 9 11 t205240)
theorem t194553_ok : checkTreeNode 12 85 14 [1,6,4,0,3,0,5,8,9,12,2] [] [] t194553 = true := by
  dsimp only [t194553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205240_ok]
  decide +kernel
def t173032 : CertTree := (.conflictDup 6 8 9 11)
theorem t173032_ok : checkTreeNode 12 85 13 [1,6,4,0,3,0,5,9,8,12,2] [] [] t173032 = true := by
  decide +kernel
def t173031 : CertTree := (.conflictDup 5 7 7 9)
theorem t173031_ok : checkTreeNode 12 85 13 [1,6,4,0,3,12,5,9,8,0,2] [] [] t173031 = true := by
  decide +kernel
def t173030 : CertTree := (.conflictDup 1 4 6 9)
theorem t173030_ok : checkTreeNode 12 85 13 [1,6,4,12,3,0,5,9,8,0,2] [] [] t173030 = true := by
  decide +kernel
def t173029 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t173029_ok : checkTreeNode 12 85 13 [1,6,4,0,3,0,5,9,8,0,2] [12] [] t173029 = true := by
  decide +kernel
def t173028 : CertTree := (.advance 6 8 t194553)
theorem t173028_ok : checkTreeNode 12 85 13 [1,6,4,0,3,0,5,8,9,12,2] [] [] t173028 = true := by
  dsimp only [t173028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194553_ok]
  decide +kernel
def t173027 : CertTree := (.conflictDup 5 7 7 9)
theorem t173027_ok : checkTreeNode 12 85 13 [1,6,4,0,3,12,5,8,9,0,2] [] [] t173027 = true := by
  decide +kernel
def t173026 : CertTree := (.conflictDup 1 4 6 9)
theorem t173026_ok : checkTreeNode 12 85 13 [1,6,4,12,3,0,5,8,9,0,2] [] [] t173026 = true := by
  decide +kernel
def t173025 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t173025_ok : checkTreeNode 12 85 13 [1,6,4,0,3,0,5,8,9,0,2] [12] [] t173025 = true := by
  decide +kernel
def t138798 : CertTree := (.dual 6 [(1,p 0x44831458a41842082102)] [])
theorem t138798_ok : checkTreeNode 12 85 12 [1,9,4,0,3,0,7,5,11,6,2] [] [] t138798 = true := by
  decide +kernel
def t138797 : CertTree := (.conflictDup 0 3 4 6)
theorem t138797_ok : checkTreeNode 12 85 12 [1,9,4,0,3,11,7,5,0,6,2] [] [] t138797 = true := by
  decide +kernel
def t138796 : CertTree := (.conflictDup 0 3 3 5)
theorem t138796_ok : checkTreeNode 12 85 12 [1,9,4,11,3,0,7,5,0,6,2] [] [] t138796 = true := by
  decide +kernel
def t138795 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t138795_ok : checkTreeNode 12 85 12 [1,9,4,0,3,0,7,5,0,6,2] [11] [] t138795 = true := by
  decide +kernel
def t138794 : CertTree := (.conflictDup 4 7 8 11)
theorem t138794_ok : checkTreeNode 12 85 12 [1,0,4,0,3,7,9,5,11,6,2] [] [] t138794 = true := by
  decide +kernel
def t138793 : CertTree := (.conflictDup 3 5 6 8)
theorem t138793_ok : checkTreeNode 12 85 12 [1,0,4,11,3,7,9,5,0,6,2] [] [] t138793 = true := by
  decide +kernel
def t138792 : CertTree := (.conflictDup 0 3 5 7)
theorem t138792_ok : checkTreeNode 12 85 12 [1,11,4,0,3,7,9,5,0,6,2] [] [] t138792 = true := by
  decide +kernel
def t138791 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t138791_ok : checkTreeNode 12 85 12 [1,0,4,0,3,7,9,5,0,6,2] [11] [] t138791 = true := by
  decide +kernel
def t138790 : CertTree := (.dual 6 [(1,p 0x44831458a41842082102)] [])
theorem t138790_ok : checkTreeNode 12 85 12 [1,9,4,0,3,0,5,7,11,6,2] [] [] t138790 = true := by
  decide +kernel
def t138789 : CertTree := (.conflictDup 0 3 4 6)
theorem t138789_ok : checkTreeNode 12 85 12 [1,9,4,0,3,11,5,7,0,6,2] [] [] t138789 = true := by
  decide +kernel
def t138788 : CertTree := (.conflictDup 0 3 3 5)
theorem t138788_ok : checkTreeNode 12 85 12 [1,9,4,11,3,0,5,7,0,6,2] [] [] t138788 = true := by
  decide +kernel
def t138787 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t138787_ok : checkTreeNode 12 85 12 [1,9,4,0,3,0,5,7,0,6,2] [11] [] t138787 = true := by
  decide +kernel
def t138786 : CertTree := (.branch false t173029 [(3,t173030),(5,t173031),(9,t173032)])
theorem t138786_ok : checkTreeNode 12 85 12 [1,6,4,0,3,0,5,9,8,0,2] [] [] t138786 = true := by
  dsimp only [t138786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173029_ok,t173030_ok,t173031_ok,t173032_ok]
  decide +kernel
def t138785 : CertTree := (.branch false t173025 [(3,t173026),(5,t173027),(9,t173028)])
theorem t138785_ok : checkTreeNode 12 85 12 [1,6,4,0,3,0,5,8,9,0,2] [] [] t138785 = true := by
  dsimp only [t138785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173025_ok,t173026_ok,t173027_ok,t173028_ok]
  decide +kernel
def t100025 : CertTree := (.branch false t138795 [(3,t138796),(5,t138797),(8,t138798)])
theorem t100025_ok : checkTreeNode 12 85 11 [1,9,4,0,3,0,7,5,0,6,2] [] [] t100025 = true := by
  dsimp only [t100025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138795_ok,t138796_ok,t138797_ok,t138798_ok]
  decide +kernel
def t100024 : CertTree := (.branch false t138791 [(1,t138792),(3,t138793),(8,t138794)])
theorem t100024_ok : checkTreeNode 12 85 11 [1,0,4,0,3,7,9,5,0,6,2] [] [] t100024 = true := by
  dsimp only [t100024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138791_ok,t138792_ok,t138793_ok,t138794_ok]
  decide +kernel
def t100023 : CertTree := (.conflictDup 6 8 8 11)
theorem t100023_ok : checkTreeNode 12 85 11 [1,0,4,0,3,9,5,10,7,6,2] [] [] t100023 = true := by
  decide +kernel
def t100022 : CertTree := (.conflictDup 3 5 8 10)
theorem t100022_ok : checkTreeNode 12 85 11 [1,0,4,10,3,9,5,0,7,6,2] [] [] t100022 = true := by
  decide +kernel
def t100021 : CertTree := (.conflictDup 0 3 8 11)
theorem t100021_ok : checkTreeNode 12 85 11 [1,10,4,0,3,9,5,0,7,6,2] [] [] t100021 = true := by
  decide +kernel
def t100020 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t100020_ok : checkTreeNode 12 85 11 [1,0,4,0,3,9,5,0,7,6,2] [10] [] t100020 = true := by
  decide +kernel
def t100019 : CertTree := (.branch false t138787 [(3,t138788),(5,t138789),(8,t138790)])
theorem t100019_ok : checkTreeNode 12 85 11 [1,9,4,0,3,0,5,7,0,6,2] [] [] t100019 = true := by
  dsimp only [t100019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138787_ok,t138788_ok,t138789_ok,t138790_ok]
  decide +kernel
def t100018 : CertTree := (.advance 0 3 t138786)
theorem t100018_ok : checkTreeNode 12 85 11 [1,6,4,0,3,0,5,9,8,0,2] [] [] t100018 = true := by
  dsimp only [t100018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138786_ok]
  decide +kernel
def t100017 : CertTree := (.advance 0 3 t138785)
theorem t100017_ok : checkTreeNode 12 85 11 [1,6,4,0,3,0,5,8,9,0,2] [] [] t100017 = true := by
  dsimp only [t100017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138785_ok]
  decide +kernel
def t62104 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t62104_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,7,5,9,6,2] [] [] t62104 = true := by
  decide +kernel
def t62103 : CertTree := (.conflictDup 4 6 6 8)
theorem t62103_ok : checkTreeNode 12 85 10 [1,0,4,0,3,9,7,5,0,6,2] [] [] t62103 = true := by
  decide +kernel
def t62102 : CertTree := (.conflictDup 3 5 6 8)
theorem t62102_ok : checkTreeNode 12 85 10 [1,0,4,9,3,0,7,5,0,6,2] [] [] t62102 = true := by
  decide +kernel
def t62101 : CertTree := (.advance 0 2 t100025)
theorem t62101_ok : checkTreeNode 12 85 10 [1,9,4,0,3,0,7,5,0,6,2] [] [] t62101 = true := by
  dsimp only [t62101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100025_ok]
  decide +kernel
def t62100 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62100_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,7,5,0,6,2] [9] [] t62100 = true := by
  decide +kernel
def t62099 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t62099_ok : checkTreeNode 12 85 10 [1,0,4,0,3,7,0,5,9,6,2] [] [] t62099 = true := by
  decide +kernel
def t62098 : CertTree := (.advance 4 6 t100024)
theorem t62098_ok : checkTreeNode 12 85 10 [1,0,4,0,3,7,9,5,0,6,2] [] [] t62098 = true := by
  dsimp only [t62098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100024_ok]
  decide +kernel
def t62097 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t62097_ok : checkTreeNode 12 85 10 [1,0,4,9,3,7,0,5,0,6,2] [] [] t62097 = true := by
  decide +kernel
def t62096 : CertTree := (.conflictDup 0 2 4 6)
theorem t62096_ok : checkTreeNode 12 85 10 [1,9,4,0,3,7,0,5,0,6,2] [] [] t62096 = true := by
  decide +kernel
def t62095 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t62095_ok : checkTreeNode 12 85 10 [1,0,4,0,3,7,0,5,0,6,2] [9] [] t62095 = true := by
  decide +kernel
def t62094 : CertTree := (.conflictDup 0 3 9 11)
theorem t62094_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,0,5,8,9,2] [] [] t62094 = true := by
  decide +kernel
def t62093 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t62093_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,9,5,8,0,2] [] [] t62093 = true := by
  decide +kernel
def t62092 : CertTree := (.dual 9998 [(714,p 0xb96a48b520992730839468c41852082902),(2857,p 0x16a50739c2108),(1429,p 0x39ce)] [])
theorem t62092_ok : checkTreeNode 12 85 10 [1,6,4,0,3,9,0,5,8,0,2] [] [] t62092 = true := by
  decide +kernel
def t62091 : CertTree := (.conflictDup 2 4 7 9)
theorem t62091_ok : checkTreeNode 12 85 10 [1,6,4,9,3,0,0,5,8,0,2] [] [] t62091 = true := by
  decide +kernel
def t62090 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t62090_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,0,5,8,0,2] [9] [] t62090 = true := by
  decide +kernel
def t62089 : CertTree := (.conflictDup 0 3 9 11)
theorem t62089_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,8,5,0,9,2] [] [] t62089 = true := by
  decide +kernel
def t62088 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t62088_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,8,5,9,0,2] [] [] t62088 = true := by
  decide +kernel
def t62087 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t62087_ok : checkTreeNode 12 85 10 [1,6,4,0,3,9,8,5,0,0,2] [] [] t62087 = true := by
  decide +kernel
def t62086 : CertTree := (.conflictDup 2 4 6 8)
theorem t62086_ok : checkTreeNode 12 85 10 [1,6,4,9,3,0,8,5,0,0,2] [] [] t62086 = true := by
  decide +kernel
def t62085 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t62085_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,8,5,0,0,2] [9] [] t62085 = true := by
  decide +kernel
def t62084 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t62084_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,5,9,7,6,2] [] [] t62084 = true := by
  decide +kernel
def t62083 : CertTree := (.branch false t100020 [(1,t100021),(3,t100022),(7,t100023)])
theorem t62083_ok : checkTreeNode 12 85 10 [1,0,4,0,3,9,5,0,7,6,2] [] [] t62083 = true := by
  dsimp only [t62083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100020_ok,t100021_ok,t100022_ok,t100023_ok]
  decide +kernel
def t62082 : CertTree := (.conflictDup 2 4 8 10)
theorem t62082_ok : checkTreeNode 12 85 10 [1,0,4,9,3,0,5,0,7,6,2] [] [] t62082 = true := by
  decide +kernel
def t62081 : CertTree := (.conflictDup 1 3 8 10)
theorem t62081_ok : checkTreeNode 12 85 10 [1,9,4,0,3,0,5,0,7,6,2] [] [] t62081 = true := by
  decide +kernel
def t62080 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62080_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,5,0,7,6,2] [9] [] t62080 = true := by
  decide +kernel
def t62079 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t62079_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,5,7,9,6,2] [] [] t62079 = true := by
  decide +kernel
def t62078 : CertTree := (.conflictDup 4 6 6 8)
theorem t62078_ok : checkTreeNode 12 85 10 [1,0,4,0,3,9,5,7,0,6,2] [] [] t62078 = true := by
  decide +kernel
def t62077 : CertTree := (.conflictDup 3 5 6 8)
theorem t62077_ok : checkTreeNode 12 85 10 [1,0,4,9,3,0,5,7,0,6,2] [] [] t62077 = true := by
  decide +kernel
def t62076 : CertTree := (.advance 0 2 t100019)
theorem t62076_ok : checkTreeNode 12 85 10 [1,9,4,0,3,0,5,7,0,6,2] [] [] t62076 = true := by
  dsimp only [t62076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100019_ok]
  decide +kernel
def t62075 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62075_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,5,7,0,6,2] [9] [] t62075 = true := by
  decide +kernel
def t62074 : CertTree := (.conflictDup 4 7 8 10)
theorem t62074_ok : checkTreeNode 12 85 10 [1,0,4,0,3,7,5,0,9,6,2] [] [] t62074 = true := by
  decide +kernel
def t62073 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2616929120831a3082),(454,p 0x16948910830e1882),(909,p 0x14948910830e1882)] [])
theorem t62073_ok : checkTreeNode 12 85 10 [1,0,4,0,3,7,5,9,0,6,2] [] [] t62073 = true := by
  decide +kernel
def t62072 : CertTree := (.conflictDup 3 5 5 7)
theorem t62072_ok : checkTreeNode 12 85 10 [1,0,4,9,3,7,5,0,0,6,2] [] [] t62072 = true := by
  decide +kernel
def t62071 : CertTree := (.conflictDup 0 2 4 6)
theorem t62071_ok : checkTreeNode 12 85 10 [1,9,4,0,3,7,5,0,0,6,2] [] [] t62071 = true := by
  decide +kernel
def t62070 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t62070_ok : checkTreeNode 12 85 10 [1,0,4,0,3,7,5,0,0,6,2] [9] [] t62070 = true := by
  decide +kernel
def t62069 : CertTree := (.conflictDup 1 3 9 11)
theorem t62069_ok : checkTreeNode 12 85 10 [1,7,4,0,3,0,5,0,6,9,2] [] [] t62069 = true := by
  decide +kernel
def t62068 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t62068_ok : checkTreeNode 12 85 10 [1,7,4,0,3,0,5,9,6,0,2] [] [] t62068 = true := by
  decide +kernel
def t62067 : CertTree := (.conflictDup 0 3 4 6)
theorem t62067_ok : checkTreeNode 12 85 10 [1,7,4,0,3,9,5,0,6,0,2] [] [] t62067 = true := by
  decide +kernel
def t62066 : CertTree := (.conflictDup 0 3 3 5)
theorem t62066_ok : checkTreeNode 12 85 10 [1,7,4,9,3,0,5,0,6,0,2] [] [] t62066 = true := by
  decide +kernel
def t62065 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62065_ok : checkTreeNode 12 85 10 [1,7,4,0,3,0,5,0,6,0,2] [9] [] t62065 = true := by
  decide +kernel
def t62064 : CertTree := (.conflictDup 0 3 9 11)
theorem t62064_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,5,0,8,9,2] [] [] t62064 = true := by
  decide +kernel
def t62063 : CertTree := (.advance 1 3 t100018)
theorem t62063_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,5,9,8,0,2] [] [] t62063 = true := by
  dsimp only [t62063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100018_ok]
  decide +kernel
def t62062 : CertTree := (.dual 10004 [(536,p 0xb96a4972d0712830941478e41862083102),(357,p 0x5a944c841c2108),(2143,p 0x16a5084202108),(357,p 0xb5284210)] [])
theorem t62062_ok : checkTreeNode 12 85 10 [1,6,4,0,3,9,5,0,8,0,2] [] [] t62062 = true := by
  decide +kernel
def t62061 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t62061_ok : checkTreeNode 12 85 10 [1,6,4,9,3,0,5,0,8,0,2] [] [] t62061 = true := by
  decide +kernel
def t62060 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62060_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,5,0,8,0,2] [9] [] t62060 = true := by
  decide +kernel
def t62059 : CertTree := (.conflictDup 0 3 9 11)
theorem t62059_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,5,8,0,9,2] [] [] t62059 = true := by
  decide +kernel
def t62058 : CertTree := (.advance 1 3 t100017)
theorem t62058_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,5,8,9,0,2] [] [] t62058 = true := by
  dsimp only [t62058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100017_ok]
  decide +kernel
def t62057 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t62057_ok : checkTreeNode 12 85 10 [1,6,4,0,3,9,5,8,0,0,2] [] [] t62057 = true := by
  decide +kernel
def t62056 : CertTree := (.conflictDup 2 4 6 8)
theorem t62056_ok : checkTreeNode 12 85 10 [1,6,4,9,3,0,5,8,0,0,2] [] [] t62056 = true := by
  decide +kernel
def t62055 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t62055_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,5,8,0,0,2] [9] [] t62055 = true := by
  decide +kernel
def t33010 : CertTree := (.branch false t62100 [(1,t62101),(3,t62102),(5,t62103),(8,t62104)])
theorem t33010_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,7,5,0,6,2] [] [] t33010 = true := by
  dsimp only [t33010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62100_ok,t62101_ok,t62102_ok,t62103_ok,t62104_ok]
  decide +kernel
def t33009 : CertTree := (.branch false t62095 [(1,t62096),(3,t62097),(6,t62098),(8,t62099)])
theorem t33009_ok : checkTreeNode 12 85 9 [1,0,4,0,3,7,0,5,0,6,2] [] [] t33009 = true := by
  dsimp only [t33009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62095_ok,t62096_ok,t62097_ok,t62098_ok,t62099_ok]
  decide +kernel
def t33008 : CertTree := (.conflictDup 4 6 9 11)
theorem t33008_ok : checkTreeNode 12 85 9 [1,0,4,0,3,7,0,5,6,8,2] [] [] t33008 = true := by
  decide +kernel
def t33007 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t33007_ok : checkTreeNode 12 85 9 [1,0,4,0,3,7,8,5,6,0,2] [] [] t33007 = true := by
  decide +kernel
def t33006 : CertTree := (.conflictDup 3 5 7 9)
theorem t33006_ok : checkTreeNode 12 85 9 [1,0,4,8,3,7,0,5,6,0,2] [] [] t33006 = true := by
  decide +kernel
def t33005 : CertTree := (.dual 10000 [(217,p 0xb96a48b520b92730939468c41852082902),(870,p 0xb96a48b520990730839468a41852082902),(1522,p 0xb52839ce)] [])
theorem t33005_ok : checkTreeNode 12 85 9 [1,8,4,0,3,7,0,5,6,0,2] [] [] t33005 = true := by
  decide +kernel
def t33004 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33004_ok : checkTreeNode 12 85 9 [1,0,4,0,3,7,0,5,6,0,2] [8] [] t33004 = true := by
  decide +kernel
def t33003 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33003_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,6,5,8,7,2] [] [] t33003 = true := by
  decide +kernel
def t33002 : CertTree := (.conflictDup 4 6 6 8)
theorem t33002_ok : checkTreeNode 12 85 9 [1,0,4,0,3,8,6,5,0,7,2] [] [] t33002 = true := by
  decide +kernel
def t33001 : CertTree := (.conflictDup 3 5 6 8)
theorem t33001_ok : checkTreeNode 12 85 9 [1,0,4,8,3,0,6,5,0,7,2] [] [] t33001 = true := by
  decide +kernel
def t33000 : CertTree := (.conflictDup 0 2 9 11)
theorem t33000_ok : checkTreeNode 12 85 9 [1,8,4,0,3,0,6,5,0,7,2] [] [] t33000 = true := by
  decide +kernel
def t32999 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32999_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,6,5,0,7,2] [8] [] t32999 = true := by
  decide +kernel
def t32998 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t32998_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,0,5,7,8,2] [] [] t32998 = true := by
  decide +kernel
def t32997 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t32997_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,8,5,7,0,2] [] [] t32997 = true := by
  decide +kernel
def t32996 : CertTree := (.conflictDup 2 4 7 9)
theorem t32996_ok : checkTreeNode 12 85 9 [1,0,4,8,3,6,0,5,7,0,2] [] [] t32996 = true := by
  decide +kernel
def t32995 : CertTree := (.conflictDup 1 3 7 9)
theorem t32995_ok : checkTreeNode 12 85 9 [1,8,4,0,3,6,0,5,7,0,2] [] [] t32995 = true := by
  decide +kernel
def t32994 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t32994_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,0,5,7,0,2] [8] [] t32994 = true := by
  decide +kernel
def t32993 : CertTree := (.conflictDup 1 3 9 11)
theorem t32993_ok : checkTreeNode 12 85 9 [1,6,4,0,3,0,0,5,0,8,2] [] [] t32993 = true := by
  decide +kernel
def t32992 : CertTree := (.branch false t62090 [(3,t62091),(5,t62092),(6,t62093),(9,t62094)])
theorem t32992_ok : checkTreeNode 12 85 9 [1,6,4,0,3,0,0,5,8,0,2] [] [] t32992 = true := by
  dsimp only [t32992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62090_ok,t62091_ok,t62092_ok,t62093_ok,t62094_ok]
  decide +kernel
def t32991 : CertTree := (.branch false t62085 [(3,t62086),(5,t62087),(8,t62088),(9,t62089)])
theorem t32991_ok : checkTreeNode 12 85 9 [1,6,4,0,3,0,8,5,0,0,2] [] [] t32991 = true := by
  dsimp only [t32991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62085_ok,t62086_ok,t62087_ok,t62088_ok,t62089_ok]
  decide +kernel
def t32990 : CertTree := (.conflictDup 0 3 4 6)
theorem t32990_ok : checkTreeNode 12 85 9 [1,6,4,0,3,8,0,5,0,0,2] [] [] t32990 = true := by
  decide +kernel
def t32989 : CertTree := (.conflictDup 0 3 3 5)
theorem t32989_ok : checkTreeNode 12 85 9 [1,6,4,8,3,0,0,5,0,0,2] [] [] t32989 = true := by
  decide +kernel
def t32988 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t32988_ok : checkTreeNode 12 85 9 [1,6,4,0,3,0,0,5,0,0,2] [8] [] t32988 = true := by
  decide +kernel
def t32987 : CertTree := (.branch false t62080 [(1,t62081),(3,t62082),(5,t62083),(7,t62084)])
theorem t32987_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,5,0,7,6,2] [] [] t32987 = true := by
  dsimp only [t32987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62080_ok,t62081_ok,t62082_ok,t62083_ok,t62084_ok]
  decide +kernel
def t32986 : CertTree := (.branch false t62075 [(1,t62076),(3,t62077),(5,t62078),(8,t62079)])
theorem t32986_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,5,7,0,6,2] [] [] t32986 = true := by
  dsimp only [t32986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62075_ok,t62076_ok,t62077_ok,t62078_ok,t62079_ok]
  decide +kernel
def t32985 : CertTree := (.branch false t62070 [(1,t62071),(3,t62072),(7,t62073),(8,t62074)])
theorem t32985_ok : checkTreeNode 12 85 9 [1,0,4,0,3,7,5,0,0,6,2] [] [] t32985 = true := by
  dsimp only [t32985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62070_ok,t62071_ok,t62072_ok,t62073_ok,t62074_ok]
  decide +kernel
def t32984 : CertTree := (.conflictDup 6 8 8 10)
theorem t32984_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,5,8,6,7,2] [] [] t32984 = true := by
  decide +kernel
def t32983 : CertTree := (.conflictDup 5 7 8 10)
theorem t32983_ok : checkTreeNode 12 85 9 [1,0,4,0,3,8,5,0,6,7,2] [] [] t32983 = true := by
  decide +kernel
def t32982 : CertTree := (.conflictDup 2 5 8 11)
theorem t32982_ok : checkTreeNode 12 85 9 [1,0,4,8,3,0,5,0,6,7,2] [] [] t32982 = true := by
  decide +kernel
def t32981 : CertTree := (.conflictDup 0 2 9 11)
theorem t32981_ok : checkTreeNode 12 85 9 [1,8,4,0,3,0,5,0,6,7,2] [] [] t32981 = true := by
  decide +kernel
def t32980 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t32980_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,5,0,6,7,2] [8] [] t32980 = true := by
  decide +kernel
def t32979 : CertTree := (.branch false t62065 [(3,t62066),(5,t62067),(7,t62068),(9,t62069)])
theorem t32979_ok : checkTreeNode 12 85 9 [1,7,4,0,3,0,5,0,6,0,2] [] [] t32979 = true := by
  dsimp only [t32979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62065_ok,t62066_ok,t62067_ok,t62068_ok,t62069_ok]
  decide +kernel
def t32978 : CertTree := (.dual 10000 [(2500,p 0x78e628b14830e1882)] [])
theorem t32978_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,5,6,8,7,2] [] [] t32978 = true := by
  decide +kernel
def t32977 : CertTree := (.conflictDup 4 6 6 8)
theorem t32977_ok : checkTreeNode 12 85 9 [1,0,4,0,3,8,5,6,0,7,2] [] [] t32977 = true := by
  decide +kernel
def t32976 : CertTree := (.conflictDup 3 5 6 8)
theorem t32976_ok : checkTreeNode 12 85 9 [1,0,4,8,3,0,5,6,0,7,2] [] [] t32976 = true := by
  decide +kernel
def t32975 : CertTree := (.conflictDup 0 2 9 11)
theorem t32975_ok : checkTreeNode 12 85 9 [1,8,4,0,3,0,5,6,0,7,2] [] [] t32975 = true := by
  decide +kernel
def t32974 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32974_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,5,6,0,7,2] [8] [] t32974 = true := by
  decide +kernel
def t32973 : CertTree := (.conflictDup 1 3 9 11)
theorem t32973_ok : checkTreeNode 12 85 9 [1,6,4,0,3,0,5,0,0,8,2] [] [] t32973 = true := by
  decide +kernel
def t32972 : CertTree := (.branch false t62060 [(3,t62061),(5,t62062),(7,t62063),(9,t62064)])
theorem t32972_ok : checkTreeNode 12 85 9 [1,6,4,0,3,0,5,0,8,0,2] [] [] t32972 = true := by
  dsimp only [t32972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62060_ok,t62061_ok,t62062_ok,t62063_ok,t62064_ok]
  decide +kernel
def t32971 : CertTree := (.branch false t62055 [(3,t62056),(5,t62057),(8,t62058),(9,t62059)])
theorem t32971_ok : checkTreeNode 12 85 9 [1,6,4,0,3,0,5,8,0,0,2] [] [] t32971 = true := by
  dsimp only [t32971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62055_ok,t62056_ok,t62057_ok,t62058_ok,t62059_ok]
  decide +kernel
def t32970 : CertTree := (.conflictDup 0 3 4 6)
theorem t32970_ok : checkTreeNode 12 85 9 [1,6,4,0,3,8,5,0,0,0,2] [] [] t32970 = true := by
  decide +kernel
def t32969 : CertTree := (.conflictDup 0 3 3 5)
theorem t32969_ok : checkTreeNode 12 85 9 [1,6,4,8,3,0,5,0,0,0,2] [] [] t32969 = true := by
  decide +kernel
def t32968 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t32968_ok : checkTreeNode 12 85 9 [1,6,4,0,3,0,5,0,0,0,2] [8] [] t32968 = true := by
  decide +kernel
def t16549 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t16549_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,0,5,7,6,2] [] [] t16549 = true := by
  decide +kernel
def t16548 : CertTree := (.advance 9 11 t33010)
theorem t16548_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,7,5,0,6,2] [] [] t16548 = true := by
  dsimp only [t16548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33010_ok]
  decide +kernel
def t16547 : CertTree := (.advance 9 11 t33009)
theorem t16547_ok : checkTreeNode 12 85 8 [1,0,4,0,3,7,0,5,0,6,2] [] [] t16547 = true := by
  dsimp only [t16547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33009_ok]
  decide +kernel
def t16546 : CertTree := (.dual 10001 [(156,p 0xb96941744831439881cc3162882),(313,p 0xb96941744731439881cc3162882),(312,p 0xb969415447314398818c3162882),(157,p 0xb969415447314318818c3162882),(156,p 0xb969413447314318818c3162882),(156,p 0xb9694113c7314318818c3162882)] [])
theorem t16546_ok : checkTreeNode 12 85 8 [1,0,4,7,3,0,0,5,0,6,2] [] [] t16546 = true := by
  decide +kernel
def t16545 : CertTree := (.conflictDup 0 2 9 11)
theorem t16545_ok : checkTreeNode 12 85 8 [1,7,4,0,3,0,0,5,0,6,2] [] [] t16545 = true := by
  decide +kernel
def t16544 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t16544_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,0,5,0,6,2] [7] [] t16544 = true := by
  decide +kernel
def t16543 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t16543_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,0,5,6,7,2] [] [] t16543 = true := by
  decide +kernel
def t16542 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16542_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,7,5,6,0,2] [] [] t16542 = true := by
  decide +kernel
def t16541 : CertTree := (.branch false t33004 [(1,t33005),(3,t33006),(6,t33007),(9,t33008)])
theorem t16541_ok : checkTreeNode 12 85 8 [1,0,4,0,3,7,0,5,6,0,2] [] [] t16541 = true := by
  dsimp only [t16541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33004_ok,t33005_ok,t33006_ok,t33007_ok,t33008_ok]
  decide +kernel
def t16540 : CertTree := (.conflictDup 2 4 7 9)
theorem t16540_ok : checkTreeNode 12 85 8 [1,0,4,7,3,0,0,5,6,0,2] [] [] t16540 = true := by
  decide +kernel
def t16539 : CertTree := (.conflictDup 1 3 7 9)
theorem t16539_ok : checkTreeNode 12 85 8 [1,7,4,0,3,0,0,5,6,0,2] [] [] t16539 = true := by
  decide +kernel
def t16538 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f1883162882),(1,p 0x2e5a922d482688e628d1483122082),(2,p 0x2e5a922d482288e628d1083122082),(3,p 0x5cb52489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t16538_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,0,5,6,0,2] [7] [] t16538 = true := by
  decide +kernel
def t16537 : CertTree := (.branch false t32999 [(1,t33000),(3,t33001),(5,t33002),(8,t33003)])
theorem t16537_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,6,5,0,7,2] [] [] t16537 = true := by
  dsimp only [t16537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32999_ok,t33000_ok,t33001_ok,t33002_ok,t33003_ok]
  decide +kernel
def t16536 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16536_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,6,5,7,0,2] [] [] t16536 = true := by
  decide +kernel
def t16535 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t16535_ok : checkTreeNode 12 85 8 [1,0,4,0,3,7,6,5,0,0,2] [] [] t16535 = true := by
  decide +kernel
def t16534 : CertTree := (.conflictDup 2 4 6 8)
theorem t16534_ok : checkTreeNode 12 85 8 [1,0,4,7,3,0,6,5,0,0,2] [] [] t16534 = true := by
  decide +kernel
def t16533 : CertTree := (.conflictDup 1 3 6 8)
theorem t16533_ok : checkTreeNode 12 85 8 [1,7,4,0,3,0,6,5,0,0,2] [] [] t16533 = true := by
  decide +kernel
def t16532 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t16532_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,6,5,0,0,2] [7] [] t16532 = true := by
  decide +kernel
def t16531 : CertTree := (.conflictDup 4 6 9 11)
theorem t16531_ok : checkTreeNode 12 85 8 [1,0,4,0,3,6,0,5,0,7,2] [] [] t16531 = true := by
  decide +kernel
def t16530 : CertTree := (.branch false t32994 [(1,t32995),(3,t32996),(6,t32997),(9,t32998)])
theorem t16530_ok : checkTreeNode 12 85 8 [1,0,4,0,3,6,0,5,7,0,2] [] [] t16530 = true := by
  dsimp only [t16530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32994_ok,t32995_ok,t32996_ok,t32997_ok,t32998_ok]
  decide +kernel
def t16529 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t16529_ok : checkTreeNode 12 85 8 [1,0,4,0,3,6,7,5,0,0,2] [] [] t16529 = true := by
  decide +kernel
def t16528 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t16528_ok : checkTreeNode 12 85 8 [1,0,4,7,3,6,0,5,0,0,2] [] [] t16528 = true := by
  decide +kernel
def t16527 : CertTree := (.dual 10 [(1,p 0x175cb4a0992730839468c41852082902),(2,p 0x5c94a439ce)] [])
theorem t16527_ok : checkTreeNode 12 85 8 [1,7,4,0,3,6,0,5,0,0,2] [] [] t16527 = true := by
  decide +kernel
def t16526 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t16526_ok : checkTreeNode 12 85 8 [1,0,4,0,3,6,0,5,0,0,2] [7] [] t16526 = true := by
  decide +kernel
def t16525 : CertTree := (.branch false t32988 [(3,t32989),(5,t32990),(6,t32991),(8,t32992),(9,t32993)])
theorem t16525_ok : checkTreeNode 12 85 8 [1,6,4,0,3,0,0,5,0,0,2] [] [] t16525 = true := by
  dsimp only [t16525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32988_ok,t32989_ok,t32990_ok,t32991_ok,t32992_ok,t32993_ok]
  decide +kernel
def t16524 : CertTree := (.advance 9 11 t32987)
theorem t16524_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,5,0,7,6,2] [] [] t16524 = true := by
  dsimp only [t16524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32987_ok]
  decide +kernel
def t16523 : CertTree := (.advance 9 11 t32986)
theorem t16523_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,5,7,0,6,2] [] [] t16523 = true := by
  dsimp only [t16523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32986_ok]
  decide +kernel
def t16522 : CertTree := (.advance 9 11 t32985)
theorem t16522_ok : checkTreeNode 12 85 8 [1,0,4,0,3,7,5,0,0,6,2] [] [] t16522 = true := by
  dsimp only [t16522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32985_ok]
  decide +kernel
def t16521 : CertTree := (.dual 10001 [(156,p 0xbae5a0e44831439881cc3162882),(313,p 0xbae5a0e44731439881cc3162882),(312,p 0xbae520e447314398818c3162882),(157,p 0xbae520e447314318818c3162882),(156,p 0xbae4a0e447314318818c3162882),(156,p 0xbae420e3c7314318818c3162882)] [])
theorem t16521_ok : checkTreeNode 12 85 8 [1,0,4,7,3,0,5,0,0,6,2] [] [] t16521 = true := by
  decide +kernel
def t16520 : CertTree := (.conflictDup 0 2 9 11)
theorem t16520_ok : checkTreeNode 12 85 8 [1,7,4,0,3,0,5,0,0,6,2] [] [] t16520 = true := by
  decide +kernel
def t16519 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t16519_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,5,0,0,6,2] [7] [] t16519 = true := by
  decide +kernel
def t16518 : CertTree := (.branch false t32980 [(1,t32981),(3,t32982),(5,t32983),(7,t32984)])
theorem t16518_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,5,0,6,7,2] [] [] t16518 = true := by
  dsimp only [t16518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32980_ok,t32981_ok,t32982_ok,t32983_ok,t32984_ok]
  decide +kernel
def t16517 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16517_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,5,7,6,0,2] [] [] t16517 = true := by
  decide +kernel
def t16516 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16516_ok : checkTreeNode 12 85 8 [1,0,4,0,3,7,5,0,6,0,2] [] [] t16516 = true := by
  decide +kernel
def t16515 : CertTree := (.dual 10001 [(455,p 0x172d492e5a0e4c8314398818c3162882),(454,p 0xb96a497250722398a18c4122082),(909,p 0x5cb524890838f18c50e1882)] [])
theorem t16515_ok : checkTreeNode 12 85 8 [1,0,4,7,3,0,5,0,6,0,2] [] [] t16515 = true := by
  decide +kernel
def t16514 : CertTree := (.advance 0 2 t32979)
theorem t16514_ok : checkTreeNode 12 85 8 [1,7,4,0,3,0,5,0,6,0,2] [] [] t16514 = true := by
  dsimp only [t16514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32979_ok]
  decide +kernel
def t16513 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t16513_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,5,0,6,0,2] [7] [] t16513 = true := by
  decide +kernel
def t16512 : CertTree := (.branch false t32974 [(1,t32975),(3,t32976),(5,t32977),(8,t32978)])
theorem t16512_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,5,6,0,7,2] [] [] t16512 = true := by
  dsimp only [t16512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32974_ok,t32975_ok,t32976_ok,t32977_ok,t32978_ok]
  decide +kernel
def t16511 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16511_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,5,6,7,0,2] [] [] t16511 = true := by
  decide +kernel
def t16510 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t16510_ok : checkTreeNode 12 85 8 [1,0,4,0,3,7,5,6,0,0,2] [] [] t16510 = true := by
  decide +kernel
def t16509 : CertTree := (.conflictDup 2 4 6 8)
theorem t16509_ok : checkTreeNode 12 85 8 [1,0,4,7,3,0,5,6,0,0,2] [] [] t16509 = true := by
  decide +kernel
def t16508 : CertTree := (.conflictDup 1 3 6 8)
theorem t16508_ok : checkTreeNode 12 85 8 [1,7,4,0,3,0,5,6,0,0,2] [] [] t16508 = true := by
  decide +kernel
def t16507 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t16507_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,5,6,0,0,2] [7] [] t16507 = true := by
  decide +kernel
def t16506 : CertTree := (.branch false t32968 [(3,t32969),(5,t32970),(7,t32971),(8,t32972),(9,t32973)])
theorem t16506_ok : checkTreeNode 12 85 8 [1,6,4,0,3,0,5,0,0,0,2] [] [] t16506 = true := by
  dsimp only [t16506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32968_ok,t32969_ok,t32970_ok,t32971_ok,t32972_ok,t32973_ok]
  decide +kernel
def t7647 : CertTree := (.branch false t16544 [(1,t16545),(3,t16546),(5,t16547),(6,t16548),(8,t16549)])
theorem t7647_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,0,5,0,6,2] [] [] t7647 = true := by
  dsimp only [t7647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16544_ok,t16545_ok,t16546_ok,t16547_ok,t16548_ok,t16549_ok]
  decide +kernel
def t7646 : CertTree := (.branch false t16538 [(1,t16539),(3,t16540),(5,t16541),(6,t16542),(9,t16543)])
theorem t7646_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,0,5,6,0,2] [] [] t7646 = true := by
  dsimp only [t7646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16538_ok,t16539_ok,t16540_ok,t16541_ok,t16542_ok,t16543_ok]
  decide +kernel
def t7645 : CertTree := (.branch false t16532 [(1,t16533),(3,t16534),(5,t16535),(8,t16536),(9,t16537)])
theorem t7645_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,6,5,0,0,2] [] [] t7645 = true := by
  dsimp only [t7645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16532_ok,t16533_ok,t16534_ok,t16535_ok,t16536_ok,t16537_ok]
  decide +kernel
def t7644 : CertTree := (.branch false t16526 [(1,t16527),(3,t16528),(6,t16529),(8,t16530),(9,t16531)])
theorem t7644_ok : checkTreeNode 12 85 7 [1,0,4,0,3,6,0,5,0,0,2] [] [] t7644 = true := by
  dsimp only [t7644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16526_ok,t16527_ok,t16528_ok,t16529_ok,t16530_ok,t16531_ok]
  decide +kernel
def t7643 : CertTree := (.dual 10002 [(531,p 0x2eb9694174c8314398818c3162882),(439,p 0x2eb969413447314398818c3162882),(151,p 0x175ca4a079a318a18c40a1082),(19,p 0x175c94a079a318a18c40a1082),(15,p 0x175494a079a318a18c40a1082),(19,p 0x5ca4a479a318a18c40a1082),(351,p 0xb94948f18c60a1082),(215,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t7643_ok : checkTreeNode 12 85 7 [1,0,4,6,3,0,0,5,0,0,2] [] [] t7643 = true := by
  decide +kernel
def t7642 : CertTree := (.advance 0 2 t16525)
theorem t7642_ok : checkTreeNode 12 85 7 [1,6,4,0,3,0,0,5,0,0,2] [] [] t7642 = true := by
  dsimp only [t7642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16525_ok]
  decide +kernel
def t7641 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t7641_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,0,5,0,0,2] [6] [] t7641 = true := by
  decide +kernel
def t7640 : CertTree := (.branch false t16519 [(1,t16520),(3,t16521),(5,t16522),(7,t16523),(8,t16524)])
theorem t7640_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,5,0,0,6,2] [] [] t7640 = true := by
  dsimp only [t7640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16519_ok,t16520_ok,t16521_ok,t16522_ok,t16523_ok,t16524_ok]
  decide +kernel
def t7639 : CertTree := (.branch false t16513 [(1,t16514),(3,t16515),(5,t16516),(7,t16517),(9,t16518)])
theorem t7639_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,5,0,6,0,2] [] [] t7639 = true := by
  dsimp only [t7639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16513_ok,t16514_ok,t16515_ok,t16516_ok,t16517_ok,t16518_ok]
  decide +kernel
def t7638 : CertTree := (.branch false t16507 [(1,t16508),(3,t16509),(5,t16510),(8,t16511),(9,t16512)])
theorem t7638_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,5,6,0,0,2] [] [] t7638 = true := by
  dsimp only [t7638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16507_ok,t16508_ok,t16509_ok,t16510_ok,t16511_ok,t16512_ok]
  decide +kernel
def t7637 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7637_ok : checkTreeNode 12 85 7 [1,0,4,0,3,6,5,0,0,0,2] [] [] t7637 = true := by
  decide +kernel
def t7636 : CertTree := (.dual 10002 [(531,p 0x2ebae5a0e4c8314398818c3162882),(439,p 0x2ebae4a0e447314398818c3162882),(151,p 0x5d729081a318a18c40a1082),(19,p 0x5d725081a318a18c40a1082),(15,p 0x5d525081a318a18c40a1082),(19,p 0x5d521081a318a18c40a1082),(351,p 0xbaa421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t7636_ok : checkTreeNode 12 85 7 [1,0,4,6,3,0,5,0,0,0,2] [] [] t7636 = true := by
  decide +kernel
def t7635 : CertTree := (.advance 0 2 t16506)
theorem t7635_ok : checkTreeNode 12 85 7 [1,6,4,0,3,0,5,0,0,0,2] [] [] t7635 = true := by
  dsimp only [t7635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16506_ok]
  decide +kernel
def t7634 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t7634_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,5,0,0,0,2] [6] [] t7634 = true := by
  decide +kernel
def t2959 : CertTree := (.branch false t7641 [(1,t7642),(3,t7643),(5,t7644),(6,t7645),(8,t7646),(9,t7647)])
theorem t2959_ok : checkTreeNode 12 85 6 [1,0,4,0,3,0,0,5,0,0,2] [] [] t2959 = true := by
  dsimp only [t2959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7641_ok,t7642_ok,t7643_ok,t7644_ok,t7645_ok,t7646_ok,t7647_ok]
  decide +kernel
def t2958 : CertTree := (.branch false t7634 [(1,t7635),(3,t7636),(5,t7637),(7,t7638),(8,t7639),(9,t7640)])
theorem t2958_ok : checkTreeNode 12 85 6 [1,0,4,0,3,0,5,0,0,0,2] [] [] t2958 = true := by
  dsimp only [t2958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7634_ok,t7635_ok,t7636_ok,t7637_ok,t7638_ok,t7639_ok,t7640_ok]
  decide +kernel
end Pure12L85
