import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205246 : CertTree := (.conflictDup 4 7 7 9)
theorem t205246_ok : checkTreeNode 12 85 15 [1,7,4,0,3,6,10,14,5,13,2] [] [] t205246 = true := by
  decide +kernel
def t205245 : CertTree := (.conflictDup 2 4 8 10)
theorem t205245_ok : checkTreeNode 12 85 15 [1,7,4,14,3,6,10,0,5,13,2] [] [] t205245 = true := by
  decide +kernel
def t205244 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t205244_ok : checkTreeNode 12 85 15 [1,7,4,0,3,6,10,0,5,13,2] [14] [] t205244 = true := by
  decide +kernel
def t205243 : CertTree := (.conflictDup 6 8 8 11)
theorem t205243_ok : checkTreeNode 12 85 15 [1,6,4,0,3,9,8,13,5,14,2] [] [] t205243 = true := by
  decide +kernel
def t205242 : CertTree := (.conflictDup 2 4 7 9)
theorem t205242_ok : checkTreeNode 12 85 15 [1,6,4,14,3,9,8,13,5,0,2] [] [] t205242 = true := by
  decide +kernel
def t205241 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t205241_ok : checkTreeNode 12 85 15 [1,6,4,0,3,9,8,13,5,0,2] [14] [] t205241 = true := by
  decide +kernel
def t194564 : CertTree := (.branch false t205244 [(3,t205245),(7,t205246)])
theorem t194564_ok : checkTreeNode 12 85 14 [1,7,4,0,3,6,10,0,5,13,2] [] [] t194564 = true := by
  dsimp only [t194564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205244_ok,t205245_ok,t205246_ok]
  decide +kernel
def t194563 : CertTree := (.dual 13 [(1,p 0xb96a48b52078c41862083102)] [])
theorem t194563_ok : checkTreeNode 12 85 14 [1,7,4,0,3,6,10,13,5,0,2] [] [] t194563 = true := by
  decide +kernel
def t194562 : CertTree := (.conflictDup 3 5 5 7)
theorem t194562_ok : checkTreeNode 12 85 14 [1,7,4,13,3,6,10,0,5,0,2] [] [] t194562 = true := by
  decide +kernel
def t194561 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t194561_ok : checkTreeNode 12 85 14 [1,7,4,0,3,6,10,0,5,0,2] [13] [] t194561 = true := by
  decide +kernel
def t194560 : CertTree := (.conflictDup 4 6 9 11)
theorem t194560_ok : checkTreeNode 12 85 14 [1,6,4,0,3,12,8,9,5,13,2] [] [] t194560 = true := by
  decide +kernel
def t194559 : CertTree := (.conflictDup 2 4 6 8)
theorem t194559_ok : checkTreeNode 12 85 14 [1,6,4,13,3,12,8,9,5,0,2] [] [] t194559 = true := by
  decide +kernel
def t194558 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t194558_ok : checkTreeNode 12 85 14 [1,6,4,0,3,12,8,9,5,0,2] [13] [] t194558 = true := by
  decide +kernel
def t194557 : CertTree := (.conflictDup 4 7 8 11)
theorem t194557_ok : checkTreeNode 12 85 14 [1,6,4,0,3,9,8,0,5,13,2] [] [] t194557 = true := by
  decide +kernel
def t194556 : CertTree := (.branch false t205241 [(3,t205242),(9,t205243)])
theorem t194556_ok : checkTreeNode 12 85 14 [1,6,4,0,3,9,8,13,5,0,2] [] [] t194556 = true := by
  dsimp only [t194556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205241_ok,t205242_ok,t205243_ok]
  decide +kernel
def t194555 : CertTree := (.conflictDup 2 4 5 7)
theorem t194555_ok : checkTreeNode 12 85 14 [1,6,4,13,3,9,8,0,5,0,2] [] [] t194555 = true := by
  decide +kernel
def t194554 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t194554_ok : checkTreeNode 12 85 14 [1,6,4,0,3,9,8,0,5,0,2] [13] [] t194554 = true := by
  decide +kernel
def t173046 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t173046_ok : checkTreeNode 12 85 13 [1,0,4,0,3,7,9,12,5,6,2] [] [] t173046 = true := by
  decide +kernel
def t173045 : CertTree := (.conflictDup 2 4 5 7)
theorem t173045_ok : checkTreeNode 12 85 13 [1,0,4,12,3,7,9,0,5,6,2] [] [] t173045 = true := by
  decide +kernel
def t173044 : CertTree := (.conflictDup 0 2 8 11)
theorem t173044_ok : checkTreeNode 12 85 13 [1,12,4,0,3,7,9,0,5,6,2] [] [] t173044 = true := by
  decide +kernel
def t173043 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t173043_ok : checkTreeNode 12 85 13 [1,0,4,0,3,7,9,0,5,6,2] [12] [] t173043 = true := by
  decide +kernel
def t173042 : CertTree := (.branch false t194561 [(3,t194562),(7,t194563),(9,t194564)])
theorem t173042_ok : checkTreeNode 12 85 13 [1,7,4,0,3,6,10,0,5,0,2] [] [] t173042 = true := by
  dsimp only [t173042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194561_ok,t194562_ok,t194563_ok,t194564_ok]
  decide +kernel
def t173041 : CertTree := (.conflictDup 6 8 8 10)
theorem t173041_ok : checkTreeNode 12 85 13 [1,6,4,0,3,0,9,8,5,12,2] [] [] t173041 = true := by
  decide +kernel
def t173040 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c68c41852082902),(1,p 0x5a94)] [])
theorem t173040_ok : checkTreeNode 12 85 13 [1,6,4,0,3,12,9,8,5,0,2] [] [] t173040 = true := by
  decide +kernel
def t173039 : CertTree := (.conflictDup 1 4 6 9)
theorem t173039_ok : checkTreeNode 12 85 13 [1,6,4,12,3,0,9,8,5,0,2] [] [] t173039 = true := by
  decide +kernel
def t173038 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t173038_ok : checkTreeNode 12 85 13 [1,6,4,0,3,0,9,8,5,0,2] [12] [] t173038 = true := by
  decide +kernel
def t173037 : CertTree := (.conflictDup 7 9 9 11)
theorem t173037_ok : checkTreeNode 12 85 13 [1,6,4,0,3,0,8,9,5,12,2] [] [] t173037 = true := by
  decide +kernel
def t173036 : CertTree := (.branch false t194558 [(3,t194559),(9,t194560)])
theorem t173036_ok : checkTreeNode 12 85 13 [1,6,4,0,3,12,8,9,5,0,2] [] [] t173036 = true := by
  dsimp only [t173036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194558_ok,t194559_ok,t194560_ok]
  decide +kernel
def t173035 : CertTree := (.conflictDup 1 4 6 9)
theorem t173035_ok : checkTreeNode 12 85 13 [1,6,4,12,3,0,8,9,5,0,2] [] [] t173035 = true := by
  decide +kernel
def t173034 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t173034_ok : checkTreeNode 12 85 13 [1,6,4,0,3,0,8,9,5,0,2] [12] [] t173034 = true := by
  decide +kernel
def t173033 : CertTree := (.branch false t194554 [(3,t194555),(7,t194556),(9,t194557)])
theorem t173033_ok : checkTreeNode 12 85 13 [1,6,4,0,3,9,8,0,5,0,2] [] [] t173033 = true := by
  dsimp only [t173033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194554_ok,t194555_ok,t194556_ok,t194557_ok]
  decide +kernel
def t138803 : CertTree := (.branch false t173043 [(1,t173044),(3,t173045),(7,t173046)])
theorem t138803_ok : checkTreeNode 12 85 12 [1,0,4,0,3,7,9,0,5,6,2] [] [] t138803 = true := by
  dsimp only [t138803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173043_ok,t173044_ok,t173045_ok,t173046_ok]
  decide +kernel
def t138802 : CertTree := (.advance 0 3 t173042)
theorem t138802_ok : checkTreeNode 12 85 12 [1,7,4,0,3,6,10,0,5,0,2] [] [] t138802 = true := by
  dsimp only [t138802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173042_ok]
  decide +kernel
def t138801 : CertTree := (.branch false t173038 [(3,t173039),(5,t173040),(9,t173041)])
theorem t138801_ok : checkTreeNode 12 85 12 [1,6,4,0,3,0,9,8,5,0,2] [] [] t138801 = true := by
  dsimp only [t138801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173038_ok,t173039_ok,t173040_ok,t173041_ok]
  decide +kernel
def t138800 : CertTree := (.branch false t173034 [(3,t173035),(5,t173036),(9,t173037)])
theorem t138800_ok : checkTreeNode 12 85 12 [1,6,4,0,3,0,8,9,5,0,2] [] [] t138800 = true := by
  dsimp only [t138800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173034_ok,t173035_ok,t173036_ok,t173037_ok]
  decide +kernel
def t138799 : CertTree := (.advance 4 6 t173033)
theorem t138799_ok : checkTreeNode 12 85 12 [1,6,4,0,3,9,8,0,5,0,2] [] [] t138799 = true := by
  dsimp only [t138799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173033_ok]
  decide +kernel
def t100038 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t100038_ok : checkTreeNode 12 85 11 [1,0,4,0,3,9,7,10,5,6,2] [] [] t100038 = true := by
  decide +kernel
def t100037 : CertTree := (.conflictDup 3 5 8 11)
theorem t100037_ok : checkTreeNode 12 85 11 [1,0,4,10,3,9,7,0,5,6,2] [] [] t100037 = true := by
  decide +kernel
def t100036 : CertTree := (.conflictDup 0 2 8 10)
theorem t100036_ok : checkTreeNode 12 85 11 [1,10,4,0,3,9,7,0,5,6,2] [] [] t100036 = true := by
  decide +kernel
def t100035 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t100035_ok : checkTreeNode 12 85 11 [1,0,4,0,3,9,7,0,5,6,2] [10] [] t100035 = true := by
  decide +kernel
def t100034 : CertTree := (.advance 8 10 t138803)
theorem t100034_ok : checkTreeNode 12 85 11 [1,0,4,0,3,7,9,0,5,6,2] [] [] t100034 = true := by
  dsimp only [t100034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138803_ok]
  decide +kernel
def t100033 : CertTree := (.conflictDup 0 3 9 11)
theorem t100033_ok : checkTreeNode 12 85 11 [1,7,4,0,3,6,0,0,5,10,2] [] [] t100033 = true := by
  decide +kernel
def t100032 : CertTree := (.dual 9998 [(833,p 0xb96a48b520992730939468c41862083102),(2500,p 0xb52839ce)] [])
theorem t100032_ok : checkTreeNode 12 85 11 [1,7,4,0,3,6,0,10,5,0,2] [] [] t100032 = true := by
  decide +kernel
def t100031 : CertTree := (.advance 1 3 t138802)
theorem t100031_ok : checkTreeNode 12 85 11 [1,7,4,0,3,6,10,0,5,0,2] [] [] t100031 = true := by
  dsimp only [t100031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138802_ok]
  decide +kernel
def t100030 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t100030_ok : checkTreeNode 12 85 11 [1,7,4,10,3,6,0,0,5,0,2] [] [] t100030 = true := by
  decide +kernel
def t100029 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t100029_ok : checkTreeNode 12 85 11 [1,7,4,0,3,6,0,0,5,0,2] [10] [] t100029 = true := by
  decide +kernel
def t100028 : CertTree := (.advance 0 3 t138801)
theorem t100028_ok : checkTreeNode 12 85 11 [1,6,4,0,3,0,9,8,5,0,2] [] [] t100028 = true := by
  dsimp only [t100028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138801_ok]
  decide +kernel
def t100027 : CertTree := (.advance 0 3 t138800)
theorem t100027_ok : checkTreeNode 12 85 11 [1,6,4,0,3,0,8,9,5,0,2] [] [] t100027 = true := by
  dsimp only [t100027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138800_ok]
  decide +kernel
def t100026 : CertTree := (.advance 0 3 t138799)
theorem t100026_ok : checkTreeNode 12 85 11 [1,6,4,0,3,9,8,0,5,0,2] [] [] t100026 = true := by
  dsimp only [t100026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138799_ok]
  decide +kernel
def t62130 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t62130_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,7,9,5,6,2] [] [] t62130 = true := by
  decide +kernel
def t62129 : CertTree := (.branch false t100035 [(1,t100036),(3,t100037),(7,t100038)])
theorem t62129_ok : checkTreeNode 12 85 10 [1,0,4,0,3,9,7,0,5,6,2] [] [] t62129 = true := by
  dsimp only [t62129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100035_ok,t100036_ok,t100037_ok,t100038_ok]
  decide +kernel
def t62128 : CertTree := (.conflictDup 2 4 8 11)
theorem t62128_ok : checkTreeNode 12 85 10 [1,0,4,9,3,0,7,0,5,6,2] [] [] t62128 = true := by
  decide +kernel
def t62127 : CertTree := (.conflictDup 1 3 8 11)
theorem t62127_ok : checkTreeNode 12 85 10 [1,9,4,0,3,0,7,0,5,6,2] [] [] t62127 = true := by
  decide +kernel
def t62126 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62126_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,7,0,5,6,2] [9] [] t62126 = true := by
  decide +kernel
def t62125 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t62125_ok : checkTreeNode 12 85 10 [1,0,4,0,3,7,0,9,5,6,2] [] [] t62125 = true := by
  decide +kernel
def t62124 : CertTree := (.advance 4 6 t100034)
theorem t62124_ok : checkTreeNode 12 85 10 [1,0,4,0,3,7,9,0,5,6,2] [] [] t62124 = true := by
  dsimp only [t62124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100034_ok]
  decide +kernel
def t62123 : CertTree := (.conflictDup 2 4 8 11)
theorem t62123_ok : checkTreeNode 12 85 10 [1,0,4,9,3,7,0,0,5,6,2] [] [] t62123 = true := by
  decide +kernel
def t62122 : CertTree := (.conflictDup 1 3 8 11)
theorem t62122_ok : checkTreeNode 12 85 10 [1,9,4,0,3,7,0,0,5,6,2] [] [] t62122 = true := by
  decide +kernel
def t62121 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t62121_ok : checkTreeNode 12 85 10 [1,0,4,0,3,7,0,0,5,6,2] [9] [] t62121 = true := by
  decide +kernel
def t62120 : CertTree := (.conflictDup 1 3 9 11)
theorem t62120_ok : checkTreeNode 12 85 10 [1,7,4,0,3,0,6,0,5,9,2] [] [] t62120 = true := by
  decide +kernel
def t62119 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t62119_ok : checkTreeNode 12 85 10 [1,7,4,0,3,0,6,9,5,0,2] [] [] t62119 = true := by
  decide +kernel
def t62118 : CertTree := (.conflictDup 0 3 4 6)
theorem t62118_ok : checkTreeNode 12 85 10 [1,7,4,0,3,9,6,0,5,0,2] [] [] t62118 = true := by
  decide +kernel
def t62117 : CertTree := (.conflictDup 0 3 3 5)
theorem t62117_ok : checkTreeNode 12 85 10 [1,7,4,9,3,0,6,0,5,0,2] [] [] t62117 = true := by
  decide +kernel
def t62116 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62116_ok : checkTreeNode 12 85 10 [1,7,4,0,3,0,6,0,5,0,2] [9] [] t62116 = true := by
  decide +kernel
def t62115 : CertTree := (.branch false t100029 [(3,t100030),(6,t100031),(7,t100032),(9,t100033)])
theorem t62115_ok : checkTreeNode 12 85 10 [1,7,4,0,3,6,0,0,5,0,2] [] [] t62115 = true := by
  dsimp only [t62115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100029_ok,t100030_ok,t100031_ok,t100032_ok,t100033_ok]
  decide +kernel
def t62114 : CertTree := (.conflictDup 0 3 9 11)
theorem t62114_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,0,8,5,9,2] [] [] t62114 = true := by
  decide +kernel
def t62113 : CertTree := (.advance 1 3 t100028)
theorem t62113_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,9,8,5,0,2] [] [] t62113 = true := by
  dsimp only [t62113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100028_ok]
  decide +kernel
def t62112 : CertTree := (.dual 9998 [(714,p 0xb96a48b520992730839468c41852082902),(2857,p 0x16a50739c2108),(1429,p 0x39ce)] [])
theorem t62112_ok : checkTreeNode 12 85 10 [1,6,4,0,3,9,0,8,5,0,2] [] [] t62112 = true := by
  decide +kernel
def t62111 : CertTree := (.conflictDup 2 4 7 9)
theorem t62111_ok : checkTreeNode 12 85 10 [1,6,4,9,3,0,0,8,5,0,2] [] [] t62111 = true := by
  decide +kernel
def t62110 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t62110_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,0,8,5,0,2] [9] [] t62110 = true := by
  decide +kernel
def t62109 : CertTree := (.conflictDup 0 3 9 11)
theorem t62109_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,8,0,5,9,2] [] [] t62109 = true := by
  decide +kernel
def t62108 : CertTree := (.advance 1 3 t100027)
theorem t62108_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,8,9,5,0,2] [] [] t62108 = true := by
  dsimp only [t62108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100027_ok]
  decide +kernel
def t62107 : CertTree := (.advance 1 3 t100026)
theorem t62107_ok : checkTreeNode 12 85 10 [1,6,4,0,3,9,8,0,5,0,2] [] [] t62107 = true := by
  dsimp only [t62107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100026_ok]
  decide +kernel
def t62106 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t62106_ok : checkTreeNode 12 85 10 [1,6,4,9,3,0,8,0,5,0,2] [] [] t62106 = true := by
  decide +kernel
def t62105 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62105_ok : checkTreeNode 12 85 10 [1,6,4,0,3,0,8,0,5,0,2] [9] [] t62105 = true := by
  decide +kernel
def t33035 : CertTree := (.branch false t62126 [(1,t62127),(3,t62128),(5,t62129),(7,t62130)])
theorem t33035_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,7,0,5,6,2] [] [] t33035 = true := by
  dsimp only [t33035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62126_ok,t62127_ok,t62128_ok,t62129_ok,t62130_ok]
  decide +kernel
def t33034 : CertTree := (.branch false t62121 [(1,t62122),(3,t62123),(6,t62124),(7,t62125)])
theorem t33034_ok : checkTreeNode 12 85 9 [1,0,4,0,3,7,0,0,5,6,2] [] [] t33034 = true := by
  dsimp only [t33034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62121_ok,t62122_ok,t62123_ok,t62124_ok,t62125_ok]
  decide +kernel
def t33033 : CertTree := (.conflictDup 4 6 9 11)
theorem t33033_ok : checkTreeNode 12 85 9 [1,0,4,0,3,7,0,6,5,8,2] [] [] t33033 = true := by
  decide +kernel
def t33032 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t33032_ok : checkTreeNode 12 85 9 [1,0,4,0,3,7,8,6,5,0,2] [] [] t33032 = true := by
  decide +kernel
def t33031 : CertTree := (.conflictDup 3 5 7 9)
theorem t33031_ok : checkTreeNode 12 85 9 [1,0,4,8,3,7,0,6,5,0,2] [] [] t33031 = true := by
  decide +kernel
def t33030 : CertTree := (.dual 9998 [(833,p 0xb96a48b520992730939468c41852082902),(1667,p 0x16a50739c2108),(833,p 0xb52839ce)] [])
theorem t33030_ok : checkTreeNode 12 85 9 [1,8,4,0,3,7,0,6,5,0,2] [] [] t33030 = true := by
  decide +kernel
def t33029 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33029_ok : checkTreeNode 12 85 9 [1,0,4,0,3,7,0,6,5,0,2] [8] [] t33029 = true := by
  decide +kernel
def t33028 : CertTree := (.conflictDup 6 8 8 11)
theorem t33028_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,6,8,5,7,2] [] [] t33028 = true := by
  decide +kernel
def t33027 : CertTree := (.conflictDup 5 7 8 11)
theorem t33027_ok : checkTreeNode 12 85 9 [1,0,4,0,3,8,6,0,5,7,2] [] [] t33027 = true := by
  decide +kernel
def t33026 : CertTree := (.conflictDup 2 4 8 10)
theorem t33026_ok : checkTreeNode 12 85 9 [1,0,4,8,3,0,6,0,5,7,2] [] [] t33026 = true := by
  decide +kernel
def t33025 : CertTree := (.conflictDup 0 2 9 11)
theorem t33025_ok : checkTreeNode 12 85 9 [1,8,4,0,3,0,6,0,5,7,2] [] [] t33025 = true := by
  decide +kernel
def t33024 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33024_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,6,0,5,7,2] [8] [] t33024 = true := by
  decide +kernel
def t33023 : CertTree := (.branch false t62116 [(3,t62117),(5,t62118),(7,t62119),(9,t62120)])
theorem t33023_ok : checkTreeNode 12 85 9 [1,7,4,0,3,0,6,0,5,0,2] [] [] t33023 = true := by
  dsimp only [t33023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62116_ok,t62117_ok,t62118_ok,t62119_ok,t62120_ok]
  decide +kernel
def t33022 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t33022_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,0,7,5,8,2] [] [] t33022 = true := by
  decide +kernel
def t33021 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t33021_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,8,7,5,0,2] [] [] t33021 = true := by
  decide +kernel
def t33020 : CertTree := (.conflictDup 2 4 7 9)
theorem t33020_ok : checkTreeNode 12 85 9 [1,0,4,8,3,6,0,7,5,0,2] [] [] t33020 = true := by
  decide +kernel
def t33019 : CertTree := (.conflictDup 1 3 7 9)
theorem t33019_ok : checkTreeNode 12 85 9 [1,8,4,0,3,6,0,7,5,0,2] [] [] t33019 = true := by
  decide +kernel
def t33018 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33018_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,0,7,5,0,2] [8] [] t33018 = true := by
  decide +kernel
def t33017 : CertTree := (.advance 4 6 t62115)
theorem t33017_ok : checkTreeNode 12 85 9 [1,7,4,0,3,6,0,0,5,0,2] [] [] t33017 = true := by
  dsimp only [t33017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62115_ok]
  decide +kernel
def t33016 : CertTree := (.conflictDup 1 3 9 11)
theorem t33016_ok : checkTreeNode 12 85 9 [1,6,4,0,3,0,0,0,5,8,2] [] [] t33016 = true := by
  decide +kernel
def t33015 : CertTree := (.branch false t62110 [(3,t62111),(5,t62112),(6,t62113),(9,t62114)])
theorem t33015_ok : checkTreeNode 12 85 9 [1,6,4,0,3,0,0,8,5,0,2] [] [] t33015 = true := by
  dsimp only [t33015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62110_ok,t62111_ok,t62112_ok,t62113_ok,t62114_ok]
  decide +kernel
def t33014 : CertTree := (.branch false t62105 [(3,t62106),(5,t62107),(7,t62108),(9,t62109)])
theorem t33014_ok : checkTreeNode 12 85 9 [1,6,4,0,3,0,8,0,5,0,2] [] [] t33014 = true := by
  dsimp only [t33014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62105_ok,t62106_ok,t62107_ok,t62108_ok,t62109_ok]
  decide +kernel
def t33013 : CertTree := (.conflictDup 0 3 4 6)
theorem t33013_ok : checkTreeNode 12 85 9 [1,6,4,0,3,8,0,0,5,0,2] [] [] t33013 = true := by
  decide +kernel
def t33012 : CertTree := (.conflictDup 0 3 3 5)
theorem t33012_ok : checkTreeNode 12 85 9 [1,6,4,8,3,0,0,0,5,0,2] [] [] t33012 = true := by
  decide +kernel
def t33011 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t33011_ok : checkTreeNode 12 85 9 [1,6,4,0,3,0,0,0,5,0,2] [8] [] t33011 = true := by
  decide +kernel
def t16574 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t16574_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,0,7,5,6,2] [] [] t16574 = true := by
  decide +kernel
def t16573 : CertTree := (.advance 9 11 t33035)
theorem t16573_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,7,0,5,6,2] [] [] t16573 = true := by
  dsimp only [t16573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33035_ok]
  decide +kernel
def t16572 : CertTree := (.advance 9 11 t33034)
theorem t16572_ok : checkTreeNode 12 85 8 [1,0,4,0,3,7,0,0,5,6,2] [] [] t16572 = true := by
  dsimp only [t16572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33034_ok]
  decide +kernel
def t16571 : CertTree := (.conflictDup 2 4 8 10)
theorem t16571_ok : checkTreeNode 12 85 8 [1,0,4,7,3,0,0,0,5,6,2] [] [] t16571 = true := by
  decide +kernel
def t16570 : CertTree := (.conflictDup 0 2 9 11)
theorem t16570_ok : checkTreeNode 12 85 8 [1,7,4,0,3,0,0,0,5,6,2] [] [] t16570 = true := by
  decide +kernel
def t16569 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t16569_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,0,0,5,6,2] [7] [] t16569 = true := by
  decide +kernel
def t16568 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t16568_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,0,6,5,7,2] [] [] t16568 = true := by
  decide +kernel
def t16567 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16567_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,7,6,5,0,2] [] [] t16567 = true := by
  decide +kernel
def t16566 : CertTree := (.branch false t33029 [(1,t33030),(3,t33031),(6,t33032),(9,t33033)])
theorem t16566_ok : checkTreeNode 12 85 8 [1,0,4,0,3,7,0,6,5,0,2] [] [] t16566 = true := by
  dsimp only [t16566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33029_ok,t33030_ok,t33031_ok,t33032_ok,t33033_ok]
  decide +kernel
def t16565 : CertTree := (.conflictDup 2 4 7 9)
theorem t16565_ok : checkTreeNode 12 85 8 [1,0,4,7,3,0,0,6,5,0,2] [] [] t16565 = true := by
  decide +kernel
def t16564 : CertTree := (.conflictDup 1 3 7 9)
theorem t16564_ok : checkTreeNode 12 85 8 [1,7,4,0,3,0,0,6,5,0,2] [] [] t16564 = true := by
  decide +kernel
def t16563 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f1883162882),(1,p 0x2e5a922d482688e628d1483122082),(2,p 0x2e5a922d482288e628d1083122082),(3,p 0x5cb52489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t16563_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,0,6,5,0,2] [7] [] t16563 = true := by
  decide +kernel
def t16562 : CertTree := (.branch false t33024 [(1,t33025),(3,t33026),(5,t33027),(7,t33028)])
theorem t16562_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,6,0,5,7,2] [] [] t16562 = true := by
  dsimp only [t16562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33024_ok,t33025_ok,t33026_ok,t33027_ok,t33028_ok]
  decide +kernel
def t16561 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16561_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,6,7,5,0,2] [] [] t16561 = true := by
  decide +kernel
def t16560 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16560_ok : checkTreeNode 12 85 8 [1,0,4,0,3,7,6,0,5,0,2] [] [] t16560 = true := by
  decide +kernel
def t16559 : CertTree := (.dual 10001 [(455,p 0x172d492e5a0e4c8314398818c3162882),(454,p 0xb96a497250722398a18c4122082),(909,p 0x5cb524890838f18c50e1882)] [])
theorem t16559_ok : checkTreeNode 12 85 8 [1,0,4,7,3,0,6,0,5,0,2] [] [] t16559 = true := by
  decide +kernel
def t16558 : CertTree := (.advance 0 2 t33023)
theorem t16558_ok : checkTreeNode 12 85 8 [1,7,4,0,3,0,6,0,5,0,2] [] [] t16558 = true := by
  dsimp only [t16558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33023_ok]
  decide +kernel
def t16557 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t16557_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,6,0,5,0,2] [7] [] t16557 = true := by
  decide +kernel
def t16556 : CertTree := (.conflictDup 4 6 9 11)
theorem t16556_ok : checkTreeNode 12 85 8 [1,0,4,0,3,6,0,0,5,7,2] [] [] t16556 = true := by
  decide +kernel
def t16555 : CertTree := (.branch false t33018 [(1,t33019),(3,t33020),(6,t33021),(9,t33022)])
theorem t16555_ok : checkTreeNode 12 85 8 [1,0,4,0,3,6,0,7,5,0,2] [] [] t16555 = true := by
  dsimp only [t16555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33018_ok,t33019_ok,t33020_ok,t33021_ok,t33022_ok]
  decide +kernel
def t16554 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16554_ok : checkTreeNode 12 85 8 [1,0,4,0,3,6,7,0,5,0,2] [] [] t16554 = true := by
  decide +kernel
def t16553 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t16553_ok : checkTreeNode 12 85 8 [1,0,4,7,3,6,0,0,5,0,2] [] [] t16553 = true := by
  decide +kernel
def t16552 : CertTree := (.advance 0 2 t33017)
theorem t16552_ok : checkTreeNode 12 85 8 [1,7,4,0,3,6,0,0,5,0,2] [] [] t16552 = true := by
  dsimp only [t16552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33017_ok]
  decide +kernel
def t16551 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t16551_ok : checkTreeNode 12 85 8 [1,0,4,0,3,6,0,0,5,0,2] [7] [] t16551 = true := by
  decide +kernel
def t16550 : CertTree := (.branch false t33011 [(3,t33012),(5,t33013),(6,t33014),(7,t33015),(9,t33016)])
theorem t16550_ok : checkTreeNode 12 85 8 [1,6,4,0,3,0,0,0,5,0,2] [] [] t16550 = true := by
  dsimp only [t16550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33011_ok,t33012_ok,t33013_ok,t33014_ok,t33015_ok,t33016_ok]
  decide +kernel
def t7654 : CertTree := (.branch false t16569 [(1,t16570),(3,t16571),(5,t16572),(6,t16573),(7,t16574)])
theorem t7654_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,0,0,5,6,2] [] [] t7654 = true := by
  dsimp only [t7654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16569_ok,t16570_ok,t16571_ok,t16572_ok,t16573_ok,t16574_ok]
  decide +kernel
def t7653 : CertTree := (.branch false t16563 [(1,t16564),(3,t16565),(5,t16566),(6,t16567),(9,t16568)])
theorem t7653_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,0,6,5,0,2] [] [] t7653 = true := by
  dsimp only [t7653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16563_ok,t16564_ok,t16565_ok,t16566_ok,t16567_ok,t16568_ok]
  decide +kernel
def t7652 : CertTree := (.branch false t16557 [(1,t16558),(3,t16559),(5,t16560),(7,t16561),(9,t16562)])
theorem t7652_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,6,0,5,0,2] [] [] t7652 = true := by
  dsimp only [t7652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16557_ok,t16558_ok,t16559_ok,t16560_ok,t16561_ok,t16562_ok]
  decide +kernel
def t7651 : CertTree := (.branch false t16551 [(1,t16552),(3,t16553),(6,t16554),(7,t16555),(9,t16556)])
theorem t7651_ok : checkTreeNode 12 85 7 [1,0,4,0,3,6,0,0,5,0,2] [] [] t7651 = true := by
  dsimp only [t7651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16551_ok,t16552_ok,t16553_ok,t16554_ok,t16555_ok,t16556_ok]
  decide +kernel
def t7650 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t7650_ok : checkTreeNode 12 85 7 [1,0,4,6,3,0,0,0,5,0,2] [] [] t7650 = true := by
  decide +kernel
def t7649 : CertTree := (.advance 0 2 t16550)
theorem t7649_ok : checkTreeNode 12 85 7 [1,6,4,0,3,0,0,0,5,0,2] [] [] t7649 = true := by
  dsimp only [t7649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16550_ok]
  decide +kernel
def t7648 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t7648_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,0,0,5,0,2] [6] [] t7648 = true := by
  decide +kernel
def t2960 : CertTree := (.branch false t7648 [(1,t7649),(3,t7650),(5,t7651),(6,t7652),(7,t7653),(9,t7654)])
theorem t2960_ok : checkTreeNode 12 85 6 [1,0,4,0,3,0,0,0,5,0,2] [] [] t2960 = true := by
  dsimp only [t2960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7648_ok,t7649_ok,t7650_ok,t7651_ok,t7652_ok,t7653_ok,t7654_ok]
  decide +kernel
end Pure12L85
