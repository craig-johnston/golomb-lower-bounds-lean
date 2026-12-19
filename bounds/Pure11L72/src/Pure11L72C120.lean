import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228758 : CertTree := (.conflictDup 3 6 7 10)
theorem t228758_ok : checkTreeNode 11 72 17 [1,10,3,6,16,5,2,15,8,4] [] [] t228758 = true := by
  decide +kernel
def t228757 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t228757_ok : checkTreeNode 11 72 17 [1,10,3,6,0,5,2,15,8,4] [16] [] t228757 = true := by
  decide +kernel
def t226319 : CertTree := (.conflictDup 0 4 7 10)
theorem t226319_ok : checkTreeNode 11 72 16 [1,7,3,13,6,12,2,15,5,4] [] [] t226319 = true := by
  decide +kernel
def t226318 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t226318_ok : checkTreeNode 11 72 16 [1,7,3,13,6,12,2,0,5,4] [15] [] t226318 = true := by
  decide +kernel
def t226317 : CertTree := (.conflictDup 1 4 7 10)
theorem t226317_ok : checkTreeNode 11 72 16 [1,8,3,14,13,5,2,15,6,4] [] [] t226317 = true := by
  decide +kernel
def t226316 : CertTree := (.dual 1 [] [])
theorem t226316_ok : checkTreeNode 11 72 16 [1,8,3,14,13,5,2,0,6,4] [15] [] t226316 = true := by
  decide +kernel
def t226315 : CertTree := (.conflictDup 0 4 7 10)
theorem t226315_ok : checkTreeNode 11 72 16 [1,8,3,13,14,5,2,15,6,4] [] [] t226315 = true := by
  decide +kernel
def t226314 : CertTree := (.dual 1 [] [])
theorem t226314_ok : checkTreeNode 11 72 16 [1,8,3,13,14,5,2,0,6,4] [15] [] t226314 = true := by
  decide +kernel
def t226313 : CertTree := (.branch false t228757 [(4,t228758)])
theorem t226313_ok : checkTreeNode 11 72 16 [1,10,3,6,0,5,2,15,8,4] [] [] t226313 = true := by
  dsimp only [t226313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228757_ok,t228758_ok]
  decide +kernel
def t226312 : CertTree := (.conflictDup 0 4 4 6)
theorem t226312_ok : checkTreeNode 11 72 16 [1,10,3,6,15,5,2,0,8,4] [] [] t226312 = true := by
  decide +kernel
def t226311 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t226311_ok : checkTreeNode 11 72 16 [1,10,3,6,0,5,2,0,8,4] [15] [] t226311 = true := by
  decide +kernel
def t226310 : CertTree := (.conflictDup 1 4 7 9)
theorem t226310_ok : checkTreeNode 11 72 16 [1,6,3,14,5,11,2,15,8,4] [] [] t226310 = true := by
  decide +kernel
def t226309 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226309_ok : checkTreeNode 11 72 16 [1,6,3,14,5,11,2,0,8,4] [15] [] t226309 = true := by
  decide +kernel
def t221421 : CertTree := (.conflictDup 0 4 7 10)
theorem t221421_ok : checkTreeNode 11 72 15 [1,12,3,7,11,6,2,14,5,4] [] [] t221421 = true := by
  decide +kernel
def t221420 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221420_ok : checkTreeNode 11 72 15 [1,12,3,7,11,6,2,0,5,4] [14] [] t221420 = true := by
  decide +kernel
def t221419 : CertTree := (.branch false t226318 [(7,t226319)])
theorem t221419_ok : checkTreeNode 11 72 15 [1,7,3,13,6,12,2,0,5,4] [] [] t221419 = true := by
  dsimp only [t221419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226318_ok,t226319_ok]
  decide +kernel
def t221418 : CertTree := (.conflictDup 4 7 7 9)
theorem t221418_ok : checkTreeNode 11 72 15 [1,8,3,0,13,5,2,14,6,4] [] [] t221418 = true := by
  decide +kernel
def t221417 : CertTree := (.branch false t226316 [(7,t226317)])
theorem t221417_ok : checkTreeNode 11 72 15 [1,8,3,14,13,5,2,0,6,4] [] [] t221417 = true := by
  dsimp only [t221417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226316_ok,t226317_ok]
  decide +kernel
def t221416 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t221416_ok : checkTreeNode 11 72 15 [1,8,3,0,13,5,2,0,6,4] [14] [] t221416 = true := by
  decide +kernel
def t221415 : CertTree := (.conflictDup 1 4 7 10)
theorem t221415_ok : checkTreeNode 11 72 15 [1,8,3,13,0,5,2,14,6,4] [] [] t221415 = true := by
  decide +kernel
def t221414 : CertTree := (.branch false t226314 [(7,t226315)])
theorem t221414_ok : checkTreeNode 11 72 15 [1,8,3,13,14,5,2,0,6,4] [] [] t221414 = true := by
  dsimp only [t221414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226314_ok,t226315_ok]
  decide +kernel
def t221413 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t221413_ok : checkTreeNode 11 72 15 [1,8,3,13,0,5,2,0,6,4] [14] [] t221413 = true := by
  decide +kernel
def t221412 : CertTree := (.branch false t226311 [(4,t226312),(7,t226313)])
theorem t221412_ok : checkTreeNode 11 72 15 [1,10,3,6,0,5,2,0,8,4] [] [] t221412 = true := by
  dsimp only [t221412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226311_ok,t226312_ok,t226313_ok]
  decide +kernel
def t221411 : CertTree := (.conflictDup 4 6 7 9)
theorem t221411_ok : checkTreeNode 11 72 15 [1,6,3,0,5,14,2,11,8,4] [] [] t221411 = true := by
  decide +kernel
def t221410 : CertTree := (.conflictDup 1 4 7 10)
theorem t221410_ok : checkTreeNode 11 72 15 [1,6,3,14,5,0,2,11,8,4] [] [] t221410 = true := by
  decide +kernel
def t221409 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t221409_ok : checkTreeNode 11 72 15 [1,6,3,0,5,0,2,11,8,4] [14] [] t221409 = true := by
  decide +kernel
def t221408 : CertTree := (.conflictDup 4 6 6 8)
theorem t221408_ok : checkTreeNode 11 72 15 [1,6,3,0,5,11,2,14,8,4] [] [] t221408 = true := by
  decide +kernel
def t221407 : CertTree := (.branch false t226309 [(7,t226310)])
theorem t221407_ok : checkTreeNode 11 72 15 [1,6,3,14,5,11,2,0,8,4] [] [] t221407 = true := by
  dsimp only [t221407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226309_ok,t226310_ok]
  decide +kernel
def t221406 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t221406_ok : checkTreeNode 11 72 15 [1,6,3,0,5,11,2,0,8,4] [14] [] t221406 = true := by
  decide +kernel
def t221405 : CertTree := (.conflictDup 0 5 7 10)
theorem t221405_ok : checkTreeNode 11 72 15 [1,5,3,13,7,10,2,14,11,4] [] [] t221405 = true := by
  decide +kernel
def t221404 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221404_ok : checkTreeNode 11 72 15 [1,5,3,13,7,10,2,0,11,4] [14] [] t221404 = true := by
  decide +kernel
def t210125 : CertTree := (.branch false t221420 [(7,t221421)])
theorem t210125_ok : checkTreeNode 11 72 14 [1,12,3,7,11,6,2,0,5,4] [] [] t210125 = true := by
  dsimp only [t210125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221420_ok,t221421_ok]
  decide +kernel
def t210124 : CertTree := (.conflictDup 0 4 7 10)
theorem t210124_ok : checkTreeNode 11 72 14 [1,11,3,7,0,6,2,13,5,4] [] [] t210124 = true := by
  decide +kernel
def t210123 : CertTree := (.conflictDup 1 4 4 7)
theorem t210123_ok : checkTreeNode 11 72 14 [1,11,3,7,13,6,2,0,5,4] [] [] t210123 = true := by
  decide +kernel
def t210122 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210122_ok : checkTreeNode 11 72 14 [1,11,3,7,0,6,2,0,5,4] [13] [] t210122 = true := by
  decide +kernel
def t210121 : CertTree := (.conflictDup 4 7 7 10)
theorem t210121_ok : checkTreeNode 11 72 14 [1,7,3,0,6,13,2,12,5,4] [] [] t210121 = true := by
  decide +kernel
def t210120 : CertTree := (.conflictDup 1 4 6 10)
theorem t210120_ok : checkTreeNode 11 72 14 [1,7,3,13,6,0,2,12,5,4] [] [] t210120 = true := by
  decide +kernel
def t210119 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t210119_ok : checkTreeNode 11 72 14 [1,7,3,0,6,0,2,12,5,4] [13] [] t210119 = true := by
  decide +kernel
def t210118 : CertTree := (.conflictDup 4 6 7 9)
theorem t210118_ok : checkTreeNode 11 72 14 [1,7,3,0,6,12,2,13,5,4] [] [] t210118 = true := by
  decide +kernel
def t210117 : CertTree := (.advance 5 7 t221419)
theorem t210117_ok : checkTreeNode 11 72 14 [1,7,3,13,6,12,2,0,5,4] [] [] t210117 = true := by
  dsimp only [t210117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221419_ok]
  decide +kernel
def t210116 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t210116_ok : checkTreeNode 11 72 14 [1,7,3,0,6,12,2,0,5,4] [13] [] t210116 = true := by
  decide +kernel
def t210115 : CertTree := (.conflictDup 1 4 7 10)
theorem t210115_ok : checkTreeNode 11 72 14 [1,7,3,12,6,0,2,13,5,4] [] [] t210115 = true := by
  decide +kernel
def t210114 : CertTree := (.conflictDup 2 4 5 7)
theorem t210114_ok : checkTreeNode 11 72 14 [1,7,3,12,6,13,2,0,5,4] [] [] t210114 = true := by
  decide +kernel
def t210113 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t210113_ok : checkTreeNode 11 72 14 [1,7,3,12,6,0,2,0,5,4] [13] [] t210113 = true := by
  decide +kernel
def t210112 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t210112_ok : checkTreeNode 11 72 14 [1,8,3,0,0,5,2,13,6,4] [] [] t210112 = true := by
  decide +kernel
def t210111 : CertTree := (.branch false t221416 [(3,t221417),(7,t221418)])
theorem t210111_ok : checkTreeNode 11 72 14 [1,8,3,0,13,5,2,0,6,4] [] [] t210111 = true := by
  dsimp only [t210111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221416_ok,t221417_ok,t221418_ok]
  decide +kernel
def t210110 : CertTree := (.branch false t221413 [(4,t221414),(7,t221415)])
theorem t210110_ok : checkTreeNode 11 72 14 [1,8,3,13,0,5,2,0,6,4] [] [] t210110 = true := by
  dsimp only [t210110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221413_ok,t221414_ok,t221415_ok]
  decide +kernel
def t210109 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t210109_ok : checkTreeNode 11 72 14 [1,8,3,0,0,5,2,0,6,4] [13] [] t210109 = true := by
  decide +kernel
def t210108 : CertTree := (.advance 0 3 t221412)
theorem t210108_ok : checkTreeNode 11 72 14 [1,10,3,6,0,5,2,0,8,4] [] [] t210108 = true := by
  dsimp only [t210108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221412_ok]
  decide +kernel
def t210107 : CertTree := (.branch false t221409 [(3,t221410),(5,t221411)])
theorem t210107_ok : checkTreeNode 11 72 14 [1,6,3,0,5,0,2,11,8,4] [] [] t210107 = true := by
  dsimp only [t210107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221409_ok,t221410_ok,t221411_ok]
  decide +kernel
def t210106 : CertTree := (.branch false t221406 [(3,t221407),(7,t221408)])
theorem t210106_ok : checkTreeNode 11 72 14 [1,6,3,0,5,11,2,0,8,4] [] [] t210106 = true := by
  dsimp only [t210106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221406_ok,t221407_ok,t221408_ok]
  decide +kernel
def t210105 : CertTree := (.conflictDup 1 4 7 9)
theorem t210105_ok : checkTreeNode 11 72 14 [1,11,3,5,0,7,2,13,6,4] [] [] t210105 = true := by
  decide +kernel
def t210104 : CertTree := (.conflictDup 0 4 4 6)
theorem t210104_ok : checkTreeNode 11 72 14 [1,11,3,5,13,7,2,0,6,4] [] [] t210104 = true := by
  decide +kernel
def t210103 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210103_ok : checkTreeNode 11 72 14 [1,11,3,5,0,7,2,0,6,4] [13] [] t210103 = true := by
  decide +kernel
def t210102 : CertTree := (.conflictDup 5 7 8 10)
theorem t210102_ok : checkTreeNode 11 72 14 [1,5,3,0,7,13,2,10,11,4] [] [] t210102 = true := by
  decide +kernel
def t210101 : CertTree := (.conflictDup 1 4 7 9)
theorem t210101_ok : checkTreeNode 11 72 14 [1,5,3,13,7,0,2,10,11,4] [] [] t210101 = true := by
  decide +kernel
def t210100 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t210100_ok : checkTreeNode 11 72 14 [1,5,3,0,7,0,2,10,11,4] [13] [] t210100 = true := by
  decide +kernel
def t210099 : CertTree := (.conflictDup 6 8 8 10)
theorem t210099_ok : checkTreeNode 11 72 14 [1,5,3,0,7,10,2,13,11,4] [] [] t210099 = true := by
  decide +kernel
def t210098 : CertTree := (.branch false t221404 [(7,t221405)])
theorem t210098_ok : checkTreeNode 11 72 14 [1,5,3,13,7,10,2,0,11,4] [] [] t210098 = true := by
  dsimp only [t210098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221404_ok,t221405_ok]
  decide +kernel
def t210097 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t210097_ok : checkTreeNode 11 72 14 [1,5,3,0,7,10,2,0,11,4] [13] [] t210097 = true := by
  decide +kernel
def t188152 : CertTree := (.conflictDup 2 5 7 10)
theorem t188152_ok : checkTreeNode 11 72 13 [1,0,3,7,11,6,2,12,5,4] [] [] t188152 = true := by
  decide +kernel
def t188151 : CertTree := (.advance 0 2 t210125)
theorem t188151_ok : checkTreeNode 11 72 13 [1,12,3,7,11,6,2,0,5,4] [] [] t188151 = true := by
  dsimp only [t188151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210125_ok]
  decide +kernel
def t188150 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188150_ok : checkTreeNode 11 72 13 [1,0,3,7,11,6,2,0,5,4] [12] [] t188150 = true := by
  decide +kernel
def t188149 : CertTree := (.branch false t210122 [(4,t210123),(7,t210124)])
theorem t188149_ok : checkTreeNode 11 72 13 [1,11,3,7,0,6,2,0,5,4] [] [] t188149 = true := by
  dsimp only [t188149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210122_ok,t210123_ok,t210124_ok]
  decide +kernel
def t188148 : CertTree := (.branch false t210119 [(3,t210120),(5,t210121)])
theorem t188148_ok : checkTreeNode 11 72 13 [1,7,3,0,6,0,2,12,5,4] [] [] t188148 = true := by
  dsimp only [t188148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210119_ok,t210120_ok,t210121_ok]
  decide +kernel
def t188147 : CertTree := (.branch false t210116 [(3,t210117),(7,t210118)])
theorem t188147_ok : checkTreeNode 11 72 13 [1,7,3,0,6,12,2,0,5,4] [] [] t188147 = true := by
  dsimp only [t188147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210116_ok,t210117_ok,t210118_ok]
  decide +kernel
def t188146 : CertTree := (.branch false t210113 [(5,t210114),(7,t210115)])
theorem t188146_ok : checkTreeNode 11 72 13 [1,7,3,12,6,0,2,0,5,4] [] [] t188146 = true := by
  dsimp only [t188146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210113_ok,t210114_ok,t210115_ok]
  decide +kernel
def t188145 : CertTree := (.dual 7 [(1,p 0x2a520e44731468a41842082102)] [])
theorem t188145_ok : checkTreeNode 11 72 13 [1,7,3,0,6,0,2,0,5,4] [12] [] t188145 = true := by
  decide +kernel
def t188144 : CertTree := (.branch false t210109 [(3,t210110),(4,t210111),(7,t210112)])
theorem t188144_ok : checkTreeNode 11 72 13 [1,8,3,0,0,5,2,0,6,4] [] [] t188144 = true := by
  dsimp only [t188144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210109_ok,t210110_ok,t210111_ok,t210112_ok]
  decide +kernel
def t188143 : CertTree := (.advance 1 3 t210108)
theorem t188143_ok : checkTreeNode 11 72 13 [1,10,3,6,0,5,2,0,8,4] [] [] t188143 = true := by
  dsimp only [t188143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210108_ok]
  decide +kernel
def t188142 : CertTree := (.advance 6 8 t210107)
theorem t188142_ok : checkTreeNode 11 72 13 [1,6,3,0,5,0,2,11,8,4] [] [] t188142 = true := by
  dsimp only [t188142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210107_ok]
  decide +kernel
def t188141 : CertTree := (.advance 5 7 t210106)
theorem t188141_ok : checkTreeNode 11 72 13 [1,6,3,0,5,11,2,0,8,4] [] [] t188141 = true := by
  dsimp only [t188141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210106_ok]
  decide +kernel
def t188140 : CertTree := (.branch false t210103 [(4,t210104),(7,t210105)])
theorem t188140_ok : checkTreeNode 11 72 13 [1,11,3,5,0,7,2,0,6,4] [] [] t188140 = true := by
  dsimp only [t188140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210103_ok,t210104_ok,t210105_ok]
  decide +kernel
def t188139 : CertTree := (.conflictDup 5 7 8 10)
theorem t188139_ok : checkTreeNode 11 72 13 [1,5,3,0,7,12,2,11,10,4] [] [] t188139 = true := by
  decide +kernel
def t188138 : CertTree := (.conflictDup 0 4 7 9)
theorem t188138_ok : checkTreeNode 11 72 13 [1,5,3,12,7,0,2,11,10,4] [] [] t188138 = true := by
  decide +kernel
def t188137 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t188137_ok : checkTreeNode 11 72 13 [1,5,3,0,7,0,2,11,10,4] [12] [] t188137 = true := by
  decide +kernel
def t188136 : CertTree := (.conflictDup 6 8 8 10)
theorem t188136_ok : checkTreeNode 11 72 13 [1,5,3,0,7,11,2,12,10,4] [] [] t188136 = true := by
  decide +kernel
def t188135 : CertTree := (.conflictDup 1 4 4 7)
theorem t188135_ok : checkTreeNode 11 72 13 [1,5,3,12,7,11,2,0,10,4] [] [] t188135 = true := by
  decide +kernel
def t188134 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t188134_ok : checkTreeNode 11 72 13 [1,5,3,0,7,11,2,0,10,4] [12] [] t188134 = true := by
  decide +kernel
def t188133 : CertTree := (.branch false t210100 [(3,t210101),(5,t210102)])
theorem t188133_ok : checkTreeNode 11 72 13 [1,5,3,0,7,0,2,10,11,4] [] [] t188133 = true := by
  dsimp only [t188133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210100_ok,t210101_ok,t210102_ok]
  decide +kernel
def t188132 : CertTree := (.branch false t210097 [(3,t210098),(7,t210099)])
theorem t188132_ok : checkTreeNode 11 72 13 [1,5,3,0,7,10,2,0,11,4] [] [] t188132 = true := by
  dsimp only [t188132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210097_ok,t210098_ok,t210099_ok]
  decide +kernel
def t157551 : CertTree := (.dual 9218 [(196,p 0x26314814a3122082),(1177,p 0x1e314814a3122082),(196,p 0x1ca50e1882)] [])
theorem t157551_ok : checkTreeNode 11 72 12 [1,0,3,7,0,6,2,11,5,4] [] [] t157551 = true := by
  decide +kernel
def t157550 : CertTree := (.branch false t188150 [(1,t188151),(7,t188152)])
theorem t157550_ok : checkTreeNode 11 72 12 [1,0,3,7,11,6,2,0,5,4] [] [] t157550 = true := by
  dsimp only [t157550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188150_ok,t188151_ok,t188152_ok]
  decide +kernel
def t157549 : CertTree := (.advance 0 2 t188149)
theorem t157549_ok : checkTreeNode 11 72 12 [1,11,3,7,0,6,2,0,5,4] [] [] t157549 = true := by
  dsimp only [t157549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188149_ok]
  decide +kernel
def t157548 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t157548_ok : checkTreeNode 11 72 12 [1,0,3,7,0,6,2,0,5,4] [11] [] t157548 = true := by
  decide +kernel
def t157547 : CertTree := (.branch false t188145 [(3,t188146),(5,t188147),(7,t188148)])
theorem t157547_ok : checkTreeNode 11 72 12 [1,7,3,0,6,0,2,0,5,4] [] [] t157547 = true := by
  dsimp only [t157547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188145_ok,t188146_ok,t188147_ok,t188148_ok]
  decide +kernel
def t157546 : CertTree := (.advance 0 3 t188144)
theorem t157546_ok : checkTreeNode 11 72 12 [1,8,3,0,0,5,2,0,6,4] [] [] t157546 = true := by
  dsimp only [t157546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188144_ok]
  decide +kernel
def t157545 : CertTree := (.advance 8 10 t188143)
theorem t157545_ok : checkTreeNode 11 72 12 [1,10,3,6,0,5,2,0,8,4] [] [] t157545 = true := by
  dsimp only [t157545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188143_ok]
  decide +kernel
def t157544 : CertTree := (.advance 8 10 t188142)
theorem t157544_ok : checkTreeNode 11 72 12 [1,6,3,0,5,0,2,11,8,4] [] [] t157544 = true := by
  dsimp only [t157544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188142_ok]
  decide +kernel
def t157543 : CertTree := (.advance 8 10 t188141)
theorem t157543_ok : checkTreeNode 11 72 12 [1,6,3,0,5,11,2,0,8,4] [] [] t157543 = true := by
  dsimp only [t157543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188141_ok]
  decide +kernel
def t157542 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t157542_ok : checkTreeNode 11 72 12 [1,6,3,11,5,0,2,0,8,4] [] [] t157542 = true := by
  decide +kernel
def t157541 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t157541_ok : checkTreeNode 11 72 12 [1,6,3,0,5,0,2,0,8,4] [11] [] t157541 = true := by
  decide +kernel
def t157540 : CertTree := (.dual 10003 [(53,p 0x1e39481ca31a3082),(263,p 0x1e314818a3122082),(1000,p 0x1e314814a3122082),(263,p 0x1a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t157540_ok : checkTreeNode 11 72 12 [1,0,3,5,0,7,2,11,6,4] [] [] t157540 = true := by
  decide +kernel
def t157539 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t157539_ok : checkTreeNode 11 72 12 [1,0,3,5,11,7,2,0,6,4] [] [] t157539 = true := by
  decide +kernel
def t157538 : CertTree := (.advance 0 2 t188140)
theorem t157538_ok : checkTreeNode 11 72 12 [1,11,3,5,0,7,2,0,6,4] [] [] t157538 = true := by
  dsimp only [t157538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188140_ok]
  decide +kernel
def t157537 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t157537_ok : checkTreeNode 11 72 12 [1,0,3,5,0,7,2,0,6,4] [11] [] t157537 = true := by
  decide +kernel
def t157536 : CertTree := (.branch false t188137 [(3,t188138),(5,t188139)])
theorem t157536_ok : checkTreeNode 11 72 12 [1,5,3,0,7,0,2,11,10,4] [] [] t157536 = true := by
  dsimp only [t157536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188137_ok,t188138_ok,t188139_ok]
  decide +kernel
def t157535 : CertTree := (.branch false t188134 [(3,t188135),(7,t188136)])
theorem t157535_ok : checkTreeNode 11 72 12 [1,5,3,0,7,11,2,0,10,4] [] [] t157535 = true := by
  dsimp only [t157535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188134_ok,t188135_ok,t188136_ok]
  decide +kernel
def t157534 : CertTree := (.conflictDup 2 4 8 10)
theorem t157534_ok : checkTreeNode 11 72 12 [1,5,3,11,7,0,2,0,10,4] [] [] t157534 = true := by
  decide +kernel
def t157533 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t157533_ok : checkTreeNode 11 72 12 [1,5,3,0,7,0,2,0,10,4] [11] [] t157533 = true := by
  decide +kernel
def t157532 : CertTree := (.advance 6 8 t188133)
theorem t157532_ok : checkTreeNode 11 72 12 [1,5,3,0,7,0,2,10,11,4] [] [] t157532 = true := by
  dsimp only [t157532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188133_ok]
  decide +kernel
def t157531 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t157531_ok : checkTreeNode 11 72 12 [1,5,3,0,7,11,2,10,0,4] [] [] t157531 = true := by
  decide +kernel
def t157530 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t157530_ok : checkTreeNode 11 72 12 [1,5,3,11,7,0,2,10,0,4] [] [] t157530 = true := by
  decide +kernel
def t157529 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t157529_ok : checkTreeNode 11 72 12 [1,5,3,0,7,0,2,10,0,4] [11] [] t157529 = true := by
  decide +kernel
def t157528 : CertTree := (.advance 5 7 t188132)
theorem t157528_ok : checkTreeNode 11 72 12 [1,5,3,0,7,10,2,0,11,4] [] [] t157528 = true := by
  dsimp only [t157528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188132_ok]
  decide +kernel
def t157527 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t157527_ok : checkTreeNode 11 72 12 [1,5,3,0,7,10,2,11,0,4] [] [] t157527 = true := by
  decide +kernel
def t157526 : CertTree := (.conflictDup 1 4 4 7)
theorem t157526_ok : checkTreeNode 11 72 12 [1,5,3,11,7,10,2,0,0,4] [] [] t157526 = true := by
  decide +kernel
def t157525 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t157525_ok : checkTreeNode 11 72 12 [1,5,3,0,7,10,2,0,0,4] [11] [] t157525 = true := by
  decide +kernel
def t120539 : CertTree := (.conflictDup 4 7 7 9)
theorem t120539_ok : checkTreeNode 11 72 11 [1,0,3,0,7,6,2,10,5,4] [] [] t120539 = true := by
  decide +kernel
def t120538 : CertTree := (.conflictDup 2 4 4 6)
theorem t120538_ok : checkTreeNode 11 72 11 [1,0,3,10,7,6,2,0,5,4] [] [] t120538 = true := by
  decide +kernel
def t120537 : CertTree := (.conflictDup 1 3 4 6)
theorem t120537_ok : checkTreeNode 11 72 11 [1,10,3,0,7,6,2,0,5,4] [] [] t120537 = true := by
  decide +kernel
def t120536 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t120536_ok : checkTreeNode 11 72 11 [1,0,3,0,7,6,2,0,5,4] [10] [] t120536 = true := by
  decide +kernel
def t120535 : CertTree := (.branch false t157548 [(1,t157549),(4,t157550),(7,t157551)])
theorem t120535_ok : checkTreeNode 11 72 11 [1,0,3,7,0,6,2,0,5,4] [] [] t120535 = true := by
  dsimp only [t120535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157548_ok,t157549_ok,t157550_ok,t157551_ok]
  decide +kernel
def t120534 : CertTree := (.advance 0 3 t157547)
theorem t120534_ok : checkTreeNode 11 72 11 [1,7,3,0,6,0,2,0,5,4] [] [] t120534 = true := by
  dsimp only [t120534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157547_ok]
  decide +kernel
def t120533 : CertTree := (.advance 1 3 t157546)
theorem t120533_ok : checkTreeNode 11 72 11 [1,8,3,0,0,5,2,0,6,4] [] [] t120533 = true := by
  dsimp only [t120533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157546_ok]
  decide +kernel
def t120532 : CertTree := (.conflictDup 6 8 8 10)
theorem t120532_ok : checkTreeNode 11 72 11 [1,0,3,6,0,5,2,10,8,4] [] [] t120532 = true := by
  decide +kernel
def t120531 : CertTree := (.dual 8 [(1,p 0x54a41c420c2105162882)] [])
theorem t120531_ok : checkTreeNode 11 72 11 [1,0,3,6,10,5,2,0,8,4] [] [] t120531 = true := by
  decide +kernel
def t120530 : CertTree := (.advance 0 2 t157545)
theorem t120530_ok : checkTreeNode 11 72 11 [1,10,3,6,0,5,2,0,8,4] [] [] t120530 = true := by
  dsimp only [t120530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157545_ok]
  decide +kernel
def t120529 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t120529_ok : checkTreeNode 11 72 11 [1,0,3,6,0,5,2,0,8,4] [10] [] t120529 = true := by
  decide +kernel
def t120528 : CertTree := (.branch false t157541 [(3,t157542),(5,t157543),(7,t157544)])
theorem t120528_ok : checkTreeNode 11 72 11 [1,6,3,0,5,0,2,0,8,4] [] [] t120528 = true := by
  dsimp only [t120528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157541_ok,t157542_ok,t157543_ok,t157544_ok]
  decide +kernel
def t120527 : CertTree := (.branch false t157537 [(1,t157538),(4,t157539),(7,t157540)])
theorem t120527_ok : checkTreeNode 11 72 11 [1,0,3,5,0,7,2,0,6,4] [] [] t120527 = true := by
  dsimp only [t120527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157537_ok,t157538_ok,t157539_ok,t157540_ok]
  decide +kernel
def t120526 : CertTree := (.branch false t157533 [(3,t157534),(5,t157535),(7,t157536)])
theorem t120526_ok : checkTreeNode 11 72 11 [1,5,3,0,7,0,2,0,10,4] [] [] t120526 = true := by
  dsimp only [t120526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157533_ok,t157534_ok,t157535_ok,t157536_ok]
  decide +kernel
def t120525 : CertTree := (.branch false t157529 [(3,t157530),(5,t157531),(8,t157532)])
theorem t120525_ok : checkTreeNode 11 72 11 [1,5,3,0,7,0,2,10,0,4] [] [] t120525 = true := by
  dsimp only [t120525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157529_ok,t157530_ok,t157531_ok,t157532_ok]
  decide +kernel
def t120524 : CertTree := (.branch false t157525 [(3,t157526),(7,t157527),(8,t157528)])
theorem t120524_ok : checkTreeNode 11 72 11 [1,5,3,0,7,10,2,0,0,4] [] [] t120524 = true := by
  dsimp only [t120524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157525_ok,t157526_ok,t157527_ok,t157528_ok]
  decide +kernel
def t120523 : CertTree := (.dual 10000 [(3333,p 0x55121071e318a),(3334,p 0x264210)] [])
theorem t120523_ok : checkTreeNode 11 72 11 [1,5,3,10,7,0,2,0,0,4] [] [] t120523 = true := by
  decide +kernel
def t120522 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t120522_ok : checkTreeNode 11 72 11 [1,5,3,0,7,0,2,0,0,4] [10] [] t120522 = true := by
  decide +kernel
def t81984 : CertTree := (.branch false t120536 [(1,t120537),(3,t120538),(7,t120539)])
theorem t81984_ok : checkTreeNode 11 72 10 [1,0,3,0,7,6,2,0,5,4] [] [] t81984 = true := by
  dsimp only [t81984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120536_ok,t120537_ok,t120538_ok,t120539_ok]
  decide +kernel
def t81983 : CertTree := (.advance 2 4 t120535)
theorem t81983_ok : checkTreeNode 11 72 10 [1,0,3,7,0,6,2,0,5,4] [] [] t81983 = true := by
  dsimp only [t81983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120535_ok]
  decide +kernel
def t81982 : CertTree := (.advance 1 3 t120534)
theorem t81982_ok : checkTreeNode 11 72 10 [1,7,3,0,6,0,2,0,5,4] [] [] t81982 = true := by
  dsimp only [t81982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120534_ok]
  decide +kernel
def t81981 : CertTree := (.conflictDup 4 7 7 9)
theorem t81981_ok : checkTreeNode 11 72 10 [1,0,3,0,8,5,2,9,6,4] [] [] t81981 = true := by
  decide +kernel
def t81980 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t81980_ok : checkTreeNode 11 72 10 [1,0,3,9,8,5,2,0,6,4] [] [] t81980 = true := by
  decide +kernel
def t81979 : CertTree := (.conflictDup 0 2 8 10)
theorem t81979_ok : checkTreeNode 11 72 10 [1,9,3,0,8,5,2,0,6,4] [] [] t81979 = true := by
  decide +kernel
def t81978 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t81978_ok : checkTreeNode 11 72 10 [1,0,3,0,8,5,2,0,6,4] [9] [] t81978 = true := by
  decide +kernel
def t81977 : CertTree := (.conflictDup 2 4 6 8)
theorem t81977_ok : checkTreeNode 11 72 10 [1,0,3,8,0,5,2,9,6,4] [] [] t81977 = true := by
  decide +kernel
def t81976 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882),(1,p 0xa1082)] [])
theorem t81976_ok : checkTreeNode 11 72 10 [1,0,3,8,9,5,2,0,6,4] [] [] t81976 = true := by
  decide +kernel
def t81975 : CertTree := (.conflictDup 0 2 8 10)
theorem t81975_ok : checkTreeNode 11 72 10 [1,9,3,8,0,5,2,0,6,4] [] [] t81975 = true := by
  decide +kernel
def t81974 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81974_ok : checkTreeNode 11 72 10 [1,0,3,8,0,5,2,0,6,4] [9] [] t81974 = true := by
  decide +kernel
def t81973 : CertTree := (.advance 8 10 t120533)
theorem t81973_ok : checkTreeNode 11 72 10 [1,8,3,0,0,5,2,0,6,4] [] [] t81973 = true := by
  dsimp only [t81973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120533_ok]
  decide +kernel
def t81972 : CertTree := (.conflictDup 4 6 6 8)
theorem t81972_ok : checkTreeNode 11 72 10 [1,0,3,0,6,5,2,9,8,4] [] [] t81972 = true := by
  decide +kernel
def t81971 : CertTree := (.conflictDup 2 4 8 10)
theorem t81971_ok : checkTreeNode 11 72 10 [1,0,3,9,6,5,2,0,8,4] [] [] t81971 = true := by
  decide +kernel
def t81970 : CertTree := (.conflictDup 1 3 8 10)
theorem t81970_ok : checkTreeNode 11 72 10 [1,9,3,0,6,5,2,0,8,4] [] [] t81970 = true := by
  decide +kernel
def t81969 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t81969_ok : checkTreeNode 11 72 10 [1,0,3,0,6,5,2,0,8,4] [9] [] t81969 = true := by
  decide +kernel
def t81968 : CertTree := (.branch false t120529 [(1,t120530),(4,t120531),(7,t120532)])
theorem t81968_ok : checkTreeNode 11 72 10 [1,0,3,6,0,5,2,0,8,4] [] [] t81968 = true := by
  dsimp only [t81968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120529_ok,t120530_ok,t120531_ok,t120532_ok]
  decide +kernel
def t81967 : CertTree := (.advance 0 3 t120528)
theorem t81967_ok : checkTreeNode 11 72 10 [1,6,3,0,5,0,2,0,8,4] [] [] t81967 = true := by
  dsimp only [t81967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120528_ok]
  decide +kernel
def t81966 : CertTree := (.advance 8 10 t120527)
theorem t81966_ok : checkTreeNode 11 72 10 [1,0,3,5,0,7,2,0,6,4] [] [] t81966 = true := by
  dsimp only [t81966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120527_ok]
  decide +kernel
def t81965 : CertTree := (.conflictDup 2 5 7 9)
theorem t81965_ok : checkTreeNode 11 72 10 [1,0,3,5,7,0,2,9,6,4] [] [] t81965 = true := by
  decide +kernel
def t81964 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t81964_ok : checkTreeNode 11 72 10 [1,0,3,5,7,9,2,0,6,4] [] [] t81964 = true := by
  decide +kernel
def t81963 : CertTree := (.conflictDup 0 2 8 10)
theorem t81963_ok : checkTreeNode 11 72 10 [1,9,3,5,7,0,2,0,6,4] [] [] t81963 = true := by
  decide +kernel
def t81962 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t81962_ok : checkTreeNode 11 72 10 [1,0,3,5,7,0,2,0,6,4] [9] [] t81962 = true := by
  decide +kernel
def t81961 : CertTree := (.branch false t120522 [(3,t120523),(5,t120524),(7,t120525),(8,t120526)])
theorem t81961_ok : checkTreeNode 11 72 10 [1,5,3,0,7,0,2,0,0,4] [] [] t81961 = true := by
  dsimp only [t81961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120522_ok,t120523_ok,t120524_ok,t120525_ok,t120526_ok]
  decide +kernel
def t48101 : CertTree := (.advance 8 10 t81984)
theorem t48101_ok : checkTreeNode 11 72 9 [1,0,3,0,7,6,2,0,5,4] [] [] t48101 = true := by
  dsimp only [t48101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81984_ok]
  decide +kernel
def t48100 : CertTree := (.advance 8 10 t81983)
theorem t48100_ok : checkTreeNode 11 72 9 [1,0,3,7,0,6,2,0,5,4] [] [] t48100 = true := by
  dsimp only [t48100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81983_ok]
  decide +kernel
def t48099 : CertTree := (.conflictDup 3 5 7 9)
theorem t48099_ok : checkTreeNode 11 72 9 [1,0,3,7,6,0,2,8,5,4] [] [] t48099 = true := by
  decide +kernel
def t48098 : CertTree := (.conflictDup 2 4 5 7)
theorem t48098_ok : checkTreeNode 11 72 9 [1,0,3,7,6,8,2,0,5,4] [] [] t48098 = true := by
  decide +kernel
def t48097 : CertTree := (.conflictDup 0 2 8 10)
theorem t48097_ok : checkTreeNode 11 72 9 [1,8,3,7,6,0,2,0,5,4] [] [] t48097 = true := by
  decide +kernel
def t48096 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t48096_ok : checkTreeNode 11 72 9 [1,0,3,7,6,0,2,0,5,4] [8] [] t48096 = true := by
  decide +kernel
def t48095 : CertTree := (.advance 8 10 t81982)
theorem t48095_ok : checkTreeNode 11 72 9 [1,7,3,0,6,0,2,0,5,4] [] [] t48095 = true := by
  dsimp only [t48095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81982_ok]
  decide +kernel
def t48094 : CertTree := (.conflictDup 6 8 8 10)
theorem t48094_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,2,8,6,4] [] [] t48094 = true := by
  decide +kernel
def t48093 : CertTree := (.branch false t81978 [(1,t81979),(3,t81980),(7,t81981)])
theorem t48093_ok : checkTreeNode 11 72 9 [1,0,3,0,8,5,2,0,6,4] [] [] t48093 = true := by
  dsimp only [t48093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81978_ok,t81979_ok,t81980_ok,t81981_ok]
  decide +kernel
def t48092 : CertTree := (.branch false t81974 [(1,t81975),(4,t81976),(7,t81977)])
theorem t48092_ok : checkTreeNode 11 72 9 [1,0,3,8,0,5,2,0,6,4] [] [] t48092 = true := by
  dsimp only [t48092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81974_ok,t81975_ok,t81976_ok,t81977_ok]
  decide +kernel
def t48091 : CertTree := (.advance 0 2 t81973)
theorem t48091_ok : checkTreeNode 11 72 9 [1,8,3,0,0,5,2,0,6,4] [] [] t48091 = true := by
  dsimp only [t48091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81973_ok]
  decide +kernel
def t48090 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48090_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,2,0,6,4] [8] [] t48090 = true := by
  decide +kernel
def t48089 : CertTree := (.branch false t81969 [(1,t81970),(3,t81971),(7,t81972)])
theorem t48089_ok : checkTreeNode 11 72 9 [1,0,3,0,6,5,2,0,8,4] [] [] t48089 = true := by
  dsimp only [t48089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81969_ok,t81970_ok,t81971_ok,t81972_ok]
  decide +kernel
def t48088 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t48088_ok : checkTreeNode 11 72 9 [1,0,3,0,6,5,2,8,0,4] [] [] t48088 = true := by
  decide +kernel
def t48087 : CertTree := (.conflictDup 2 4 4 6)
theorem t48087_ok : checkTreeNode 11 72 9 [1,0,3,8,6,5,2,0,0,4] [] [] t48087 = true := by
  decide +kernel
def t48086 : CertTree := (.conflictDup 1 3 4 6)
theorem t48086_ok : checkTreeNode 11 72 9 [1,8,3,0,6,5,2,0,0,4] [] [] t48086 = true := by
  decide +kernel
def t48085 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t48085_ok : checkTreeNode 11 72 9 [1,0,3,0,6,5,2,0,0,4] [8] [] t48085 = true := by
  decide +kernel
def t48084 : CertTree := (.advance 2 4 t81968)
theorem t48084_ok : checkTreeNode 11 72 9 [1,0,3,6,0,5,2,0,8,4] [] [] t48084 = true := by
  dsimp only [t48084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81968_ok]
  decide +kernel
def t48083 : CertTree := (.dual 10 [(1,p 0x54a4a0524e292622394818a3122082),(1,p 0x525214a50e1882)] [])
theorem t48083_ok : checkTreeNode 11 72 9 [1,0,3,6,0,5,2,8,0,4] [] [] t48083 = true := by
  decide +kernel
def t48082 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t48082_ok : checkTreeNode 11 72 9 [1,0,3,6,8,5,2,0,0,4] [] [] t48082 = true := by
  decide +kernel
def t48081 : CertTree := (.conflictDup 0 2 2 4)
theorem t48081_ok : checkTreeNode 11 72 9 [1,8,3,6,0,5,2,0,0,4] [] [] t48081 = true := by
  decide +kernel
def t48080 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t48080_ok : checkTreeNode 11 72 9 [1,0,3,6,0,5,2,0,0,4] [8] [] t48080 = true := by
  decide +kernel
def t48079 : CertTree := (.conflictDup 6 8 8 10)
theorem t48079_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,2,8,6,4] [] [] t48079 = true := by
  decide +kernel
def t48078 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t48078_ok : checkTreeNode 11 72 9 [1,0,3,8,5,7,2,0,6,4] [] [] t48078 = true := by
  decide +kernel
def t48077 : CertTree := (.conflictDup 0 2 5 7)
theorem t48077_ok : checkTreeNode 11 72 9 [1,8,3,0,5,7,2,0,6,4] [] [] t48077 = true := by
  decide +kernel
def t48076 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t48076_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,2,0,6,4] [8] [] t48076 = true := by
  decide +kernel
def t48075 : CertTree := (.advance 1 3 t81967)
theorem t48075_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,2,0,8,4] [] [] t48075 = true := by
  dsimp only [t48075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81967_ok]
  decide +kernel
def t48074 : CertTree := (.conflictDup 0 3 6 8)
theorem t48074_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,2,8,0,4] [] [] t48074 = true := by
  decide +kernel
def t48073 : CertTree := (.conflictDup 0 3 5 7)
theorem t48073_ok : checkTreeNode 11 72 9 [1,6,3,0,5,8,2,0,0,4] [] [] t48073 = true := by
  decide +kernel
def t48072 : CertTree := (.dual 10 [(1,p 0xaaa520e4473143188),(1,p 0x55321071e398a)] [])
theorem t48072_ok : checkTreeNode 11 72 9 [1,6,3,8,5,0,2,0,0,4] [] [] t48072 = true := by
  decide +kernel
def t48071 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t48071_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,2,0,0,4] [8] [] t48071 = true := by
  decide +kernel
def t48070 : CertTree := (.advance 5 7 t81966)
theorem t48070_ok : checkTreeNode 11 72 9 [1,0,3,5,0,7,2,0,6,4] [] [] t48070 = true := by
  dsimp only [t48070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81966_ok]
  decide +kernel
def t48069 : CertTree := (.branch false t81962 [(1,t81963),(5,t81964),(7,t81965)])
theorem t48069_ok : checkTreeNode 11 72 9 [1,0,3,5,7,0,2,0,6,4] [] [] t48069 = true := by
  dsimp only [t48069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81962_ok,t81963_ok,t81964_ok,t81965_ok]
  decide +kernel
def t48068 : CertTree := (.advance 0 3 t81961)
theorem t48068_ok : checkTreeNode 11 72 9 [1,5,3,0,7,0,2,0,0,4] [] [] t48068 = true := by
  dsimp only [t48068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81961_ok]
  decide +kernel
def t24231 : CertTree := (.conflictDup 6 8 8 10)
theorem t24231_ok : checkTreeNode 11 72 8 [1,0,3,0,0,6,2,7,5,4] [] [] t24231 = true := by
  decide +kernel
def t24230 : CertTree := (.advance 5 7 t48101)
theorem t24230_ok : checkTreeNode 11 72 8 [1,0,3,0,7,6,2,0,5,4] [] [] t24230 = true := by
  dsimp only [t24230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48101_ok]
  decide +kernel
def t24229 : CertTree := (.advance 5 7 t48100)
theorem t24229_ok : checkTreeNode 11 72 8 [1,0,3,7,0,6,2,0,5,4] [] [] t24229 = true := by
  dsimp only [t24229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48100_ok]
  decide +kernel
def t24228 : CertTree := (.conflictDup 0 2 5 7)
theorem t24228_ok : checkTreeNode 11 72 8 [1,7,3,0,0,6,2,0,5,4] [] [] t24228 = true := by
  decide +kernel
def t24227 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t24227_ok : checkTreeNode 11 72 8 [1,0,3,0,0,6,2,0,5,4] [7] [] t24227 = true := by
  decide +kernel
def t24226 : CertTree := (.conflictDup 6 8 8 10)
theorem t24226_ok : checkTreeNode 11 72 8 [1,0,3,0,6,0,2,7,5,4] [] [] t24226 = true := by
  decide +kernel
def t24225 : CertTree := (.conflictDup 5 7 8 10)
theorem t24225_ok : checkTreeNode 11 72 8 [1,0,3,0,6,7,2,0,5,4] [] [] t24225 = true := by
  decide +kernel
def t24224 : CertTree := (.branch false t48096 [(1,t48097),(5,t48098),(7,t48099)])
theorem t24224_ok : checkTreeNode 11 72 8 [1,0,3,7,6,0,2,0,5,4] [] [] t24224 = true := by
  dsimp only [t24224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48096_ok,t48097_ok,t48098_ok,t48099_ok]
  decide +kernel
def t24223 : CertTree := (.advance 0 2 t48095)
theorem t24223_ok : checkTreeNode 11 72 8 [1,7,3,0,6,0,2,0,5,4] [] [] t24223 = true := by
  dsimp only [t24223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48095_ok]
  decide +kernel
def t24222 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24222_ok : checkTreeNode 11 72 8 [1,0,3,0,6,0,2,0,5,4] [7] [] t24222 = true := by
  decide +kernel
def t24221 : CertTree := (.branch false t48090 [(1,t48091),(3,t48092),(4,t48093),(7,t48094)])
theorem t24221_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,2,0,6,4] [] [] t24221 = true := by
  dsimp only [t24221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48090_ok,t48091_ok,t48092_ok,t48093_ok,t48094_ok]
  decide +kernel
def t24220 : CertTree := (.branch false t48085 [(1,t48086),(3,t48087),(7,t48088),(8,t48089)])
theorem t24220_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,2,0,0,4] [] [] t24220 = true := by
  dsimp only [t24220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48085_ok,t48086_ok,t48087_ok,t48088_ok,t48089_ok]
  decide +kernel
def t24219 : CertTree := (.branch false t48080 [(1,t48081),(4,t48082),(7,t48083),(8,t48084)])
theorem t24219_ok : checkTreeNode 11 72 8 [1,0,3,6,0,5,2,0,0,4] [] [] t24219 = true := by
  dsimp only [t24219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48080_ok,t48081_ok,t48082_ok,t48083_ok,t48084_ok]
  decide +kernel
def t24218 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24218_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,2,7,6,4] [] [] t24218 = true := by
  decide +kernel
def t24217 : CertTree := (.branch false t48076 [(1,t48077),(3,t48078),(7,t48079)])
theorem t24217_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,2,0,6,4] [] [] t24217 = true := by
  dsimp only [t24217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48076_ok,t48077_ok,t48078_ok,t48079_ok]
  decide +kernel
def t24216 : CertTree := (.conflictDup 2 4 8 10)
theorem t24216_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,2,0,6,4] [] [] t24216 = true := by
  decide +kernel
def t24215 : CertTree := (.conflictDup 1 3 8 10)
theorem t24215_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,2,0,6,4] [] [] t24215 = true := by
  decide +kernel
def t24214 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24214_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,2,0,6,4] [7] [] t24214 = true := by
  decide +kernel
def t24213 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24213_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,2,6,7,4] [] [] t24213 = true := by
  decide +kernel
def t24212 : CertTree := (.dual 5002 [(80,p 0x54a4a0524e292614928f1c831e3882),(319,p 0x54a4a0524e292612928f1c83122082),(532,p 0x525210840e1882)] [])
theorem t24212_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,2,6,0,4] [] [] t24212 = true := by
  decide +kernel
def t24211 : CertTree := (.dual 8 [(1,p 0x2a5250292722418a1cc4162882),(2,p 0x4a52)] [])
theorem t24211_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,2,6,0,4] [] [] t24211 = true := by
  decide +kernel
def t24210 : CertTree := (.conflictDup 0 2 6 8)
theorem t24210_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,2,6,0,4] [] [] t24210 = true := by
  decide +kernel
def t24209 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t24209_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,2,6,0,4] [7] [] t24209 = true := by
  decide +kernel
def t24208 : CertTree := (.conflictDup 4 6 8 10)
theorem t24208_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,2,0,7,4] [] [] t24208 = true := by
  decide +kernel
def t24207 : CertTree := (.dual 5002 [(80,p 0x54a4a0524e292614928f1c831e3882),(319,p 0x54a4a0524e292612928f1c83122082),(532,p 0x525210840e1882)] [])
theorem t24207_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,2,7,0,4] [] [] t24207 = true := by
  decide +kernel
def t24206 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t24206_ok : checkTreeNode 11 72 8 [1,0,3,7,5,6,2,0,0,4] [] [] t24206 = true := by
  decide +kernel
def t24205 : CertTree := (.conflictDup 0 2 5 7)
theorem t24205_ok : checkTreeNode 11 72 8 [1,7,3,0,5,6,2,0,0,4] [] [] t24205 = true := by
  decide +kernel
def t24204 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t24204_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,2,0,0,4] [7] [] t24204 = true := by
  decide +kernel
def t24203 : CertTree := (.branch false t48071 [(3,t48072),(5,t48073),(7,t48074),(8,t48075)])
theorem t24203_ok : checkTreeNode 11 72 8 [1,6,3,0,5,0,2,0,0,4] [] [] t24203 = true := by
  dsimp only [t24203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48071_ok,t48072_ok,t48073_ok,t48074_ok,t48075_ok]
  decide +kernel
def t24202 : CertTree := (.dual 10002 [(714,p 0x99e314814a3122082),(715,p 0x89a314814a3122082),(714,p 0x796294814a30a1082)] [])
theorem t24202_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,2,7,6,4] [] [] t24202 = true := by
  decide +kernel
def t24201 : CertTree := (.advance 2 4 t48070)
theorem t24201_ok : checkTreeNode 11 72 8 [1,0,3,5,0,7,2,0,6,4] [] [] t24201 = true := by
  dsimp only [t24201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48070_ok]
  decide +kernel
def t24200 : CertTree := (.advance 2 4 t48069)
theorem t24200_ok : checkTreeNode 11 72 8 [1,0,3,5,7,0,2,0,6,4] [] [] t24200 = true := by
  dsimp only [t24200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48069_ok]
  decide +kernel
def t24199 : CertTree := (.conflictDup 1 3 8 10)
theorem t24199_ok : checkTreeNode 11 72 8 [1,7,3,5,0,0,2,0,6,4] [] [] t24199 = true := by
  decide +kernel
def t24198 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t24198_ok : checkTreeNode 11 72 8 [1,0,3,5,0,0,2,0,6,4] [7] [] t24198 = true := by
  decide +kernel
def t24197 : CertTree := (.dual 2 [(1,p 0x1121071e5922106),(1,p 0x294a)] [])
theorem t24197_ok : checkTreeNode 11 72 8 [1,5,3,0,0,0,2,0,7,4] [] [] t24197 = true := by
  decide +kernel
def t24196 : CertTree := (.conflictDup 0 3 6 8)
theorem t24196_ok : checkTreeNode 11 72 8 [1,5,3,0,0,0,2,7,0,4] [] [] t24196 = true := by
  decide +kernel
def t24195 : CertTree := (.conflictDup 0 3 5 7)
theorem t24195_ok : checkTreeNode 11 72 8 [1,5,3,0,0,7,2,0,0,4] [] [] t24195 = true := by
  decide +kernel
def t24194 : CertTree := (.advance 1 3 t48068)
theorem t24194_ok : checkTreeNode 11 72 8 [1,5,3,0,7,0,2,0,0,4] [] [] t24194 = true := by
  dsimp only [t24194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48068_ok]
  decide +kernel
def t24193 : CertTree := (.dual 10000 [(323,p 0x2aa9283913452902946),(322,p 0x2aa92838f3452902946),(323,p 0x154c941c79a2948),(1613,p 0x1544841c79a2948),(645,p 0x1544841c7962948),(322,p 0x55121071e294a)] [])
theorem t24193_ok : checkTreeNode 11 72 8 [1,5,3,7,0,0,2,0,0,4] [] [] t24193 = true := by
  decide +kernel
def t24192 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t24192_ok : checkTreeNode 11 72 8 [1,5,3,0,0,0,2,0,0,4] [7] [] t24192 = true := by
  decide +kernel
def t9592 : CertTree := (.dual 10001 [(1667,p 0x113cb14830e1882),(833,p 0xf2cb10830e1882)] [])
theorem t9592_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,2,6,5,4] [] [] t9592 = true := by
  decide +kernel
def t9591 : CertTree := (.branch false t24227 [(1,t24228),(3,t24229),(4,t24230),(7,t24231)])
theorem t9591_ok : checkTreeNode 11 72 7 [1,0,3,0,0,6,2,0,5,4] [] [] t9591 = true := by
  dsimp only [t9591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24227_ok,t24228_ok,t24229_ok,t24230_ok,t24231_ok]
  decide +kernel
def t9590 : CertTree := (.branch false t24222 [(1,t24223),(3,t24224),(5,t24225),(7,t24226)])
theorem t9590_ok : checkTreeNode 11 72 7 [1,0,3,0,6,0,2,0,5,4] [] [] t9590 = true := by
  dsimp only [t9590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24222_ok,t24223_ok,t24224_ok,t24225_ok,t24226_ok]
  decide +kernel
def t9589 : CertTree := (.conflictDup 2 4 8 10)
theorem t9589_ok : checkTreeNode 11 72 7 [1,0,3,6,0,0,2,0,5,4] [] [] t9589 = true := by
  decide +kernel
def t9588 : CertTree := (.conflictDup 1 3 8 10)
theorem t9588_ok : checkTreeNode 11 72 7 [1,6,3,0,0,0,2,0,5,4] [] [] t9588 = true := by
  decide +kernel
def t9587 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t9587_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,2,0,5,4] [6] [] t9587 = true := by
  decide +kernel
def t9586 : CertTree := (.advance 5 7 t24221)
theorem t9586_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,2,0,6,4] [] [] t9586 = true := by
  dsimp only [t9586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24221_ok]
  decide +kernel
def t9585 : CertTree := (.dual 10 [(1,p 0xa94940a49c4a4c44d1883122082),(1,p 0x2a4a5034910830e1882)] [])
theorem t9585_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,2,6,0,4] [] [] t9585 = true := by
  decide +kernel
def t9584 : CertTree := (.advance 5 7 t24220)
theorem t9584_ok : checkTreeNode 11 72 7 [1,0,3,0,6,5,2,0,0,4] [] [] t9584 = true := by
  dsimp only [t9584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24220_ok]
  decide +kernel
def t9583 : CertTree := (.advance 5 7 t24219)
theorem t9583_ok : checkTreeNode 11 72 7 [1,0,3,6,0,5,2,0,0,4] [] [] t9583 = true := by
  dsimp only [t9583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24219_ok]
  decide +kernel
def t9582 : CertTree := (.conflictDup 0 2 5 7)
theorem t9582_ok : checkTreeNode 11 72 7 [1,6,3,0,0,5,2,0,0,4] [] [] t9582 = true := by
  decide +kernel
def t9581 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t9581_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,2,0,0,4] [6] [] t9581 = true := by
  decide +kernel
def t9580 : CertTree := (.branch false t24214 [(1,t24215),(3,t24216),(5,t24217),(7,t24218)])
theorem t9580_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,2,0,6,4] [] [] t9580 = true := by
  dsimp only [t9580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24214_ok,t24215_ok,t24216_ok,t24217_ok,t24218_ok]
  decide +kernel
def t9579 : CertTree := (.branch false t24209 [(1,t24210),(3,t24211),(5,t24212),(8,t24213)])
theorem t9579_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,2,6,0,4] [] [] t9579 = true := by
  dsimp only [t9579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24209_ok,t24210_ok,t24211_ok,t24212_ok,t24213_ok]
  decide +kernel
def t9578 : CertTree := (.branch false t24204 [(1,t24205),(3,t24206),(7,t24207),(8,t24208)])
theorem t9578_ok : checkTreeNode 11 72 7 [1,0,3,0,5,6,2,0,0,4] [] [] t9578 = true := by
  dsimp only [t9578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24204_ok,t24205_ok,t24206_ok,t24207_ok,t24208_ok]
  decide +kernel
def t9577 : CertTree := (.dual 10002 [(526,p 0xaaa520e4c831439881cc3162882),(527,p 0x555290722398a18c4162882),(263,p 0x2aa94838f1cc5122082)] [])
theorem t9577_ok : checkTreeNode 11 72 7 [1,0,3,6,5,0,2,0,0,4] [] [] t9577 = true := by
  decide +kernel
def t9576 : CertTree := (.advance 0 2 t24203)
theorem t9576_ok : checkTreeNode 11 72 7 [1,6,3,0,5,0,2,0,0,4] [] [] t9576 = true := by
  dsimp only [t9576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24203_ok]
  decide +kernel
def t9575 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t9575_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,2,0,0,4] [6] [] t9575 = true := by
  decide +kernel
def t9574 : CertTree := (.branch false t24198 [(1,t24199),(4,t24200),(5,t24201),(7,t24202)])
theorem t9574_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,2,0,6,4] [] [] t9574 = true := by
  dsimp only [t9574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24198_ok,t24199_ok,t24200_ok,t24201_ok,t24202_ok]
  decide +kernel
def t9573 : CertTree := (.conflictDup 2 4 6 8)
theorem t9573_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,2,6,0,4] [] [] t9573 = true := by
  decide +kernel
def t9572 : CertTree := (.conflictDup 2 4 5 7)
theorem t9572_ok : checkTreeNode 11 72 7 [1,0,3,5,0,6,2,0,0,4] [] [] t9572 = true := by
  decide +kernel
def t9571 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t9571_ok : checkTreeNode 11 72 7 [1,0,3,5,6,0,2,0,0,4] [] [] t9571 = true := by
  decide +kernel
def t9570 : CertTree := (.dual 8 [(1,p 0x2aa90838f3452902946),(1,p 0x55121071e314a),(2,p 0x1321081a294a)] [])
theorem t9570_ok : checkTreeNode 11 72 7 [1,6,3,5,0,0,2,0,0,4] [] [] t9570 = true := by
  decide +kernel
def t9569 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t9569_ok : checkTreeNode 11 72 7 [1,0,3,5,0,0,2,0,0,4] [6] [] t9569 = true := by
  decide +kernel
def t9568 : CertTree := (.branch false t24192 [(3,t24193),(4,t24194),(5,t24195),(7,t24196),(8,t24197)])
theorem t9568_ok : checkTreeNode 11 72 7 [1,5,3,0,0,0,2,0,0,4] [] [] t9568 = true := by
  dsimp only [t9568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24192_ok,t24193_ok,t24194_ok,t24195_ok,t24196_ok,t24197_ok]
  decide +kernel
def t2941 : CertTree := (.branch false t9587 [(1,t9588),(3,t9589),(4,t9590),(5,t9591),(7,t9592)])
theorem t2941_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,2,0,5,4] [] [] t2941 = true := by
  dsimp only [t2941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9587_ok,t9588_ok,t9589_ok,t9590_ok,t9591_ok,t9592_ok]
  decide +kernel
def t2940 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t2940_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,2,5,0,4] [] [] t2940 = true := by
  decide +kernel
def t2939 : CertTree := (.branch false t9581 [(1,t9582),(3,t9583),(4,t9584),(7,t9585),(8,t9586)])
theorem t2939_ok : checkTreeNode 11 72 6 [1,0,3,0,0,5,2,0,0,4] [] [] t2939 = true := by
  dsimp only [t2939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9581_ok,t9582_ok,t9583_ok,t9584_ok,t9585_ok,t9586_ok]
  decide +kernel
def t2938 : CertTree := (.branch false t9575 [(1,t9576),(3,t9577),(5,t9578),(7,t9579),(8,t9580)])
theorem t2938_ok : checkTreeNode 11 72 6 [1,0,3,0,5,0,2,0,0,4] [] [] t2938 = true := by
  dsimp only [t2938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9575_ok,t9576_ok,t9577_ok,t9578_ok,t9579_ok,t9580_ok]
  decide +kernel
def t2937 : CertTree := (.branch false t9569 [(1,t9570),(4,t9571),(5,t9572),(7,t9573),(8,t9574)])
theorem t2937_ok : checkTreeNode 11 72 6 [1,0,3,5,0,0,2,0,0,4] [] [] t2937 = true := by
  dsimp only [t2937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9569_ok,t9570_ok,t9571_ok,t9572_ok,t9573_ok,t9574_ok]
  decide +kernel
def t2936 : CertTree := (.advance 0 2 t9568)
theorem t2936_ok : checkTreeNode 11 72 6 [1,5,3,0,0,0,2,0,0,4] [] [] t2936 = true := by
  dsimp only [t2936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9568_ok]
  decide +kernel
def t2935 : CertTree := (.dual 30 [(1,p 0x2aa94839544f1883162882),(2,p 0x2aa9483913cd1483122082),(2,p 0x2a52103cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t2935_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,2,0,0,4] [5] [] t2935 = true := by
  decide +kernel
def t628 : CertTree := (.dual 30 [(1,p 0xaaaa9483954472906962882),(2,p 0xaaaa9483913c62905922082),(2,p 0x2aa94840f34529038e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t628_ok : checkTreeNode 11 72 5 [1,0,0,3,0,0,2,0,0,0] [4] [] t628 = true := by
  decide +kernel
def t627 : CertTree := (.branch false t2935 [(1,t2936),(3,t2937),(4,t2938),(5,t2939),(7,t2940),(8,t2941)])
theorem t627_ok : checkTreeNode 11 72 5 [1,0,3,0,0,0,2,0,0,4] [] [] t627 = true := by
  dsimp only [t627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2935_ok,t2936_ok,t2937_ok,t2938_ok,t2939_ok,t2940_ok,t2941_ok]
  decide +kernel
end Pure11L72
