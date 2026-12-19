import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228301 : CertTree := (.conflictDup 2 4 7 10)
theorem t228301_ok : checkTreeNode 11 72 16 [2,6,15,4,1,13,11,9,3,7] [] [] t228301 = true := by
  decide +kernel
def t228300 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228300_ok : checkTreeNode 11 72 16 [2,6,0,4,1,13,11,9,3,7] [15] [] t228300 = true := by
  decide +kernel
def t225394 : CertTree := (.branch false t228300 [(2,t228301)])
theorem t225394_ok : checkTreeNode 11 72 15 [2,6,0,4,1,13,11,9,3,7] [] [] t225394 = true := by
  dsimp only [t225394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228300_ok,t228301_ok]
  decide +kernel
def t219380 : CertTree := (.conflictDup 3 6 6 9)
theorem t219380_ok : checkTreeNode 11 72 14 [2,10,0,4,1,13,7,8,3,6] [] [] t219380 = true := by
  decide +kernel
def t219379 : CertTree := (.conflictDup 2 4 7 10)
theorem t219379_ok : checkTreeNode 11 72 14 [2,10,13,4,1,0,7,8,3,6] [] [] t219379 = true := by
  decide +kernel
def t219378 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219378_ok : checkTreeNode 11 72 14 [2,10,0,4,1,0,7,8,3,6] [13] [] t219378 = true := by
  decide +kernel
def t219377 : CertTree := (.advance 4 6 t225394)
theorem t219377_ok : checkTreeNode 11 72 14 [2,6,0,4,1,13,11,9,3,7] [] [] t219377 = true := by
  dsimp only [t219377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225394_ok]
  decide +kernel
def t219376 : CertTree := (.conflictDup 1 3 7 10)
theorem t219376_ok : checkTreeNode 11 72 14 [2,6,13,4,1,0,11,9,3,7] [] [] t219376 = true := by
  decide +kernel
def t219375 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219375_ok : checkTreeNode 11 72 14 [2,6,0,4,1,0,11,9,3,7] [13] [] t219375 = true := by
  decide +kernel
def t206040 : CertTree := (.branch false t219378 [(2,t219379),(5,t219380)])
theorem t206040_ok : checkTreeNode 11 72 13 [2,10,0,4,1,0,7,8,3,6] [] [] t206040 = true := by
  dsimp only [t206040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219378_ok,t219379_ok,t219380_ok]
  decide +kernel
def t206039 : CertTree := (.conflictDup 4 7 7 10)
theorem t206039_ok : checkTreeNode 11 72 13 [2,8,0,4,1,12,7,11,3,6] [] [] t206039 = true := by
  decide +kernel
def t206038 : CertTree := (.conflictDup 1 3 7 10)
theorem t206038_ok : checkTreeNode 11 72 13 [2,8,12,4,1,0,7,11,3,6] [] [] t206038 = true := by
  decide +kernel
def t206037 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206037_ok : checkTreeNode 11 72 13 [2,8,0,4,1,0,7,11,3,6] [12] [] t206037 = true := by
  decide +kernel
def t206036 : CertTree := (.branch false t219375 [(2,t219376),(5,t219377)])
theorem t206036_ok : checkTreeNode 11 72 13 [2,6,0,4,1,0,11,9,3,7] [] [] t206036 = true := by
  dsimp only [t206036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219375_ok,t219376_ok,t219377_ok]
  decide +kernel
def t206035 : CertTree := (.conflictDup 5 7 7 10)
theorem t206035_ok : checkTreeNode 11 72 13 [2,6,0,4,1,12,9,11,3,7] [] [] t206035 = true := by
  decide +kernel
def t206034 : CertTree := (.conflictDup 1 5 6 9)
theorem t206034_ok : checkTreeNode 11 72 13 [2,6,12,4,1,0,9,11,3,7] [] [] t206034 = true := by
  decide +kernel
def t206033 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206033_ok : checkTreeNode 11 72 13 [2,6,0,4,1,0,9,11,3,7] [12] [] t206033 = true := by
  decide +kernel
def t206032 : CertTree := (.conflictDup 0 3 7 9)
theorem t206032_ok : checkTreeNode 11 72 13 [2,9,4,0,1,6,10,12,3,5] [] [] t206032 = true := by
  decide +kernel
def t206031 : CertTree := (.conflictDup 2 4 5 7)
theorem t206031_ok : checkTreeNode 11 72 13 [2,9,4,12,1,6,10,0,3,5] [] [] t206031 = true := by
  decide +kernel
def t206030 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t206030_ok : checkTreeNode 11 72 13 [2,9,4,0,1,6,10,0,3,5] [12] [] t206030 = true := by
  decide +kernel
def t181247 : CertTree := (.advance 0 2 t206040)
theorem t181247_ok : checkTreeNode 11 72 12 [2,10,0,4,1,0,7,8,3,6] [] [] t181247 = true := by
  dsimp only [t181247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206040_ok]
  decide +kernel
def t181246 : CertTree := (.branch false t206037 [(2,t206038),(5,t206039)])
theorem t181246_ok : checkTreeNode 11 72 12 [2,8,0,4,1,0,7,11,3,6] [] [] t181246 = true := by
  dsimp only [t181246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206037_ok,t206038_ok,t206039_ok]
  decide +kernel
def t181245 : CertTree := (.dual 10003 [(667,p 0x15290714830a4144a083c618830c2),(133,p 0x2a4a0e34518828c2)] [])
theorem t181245_ok : checkTreeNode 11 72 12 [2,8,0,4,1,11,7,0,3,6] [] [] t181245 = true := by
  decide +kernel
def t181244 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t181244_ok : checkTreeNode 11 72 12 [2,8,11,4,1,0,7,0,3,6] [] [] t181244 = true := by
  decide +kernel
def t181243 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t181243_ok : checkTreeNode 11 72 12 [2,8,0,4,1,0,7,0,3,6] [11] [] t181243 = true := by
  decide +kernel
def t181242 : CertTree := (.advance 7 9 t206036)
theorem t181242_ok : checkTreeNode 11 72 12 [2,6,0,4,1,0,11,9,3,7] [] [] t181242 = true := by
  dsimp only [t181242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206036_ok]
  decide +kernel
def t181241 : CertTree := (.conflictDup 4 6 7 9)
theorem t181241_ok : checkTreeNode 11 72 12 [2,6,0,4,1,11,0,9,3,7] [] [] t181241 = true := by
  decide +kernel
def t181240 : CertTree := (.conflictDup 0 3 7 10)
theorem t181240_ok : checkTreeNode 11 72 12 [2,6,11,4,1,0,0,9,3,7] [] [] t181240 = true := by
  decide +kernel
def t181239 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t181239_ok : checkTreeNode 11 72 12 [2,6,0,4,1,0,0,9,3,7] [11] [] t181239 = true := by
  decide +kernel
def t181238 : CertTree := (.branch false t206033 [(2,t206034),(5,t206035)])
theorem t181238_ok : checkTreeNode 11 72 12 [2,6,0,4,1,0,9,11,3,7] [] [] t181238 = true := by
  dsimp only [t181238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206033_ok,t206034_ok,t206035_ok]
  decide +kernel
def t181237 : CertTree := (.dual 10000 [(1111,p 0x2a4a0e2c518828c2),(4445,p 0x4210)] [])
theorem t181237_ok : checkTreeNode 11 72 12 [2,6,0,4,1,11,9,0,3,7] [] [] t181237 = true := by
  decide +kernel
def t181236 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t181236_ok : checkTreeNode 11 72 12 [2,6,11,4,1,0,9,0,3,7] [] [] t181236 = true := by
  decide +kernel
def t181235 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t181235_ok : checkTreeNode 11 72 12 [2,6,0,4,1,0,9,0,3,7] [11] [] t181235 = true := by
  decide +kernel
def t181234 : CertTree := (.conflictDup 3 6 7 10)
theorem t181234_ok : checkTreeNode 11 72 12 [2,0,4,11,1,6,9,10,3,5] [] [] t181234 = true := by
  decide +kernel
def t181233 : CertTree := (.conflictDup 0 2 7 9)
theorem t181233_ok : checkTreeNode 11 72 12 [2,11,4,0,1,6,9,10,3,5] [] [] t181233 = true := by
  decide +kernel
def t181232 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t181232_ok : checkTreeNode 11 72 12 [2,0,4,0,1,6,9,10,3,5] [11] [] t181232 = true := by
  decide +kernel
def t181231 : CertTree := (.branch false t206030 [(3,t206031),(7,t206032)])
theorem t181231_ok : checkTreeNode 11 72 12 [2,9,4,0,1,6,10,0,3,5] [] [] t181231 = true := by
  dsimp only [t181231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206030_ok,t206031_ok,t206032_ok]
  decide +kernel
def t147701 : CertTree := (.conflictDup 5 7 7 10)
theorem t147701_ok : checkTreeNode 11 72 11 [2,0,0,4,1,10,7,8,3,6] [] [] t147701 = true := by
  decide +kernel
def t147700 : CertTree := (.conflictDup 2 5 6 8)
theorem t147700_ok : checkTreeNode 11 72 11 [2,0,10,4,1,0,7,8,3,6] [] [] t147700 = true := by
  decide +kernel
def t147699 : CertTree := (.advance 7 9 t181247)
theorem t147699_ok : checkTreeNode 11 72 11 [2,10,0,4,1,0,7,8,3,6] [] [] t147699 = true := by
  dsimp only [t147699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181247_ok]
  decide +kernel
def t147698 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t147698_ok : checkTreeNode 11 72 11 [2,0,0,4,1,0,7,8,3,6] [10] [] t147698 = true := by
  decide +kernel
def t147697 : CertTree := (.branch false t181243 [(2,t181244),(5,t181245),(7,t181246)])
theorem t147697_ok : checkTreeNode 11 72 11 [2,8,0,4,1,0,7,0,3,6] [] [] t147697 = true := by
  dsimp only [t147697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181243_ok,t181244_ok,t181245_ok,t181246_ok]
  decide +kernel
def t147696 : CertTree := (.branch false t181239 [(2,t181240),(5,t181241),(6,t181242)])
theorem t147696_ok : checkTreeNode 11 72 11 [2,6,0,4,1,0,0,9,3,7] [] [] t147696 = true := by
  dsimp only [t147696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181239_ok,t181240_ok,t181241_ok,t181242_ok]
  decide +kernel
def t147695 : CertTree := (.branch false t181235 [(2,t181236),(5,t181237),(7,t181238)])
theorem t147695_ok : checkTreeNode 11 72 11 [2,6,0,4,1,0,9,0,3,7] [] [] t147695 = true := by
  dsimp only [t147695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181235_ok,t181236_ok,t181237_ok,t181238_ok]
  decide +kernel
def t147694 : CertTree := (.conflictDup 0 3 7 9)
theorem t147694_ok : checkTreeNode 11 72 11 [2,7,4,0,1,0,6,10,3,5] [] [] t147694 = true := by
  decide +kernel
def t147693 : CertTree := (.conflictDup 1 3 4 6)
theorem t147693_ok : checkTreeNode 11 72 11 [2,7,4,0,1,10,6,0,3,5] [] [] t147693 = true := by
  decide +kernel
def t147692 : CertTree := (.conflictDup 1 3 3 5)
theorem t147692_ok : checkTreeNode 11 72 11 [2,7,4,10,1,0,6,0,3,5] [] [] t147692 = true := by
  decide +kernel
def t147691 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t147691_ok : checkTreeNode 11 72 11 [2,7,4,0,1,0,6,0,3,5] [10] [] t147691 = true := by
  decide +kernel
def t147690 : CertTree := (.conflictDup 4 7 7 10)
theorem t147690_ok : checkTreeNode 11 72 11 [2,0,4,0,1,6,10,9,3,5] [] [] t147690 = true := by
  decide +kernel
def t147689 : CertTree := (.conflictDup 3 6 7 10)
theorem t147689_ok : checkTreeNode 11 72 11 [2,0,4,10,1,6,0,9,3,5] [] [] t147689 = true := by
  decide +kernel
def t147688 : CertTree := (.conflictDup 0 2 7 9)
theorem t147688_ok : checkTreeNode 11 72 11 [2,10,4,0,1,6,0,9,3,5] [] [] t147688 = true := by
  decide +kernel
def t147687 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t147687_ok : checkTreeNode 11 72 11 [2,0,4,0,1,6,0,9,3,5] [10] [] t147687 = true := by
  decide +kernel
def t147686 : CertTree := (.branch false t181232 [(1,t181233),(3,t181234)])
theorem t147686_ok : checkTreeNode 11 72 11 [2,0,4,0,1,6,9,10,3,5] [] [] t147686 = true := by
  dsimp only [t147686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181232_ok,t181233_ok,t181234_ok]
  decide +kernel
def t147685 : CertTree := (.conflictDup 2 5 5 7)
theorem t147685_ok : checkTreeNode 11 72 11 [2,0,4,10,1,6,9,0,3,5] [] [] t147685 = true := by
  decide +kernel
def t147684 : CertTree := (.conflictDup 0 3 4 7)
theorem t147684_ok : checkTreeNode 11 72 11 [2,10,4,0,1,6,9,0,3,5] [] [] t147684 = true := by
  decide +kernel
def t147683 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t147683_ok : checkTreeNode 11 72 11 [2,0,4,0,1,6,9,0,3,5] [10] [] t147683 = true := by
  decide +kernel
def t147682 : CertTree := (.conflictDup 1 3 7 9)
theorem t147682_ok : checkTreeNode 11 72 11 [2,9,4,0,1,6,0,10,3,5] [] [] t147682 = true := by
  decide +kernel
def t147681 : CertTree := (.advance 0 2 t181231)
theorem t147681_ok : checkTreeNode 11 72 11 [2,9,4,0,1,6,10,0,3,5] [] [] t147681 = true := by
  dsimp only [t147681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181231_ok]
  decide +kernel
def t147680 : CertTree := (.conflictDup 0 2 3 5)
theorem t147680_ok : checkTreeNode 11 72 11 [2,9,4,10,1,6,0,0,3,5] [] [] t147680 = true := by
  decide +kernel
def t147679 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t147679_ok : checkTreeNode 11 72 11 [2,9,4,0,1,6,0,0,3,5] [10] [] t147679 = true := by
  decide +kernel
def t108462 : CertTree := (.branch false t147698 [(1,t147699),(2,t147700),(5,t147701)])
theorem t108462_ok : checkTreeNode 11 72 10 [2,0,0,4,1,0,7,8,3,6] [] [] t108462 = true := by
  dsimp only [t108462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147698_ok,t147699_ok,t147700_ok,t147701_ok]
  decide +kernel
def t108461 : CertTree := (.advance 0 2 t147697)
theorem t108461_ok : checkTreeNode 11 72 10 [2,8,0,4,1,0,7,0,3,6] [] [] t108461 = true := by
  dsimp only [t108461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147697_ok]
  decide +kernel
def t108460 : CertTree := (.advance 8 10 t147696)
theorem t108460_ok : checkTreeNode 11 72 10 [2,6,0,4,1,0,0,9,3,7] [] [] t108460 = true := by
  dsimp only [t108460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147696_ok]
  decide +kernel
def t108459 : CertTree := (.advance 8 10 t147695)
theorem t108459_ok : checkTreeNode 11 72 10 [2,6,0,4,1,0,9,0,3,7] [] [] t108459 = true := by
  dsimp only [t108459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147695_ok]
  decide +kernel
def t108458 : CertTree := (.conflictDup 4 6 8 10)
theorem t108458_ok : checkTreeNode 11 72 10 [2,6,0,4,1,9,0,0,3,7] [] [] t108458 = true := by
  decide +kernel
def t108457 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t108457_ok : checkTreeNode 11 72 10 [2,6,9,4,1,0,0,0,3,7] [] [] t108457 = true := by
  decide +kernel
def t108456 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108456_ok : checkTreeNode 11 72 10 [2,6,0,4,1,0,0,0,3,7] [9] [] t108456 = true := by
  decide +kernel
def t108455 : CertTree := (.branch false t147691 [(3,t147692),(5,t147693),(7,t147694)])
theorem t108455_ok : checkTreeNode 11 72 10 [2,7,4,0,1,0,6,0,3,5] [] [] t108455 = true := by
  dsimp only [t108455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147691_ok,t147692_ok,t147693_ok,t147694_ok]
  decide +kernel
def t108454 : CertTree := (.branch false t147687 [(1,t147688),(3,t147689),(6,t147690)])
theorem t108454_ok : checkTreeNode 11 72 10 [2,0,4,0,1,6,0,9,3,5] [] [] t108454 = true := by
  dsimp only [t108454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147687_ok,t147688_ok,t147689_ok,t147690_ok]
  decide +kernel
def t108453 : CertTree := (.branch false t147683 [(1,t147684),(3,t147685),(7,t147686)])
theorem t108453_ok : checkTreeNode 11 72 10 [2,0,4,0,1,6,9,0,3,5] [] [] t108453 = true := by
  dsimp only [t108453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147683_ok,t147684_ok,t147685_ok,t147686_ok]
  decide +kernel
def t108452 : CertTree := (.dual 10000 [(333,p 0x2aa94730839439c81ce31a3082),(667,p 0xaaa41cc1ce5122082),(667,p 0x54f1ce60e1882)] [])
theorem t108452_ok : checkTreeNode 11 72 10 [2,0,4,9,1,6,0,0,3,5] [] [] t108452 = true := by
  decide +kernel
def t108451 : CertTree := (.branch false t147679 [(3,t147680),(6,t147681),(7,t147682)])
theorem t108451_ok : checkTreeNode 11 72 10 [2,9,4,0,1,6,0,0,3,5] [] [] t108451 = true := by
  dsimp only [t108451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147679_ok,t147680_ok,t147681_ok,t147682_ok]
  decide +kernel
def t108450 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108450_ok : checkTreeNode 11 72 10 [2,0,4,0,1,6,0,0,3,5] [9] [] t108450 = true := by
  decide +kernel
def t108449 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t108449_ok : checkTreeNode 11 72 10 [2,0,4,0,1,5,9,8,3,7] [] [] t108449 = true := by
  decide +kernel
def t108448 : CertTree := (.conflictDup 3 5 8 10)
theorem t108448_ok : checkTreeNode 11 72 10 [2,0,4,9,1,5,0,8,3,7] [] [] t108448 = true := by
  decide +kernel
def t108447 : CertTree := (.conflictDup 0 2 7 9)
theorem t108447_ok : checkTreeNode 11 72 10 [2,9,4,0,1,5,0,8,3,7] [] [] t108447 = true := by
  decide +kernel
def t108446 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108446_ok : checkTreeNode 11 72 10 [2,0,4,0,1,5,0,8,3,7] [9] [] t108446 = true := by
  decide +kernel
def t68997 : CertTree := (.dual 10000 [(3333,p 0x68c628631058a1082),(3334,p 0x1084)] [])
theorem t68997_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,8,7,3,6] [] [] t68997 = true := by
  decide +kernel
def t68996 : CertTree := (.conflictDup 4 6 8 10)
theorem t68996_ok : checkTreeNode 11 72 9 [2,0,0,4,1,8,0,7,3,6] [] [] t68996 = true := by
  decide +kernel
def t68995 : CertTree := (.dual 10000 [(3333,p 0x89a318a18c40a1082),(3334,p 0x739c1084)] [])
theorem t68995_ok : checkTreeNode 11 72 9 [2,0,8,4,1,0,0,7,3,6] [] [] t68995 = true := by
  decide +kernel
def t68994 : CertTree := (.conflictDup 0 2 7 9)
theorem t68994_ok : checkTreeNode 11 72 9 [2,8,0,4,1,0,0,7,3,6] [] [] t68994 = true := by
  decide +kernel
def t68993 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t68993_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,0,7,3,6] [8] [] t68993 = true := by
  decide +kernel
def t68992 : CertTree := (.advance 8 10 t108462)
theorem t68992_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,7,8,3,6] [] [] t68992 = true := by
  dsimp only [t68992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108462_ok]
  decide +kernel
def t68991 : CertTree := (.conflictDup 4 6 8 10)
theorem t68991_ok : checkTreeNode 11 72 9 [2,0,0,4,1,8,7,0,3,6] [] [] t68991 = true := by
  decide +kernel
def t68990 : CertTree := (.dual 9999 [(1333,p 0x2a520e3c7314398818c3162082),(667,p 0x1484063181084)] [])
theorem t68990_ok : checkTreeNode 11 72 9 [2,0,8,4,1,0,7,0,3,6] [] [] t68990 = true := by
  decide +kernel
def t68989 : CertTree := (.advance 8 10 t108461)
theorem t68989_ok : checkTreeNode 11 72 9 [2,8,0,4,1,0,7,0,3,6] [] [] t68989 = true := by
  dsimp only [t68989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108461_ok]
  decide +kernel
def t68988 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68988_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,7,0,3,6] [8] [] t68988 = true := by
  decide +kernel
def t68987 : CertTree := (.branch false t108456 [(2,t108457),(5,t108458),(6,t108459),(7,t108460)])
theorem t68987_ok : checkTreeNode 11 72 9 [2,6,0,4,1,0,0,0,3,7] [] [] t68987 = true := by
  dsimp only [t68987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108456_ok,t108457_ok,t108458_ok,t108459_ok,t108460_ok]
  decide +kernel
def t68986 : CertTree := (.advance 0 2 t108455)
theorem t68986_ok : checkTreeNode 11 72 9 [2,7,4,0,1,0,6,0,3,5] [] [] t68986 = true := by
  dsimp only [t68986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108455_ok]
  decide +kernel
def t68985 : CertTree := (.branch false t108450 [(1,t108451),(3,t108452),(6,t108453),(7,t108454)])
theorem t68985_ok : checkTreeNode 11 72 9 [2,0,4,0,1,6,0,0,3,5] [] [] t68985 = true := by
  dsimp only [t68985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108450_ok,t108451_ok,t108452_ok,t108453_ok,t108454_ok]
  decide +kernel
def t68984 : CertTree := (.branch false t108446 [(1,t108447),(3,t108448),(6,t108449)])
theorem t68984_ok : checkTreeNode 11 72 9 [2,0,4,0,1,5,0,8,3,7] [] [] t68984 = true := by
  dsimp only [t68984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108446_ok,t108447_ok,t108448_ok,t108449_ok]
  decide +kernel
def t68983 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t68983_ok : checkTreeNode 11 72 9 [2,0,4,0,1,5,8,0,3,7] [] [] t68983 = true := by
  decide +kernel
def t68982 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t68982_ok : checkTreeNode 11 72 9 [2,0,4,8,1,5,0,0,3,7] [] [] t68982 = true := by
  decide +kernel
def t68981 : CertTree := (.conflictDup 0 2 8 10)
theorem t68981_ok : checkTreeNode 11 72 9 [2,8,4,0,1,5,0,0,3,7] [] [] t68981 = true := by
  decide +kernel
def t68980 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68980_ok : checkTreeNode 11 72 9 [2,0,4,0,1,5,0,0,3,7] [8] [] t68980 = true := by
  decide +kernel
def t68979 : CertTree := (.conflictDup 0 3 8 10)
theorem t68979_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,6,0,3,8] [] [] t68979 = true := by
  decide +kernel
def t68978 : CertTree := (.conflictDup 0 3 7 9)
theorem t68978_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,6,8,3,0] [] [] t68978 = true := by
  decide +kernel
def t68977 : CertTree := (.conflictDup 1 3 4 6)
theorem t68977_ok : checkTreeNode 11 72 9 [2,5,4,0,1,8,6,0,3,0] [] [] t68977 = true := by
  decide +kernel
def t68976 : CertTree := (.conflictDup 1 3 3 5)
theorem t68976_ok : checkTreeNode 11 72 9 [2,5,4,8,1,0,6,0,3,0] [] [] t68976 = true := by
  decide +kernel
def t68975 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t68975_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,6,0,3,0] [8] [] t68975 = true := by
  decide +kernel
def t37329 : CertTree := (.branch false t68993 [(1,t68994),(2,t68995),(5,t68996),(6,t68997)])
theorem t37329_ok : checkTreeNode 11 72 8 [2,0,0,4,1,0,0,7,3,6] [] [] t37329 = true := by
  dsimp only [t37329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68993_ok,t68994_ok,t68995_ok,t68996_ok,t68997_ok]
  decide +kernel
def t37328 : CertTree := (.branch false t68988 [(1,t68989),(2,t68990),(5,t68991),(7,t68992)])
theorem t37328_ok : checkTreeNode 11 72 8 [2,0,0,4,1,0,7,0,3,6] [] [] t37328 = true := by
  dsimp only [t37328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68988_ok,t68989_ok,t68990_ok,t68991_ok,t68992_ok]
  decide +kernel
def t37327 : CertTree := (.dual 9999 [(357,p 0x55528e614728a39079a3082),(714,p 0x153c739848a1082),(1965,p 0x44739c48a1082),(535,p 0x111ce70a1082)] [])
theorem t37327_ok : checkTreeNode 11 72 8 [2,0,0,4,1,7,0,0,3,6] [] [] t37327 = true := by
  decide +kernel
def t37326 : CertTree := (.dual 10002 [(313,p 0x555548314398818c3162882),(937,p 0x5553c7314398818c3162882)] [])
theorem t37326_ok : checkTreeNode 11 72 8 [2,0,7,4,1,0,0,0,3,6] [] [] t37326 = true := by
  decide +kernel
def t37325 : CertTree := (.conflictDup 0 2 8 10)
theorem t37325_ok : checkTreeNode 11 72 8 [2,7,0,4,1,0,0,0,3,6] [] [] t37325 = true := by
  decide +kernel
def t37324 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t37324_ok : checkTreeNode 11 72 8 [2,0,0,4,1,0,0,0,3,6] [7] [] t37324 = true := by
  decide +kernel
def t37323 : CertTree := (.advance 0 2 t68987)
theorem t37323_ok : checkTreeNode 11 72 8 [2,6,0,4,1,0,0,0,3,7] [] [] t37323 = true := by
  dsimp only [t37323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68987_ok]
  decide +kernel
def t37322 : CertTree := (.dual 3333 [(272,p 0x15294914a4154c9314398834518828c2),(68,p 0x15294914a4133c731431882c518828c2),(2041,p 0x5294)] [])
theorem t37322_ok : checkTreeNode 11 72 8 [2,6,0,4,1,0,0,7,3,0] [] [] t37322 = true := by
  decide +kernel
def t37321 : CertTree := (.dual 10000 [(889,p 0x1529492a520e4c931439882c518828c2),(222,p 0x1529492a4a0e3c731431882c518828c2),(5778,p 0x5294)] [])
theorem t37321_ok : checkTreeNode 11 72 8 [2,6,0,4,1,0,7,0,3,0] [] [] t37321 = true := by
  decide +kernel
def t37320 : CertTree := (.conflictDup 0 2 4 6)
theorem t37320_ok : checkTreeNode 11 72 8 [2,6,0,4,1,7,0,0,3,0] [] [] t37320 = true := by
  decide +kernel
def t37319 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t37319_ok : checkTreeNode 11 72 8 [2,6,7,4,1,0,0,0,3,0] [] [] t37319 = true := by
  decide +kernel
def t37318 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t37318_ok : checkTreeNode 11 72 8 [2,6,0,4,1,0,0,0,3,0] [7] [] t37318 = true := by
  decide +kernel
def t37317 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37317_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,7,6,3,5] [] [] t37317 = true := by
  decide +kernel
def t37316 : CertTree := (.conflictDup 4 6 8 10)
theorem t37316_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,0,6,3,5] [] [] t37316 = true := by
  decide +kernel
def t37315 : CertTree := (.conflictDup 3 5 8 10)
theorem t37315_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,0,6,3,5] [] [] t37315 = true := by
  decide +kernel
def t37314 : CertTree := (.conflictDup 0 2 7 9)
theorem t37314_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,0,6,3,5] [] [] t37314 = true := by
  decide +kernel
def t37313 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37313_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,0,6,3,5] [7] [] t37313 = true := by
  decide +kernel
def t37312 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37312_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,6,7,3,5] [] [] t37312 = true := by
  decide +kernel
def t37311 : CertTree := (.conflictDup 4 6 8 10)
theorem t37311_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,6,0,3,5] [] [] t37311 = true := by
  decide +kernel
def t37310 : CertTree := (.conflictDup 3 5 8 10)
theorem t37310_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,6,0,3,5] [] [] t37310 = true := by
  decide +kernel
def t37309 : CertTree := (.advance 8 10 t68986)
theorem t37309_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,6,0,3,5] [] [] t37309 = true := by
  dsimp only [t37309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68986_ok]
  decide +kernel
def t37308 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37308_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,6,0,3,5] [7] [] t37308 = true := by
  decide +kernel
def t37307 : CertTree := (.advance 8 10 t68985)
theorem t37307_ok : checkTreeNode 11 72 8 [2,0,4,0,1,6,0,0,3,5] [] [] t37307 = true := by
  dsimp only [t37307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68985_ok]
  decide +kernel
def t37306 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37306_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,7,5,3,6] [] [] t37306 = true := by
  decide +kernel
def t37305 : CertTree := (.conflictDup 4 6 7 9)
theorem t37305_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,0,5,3,6] [] [] t37305 = true := by
  decide +kernel
def t37304 : CertTree := (.conflictDup 3 5 7 9)
theorem t37304_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,0,5,3,6] [] [] t37304 = true := by
  decide +kernel
def t37303 : CertTree := (.conflictDup 0 2 8 10)
theorem t37303_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,0,5,3,6] [] [] t37303 = true := by
  decide +kernel
def t37302 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37302_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,0,5,3,6] [7] [] t37302 = true := by
  decide +kernel
def t37301 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37301_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,5,7,3,6] [] [] t37301 = true := by
  decide +kernel
def t37300 : CertTree := (.dual 9998 [(385,p 0x2a520e290614828f1c831a3082),(384,p 0x2a520e290614828f1c83162882),(769,p 0x21080e1882)] [])
theorem t37300_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,5,0,3,6] [] [] t37300 = true := by
  decide +kernel
def t37299 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882),(833,p 0x4210)] [])
theorem t37299_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,5,0,3,6] [] [] t37299 = true := by
  decide +kernel
def t37298 : CertTree := (.conflictDup 0 2 8 10)
theorem t37298_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,5,0,3,6] [] [] t37298 = true := by
  decide +kernel
def t37297 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37297_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,5,0,3,6] [7] [] t37297 = true := by
  decide +kernel
def t37296 : CertTree := (.conflictDup 1 3 8 10)
theorem t37296_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,5,0,3,7] [] [] t37296 = true := by
  decide +kernel
def t37295 : CertTree := (.conflictDup 1 3 7 9)
theorem t37295_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,5,7,3,0] [] [] t37295 = true := by
  decide +kernel
def t37294 : CertTree := (.conflictDup 0 3 5 7)
theorem t37294_ok : checkTreeNode 11 72 8 [2,6,4,0,1,7,5,0,3,0] [] [] t37294 = true := by
  decide +kernel
def t37293 : CertTree := (.conflictDup 0 2 3 5)
theorem t37293_ok : checkTreeNode 11 72 8 [2,6,4,7,1,0,5,0,3,0] [] [] t37293 = true := by
  decide +kernel
def t37292 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t37292_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,5,0,3,0] [7] [] t37292 = true := by
  decide +kernel
def t37291 : CertTree := (.branch false t68980 [(1,t68981),(3,t68982),(6,t68983),(7,t68984)])
theorem t37291_ok : checkTreeNode 11 72 8 [2,0,4,0,1,5,0,0,3,7] [] [] t37291 = true := by
  dsimp only [t37291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68980_ok,t68981_ok,t68982_ok,t68983_ok,t68984_ok]
  decide +kernel
def t37290 : CertTree := (.dual 10000 [(714,p 0x15294914a41528e614728f1c831a3082),(715,p 0x1529490e1882),(3571,p 0x5294)] [])
theorem t37290_ok : checkTreeNode 11 72 8 [2,0,4,0,1,5,0,7,3,0] [] [] t37290 = true := by
  decide +kernel
def t37289 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t37289_ok : checkTreeNode 11 72 8 [2,0,4,0,1,5,7,0,3,0] [] [] t37289 = true := by
  decide +kernel
def t37288 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t37288_ok : checkTreeNode 11 72 8 [2,0,4,7,1,5,0,0,3,0] [] [] t37288 = true := by
  decide +kernel
def t37287 : CertTree := (.dual 9998 [(714,p 0x1529492aa94730a39478e41862083102),(715,p 0x54a5244a10),(3571,p 0x5294)] [])
theorem t37287_ok : checkTreeNode 11 72 8 [2,7,4,0,1,5,0,0,3,0] [] [] t37287 = true := by
  decide +kernel
def t37286 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t37286_ok : checkTreeNode 11 72 8 [2,0,4,0,1,5,0,0,3,0] [7] [] t37286 = true := by
  decide +kernel
def t37285 : CertTree := (.branch false t68975 [(3,t68976),(5,t68977),(7,t68978),(9,t68979)])
theorem t37285_ok : checkTreeNode 11 72 8 [2,5,4,0,1,0,6,0,3,0] [] [] t37285 = true := by
  dsimp only [t37285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68975_ok,t68976_ok,t68977_ok,t68978_ok,t68979_ok]
  decide +kernel
def t17469 : CertTree := (.branch false t37324 [(1,t37325),(2,t37326),(5,t37327),(6,t37328),(7,t37329)])
theorem t17469_ok : checkTreeNode 11 72 7 [2,0,0,4,1,0,0,0,3,6] [] [] t17469 = true := by
  dsimp only [t17469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37324_ok,t37325_ok,t37326_ok,t37327_ok,t37328_ok,t37329_ok]
  decide +kernel
def t17468 : CertTree := (.dual 10000 [(333,p 0x2a529229482a99262883106962882),(667,p 0x2a529229482668c628631058e1082),(1333,p 0x2a529229482268c628631058a1082),(1334,p 0x2a52921ce70a1082)] [])
theorem t17468_ok : checkTreeNode 11 72 7 [2,0,0,4,1,0,0,6,3,0] [] [] t17468 = true := by
  decide +kernel
def t17467 : CertTree := (.dual 9998 [(357,p 0x2a529254a41ca9262893106962882),(714,p 0x2a529254a41c88e62873105962882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t17467_ok : checkTreeNode 11 72 7 [2,0,0,4,1,0,6,0,3,0] [] [] t17467 = true := by
  decide +kernel
def t17466 : CertTree := (.dual 9998 [(833,p 0x2a529255528e61072873906962882),(834,p 0x2a52924c739c48a1082),(833,p 0x1529490a1082)] [])
theorem t17466_ok : checkTreeNode 11 72 7 [2,0,0,4,1,6,0,0,3,0] [] [] t17466 = true := by
  decide +kernel
def t17465 : CertTree := (.dual 5000 [(156,p 0x2a5292555548314398818c3162882),(469,p 0x2a52925553c7314398818c3162882)] [])
theorem t17465_ok : checkTreeNode 11 72 7 [2,0,6,4,1,0,0,0,3,0] [] [] t17465 = true := by
  decide +kernel
def t17464 : CertTree := (.branch false t37318 [(2,t37319),(5,t37320),(6,t37321),(7,t37322),(9,t37323)])
theorem t17464_ok : checkTreeNode 11 72 7 [2,6,0,4,1,0,0,0,3,0] [] [] t17464 = true := by
  dsimp only [t17464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37318_ok,t37319_ok,t37320_ok,t37321_ok,t37322_ok,t37323_ok]
  decide +kernel
def t17463 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873106962882),(2,p 0x54a524aaa88e62863105922082),(2,p 0x2a529254f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t17463_ok : checkTreeNode 11 72 7 [2,0,0,4,1,0,0,0,3,0] [6] [] t17463 = true := by
  decide +kernel
def t17462 : CertTree := (.branch false t37313 [(1,t37314),(3,t37315),(5,t37316),(6,t37317)])
theorem t17462_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,0,6,3,5] [] [] t17462 = true := by
  dsimp only [t17462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37313_ok,t37314_ok,t37315_ok,t37316_ok,t37317_ok]
  decide +kernel
def t17461 : CertTree := (.branch false t37308 [(1,t37309),(3,t37310),(5,t37311),(7,t37312)])
theorem t17461_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,6,0,3,5] [] [] t17461 = true := by
  dsimp only [t17461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37308_ok,t37309_ok,t37310_ok,t37311_ok,t37312_ok]
  decide +kernel
def t17460 : CertTree := (.advance 4 6 t37307)
theorem t17460_ok : checkTreeNode 11 72 7 [2,0,4,0,1,6,0,0,3,5] [] [] t17460 = true := by
  dsimp only [t17460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37307_ok]
  decide +kernel
def t17459 : CertTree := (.dual 10000 [(156,p 0x5554c831439881cc3162882),(1094,p 0x555447314318818c3162882),(312,p 0x2a79a318a),(313,p 0x39ce)] [])
theorem t17459_ok : checkTreeNode 11 72 7 [2,0,4,6,1,0,0,0,3,5] [] [] t17459 = true := by
  decide +kernel
def t17458 : CertTree := (.conflictDup 0 2 8 10)
theorem t17458_ok : checkTreeNode 11 72 7 [2,6,4,0,1,0,0,0,3,5] [] [] t17458 = true := by
  decide +kernel
def t17457 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17457_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,0,0,3,5] [6] [] t17457 = true := by
  decide +kernel
def t17456 : CertTree := (.branch false t37302 [(1,t37303),(3,t37304),(5,t37305),(6,t37306)])
theorem t17456_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,0,5,3,6] [] [] t17456 = true := by
  dsimp only [t17456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37302_ok,t37303_ok,t37304_ok,t37305_ok,t37306_ok]
  decide +kernel
def t17455 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t17455_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,6,5,3,0] [] [] t17455 = true := by
  decide +kernel
def t17454 : CertTree := (.dual 10000 [(238,p 0x15294914a41524e612728d18831a3082),(714,p 0x15294914a41524e612728d1883162882),(477,p 0x2a52921ce70e1882),(5238,p 0x5294)] [])
theorem t17454_ok : checkTreeNode 11 72 7 [2,0,4,0,1,6,0,5,3,0] [] [] t17454 = true := by
  decide +kernel
def t17453 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398818c3162882),(2,p 0xa94a48a520aa2398a18c4122082),(2,p 0x54a52452903cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t17453_ok : checkTreeNode 11 72 7 [2,0,4,6,1,0,0,5,3,0] [] [] t17453 = true := by
  decide +kernel
def t17452 : CertTree := (.conflictDup 0 2 7 9)
theorem t17452_ok : checkTreeNode 11 72 7 [2,6,4,0,1,0,0,5,3,0] [] [] t17452 = true := by
  decide +kernel
def t17451 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t17451_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,0,5,3,0] [6] [] t17451 = true := by
  decide +kernel
def t17450 : CertTree := (.branch false t37297 [(1,t37298),(3,t37299),(5,t37300),(7,t37301)])
theorem t17450_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,5,0,3,6] [] [] t17450 = true := by
  dsimp only [t17450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37297_ok,t37298_ok,t37299_ok,t37300_ok,t37301_ok]
  decide +kernel
def t17449 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t17449_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,5,6,3,0] [] [] t17449 = true := by
  decide +kernel
def t17448 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t17448_ok : checkTreeNode 11 72 7 [2,0,4,0,1,6,5,0,3,0] [] [] t17448 = true := by
  decide +kernel
def t17447 : CertTree := (.dual 9998 [(357,p 0x1529492a520e549314498818c3162882),(714,p 0xa94a495290722398a1cc4162882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t17447_ok : checkTreeNode 11 72 7 [2,0,4,6,1,0,5,0,3,0] [] [] t17447 = true := by
  decide +kernel
def t17446 : CertTree := (.branch false t37292 [(3,t37293),(5,t37294),(7,t37295),(9,t37296)])
theorem t17446_ok : checkTreeNode 11 72 7 [2,6,4,0,1,0,5,0,3,0] [] [] t17446 = true := by
  dsimp only [t17446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37292_ok,t37293_ok,t37294_ok,t37295_ok,t37296_ok]
  decide +kernel
def t17445 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t17445_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,5,0,3,0] [6] [] t17445 = true := by
  decide +kernel
def t17444 : CertTree := (.branch false t37286 [(1,t37287),(3,t37288),(6,t37289),(7,t37290),(9,t37291)])
theorem t17444_ok : checkTreeNode 11 72 7 [2,0,4,0,1,5,0,0,3,0] [] [] t17444 = true := by
  dsimp only [t17444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37286_ok,t37287_ok,t37288_ok,t37289_ok,t37290_ok,t37291_ok]
  decide +kernel
def t17443 : CertTree := (.conflictDup 1 3 8 10)
theorem t17443_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,0,0,3,6] [] [] t17443 = true := by
  decide +kernel
def t17442 : CertTree := (.conflictDup 1 3 7 9)
theorem t17442_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,0,6,3,0] [] [] t17442 = true := by
  decide +kernel
def t17441 : CertTree := (.advance 0 2 t37285)
theorem t17441_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,6,0,3,0] [] [] t17441 = true := by
  dsimp only [t17441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37285_ok]
  decide +kernel
def t17440 : CertTree := (.conflictDup 0 2 4 6)
theorem t17440_ok : checkTreeNode 11 72 7 [2,5,4,0,1,6,0,0,3,0] [] [] t17440 = true := by
  decide +kernel
def t17439 : CertTree := (.conflictDup 0 2 3 5)
theorem t17439_ok : checkTreeNode 11 72 7 [2,5,4,6,1,0,0,0,3,0] [] [] t17439 = true := by
  decide +kernel
def t17438 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t17438_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,0,0,3,0] [6] [] t17438 = true := by
  decide +kernel
def t6194 : CertTree := (.branch false t17463 [(1,t17464),(2,t17465),(5,t17466),(6,t17467),(7,t17468),(9,t17469)])
theorem t6194_ok : checkTreeNode 11 72 6 [2,0,0,4,1,0,0,0,3,0] [] [] t6194 = true := by
  dsimp only [t6194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17463_ok,t17464_ok,t17465_ok,t17466_ok,t17467_ok,t17468_ok,t17469_ok]
  decide +kernel
def t6193 : CertTree := (.branch false t17457 [(1,t17458),(3,t17459),(5,t17460),(6,t17461),(7,t17462)])
theorem t6193_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,0,0,3,5] [] [] t6193 = true := by
  dsimp only [t6193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17457_ok,t17458_ok,t17459_ok,t17460_ok,t17461_ok,t17462_ok]
  decide +kernel
def t6192 : CertTree := (.branch false t17451 [(1,t17452),(3,t17453),(5,t17454),(6,t17455),(9,t17456)])
theorem t6192_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,0,5,3,0] [] [] t6192 = true := by
  dsimp only [t6192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17451_ok,t17452_ok,t17453_ok,t17454_ok,t17455_ok,t17456_ok]
  decide +kernel
def t6191 : CertTree := (.branch false t17445 [(1,t17446),(3,t17447),(5,t17448),(7,t17449),(9,t17450)])
theorem t6191_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,5,0,3,0] [] [] t6191 = true := by
  dsimp only [t6191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17445_ok,t17446_ok,t17447_ok,t17448_ok,t17449_ok,t17450_ok]
  decide +kernel
def t6190 : CertTree := (.advance 4 6 t17444)
theorem t6190_ok : checkTreeNode 11 72 6 [2,0,4,0,1,5,0,0,3,0] [] [] t6190 = true := by
  dsimp only [t6190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17444_ok]
  decide +kernel
def t6189 : CertTree := (.dual 5000 [(156,p 0x2a5292555548314398818c3162882),(469,p 0x2a52925553c7314398818c3162882),(2344,p 0x5294)] [])
theorem t6189_ok : checkTreeNode 11 72 6 [2,0,4,5,1,0,0,0,3,0] [] [] t6189 = true := by
  decide +kernel
def t6188 : CertTree := (.branch false t17438 [(3,t17439),(5,t17440),(6,t17441),(7,t17442),(9,t17443)])
theorem t6188_ok : checkTreeNode 11 72 6 [2,5,4,0,1,0,0,0,3,0] [] [] t6188 = true := by
  dsimp only [t6188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17438_ok,t17439_ok,t17440_ok,t17441_ok,t17442_ok,t17443_ok]
  decide +kernel
def t6187 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t6187_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,0,0,3,0] [5] [] t6187 = true := by
  decide +kernel
def t1720 : CertTree := (.advance 3 5 t6194)
theorem t1720_ok : checkTreeNode 11 72 5 [2,0,0,4,1,0,0,0,3,0] [] [] t1720 = true := by
  dsimp only [t1720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6194_ok]
  decide +kernel
def t1719 : CertTree := (.branch false t6187 [(1,t6188),(3,t6189),(5,t6190),(6,t6191),(7,t6192),(9,t6193)])
theorem t1719_ok : checkTreeNode 11 72 5 [2,0,4,0,1,0,0,0,3,0] [] [] t1719 = true := by
  dsimp only [t1719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6187_ok,t6188_ok,t6189_ok,t6190_ok,t6191_ok,t6192_ok,t6193_ok]
  decide +kernel
end Pure11L72
