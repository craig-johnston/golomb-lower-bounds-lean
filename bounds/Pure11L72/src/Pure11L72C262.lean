import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203550 : CertTree := (.conflictDup 5 7 7 10)
theorem t203550_ok : checkTreeNode 11 72 13 [7,8,1,0,4,6,11,12,2,3] [] [] t203550 = true := by
  decide +kernel
def t203549 : CertTree := (.conflictDup 2 5 5 7)
theorem t203549_ok : checkTreeNode 11 72 13 [7,8,1,12,4,6,11,0,2,3] [] [] t203549 = true := by
  decide +kernel
def t203548 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203548_ok : checkTreeNode 11 72 13 [7,8,1,0,4,6,11,0,2,3] [12] [] t203548 = true := by
  decide +kernel
def t203547 : CertTree := (.conflictDup 5 7 7 10)
theorem t203547_ok : checkTreeNode 11 72 13 [6,8,1,0,4,7,10,12,2,3] [] [] t203547 = true := by
  decide +kernel
def t203546 : CertTree := (.conflictDup 2 5 5 7)
theorem t203546_ok : checkTreeNode 11 72 13 [6,8,1,12,4,7,10,0,2,3] [] [] t203546 = true := by
  decide +kernel
def t203545 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203545_ok : checkTreeNode 11 72 13 [6,8,1,0,4,7,10,0,2,3] [12] [] t203545 = true := by
  decide +kernel
def t177579 : CertTree := (.conflictDup 0 3 7 10)
theorem t177579_ok : checkTreeNode 11 72 12 [7,8,1,0,4,6,0,11,2,3] [] [] t177579 = true := by
  decide +kernel
def t177578 : CertTree := (.branch false t203548 [(3,t203549),(7,t203550)])
theorem t177578_ok : checkTreeNode 11 72 12 [7,8,1,0,4,6,11,0,2,3] [] [] t177578 = true := by
  dsimp only [t177578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203548_ok,t203549_ok,t203550_ok]
  decide +kernel
def t177577 : CertTree := (.conflictDup 0 2 3 5)
theorem t177577_ok : checkTreeNode 11 72 12 [7,8,1,11,4,6,0,0,2,3] [] [] t177577 = true := by
  decide +kernel
def t177576 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177576_ok : checkTreeNode 11 72 12 [7,8,1,0,4,6,0,0,2,3] [11] [] t177576 = true := by
  decide +kernel
def t177575 : CertTree := (.conflictDup 4 6 7 9)
theorem t177575_ok : checkTreeNode 11 72 12 [8,6,1,0,4,9,10,11,2,3] [] [] t177575 = true := by
  decide +kernel
def t177574 : CertTree := (.conflictDup 0 3 3 5)
theorem t177574_ok : checkTreeNode 11 72 12 [8,6,1,11,4,9,10,0,2,3] [] [] t177574 = true := by
  decide +kernel
def t177573 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t177573_ok : checkTreeNode 11 72 12 [8,6,1,0,4,9,10,0,2,3] [11] [] t177573 = true := by
  decide +kernel
def t177572 : CertTree := (.branch false t203545 [(3,t203546),(7,t203547)])
theorem t177572_ok : checkTreeNode 11 72 12 [6,8,1,0,4,7,10,0,2,3] [] [] t177572 = true := by
  dsimp only [t177572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203545_ok,t203546_ok,t203547_ok]
  decide +kernel
def t143443 : CertTree := (.conflictDup 0 2 7 10)
theorem t143443_ok : checkTreeNode 11 72 11 [7,8,1,0,4,0,6,10,2,3] [] [] t143443 = true := by
  decide +kernel
def t143442 : CertTree := (.conflictDup 0 3 5 7)
theorem t143442_ok : checkTreeNode 11 72 11 [7,8,1,0,4,10,6,0,2,3] [] [] t143442 = true := by
  decide +kernel
def t143441 : CertTree := (.conflictDup 0 2 2 5)
theorem t143441_ok : checkTreeNode 11 72 11 [7,8,1,10,4,0,6,0,2,3] [] [] t143441 = true := by
  decide +kernel
def t143440 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143440_ok : checkTreeNode 11 72 11 [7,8,1,0,4,0,6,0,2,3] [10] [] t143440 = true := by
  decide +kernel
def t143439 : CertTree := (.branch false t177576 [(3,t177577),(6,t177578),(7,t177579)])
theorem t143439_ok : checkTreeNode 11 72 11 [7,8,1,0,4,6,0,0,2,3] [] [] t143439 = true := by
  dsimp only [t143439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177576_ok,t177577_ok,t177578_ok,t177579_ok]
  decide +kernel
def t143438 : CertTree := (.conflictDup 0 3 7 10)
theorem t143438_ok : checkTreeNode 11 72 11 [8,6,1,0,4,9,0,10,2,3] [] [] t143438 = true := by
  decide +kernel
def t143437 : CertTree := (.branch false t177573 [(3,t177574),(7,t177575)])
theorem t143437_ok : checkTreeNode 11 72 11 [8,6,1,0,4,9,10,0,2,3] [] [] t143437 = true := by
  dsimp only [t143437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177573_ok,t177574_ok,t177575_ok]
  decide +kernel
def t143436 : CertTree := (.conflictDup 0 2 3 5)
theorem t143436_ok : checkTreeNode 11 72 11 [8,6,1,10,4,9,0,0,2,3] [] [] t143436 = true := by
  decide +kernel
def t143435 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t143435_ok : checkTreeNode 11 72 11 [8,6,1,0,4,9,0,0,2,3] [10] [] t143435 = true := by
  decide +kernel
def t143434 : CertTree := (.conflictDup 0 3 7 10)
theorem t143434_ok : checkTreeNode 11 72 11 [6,8,1,0,4,0,7,10,2,3] [] [] t143434 = true := by
  decide +kernel
def t143433 : CertTree := (.conflictDup 0 2 4 6)
theorem t143433_ok : checkTreeNode 11 72 11 [6,8,1,0,4,10,7,0,2,3] [] [] t143433 = true := by
  decide +kernel
def t143432 : CertTree := (.conflictDup 0 2 3 5)
theorem t143432_ok : checkTreeNode 11 72 11 [6,8,1,10,4,0,7,0,2,3] [] [] t143432 = true := by
  decide +kernel
def t143431 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143431_ok : checkTreeNode 11 72 11 [6,8,1,0,4,0,7,0,2,3] [10] [] t143431 = true := by
  decide +kernel
def t143430 : CertTree := (.conflictDup 0 3 7 10)
theorem t143430_ok : checkTreeNode 11 72 11 [6,8,1,0,4,7,0,10,2,3] [] [] t143430 = true := by
  decide +kernel
def t143429 : CertTree := (.advance 4 6 t177572)
theorem t143429_ok : checkTreeNode 11 72 11 [6,8,1,0,4,7,10,0,2,3] [] [] t143429 = true := by
  dsimp only [t143429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177572_ok]
  decide +kernel
def t143428 : CertTree := (.conflictDup 2 4 4 6)
theorem t143428_ok : checkTreeNode 11 72 11 [6,8,1,10,4,7,0,0,2,3] [] [] t143428 = true := by
  decide +kernel
def t143427 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t143427_ok : checkTreeNode 11 72 11 [6,8,1,0,4,7,0,0,2,3] [10] [] t143427 = true := by
  decide +kernel
def t143426 : CertTree := (.dual 10 [(2,p 0x1e398a2c520c2104),(1,p 0x1a318a)] [])
theorem t143426_ok : checkTreeNode 11 72 11 [6,7,1,0,4,0,9,10,2,3] [] [] t143426 = true := by
  decide +kernel
def t143425 : CertTree := (.conflictDup 0 3 4 6)
theorem t143425_ok : checkTreeNode 11 72 11 [6,7,1,0,4,10,9,0,2,3] [] [] t143425 = true := by
  decide +kernel
def t143424 : CertTree := (.conflictDup 0 3 3 5)
theorem t143424_ok : checkTreeNode 11 72 11 [6,7,1,10,4,0,9,0,2,3] [] [] t143424 = true := by
  decide +kernel
def t143423 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143423_ok : checkTreeNode 11 72 11 [6,7,1,0,4,0,9,0,2,3] [10] [] t143423 = true := by
  decide +kernel
def t104049 : CertTree := (.branch false t143440 [(3,t143441),(5,t143442),(7,t143443)])
theorem t104049_ok : checkTreeNode 11 72 10 [7,8,1,0,4,0,6,0,2,3] [] [] t104049 = true := by
  dsimp only [t104049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143440_ok,t143441_ok,t143442_ok,t143443_ok]
  decide +kernel
def t104048 : CertTree := (.advance 4 6 t143439)
theorem t104048_ok : checkTreeNode 11 72 10 [7,8,1,0,4,6,0,0,2,3] [] [] t104048 = true := by
  dsimp only [t104048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143439_ok]
  decide +kernel
def t104047 : CertTree := (.conflictDup 0 2 7 10)
theorem t104047_ok : checkTreeNode 11 72 10 [8,6,1,0,4,0,0,9,2,3] [] [] t104047 = true := by
  decide +kernel
def t104046 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a2c520c2904),(3333,p 0x318c)] [])
theorem t104046_ok : checkTreeNode 11 72 10 [8,6,1,0,4,0,9,0,2,3] [] [] t104046 = true := by
  decide +kernel
def t104045 : CertTree := (.branch false t143435 [(3,t143436),(6,t143437),(7,t143438)])
theorem t104045_ok : checkTreeNode 11 72 10 [8,6,1,0,4,9,0,0,2,3] [] [] t104045 = true := by
  dsimp only [t104045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143435_ok,t143436_ok,t143437_ok,t143438_ok]
  decide +kernel
def t104044 : CertTree := (.conflictDup 0 2 2 5)
theorem t104044_ok : checkTreeNode 11 72 10 [8,6,1,9,4,0,0,0,2,3] [] [] t104044 = true := by
  decide +kernel
def t104043 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t104043_ok : checkTreeNode 11 72 10 [8,6,1,0,4,0,0,0,2,3] [9] [] t104043 = true := by
  decide +kernel
def t104042 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t104042_ok : checkTreeNode 11 72 10 [6,0,1,0,4,8,7,9,2,3] [] [] t104042 = true := by
  decide +kernel
def t104041 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104041_ok : checkTreeNode 11 72 10 [6,0,1,9,4,8,7,0,2,3] [] [] t104041 = true := by
  decide +kernel
def t104040 : CertTree := (.conflictDup 0 2 5 7)
theorem t104040_ok : checkTreeNode 11 72 10 [6,9,1,0,4,8,7,0,2,3] [] [] t104040 = true := by
  decide +kernel
def t104039 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104039_ok : checkTreeNode 11 72 10 [6,0,1,0,4,8,7,0,2,3] [9] [] t104039 = true := by
  decide +kernel
def t104038 : CertTree := (.branch false t143431 [(3,t143432),(5,t143433),(7,t143434)])
theorem t104038_ok : checkTreeNode 11 72 10 [6,8,1,0,4,0,7,0,2,3] [] [] t104038 = true := by
  dsimp only [t104038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143431_ok,t143432_ok,t143433_ok,t143434_ok]
  decide +kernel
def t104037 : CertTree := (.dual 7 [(1,p 0xd1483122082)] [])
theorem t104037_ok : checkTreeNode 11 72 10 [6,0,1,0,4,7,9,8,2,3] [] [] t104037 = true := by
  decide +kernel
def t104036 : CertTree := (.conflictDup 3 5 7 10)
theorem t104036_ok : checkTreeNode 11 72 10 [6,0,1,9,4,7,0,8,2,3] [] [] t104036 = true := by
  decide +kernel
def t104035 : CertTree := (.conflictDup 1 3 7 9)
theorem t104035_ok : checkTreeNode 11 72 10 [6,9,1,0,4,7,0,8,2,3] [] [] t104035 = true := by
  decide +kernel
def t104034 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104034_ok : checkTreeNode 11 72 10 [6,0,1,0,4,7,0,8,2,3] [9] [] t104034 = true := by
  decide +kernel
def t104033 : CertTree := (.conflictDup 4 6 7 9)
theorem t104033_ok : checkTreeNode 11 72 10 [6,0,1,0,4,7,8,9,2,3] [] [] t104033 = true := by
  decide +kernel
def t104032 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104032_ok : checkTreeNode 11 72 10 [6,0,1,9,4,7,8,0,2,3] [] [] t104032 = true := by
  decide +kernel
def t104031 : CertTree := (.conflictDup 0 2 5 7)
theorem t104031_ok : checkTreeNode 11 72 10 [6,9,1,0,4,7,8,0,2,3] [] [] t104031 = true := by
  decide +kernel
def t104030 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104030_ok : checkTreeNode 11 72 10 [6,0,1,0,4,7,8,0,2,3] [9] [] t104030 = true := by
  decide +kernel
def t104029 : CertTree := (.branch false t143427 [(3,t143428),(6,t143429),(7,t143430)])
theorem t104029_ok : checkTreeNode 11 72 10 [6,8,1,0,4,7,0,0,2,3] [] [] t104029 = true := by
  dsimp only [t104029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143427_ok,t143428_ok,t143429_ok,t143430_ok]
  decide +kernel
def t104028 : CertTree := (.conflictDup 0 3 7 10)
theorem t104028_ok : checkTreeNode 11 72 10 [6,7,1,0,4,0,0,9,2,3] [] [] t104028 = true := by
  decide +kernel
def t104027 : CertTree := (.branch false t143423 [(3,t143424),(5,t143425),(7,t143426)])
theorem t104027_ok : checkTreeNode 11 72 10 [6,7,1,0,4,0,9,0,2,3] [] [] t104027 = true := by
  dsimp only [t104027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143423_ok,t143424_ok,t143425_ok,t143426_ok]
  decide +kernel
def t104026 : CertTree := (.conflictDup 0 2 4 6)
theorem t104026_ok : checkTreeNode 11 72 10 [6,7,1,0,4,9,0,0,2,3] [] [] t104026 = true := by
  decide +kernel
def t104025 : CertTree := (.conflictDup 0 2 3 5)
theorem t104025_ok : checkTreeNode 11 72 10 [6,7,1,9,4,0,0,0,2,3] [] [] t104025 = true := by
  decide +kernel
def t104024 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t104024_ok : checkTreeNode 11 72 10 [6,7,1,0,4,0,0,0,2,3] [9] [] t104024 = true := by
  decide +kernel
def t65002 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65002_ok : checkTreeNode 11 72 9 [7,0,1,0,4,0,6,8,2,3] [] [] t65002 = true := by
  decide +kernel
def t65001 : CertTree := (.dual 10003 [(667,p 0x2a520e290614828f1c831a2882),(333,p 0xa94838b14830e1882)] [])
theorem t65001_ok : checkTreeNode 11 72 9 [7,0,1,0,4,8,6,0,2,3] [] [] t65001 = true := by
  decide +kernel
def t65000 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t65000_ok : checkTreeNode 11 72 9 [7,0,1,8,4,0,6,0,2,3] [] [] t65000 = true := by
  decide +kernel
def t64999 : CertTree := (.advance 1 3 t104049)
theorem t64999_ok : checkTreeNode 11 72 9 [7,8,1,0,4,0,6,0,2,3] [] [] t64999 = true := by
  dsimp only [t64999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104049_ok]
  decide +kernel
def t64998 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64998_ok : checkTreeNode 11 72 9 [7,0,1,0,4,0,6,0,2,3] [8] [] t64998 = true := by
  decide +kernel
def t64997 : CertTree := (.conflictDup 4 6 7 9)
theorem t64997_ok : checkTreeNode 11 72 9 [7,0,1,0,4,6,0,8,2,3] [] [] t64997 = true := by
  decide +kernel
def t64996 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c831a2082),(1667,p 0x1884)] [])
theorem t64996_ok : checkTreeNode 11 72 9 [7,0,1,0,4,6,8,0,2,3] [] [] t64996 = true := by
  decide +kernel
def t64995 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t64995_ok : checkTreeNode 11 72 9 [7,0,1,8,4,6,0,0,2,3] [] [] t64995 = true := by
  decide +kernel
def t64994 : CertTree := (.advance 1 3 t104048)
theorem t64994_ok : checkTreeNode 11 72 9 [7,8,1,0,4,6,0,0,2,3] [] [] t64994 = true := by
  dsimp only [t64994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104048_ok]
  decide +kernel
def t64993 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64993_ok : checkTreeNode 11 72 9 [7,0,1,0,4,6,0,0,2,3] [8] [] t64993 = true := by
  decide +kernel
def t64992 : CertTree := (.dual 16 [(1,p 0x2a78e628b14830a4107),(1,p 0x2a78e628b1483084107),(1,p 0x2678c628b1483084107),(5,p 0xc6303)] [])
theorem t64992_ok : checkTreeNode 11 72 9 [0,6,1,0,4,0,0,8,2,3] [] [] t64992 = true := by
  decide +kernel
def t64991 : CertTree := (.dual 10003 [(417,p 0x54a41c78e628d18830a4109),(1250,p 0x54a41c78e628b1483084107),(2500,p 0xc6303)] [])
theorem t64991_ok : checkTreeNode 11 72 9 [0,6,1,0,4,0,8,0,2,3] [] [] t64991 = true := by
  decide +kernel
def t64990 : CertTree := (.dual 5 [(1,p 0x5531ce60e728b1483084107)] [])
theorem t64990_ok : checkTreeNode 11 72 9 [0,6,1,0,4,8,0,0,2,3] [] [] t64990 = true := by
  decide +kernel
def t64989 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t64989_ok : checkTreeNode 11 72 9 [0,6,1,8,4,0,0,0,2,3] [] [] t64989 = true := by
  decide +kernel
def t64988 : CertTree := (.branch false t104043 [(3,t104044),(5,t104045),(6,t104046),(7,t104047)])
theorem t64988_ok : checkTreeNode 11 72 9 [8,6,1,0,4,0,0,0,2,3] [] [] t64988 = true := by
  dsimp only [t64988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104043_ok,t104044_ok,t104045_ok,t104046_ok,t104047_ok]
  decide +kernel
def t64987 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t64987_ok : checkTreeNode 11 72 9 [0,6,1,0,4,0,0,0,2,3] [8] [] t64987 = true := by
  decide +kernel
def t64986 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64986_ok : checkTreeNode 11 72 9 [6,0,1,0,4,0,8,7,2,3] [] [] t64986 = true := by
  decide +kernel
def t64985 : CertTree := (.conflictDup 4 6 7 10)
theorem t64985_ok : checkTreeNode 11 72 9 [6,0,1,0,4,8,0,7,2,3] [] [] t64985 = true := by
  decide +kernel
def t64984 : CertTree := (.conflictDup 3 5 7 10)
theorem t64984_ok : checkTreeNode 11 72 9 [6,0,1,8,4,0,0,7,2,3] [] [] t64984 = true := by
  decide +kernel
def t64983 : CertTree := (.conflictDup 1 3 7 9)
theorem t64983_ok : checkTreeNode 11 72 9 [6,8,1,0,4,0,0,7,2,3] [] [] t64983 = true := by
  decide +kernel
def t64982 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64982_ok : checkTreeNode 11 72 9 [6,0,1,0,4,0,0,7,2,3] [8] [] t64982 = true := by
  decide +kernel
def t64981 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64981_ok : checkTreeNode 11 72 9 [6,0,1,0,4,0,7,8,2,3] [] [] t64981 = true := by
  decide +kernel
def t64980 : CertTree := (.branch false t104039 [(1,t104040),(3,t104041),(7,t104042)])
theorem t64980_ok : checkTreeNode 11 72 9 [6,0,1,0,4,8,7,0,2,3] [] [] t64980 = true := by
  dsimp only [t64980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104039_ok,t104040_ok,t104041_ok,t104042_ok]
  decide +kernel
def t64979 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64979_ok : checkTreeNode 11 72 9 [6,0,1,8,4,0,7,0,2,3] [] [] t64979 = true := by
  decide +kernel
def t64978 : CertTree := (.advance 1 3 t104038)
theorem t64978_ok : checkTreeNode 11 72 9 [6,8,1,0,4,0,7,0,2,3] [] [] t64978 = true := by
  dsimp only [t64978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104038_ok]
  decide +kernel
def t64977 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64977_ok : checkTreeNode 11 72 9 [6,0,1,0,4,0,7,0,2,3] [8] [] t64977 = true := by
  decide +kernel
def t64976 : CertTree := (.branch false t104034 [(1,t104035),(3,t104036),(6,t104037)])
theorem t64976_ok : checkTreeNode 11 72 9 [6,0,1,0,4,7,0,8,2,3] [] [] t64976 = true := by
  dsimp only [t64976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104034_ok,t104035_ok,t104036_ok,t104037_ok]
  decide +kernel
def t64975 : CertTree := (.branch false t104030 [(1,t104031),(3,t104032),(7,t104033)])
theorem t64975_ok : checkTreeNode 11 72 9 [6,0,1,0,4,7,8,0,2,3] [] [] t64975 = true := by
  dsimp only [t64975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104030_ok,t104031_ok,t104032_ok,t104033_ok]
  decide +kernel
def t64974 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t64974_ok : checkTreeNode 11 72 9 [6,0,1,8,4,7,0,0,2,3] [] [] t64974 = true := by
  decide +kernel
def t64973 : CertTree := (.advance 1 3 t104029)
theorem t64973_ok : checkTreeNode 11 72 9 [6,8,1,0,4,7,0,0,2,3] [] [] t64973 = true := by
  dsimp only [t64973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104029_ok]
  decide +kernel
def t64972 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64972_ok : checkTreeNode 11 72 9 [6,0,1,0,4,7,0,0,2,3] [8] [] t64972 = true := by
  decide +kernel
def t64971 : CertTree := (.branch false t104024 [(3,t104025),(5,t104026),(6,t104027),(7,t104028)])
theorem t64971_ok : checkTreeNode 11 72 9 [6,7,1,0,4,0,0,0,2,3] [] [] t64971 = true := by
  dsimp only [t64971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104024_ok,t104025_ok,t104026_ok,t104027_ok,t104028_ok]
  decide +kernel
def t34006 : CertTree := (.dual 10002 [(417,p 0x1318c51a3106249),(625,p 0x1118c51629061c7),(833,p 0xd18c51629061c7),(417,p 0xd18c51221061c7),(2083,p 0xc6303)] [])
theorem t34006_ok : checkTreeNode 11 72 8 [0,0,1,0,4,0,6,7,2,3] [] [] t34006 = true := by
  decide +kernel
def t34005 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34005_ok : checkTreeNode 11 72 8 [0,0,1,0,4,7,6,0,2,3] [] [] t34005 = true := by
  decide +kernel
def t34004 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731031862cb),(2,p 0x2a520e4473143188249),(2,p 0x29081e318a1c7),(1,p 0x318c145),(9,p 0x3)] [])
theorem t34004_ok : checkTreeNode 11 72 8 [0,0,1,7,4,0,6,0,2,3] [] [] t34004 = true := by
  decide +kernel
def t34003 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303),(1667,p 0x3)] [])
theorem t34003_ok : checkTreeNode 11 72 8 [0,7,1,0,4,0,6,0,2,3] [] [] t34003 = true := by
  decide +kernel
def t34002 : CertTree := (.branch false t64998 [(1,t64999),(3,t65000),(5,t65001),(7,t65002)])
theorem t34002_ok : checkTreeNode 11 72 8 [7,0,1,0,4,0,6,0,2,3] [] [] t34002 = true := by
  dsimp only [t34002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64998_ok,t64999_ok,t65000_ok,t65001_ok,t65002_ok]
  decide +kernel
def t34001 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t34001_ok : checkTreeNode 11 72 8 [0,0,1,0,4,0,6,0,2,3] [7] [] t34001 = true := by
  decide +kernel
def t34000 : CertTree := (.dual 11 [(1,p 0x2a51cc24e51a31062c9),(1,p 0x1221061c3),(1,p 0x1c3)] [])
theorem t34000_ok : checkTreeNode 11 72 8 [0,0,1,0,4,6,0,7,2,3] [] [] t34000 = true := by
  decide +kernel
def t33999 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051e390634d),(715,p 0x4a101c7),(3571,p 0x3)] [])
theorem t33999_ok : checkTreeNode 11 72 8 [0,0,1,0,4,6,7,0,2,3] [] [] t33999 = true := by
  decide +kernel
def t33998 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c82cb),(2,p 0x1554839839ca249),(2,p 0xa9e39cc1c7),(1,p 0x39ce145),(9,p 0x3)] [])
theorem t33998_ok : checkTreeNode 11 72 8 [0,0,1,7,4,6,0,0,2,3] [] [] t33998 = true := by
  decide +kernel
def t33997 : CertTree := (.dual 10000 [(909,p 0x55528e612728d18830c410b),(5455,p 0x3)] [])
theorem t33997_ok : checkTreeNode 11 72 8 [0,7,1,0,4,6,0,0,2,3] [] [] t33997 = true := by
  decide +kernel
def t33996 : CertTree := (.branch false t64993 [(1,t64994),(3,t64995),(6,t64996),(7,t64997)])
theorem t33996_ok : checkTreeNode 11 72 8 [7,0,1,0,4,6,0,0,2,3] [] [] t33996 = true := by
  dsimp only [t33996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64993_ok,t64994_ok,t64995_ok,t64996_ok,t64997_ok]
  decide +kernel
def t33995 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e31062cb),(2,p 0xaaa41cc1ce51a2906249),(2,p 0x153c739829081c7),(1,p 0x739c2108145),(9,p 0x3)] [])
theorem t33995_ok : checkTreeNode 11 72 8 [0,0,1,0,4,6,0,0,2,3] [7] [] t33995 = true := by
  decide +kernel
def t33994 : CertTree := (.branch false t64987 [(0,t64988),(3,t64989),(5,t64990),(6,t64991),(7,t64992)])
theorem t33994_ok : checkTreeNode 11 72 8 [0,6,1,0,4,0,0,0,2,3] [] [] t33994 = true := by
  dsimp only [t33994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64987_ok,t64988_ok,t64989_ok,t64990_ok,t64991_ok,t64992_ok]
  decide +kernel
def t33993 : CertTree := (.branch false t64982 [(1,t64983),(3,t64984),(5,t64985),(6,t64986)])
theorem t33993_ok : checkTreeNode 11 72 8 [6,0,1,0,4,0,0,7,2,3] [] [] t33993 = true := by
  dsimp only [t33993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64982_ok,t64983_ok,t64984_ok,t64985_ok,t64986_ok]
  decide +kernel
def t33992 : CertTree := (.branch false t64977 [(1,t64978),(3,t64979),(5,t64980),(7,t64981)])
theorem t33992_ok : checkTreeNode 11 72 8 [6,0,1,0,4,0,7,0,2,3] [] [] t33992 = true := by
  dsimp only [t33992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64977_ok,t64978_ok,t64979_ok,t64980_ok,t64981_ok]
  decide +kernel
def t33991 : CertTree := (.branch false t64972 [(1,t64973),(3,t64974),(6,t64975),(7,t64976)])
theorem t33991_ok : checkTreeNode 11 72 8 [6,0,1,0,4,7,0,0,2,3] [] [] t33991 = true := by
  dsimp only [t33991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64972_ok,t64973_ok,t64974_ok,t64975_ok,t64976_ok]
  decide +kernel
def t33990 : CertTree := (.dual 6 [(1,p 0x5553c7314318818c3122082)] [])
theorem t33990_ok : checkTreeNode 11 72 8 [6,0,1,7,4,0,0,0,2,3] [] [] t33990 = true := by
  decide +kernel
def t33989 : CertTree := (.advance 1 3 t64971)
theorem t33989_ok : checkTreeNode 11 72 8 [6,7,1,0,4,0,0,0,2,3] [] [] t33989 = true := by
  dsimp only [t33989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64971_ok]
  decide +kernel
def t33988 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33988_ok : checkTreeNode 11 72 8 [6,0,1,0,4,0,0,0,2,3] [7] [] t33988 = true := by
  decide +kernel
def t15065 : CertTree := (.dual 4 [(1,p 0x4cf18c51629061c7),(1,p 0xc6303)] [])
theorem t15065_ok : checkTreeNode 11 72 7 [0,0,1,0,4,0,0,6,2,3] [] [] t15065 = true := by
  decide +kernel
def t15064 : CertTree := (.branch false t34001 [(0,t34002),(1,t34003),(3,t34004),(5,t34005),(7,t34006)])
theorem t15064_ok : checkTreeNode 11 72 7 [0,0,1,0,4,0,6,0,2,3] [] [] t15064 = true := by
  dsimp only [t15064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34001_ok,t34002_ok,t34003_ok,t34004_ok,t34005_ok,t34006_ok]
  decide +kernel
def t15063 : CertTree := (.branch false t33995 [(0,t33996),(1,t33997),(3,t33998),(6,t33999),(7,t34000)])
theorem t15063_ok : checkTreeNode 11 72 7 [0,0,1,0,4,6,0,0,2,3] [] [] t15063 = true := by
  dsimp only [t15063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33995_ok,t33996_ok,t33997_ok,t33998_ok,t33999_ok,t34000_ok]
  decide +kernel
def t15062 : CertTree := (.dual 30 [(1,p 0xaaaa90628731031862cb),(2,p 0x5554473143188249),(2,p 0x2a79e318a1c7),(1,p 0x1e318c145),(9,p 0x3)] [])
theorem t15062_ok : checkTreeNode 11 72 7 [0,0,1,6,4,0,0,0,2,3] [] [] t15062 = true := by
  decide +kernel
def t15061 : CertTree := (.advance 1 3 t33994)
theorem t15061_ok : checkTreeNode 11 72 7 [0,6,1,0,4,0,0,0,2,3] [] [] t15061 = true := by
  dsimp only [t15061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33994_ok]
  decide +kernel
def t15060 : CertTree := (.branch false t33988 [(1,t33989),(3,t33990),(5,t33991),(6,t33992),(7,t33993)])
theorem t15060_ok : checkTreeNode 11 72 7 [6,0,1,0,4,0,0,0,2,3] [] [] t15060 = true := by
  dsimp only [t15060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33988_ok,t33989_ok,t33990_ok,t33991_ok,t33992_ok,t33993_ok]
  decide +kernel
def t15059 : CertTree := (.dual 30 [(1,p 0x1555520c51e31062cb),(2,p 0x155511cc51a2906249),(2,p 0x54f3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t15059_ok : checkTreeNode 11 72 7 [0,0,1,0,4,0,0,0,2,3] [6] [] t15059 = true := by
  decide +kernel
def t5133 : CertTree := (.branch false t15059 [(0,t15060),(1,t15061),(3,t15062),(5,t15063),(6,t15064),(7,t15065)])
theorem t5133_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,0,0,2,3] [] [] t5133 = true := by
  dsimp only [t5133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15059_ok,t15060_ok,t15061_ok,t15062_ok,t15063_ok,t15064_ok,t15065_ok]
  decide +kernel
def t1356 : CertTree := (.advance 8 10 t5133)
theorem t1356_ok : checkTreeNode 11 72 5 [0,0,1,0,4,0,0,0,2,3] [] [] t1356 = true := by
  dsimp only [t1356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5133_ok]
  decide +kernel
end Pure11L72
