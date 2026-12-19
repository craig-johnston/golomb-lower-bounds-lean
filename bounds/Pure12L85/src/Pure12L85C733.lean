import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207801 : CertTree := (.conflictDup 4 7 8 11)
theorem t207801_ok : checkTreeNode 12 85 15 [2,3,10,0,1,8,14,6,12,7,4] [] [] t207801 = true := by
  decide +kernel
def t207800 : CertTree := (.conflictDup 3 6 8 11)
theorem t207800_ok : checkTreeNode 12 85 15 [2,3,10,14,1,8,0,6,12,7,4] [] [] t207800 = true := by
  decide +kernel
def t207799 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207799_ok : checkTreeNode 12 85 15 [2,3,10,0,1,8,0,6,12,7,4] [14] [] t207799 = true := by
  decide +kernel
def t207798 : CertTree := (.conflictDup 4 7 8 10)
theorem t207798_ok : checkTreeNode 12 85 15 [2,3,10,0,1,8,12,6,14,7,4] [] [] t207798 = true := by
  decide +kernel
def t207797 : CertTree := (.conflictDup 1 4 4 8)
theorem t207797_ok : checkTreeNode 12 85 15 [2,3,10,14,1,8,12,6,0,7,4] [] [] t207797 = true := by
  decide +kernel
def t207796 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207796_ok : checkTreeNode 12 85 15 [2,3,10,0,1,8,12,6,0,7,4] [14] [] t207796 = true := by
  decide +kernel
def t201133 : CertTree := (.branch false t207799 [(3,t207800),(6,t207801)])
theorem t201133_ok : checkTreeNode 12 85 14 [2,3,10,0,1,8,0,6,12,7,4] [] [] t201133 = true := by
  dsimp only [t201133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207799_ok,t207800_ok,t207801_ok]
  decide +kernel
def t201132 : CertTree := (.branch false t207796 [(3,t207797),(8,t207798)])
theorem t201132_ok : checkTreeNode 12 85 14 [2,3,10,0,1,8,12,6,0,7,4] [] [] t201132 = true := by
  dsimp only [t201132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207796_ok,t207797_ok,t207798_ok]
  decide +kernel
def t185453 : CertTree := (.conflictDup 5 7 7 10)
theorem t185453_ok : checkTreeNode 12 85 13 [2,3,0,0,1,9,12,6,8,7,4] [] [] t185453 = true := by
  decide +kernel
def t185452 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t185452_ok : checkTreeNode 12 85 13 [2,3,0,12,1,9,0,6,8,7,4] [] [] t185452 = true := by
  decide +kernel
def t185451 : CertTree := (.conflictDup 1 3 8 10)
theorem t185451_ok : checkTreeNode 12 85 13 [2,3,12,0,1,9,0,6,8,7,4] [] [] t185451 = true := by
  decide +kernel
def t185450 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185450_ok : checkTreeNode 12 85 13 [2,3,0,0,1,9,0,6,8,7,4] [12] [] t185450 = true := by
  decide +kernel
def t185449 : CertTree := (.conflictDup 4 7 8 11)
theorem t185449_ok : checkTreeNode 12 85 13 [2,3,0,0,1,8,12,6,10,7,4] [] [] t185449 = true := by
  decide +kernel
def t185448 : CertTree := (.conflictDup 3 6 8 11)
theorem t185448_ok : checkTreeNode 12 85 13 [2,3,0,12,1,8,0,6,10,7,4] [] [] t185448 = true := by
  decide +kernel
def t185447 : CertTree := (.conflictDup 0 3 8 10)
theorem t185447_ok : checkTreeNode 12 85 13 [2,3,12,0,1,8,0,6,10,7,4] [] [] t185447 = true := by
  decide +kernel
def t185446 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185446_ok : checkTreeNode 12 85 13 [2,3,0,0,1,8,0,6,10,7,4] [12] [] t185446 = true := by
  decide +kernel
def t185445 : CertTree := (.advance 1 3 t201133)
theorem t185445_ok : checkTreeNode 12 85 13 [2,3,10,0,1,8,0,6,12,7,4] [] [] t185445 = true := by
  dsimp only [t185445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201133_ok]
  decide +kernel
def t185444 : CertTree := (.advance 1 3 t201132)
theorem t185444_ok : checkTreeNode 12 85 13 [2,3,10,0,1,8,12,6,0,7,4] [] [] t185444 = true := by
  dsimp only [t185444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201132_ok]
  decide +kernel
def t185443 : CertTree := (.conflictDup 1 3 3 5)
theorem t185443_ok : checkTreeNode 12 85 13 [2,3,10,12,1,8,0,6,0,7,4] [] [] t185443 = true := by
  decide +kernel
def t185442 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185442_ok : checkTreeNode 12 85 13 [2,3,10,0,1,8,0,6,0,7,4] [12] [] t185442 = true := by
  decide +kernel
def t156689 : CertTree := (.branch false t185450 [(2,t185451),(3,t185452),(6,t185453)])
theorem t156689_ok : checkTreeNode 12 85 12 [2,3,0,0,1,9,0,6,8,7,4] [] [] t156689 = true := by
  dsimp only [t156689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185450_ok,t185451_ok,t185452_ok,t185453_ok]
  decide +kernel
def t156688 : CertTree := (.branch false t185446 [(2,t185447),(3,t185448),(6,t185449)])
theorem t156688_ok : checkTreeNode 12 85 12 [2,3,0,0,1,8,0,6,10,7,4] [] [] t156688 = true := by
  dsimp only [t156688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185446_ok,t185447_ok,t185448_ok,t185449_ok]
  decide +kernel
def t156687 : CertTree := (.branch false t185442 [(3,t185443),(6,t185444),(8,t185445)])
theorem t156687_ok : checkTreeNode 12 85 12 [2,3,10,0,1,8,0,6,0,7,4] [] [] t156687 = true := by
  dsimp only [t156687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185442_ok,t185443_ok,t185444_ok,t185445_ok]
  decide +kernel
def t156686 : CertTree := (.conflictDup 4 7 7 10)
theorem t156686_ok : checkTreeNode 12 85 12 [2,3,0,0,1,9,11,6,7,8,4] [] [] t156686 = true := by
  decide +kernel
def t156685 : CertTree := (.conflictDup 3 5 9 11)
theorem t156685_ok : checkTreeNode 12 85 12 [2,3,0,11,1,9,0,6,7,8,4] [] [] t156685 = true := by
  decide +kernel
def t156684 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t156684_ok : checkTreeNode 12 85 12 [2,3,11,0,1,9,0,6,7,8,4] [] [] t156684 = true := by
  decide +kernel
def t156683 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156683_ok : checkTreeNode 12 85 12 [2,3,0,0,1,9,0,6,7,8,4] [11] [] t156683 = true := by
  decide +kernel
def t116682 : CertTree := (.advance 9 11 t156689)
theorem t116682_ok : checkTreeNode 12 85 11 [2,3,0,0,1,9,0,6,8,7,4] [] [] t116682 = true := by
  dsimp only [t116682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156689_ok]
  decide +kernel
def t116681 : CertTree := (.advance 9 11 t156688)
theorem t116681_ok : checkTreeNode 12 85 11 [2,3,0,0,1,8,0,6,10,7,4] [] [] t116681 = true := by
  dsimp only [t116681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156688_ok]
  decide +kernel
def t116680 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e292614929134618830c2),(1,p 0xa92940b1c318818c2),(1,p 0x18c6)] [])
theorem t116680_ok : checkTreeNode 12 85 11 [2,3,0,0,1,8,10,6,0,7,4] [] [] t116680 = true := by
  decide +kernel
def t116679 : CertTree := (.conflictDup 3 5 9 11)
theorem t116679_ok : checkTreeNode 12 85 11 [2,3,0,10,1,8,0,6,0,7,4] [] [] t116679 = true := by
  decide +kernel
def t116678 : CertTree := (.advance 9 11 t156687)
theorem t116678_ok : checkTreeNode 12 85 11 [2,3,10,0,1,8,0,6,0,7,4] [] [] t116678 = true := by
  dsimp only [t116678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156687_ok]
  decide +kernel
def t116677 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116677_ok : checkTreeNode 12 85 11 [2,3,0,0,1,8,0,6,0,7,4] [10] [] t116677 = true := by
  decide +kernel
def t116676 : CertTree := (.branch false t156683 [(2,t156684),(3,t156685),(6,t156686)])
theorem t116676_ok : checkTreeNode 12 85 11 [2,3,0,0,1,9,0,6,7,8,4] [] [] t116676 = true := by
  dsimp only [t116676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156683_ok,t156684_ok,t156685_ok,t156686_ok]
  decide +kernel
def t77562 : CertTree := (.conflictDup 6 8 8 11)
theorem t77562_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,8,9,6,7,4] [] [] t77562 = true := by
  decide +kernel
def t77561 : CertTree := (.conflictDup 5 7 8 11)
theorem t77561_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,8,0,6,7,4] [] [] t77561 = true := by
  decide +kernel
def t77560 : CertTree := (.dual 9999 [(833,p 0x2e520e44831439882c518828c2),(278,p 0x2e4a0e3c731439882c518828c2),(833,p 0x21081a318a)] [])
theorem t77560_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,8,0,6,7,4] [] [] t77560 = true := by
  decide +kernel
def t77559 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t77559_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,8,0,6,7,4] [] [] t77559 = true := by
  decide +kernel
def t77558 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77558_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,8,0,6,7,4] [9] [] t77558 = true := by
  decide +kernel
def t77557 : CertTree := (.dual 10 [(1,p 0x992628f2c518828c2)] [])
theorem t77557_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,9,7,6,8,4] [] [] t77557 = true := by
  decide +kernel
def t77556 : CertTree := (.dual 5 [(1,p 0x111ce60e728d1c318818c2),(1,p 0x739c58e18c4)] [])
theorem t77556_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,0,7,6,8,4] [] [] t77556 = true := by
  decide +kernel
def t77555 : CertTree := (.dual 5001 [(430,p 0x174c8314398834518828c2),(54,p 0x133c731431882c518828c2),(215,p 0x34631418c6)] [])
theorem t77555_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,0,7,6,8,4] [] [] t77555 = true := by
  decide +kernel
def t77554 : CertTree := (.conflictDup 1 3 9 11)
theorem t77554_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,0,7,6,8,4] [] [] t77554 = true := by
  decide +kernel
def t77553 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77553_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,0,7,6,8,4] [9] [] t77553 = true := by
  decide +kernel
def t77552 : CertTree := (.dual 10 [(1,p 0x992628f2c518828c2)] [])
theorem t77552_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,7,9,6,8,4] [] [] t77552 = true := by
  decide +kernel
def t77551 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t77551_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,7,0,6,8,4] [] [] t77551 = true := by
  decide +kernel
def t77550 : CertTree := (.dual 10000 [(1111,p 0x2e520e44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t77550_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,7,0,6,8,4] [] [] t77550 = true := by
  decide +kernel
def t77549 : CertTree := (.conflictDup 1 3 9 11)
theorem t77549_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,7,0,6,8,4] [] [] t77549 = true := by
  decide +kernel
def t77548 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77548_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,7,0,6,8,4] [9] [] t77548 = true := by
  decide +kernel
def t77547 : CertTree := (.conflictDup 6 8 8 10)
theorem t77547_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,9,6,8,7,4] [] [] t77547 = true := by
  decide +kernel
def t77546 : CertTree := (.advance 4 6 t116682)
theorem t77546_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,0,6,8,7,4] [] [] t77546 = true := by
  dsimp only [t77546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116682_ok]
  decide +kernel
def t77545 : CertTree := (.dual 10000 [(741,p 0x1544831439882c518828c2),(370,p 0x1344831431882c518828c2),(741,p 0x79a318a)] [])
theorem t77545_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,0,6,8,7,4] [] [] t77545 = true := by
  decide +kernel
def t77544 : CertTree := (.conflictDup 0 3 7 9)
theorem t77544_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,0,6,8,7,4] [] [] t77544 = true := by
  decide +kernel
def t77543 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77543_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,0,6,8,7,4] [9] [] t77543 = true := by
  decide +kernel
def t77542 : CertTree := (.dual 10 [(1,p 0x992628f2c518828c2)] [])
theorem t77542_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,8,6,9,7,4] [] [] t77542 = true := by
  decide +kernel
def t77541 : CertTree := (.dual 9999 [(588,p 0x5cb4a05a4e252612929134618828c2),(1177,p 0xa92940b1c318818c2)] [])
theorem t77541_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,8,6,0,7,4] [] [] t77541 = true := by
  decide +kernel
def t77540 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t77540_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,8,6,0,7,4] [] [] t77540 = true := by
  decide +kernel
def t77539 : CertTree := (.conflictDup 0 3 6 8)
theorem t77539_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,8,6,0,7,4] [] [] t77539 = true := by
  decide +kernel
def t77538 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t77538_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,8,6,0,7,4] [9] [] t77538 = true := by
  decide +kernel
def t77537 : CertTree := (.branch false t116677 [(2,t116678),(3,t116679),(6,t116680),(8,t116681)])
theorem t77537_ok : checkTreeNode 12 85 10 [2,3,0,0,1,8,0,6,0,7,4] [] [] t77537 = true := by
  dsimp only [t77537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116677_ok,t116678_ok,t116679_ok,t116680_ok,t116681_ok]
  decide +kernel
def t77536 : CertTree := (.conflictDup 6 8 8 10)
theorem t77536_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,9,6,7,8,4] [] [] t77536 = true := by
  decide +kernel
def t77535 : CertTree := (.advance 4 6 t116676)
theorem t77535_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,0,6,7,8,4] [] [] t77535 = true := by
  dsimp only [t77535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116676_ok]
  decide +kernel
def t77534 : CertTree := (.dual 5001 [(430,p 0x174c8314398834518828c2),(54,p 0x133c731431882c518828c2),(215,p 0x34631418c6)] [])
theorem t77534_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,0,6,7,8,4] [] [] t77534 = true := by
  decide +kernel
def t77533 : CertTree := (.conflictDup 1 3 9 11)
theorem t77533_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,0,6,7,8,4] [] [] t77533 = true := by
  decide +kernel
def t77532 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77532_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,0,6,7,8,4] [9] [] t77532 = true := by
  decide +kernel
def t42029 : CertTree := (.dual 20 [(1,p 0x2e992628f2c518828c2),(3,p 0x2268c628b1c318818c2),(2,p 0x3cd18c51618c6)] [])
theorem t42029_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,0,8,6,7,4] [] [] t42029 = true := by
  decide +kernel
def t42028 : CertTree := (.branch false t77558 [(2,t77559),(3,t77560),(5,t77561),(7,t77562)])
theorem t42028_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,8,0,6,7,4] [] [] t42028 = true := by
  dsimp only [t42028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77558_ok,t77559_ok,t77560_ok,t77561_ok,t77562_ok]
  decide +kernel
def t42027 : CertTree := (.dual 16 [(2,p 0x5511ce60e728d1c318818c2),(2,p 0x4cf1ce60e728d1c318818c2),(1,p 0x98e738b1c318818c2),(1,p 0x131ce71618c6)] [])
theorem t42027_ok : checkTreeNode 12 85 9 [2,3,0,0,1,8,0,0,6,7,4] [] [] t42027 = true := by
  decide +kernel
def t42026 : CertTree := (.dual 9 [(1,p 0x5d33c731439882c518828c2),(3,p 0x89e318c)] [])
theorem t42026_ok : checkTreeNode 12 85 9 [2,3,0,8,1,0,0,0,6,7,4] [] [] t42026 = true := by
  decide +kernel
def t42025 : CertTree := (.conflictDup 1 3 9 11)
theorem t42025_ok : checkTreeNode 12 85 9 [2,3,8,0,1,0,0,0,6,7,4] [] [] t42025 = true := by
  decide +kernel
def t42024 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t42024_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,0,0,6,7,4] [8] [] t42024 = true := by
  decide +kernel
def t42023 : CertTree := (.branch false t77553 [(2,t77554),(3,t77555),(5,t77556),(6,t77557)])
theorem t42023_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,0,7,6,8,4] [] [] t42023 = true := by
  dsimp only [t42023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77553_ok,t77554_ok,t77555_ok,t77556_ok,t77557_ok]
  decide +kernel
def t42022 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t42022_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,8,7,6,0,4] [] [] t42022 = true := by
  decide +kernel
def t42021 : CertTree := (.dual 10 [(1,p 0x172d4916a41524e612728d34518828c2),(3,p 0x5294)] [])
theorem t42021_ok : checkTreeNode 12 85 9 [2,3,0,0,1,8,0,7,6,0,4] [] [] t42021 = true := by
  decide +kernel
def t42020 : CertTree := (.dual 9999 [(833,p 0x172d4916a41544831439882c518828c2),(278,p 0x172d4916a41344731431882c518828c2),(833,p 0x5ca52479a318a)] [])
theorem t42020_ok : checkTreeNode 12 85 9 [2,3,0,8,1,0,0,7,6,0,4] [] [] t42020 = true := by
  decide +kernel
def t42019 : CertTree := (.conflictDup 0 3 7 9)
theorem t42019_ok : checkTreeNode 12 85 9 [2,3,8,0,1,0,0,7,6,0,4] [] [] t42019 = true := by
  decide +kernel
def t42018 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t42018_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,0,7,6,0,4] [8] [] t42018 = true := by
  decide +kernel
def t42017 : CertTree := (.branch false t77548 [(2,t77549),(3,t77550),(5,t77551),(7,t77552)])
theorem t42017_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,7,0,6,8,4] [] [] t42017 = true := by
  dsimp only [t42017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77548_ok,t77549_ok,t77550_ok,t77551_ok,t77552_ok]
  decide +kernel
def t42016 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t42016_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,7,8,6,0,4] [] [] t42016 = true := by
  decide +kernel
def t42015 : CertTree := (.dual 10006 [(455,p 0x172d492e5a0e2d061282913c718830c2),(909,p 0x5cb524990838b1c318818c2),(454,p 0xb96a48842058e18c4)] [])
theorem t42015_ok : checkTreeNode 12 85 9 [2,3,0,0,1,8,7,0,6,0,4] [] [] t42015 = true := by
  decide +kernel
def t42014 : CertTree := (.dual 10002 [(123,p 0x172d492e5a0e4c931441883c718838c2),(741,p 0x172d492e5a0e4c8314398834518828c2),(83,p 0x172d4926420e3c731439882c518828c2)] [])
theorem t42014_ok : checkTreeNode 12 85 9 [2,3,0,8,1,0,7,0,6,0,4] [] [] t42014 = true := by
  decide +kernel
def t42013 : CertTree := (.dual 9999 [(571,p 0x172d492e520e44831468a41852082902),(286,p 0x172d492a4a0e3c731468a41852082902),(1143,p 0x172d4926420e3c73142908)] [])
theorem t42013_ok : checkTreeNode 12 85 9 [2,3,8,0,1,0,7,0,6,0,4] [] [] t42013 = true := by
  decide +kernel
def t42012 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t42012_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,7,0,6,0,4] [8] [] t42012 = true := by
  decide +kernel
def t42011 : CertTree := (.branch false t77543 [(2,t77544),(3,t77545),(5,t77546),(6,t77547)])
theorem t42011_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,0,6,8,7,4] [] [] t42011 = true := by
  dsimp only [t42011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77543_ok,t77544_ok,t77545_ok,t77546_ok,t77547_ok]
  decide +kernel
def t42010 : CertTree := (.branch false t77538 [(2,t77539),(3,t77540),(5,t77541),(8,t77542)])
theorem t42010_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,8,6,0,7,4] [] [] t42010 = true := by
  dsimp only [t42010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77538_ok,t77539_ok,t77540_ok,t77541_ok,t77542_ok]
  decide +kernel
def t42009 : CertTree := (.advance 4 6 t77537)
theorem t42009_ok : checkTreeNode 12 85 9 [2,3,0,0,1,8,0,6,0,7,4] [] [] t42009 = true := by
  dsimp only [t42009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77537_ok]
  decide +kernel
def t42008 : CertTree := (.dual 10000 [(847,p 0xb9694174c8314398834518828c2),(170,p 0xb9694113c731431882c518828c2),(339,p 0x25291a318a)] [])
theorem t42008_ok : checkTreeNode 12 85 9 [2,3,0,8,1,0,0,6,0,7,4] [] [] t42008 = true := by
  decide +kernel
def t42007 : CertTree := (.conflictDup 1 3 9 11)
theorem t42007_ok : checkTreeNode 12 85 9 [2,3,8,0,1,0,0,6,0,7,4] [] [] t42007 = true := by
  decide +kernel
def t42006 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t42006_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,0,6,0,7,4] [8] [] t42006 = true := by
  decide +kernel
def t42005 : CertTree := (.branch false t77532 [(2,t77533),(3,t77534),(5,t77535),(6,t77536)])
theorem t42005_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,0,6,7,8,4] [] [] t42005 = true := by
  dsimp only [t42005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77532_ok,t77533_ok,t77534_ok,t77535_ok,t77536_ok]
  decide +kernel
def t42004 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t42004_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,8,6,7,0,4] [] [] t42004 = true := by
  decide +kernel
def t42003 : CertTree := (.dual 10 [(1,p 0x172d4916a41524e612728d34518828c2),(3,p 0x5294)] [])
theorem t42003_ok : checkTreeNode 12 85 9 [2,3,0,0,1,8,0,6,7,0,4] [] [] t42003 = true := by
  decide +kernel
def t42002 : CertTree := (.dual 9999 [(833,p 0x172d4916a41544831439882c518828c2),(278,p 0x172d4916a41344731431882c518828c2),(833,p 0x5ca52479a318a)] [])
theorem t42002_ok : checkTreeNode 12 85 9 [2,3,0,8,1,0,0,6,7,0,4] [] [] t42002 = true := by
  decide +kernel
def t42001 : CertTree := (.conflictDup 0 3 7 9)
theorem t42001_ok : checkTreeNode 12 85 9 [2,3,8,0,1,0,0,6,7,0,4] [] [] t42001 = true := by
  decide +kernel
def t42000 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t42000_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,0,6,7,0,4] [8] [] t42000 = true := by
  decide +kernel
def t20903 : CertTree := (.branch false t42024 [(2,t42025),(3,t42026),(5,t42027),(6,t42028),(7,t42029)])
theorem t20903_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,0,0,6,7,4] [] [] t20903 = true := by
  dsimp only [t20903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42024_ok,t42025_ok,t42026_ok,t42027_ok,t42028_ok,t42029_ok]
  decide +kernel
def t20902 : CertTree := (.branch false t42018 [(2,t42019),(3,t42020),(5,t42021),(6,t42022),(9,t42023)])
theorem t20902_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,0,7,6,0,4] [] [] t20902 = true := by
  dsimp only [t20902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42018_ok,t42019_ok,t42020_ok,t42021_ok,t42022_ok,t42023_ok]
  decide +kernel
def t20901 : CertTree := (.branch false t42012 [(2,t42013),(3,t42014),(5,t42015),(7,t42016),(9,t42017)])
theorem t20901_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,7,0,6,0,4] [] [] t20901 = true := by
  dsimp only [t20901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42012_ok,t42013_ok,t42014_ok,t42015_ok,t42016_ok,t42017_ok]
  decide +kernel
def t20900 : CertTree := (.dual 10002 [(513,p 0x2e5a925d724e612728f34618830c2),(513,p 0x2e5a925511ce60e728d1c318818c2),(256,p 0x2e5a924cf1ce60e728d1c318818c2),(513,p 0x172d492678e730b1c318818c2),(256,p 0xa5284210)] [])
theorem t20900_ok : checkTreeNode 12 85 8 [2,3,0,0,1,7,0,0,6,0,4] [] [] t20900 = true := by
  decide +kernel
def t20899 : CertTree := (.dual 10003 [(526,p 0x2e5a925d74c8314398834518828c2),(527,p 0x2e5a925d33c731439882c518828c2),(1052,p 0xb52889e318c),(527,p 0xa528318c)] [])
theorem t20899_ok : checkTreeNode 12 85 8 [2,3,0,7,1,0,0,0,6,0,4] [] [] t20899 = true := by
  decide +kernel
def t20898 : CertTree := (.dual 10001 [(222,p 0x2e5a925d544831468c41852082902),(222,p 0x2e5a925d544831468a41852082902),(223,p 0x2e5a925d344831468a41852082902),(222,p 0x2e5a925d33c731468a41852082902),(889,p 0x2e5a924d13c73142908),(222,p 0x1729492279a318a)] [])
theorem t20898_ok : checkTreeNode 12 85 8 [2,3,7,0,1,0,0,0,6,0,4] [] [] t20898 = true := by
  decide +kernel
def t20897 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t20897_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,0,0,6,0,4] [7] [] t20897 = true := by
  decide +kernel
def t20896 : CertTree := (.branch false t42006 [(2,t42007),(3,t42008),(5,t42009),(6,t42010),(8,t42011)])
theorem t20896_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,0,6,0,7,4] [] [] t20896 = true := by
  dsimp only [t20896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42006_ok,t42007_ok,t42008_ok,t42009_ok,t42010_ok,t42011_ok]
  decide +kernel
def t20895 : CertTree := (.branch false t42000 [(2,t42001),(3,t42002),(5,t42003),(6,t42004),(9,t42005)])
theorem t20895_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,0,6,7,0,4] [] [] t20895 = true := by
  dsimp only [t20895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42000_ok,t42001_ok,t42002_ok,t42003_ok,t42004_ok,t42005_ok]
  decide +kernel
def t20894 : CertTree := (.dual 42 [(3,p 0x2eb96940b49c992628f34518828c2),(1,p 0x2eb96940a49c890628d2c518828c2),(1,p 0x1725291a318a1c318818c2)] [])
theorem t20894_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,7,6,0,0,4] [] [] t20894 = true := by
  decide +kernel
def t20893 : CertTree := (.dual 9999 [(769,p 0x2eb96941728e612728f34618830c2),(385,p 0x1725290e18c4),(384,p 0x2a4a52),(1924,p 0x5294)] [])
theorem t20893_ok : checkTreeNode 12 85 8 [2,3,0,0,1,7,0,6,0,0,4] [] [] t20893 = true := by
  decide +kernel
def t20892 : CertTree := (.dual 10000 [(833,p 0x2eb96941344831439882c518828c2),(278,p 0x2eb96941344731431882c518828c2),(1667,p 0x1725291e318c)] [])
theorem t20892_ok : checkTreeNode 12 85 8 [2,3,0,7,1,0,0,6,0,0,4] [] [] t20892 = true := by
  decide +kernel
def t20891 : CertTree := (.dual 10000 [(1111,p 0x2eb96941344831468a41852082902),(556,p 0x174c94a089a318a),(1111,p 0x1725291e318c)] [])
theorem t20891_ok : checkTreeNode 12 85 8 [2,3,7,0,1,0,0,6,0,0,4] [] [] t20891 = true := by
  decide +kernel
def t20890 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t20890_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,0,6,0,0,4] [7] [] t20890 = true := by
  decide +kernel
def t9836 : CertTree := (.branch false t20897 [(2,t20898),(3,t20899),(5,t20900),(6,t20901),(7,t20902),(9,t20903)])
theorem t9836_ok : checkTreeNode 12 85 7 [2,3,0,0,1,0,0,0,6,0,4] [] [] t9836 = true := by
  dsimp only [t9836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20897_ok,t20898_ok,t20899_ok,t20900_ok,t20901_ok,t20902_ok,t20903_ok]
  decide +kernel
def t9835 : CertTree := (.branch false t20890 [(2,t20891),(3,t20892),(5,t20893),(6,t20894),(8,t20895),(9,t20896)])
theorem t9835_ok : checkTreeNode 12 85 7 [2,3,0,0,1,0,0,6,0,0,4] [] [] t9835 = true := by
  dsimp only [t9835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20890_ok,t20891_ok,t20892_ok,t20893_ok,t20894_ok,t20895_ok,t20896_ok]
  decide +kernel
end Pure12L85
