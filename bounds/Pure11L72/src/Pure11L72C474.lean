import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229984 : CertTree := (.conflictDup 3 5 7 10)
theorem t229984_ok : checkTreeNode 11 72 18 [1,8,5,11,12,7,3,17,2,4] [15] [] t229984 = true := by
  decide +kernel
def t229983 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229983_ok : checkTreeNode 11 72 18 [1,8,5,11,12,7,3,0,2,4] [17,15] [] t229983 = true := by
  decide +kernel
def t228930 : CertTree := (.conflictDup 4 6 7 9)
theorem t228930_ok : checkTreeNode 11 72 17 [1,8,5,12,11,7,3,16,2,4] [15] [] t228930 = true := by
  decide +kernel
def t228929 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228929_ok : checkTreeNode 11 72 17 [1,8,5,12,11,7,3,0,2,4] [16,15] [] t228929 = true := by
  decide +kernel
def t228928 : CertTree := (.branch false t229983 [(7,t229984)])
theorem t228928_ok : checkTreeNode 11 72 17 [1,8,5,11,12,7,3,0,2,4] [15] [] t228928 = true := by
  dsimp only [t228928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229983_ok,t229984_ok]
  decide +kernel
def t226632 : CertTree := (.conflictDup 4 7 7 10)
theorem t226632_ok : checkTreeNode 11 72 16 [1,8,5,12,11,7,3,15,2,4] [] [] t226632 = true := by
  decide +kernel
def t226631 : CertTree := (.branch false t228929 [(7,t228930)])
theorem t226631_ok : checkTreeNode 11 72 16 [1,8,5,12,11,7,3,0,2,4] [15] [] t226631 = true := by
  dsimp only [t226631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228929_ok,t228930_ok]
  decide +kernel
def t226630 : CertTree := (.conflictDup 1 4 6 10)
theorem t226630_ok : checkTreeNode 11 72 16 [1,8,5,11,12,7,3,15,2,4] [] [] t226630 = true := by
  decide +kernel
def t226629 : CertTree := (.advance 2 4 t228928)
theorem t226629_ok : checkTreeNode 11 72 16 [1,8,5,11,12,7,3,0,2,4] [15] [] t226629 = true := by
  dsimp only [t226629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228928_ok]
  decide +kernel
def t226606 : CertTree := (.conflictDup 3 6 6 8)
theorem t226606_ok : checkTreeNode 11 72 16 [1,13,10,8,9,3,15,5,2,4] [] [] t226606 = true := by
  decide +kernel
def t226605 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226605_ok : checkTreeNode 11 72 16 [1,13,10,8,9,3,0,5,2,4] [15] [] t226605 = true := by
  decide +kernel
def t222132 : CertTree := (.branch false t226631 [(7,t226632)])
theorem t222132_ok : checkTreeNode 11 72 15 [1,8,5,12,11,7,3,0,2,4] [] [] t222132 = true := by
  dsimp only [t222132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226631_ok,t226632_ok]
  decide +kernel
def t222131 : CertTree := (.branch false t226629 [(7,t226630)])
theorem t222131_ok : checkTreeNode 11 72 15 [1,8,5,11,12,7,3,0,2,4] [] [] t222131 = true := by
  dsimp only [t222131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226629_ok,t226630_ok]
  decide +kernel
def t222103 : CertTree := (.branch false t226605 [(6,t226606)])
theorem t222103_ok : checkTreeNode 11 72 15 [1,13,10,8,9,3,0,5,2,4] [] [] t222103 = true := by
  dsimp only [t222103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226605_ok,t226606_ok]
  decide +kernel
def t222102 : CertTree := (.conflictDup 3 5 6 10)
theorem t222102_ok : checkTreeNode 11 72 15 [1,9,8,13,12,3,14,5,2,4] [] [] t222102 = true := by
  decide +kernel
def t222101 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t222101_ok : checkTreeNode 11 72 15 [1,9,8,13,12,3,0,5,2,4] [14] [] t222101 = true := by
  decide +kernel
def t222100 : CertTree := (.conflictDup 3 5 6 10)
theorem t222100_ok : checkTreeNode 11 72 15 [1,9,8,12,13,3,14,5,2,4] [] [] t222100 = true := by
  decide +kernel
def t222099 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t222099_ok : checkTreeNode 11 72 15 [1,9,8,12,13,3,0,5,2,4] [14] [] t222099 = true := by
  decide +kernel
def t211680 : CertTree := (.advance 0 3 t222132)
theorem t211680_ok : checkTreeNode 11 72 14 [1,8,5,12,11,7,3,0,2,4] [] [] t211680 = true := by
  dsimp only [t211680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222132_ok]
  decide +kernel
def t211679 : CertTree := (.advance 0 3 t222131)
theorem t211679_ok : checkTreeNode 11 72 14 [1,8,5,11,12,7,3,0,2,4] [] [] t211679 = true := by
  dsimp only [t211679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222131_ok]
  decide +kernel
def t211678 : CertTree := (.conflictDup 0 3 7 9)
theorem t211678_ok : checkTreeNode 11 72 14 [1,9,5,7,0,8,3,13,2,4] [] [] t211678 = true := by
  decide +kernel
def t211677 : CertTree := (.conflictDup 1 4 4 6)
theorem t211677_ok : checkTreeNode 11 72 14 [1,9,5,7,13,8,3,0,2,4] [] [] t211677 = true := by
  decide +kernel
def t211676 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t211676_ok : checkTreeNode 11 72 14 [1,9,5,7,0,8,3,0,2,4] [13] [] t211676 = true := by
  decide +kernel
def t211616 : CertTree := (.conflictDup 3 6 6 9)
theorem t211616_ok : checkTreeNode 11 72 14 [1,0,10,8,9,3,13,5,2,4] [] [] t211616 = true := by
  decide +kernel
def t211615 : CertTree := (.advance 0 2 t222103)
theorem t211615_ok : checkTreeNode 11 72 14 [1,13,10,8,9,3,0,5,2,4] [] [] t211615 = true := by
  dsimp only [t211615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222103_ok]
  decide +kernel
def t211614 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t211614_ok : checkTreeNode 11 72 14 [1,0,10,8,9,3,0,5,2,4] [13] [] t211614 = true := by
  decide +kernel
def t211613 : CertTree := (.conflictDup 3 5 6 9)
theorem t211613_ok : checkTreeNode 11 72 14 [1,9,0,8,12,3,13,5,2,4] [] [] t211613 = true := by
  decide +kernel
def t211612 : CertTree := (.conflictDup 0 3 3 6)
theorem t211612_ok : checkTreeNode 11 72 14 [1,9,13,8,12,3,0,5,2,4] [] [] t211612 = true := by
  decide +kernel
def t211611 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t211611_ok : checkTreeNode 11 72 14 [1,9,0,8,12,3,0,5,2,4] [13] [] t211611 = true := by
  decide +kernel
def t211610 : CertTree := (.conflictDup 2 4 6 9)
theorem t211610_ok : checkTreeNode 11 72 14 [1,9,12,8,0,3,13,5,2,4] [] [] t211610 = true := by
  decide +kernel
def t211609 : CertTree := (.conflictDup 1 3 3 5)
theorem t211609_ok : checkTreeNode 11 72 14 [1,9,12,8,13,3,0,5,2,4] [] [] t211609 = true := by
  decide +kernel
def t211608 : CertTree := (.dual 1 [] [])
theorem t211608_ok : checkTreeNode 11 72 14 [1,9,12,8,0,3,0,5,2,4] [13] [] t211608 = true := by
  decide +kernel
def t211607 : CertTree := (.conflictDup 2 4 6 8)
theorem t211607_ok : checkTreeNode 11 72 14 [1,0,8,10,9,3,13,5,2,4] [] [] t211607 = true := by
  decide +kernel
def t211606 : CertTree := (.conflictDup 0 3 3 6)
theorem t211606_ok : checkTreeNode 11 72 14 [1,13,8,10,9,3,0,5,2,4] [] [] t211606 = true := by
  decide +kernel
def t211605 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t211605_ok : checkTreeNode 11 72 14 [1,0,8,10,9,3,0,5,2,4] [13] [] t211605 = true := by
  decide +kernel
def t211604 : CertTree := (.conflictDup 0 3 6 8)
theorem t211604_ok : checkTreeNode 11 72 14 [1,9,8,0,12,3,13,5,2,4] [] [] t211604 = true := by
  decide +kernel
def t211603 : CertTree := (.branch false t222101 [(6,t222102)])
theorem t211603_ok : checkTreeNode 11 72 14 [1,9,8,13,12,3,0,5,2,4] [] [] t211603 = true := by
  dsimp only [t211603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222101_ok,t222102_ok]
  decide +kernel
def t211602 : CertTree := (.dual 5 [(1,p 0x4c83982106)] [])
theorem t211602_ok : checkTreeNode 11 72 14 [1,9,8,0,12,3,0,5,2,4] [13] [] t211602 = true := by
  decide +kernel
def t211601 : CertTree := (.conflictDup 2 4 6 9)
theorem t211601_ok : checkTreeNode 11 72 14 [1,9,8,12,0,3,13,5,2,4] [] [] t211601 = true := by
  decide +kernel
def t211600 : CertTree := (.branch false t222099 [(6,t222100)])
theorem t211600_ok : checkTreeNode 11 72 14 [1,9,8,12,13,3,0,5,2,4] [] [] t211600 = true := by
  dsimp only [t211600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222099_ok,t222100_ok]
  decide +kernel
def t211599 : CertTree := (.dual 1 [] [])
theorem t211599_ok : checkTreeNode 11 72 14 [1,9,8,12,0,3,0,5,2,4] [13] [] t211599 = true := by
  decide +kernel
def t211598 : CertTree := (.conflictDup 3 6 7 10)
theorem t211598_ok : checkTreeNode 11 72 14 [1,11,0,9,7,3,5,13,2,4] [] [] t211598 = true := by
  decide +kernel
def t211597 : CertTree := (.conflictDup 1 3 3 7)
theorem t211597_ok : checkTreeNode 11 72 14 [1,11,13,9,7,3,5,0,2,4] [] [] t211597 = true := by
  decide +kernel
def t211596 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t211596_ok : checkTreeNode 11 72 14 [1,11,0,9,7,3,5,0,2,4] [13] [] t211596 = true := by
  decide +kernel
def t211595 : CertTree := (.conflictDup 4 7 7 9)
theorem t211595_ok : checkTreeNode 11 72 14 [1,11,9,0,7,3,5,13,2,4] [] [] t211595 = true := by
  decide +kernel
def t211594 : CertTree := (.conflictDup 1 3 3 5)
theorem t211594_ok : checkTreeNode 11 72 14 [1,11,9,13,7,3,5,0,2,4] [] [] t211594 = true := by
  decide +kernel
def t211593 : CertTree := (.dual 12 [(1,p 0x15290714830a41478c41852082902)] [])
theorem t211593_ok : checkTreeNode 11 72 14 [1,11,9,0,7,3,5,0,2,4] [13] [] t211593 = true := by
  decide +kernel
def t211592 : CertTree := (.conflictDup 3 6 7 10)
theorem t211592_ok : checkTreeNode 11 72 14 [1,10,0,7,9,3,5,13,2,4] [] [] t211592 = true := by
  decide +kernel
def t211591 : CertTree := (.conflictDup 0 3 3 7)
theorem t211591_ok : checkTreeNode 11 72 14 [1,10,13,7,9,3,5,0,2,4] [] [] t211591 = true := by
  decide +kernel
def t211590 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t211590_ok : checkTreeNode 11 72 14 [1,10,0,7,9,3,5,0,2,4] [13] [] t211590 = true := by
  decide +kernel
def t211589 : CertTree := (.conflictDup 4 6 7 9)
theorem t211589_ok : checkTreeNode 11 72 14 [1,10,7,9,12,3,5,13,2,4] [] [] t211589 = true := by
  decide +kernel
def t211588 : CertTree := (.dual 10 [(1,p 0x54a41c520c),(1,p 0x4210)] [])
theorem t211588_ok : checkTreeNode 11 72 14 [1,10,7,9,12,3,5,0,2,4] [13] [] t211588 = true := by
  decide +kernel
def t211587 : CertTree := (.conflictDup 4 6 7 9)
theorem t211587_ok : checkTreeNode 11 72 14 [1,9,7,11,12,3,5,13,2,4] [] [] t211587 = true := by
  decide +kernel
def t211586 : CertTree := (.dual 10 [(1,p 0x54a41c520c),(1,p 0x4210)] [])
theorem t211586_ok : checkTreeNode 11 72 14 [1,9,7,11,12,3,5,0,2,4] [13] [] t211586 = true := by
  decide +kernel
def t191093 : CertTree := (.conflictDup 4 6 7 10)
theorem t191093_ok : checkTreeNode 11 72 13 [1,8,5,0,11,7,3,12,2,4] [] [] t191093 = true := by
  decide +kernel
def t191092 : CertTree := (.advance 1 3 t211680)
theorem t191092_ok : checkTreeNode 11 72 13 [1,8,5,12,11,7,3,0,2,4] [] [] t191092 = true := by
  dsimp only [t191092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211680_ok]
  decide +kernel
def t191091 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e2106122106),(6666,p 0x2108)] [])
theorem t191091_ok : checkTreeNode 11 72 13 [1,8,5,0,11,7,3,0,2,4] [12] [] t191091 = true := by
  decide +kernel
def t191090 : CertTree := (.conflictDup 0 3 7 9)
theorem t191090_ok : checkTreeNode 11 72 13 [1,8,5,11,0,7,3,12,2,4] [] [] t191090 = true := by
  decide +kernel
def t191089 : CertTree := (.advance 1 3 t211679)
theorem t191089_ok : checkTreeNode 11 72 13 [1,8,5,11,12,7,3,0,2,4] [] [] t191089 = true := by
  dsimp only [t191089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211679_ok]
  decide +kernel
def t191088 : CertTree := (.dual 2 [(1,p 0x9420294a)] [])
theorem t191088_ok : checkTreeNode 11 72 13 [1,8,5,11,0,7,3,0,2,4] [12] [] t191088 = true := by
  decide +kernel
def t191087 : CertTree := (.branch false t211676 [(4,t211677),(7,t211678)])
theorem t191087_ok : checkTreeNode 11 72 13 [1,9,5,7,0,8,3,0,2,4] [] [] t191087 = true := by
  dsimp only [t191087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211676_ok,t211677_ok,t211678_ok]
  decide +kernel
def t190947 : CertTree := (.branch false t211614 [(1,t211615),(6,t211616)])
theorem t190947_ok : checkTreeNode 11 72 13 [1,0,10,8,9,3,0,5,2,4] [] [] t190947 = true := by
  dsimp only [t190947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211614_ok,t211615_ok,t211616_ok]
  decide +kernel
def t190946 : CertTree := (.conflictDup 2 4 6 8)
theorem t190946_ok : checkTreeNode 11 72 13 [1,0,9,8,10,3,12,5,2,4] [] [] t190946 = true := by
  decide +kernel
def t190945 : CertTree := (.conflictDup 0 2 4 6)
theorem t190945_ok : checkTreeNode 11 72 13 [1,12,9,8,10,3,0,5,2,4] [] [] t190945 = true := by
  decide +kernel
def t190944 : CertTree := (.dual 10004 [(78,p 0x54a39849ca24e41a2882),(310,p 0x2a49cc1ce5122082),(620,p 0x1524e6122082),(310,p 0x1520e6122082),(232,p 0x1ce70a1082),(698,p 0xa1082)] [])
theorem t190944_ok : checkTreeNode 11 72 13 [1,0,9,8,10,3,0,5,2,4] [12] [] t190944 = true := by
  decide +kernel
def t190943 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t190943_ok : checkTreeNode 11 72 13 [1,9,0,8,0,3,12,5,2,4] [] [] t190943 = true := by
  decide +kernel
def t190942 : CertTree := (.branch false t211611 [(2,t211612),(6,t211613)])
theorem t190942_ok : checkTreeNode 11 72 13 [1,9,0,8,12,3,0,5,2,4] [] [] t190942 = true := by
  dsimp only [t190942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211611_ok,t211612_ok,t211613_ok]
  decide +kernel
def t190941 : CertTree := (.branch false t211608 [(4,t211609),(6,t211610)])
theorem t190941_ok : checkTreeNode 11 72 13 [1,9,12,8,0,3,0,5,2,4] [] [] t190941 = true := by
  dsimp only [t190941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211608_ok,t211609_ok,t211610_ok]
  decide +kernel
def t190940 : CertTree := (.dual 8 [(1,p 0x1520e61e31482c418820c2),(1,p 0xe738629418c6)] [])
theorem t190940_ok : checkTreeNode 11 72 13 [1,9,0,8,0,3,0,5,2,4] [12] [] t190940 = true := by
  decide +kernel
def t190939 : CertTree := (.branch false t211605 [(1,t211606),(6,t211607)])
theorem t190939_ok : checkTreeNode 11 72 13 [1,0,8,10,9,3,0,5,2,4] [] [] t190939 = true := by
  dsimp only [t190939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211605_ok,t211606_ok,t211607_ok]
  decide +kernel
def t190938 : CertTree := (.conflictDup 3 5 6 9)
theorem t190938_ok : checkTreeNode 11 72 13 [1,0,8,9,10,3,12,5,2,4] [] [] t190938 = true := by
  decide +kernel
def t190937 : CertTree := (.conflictDup 0 2 4 6)
theorem t190937_ok : checkTreeNode 11 72 13 [1,12,8,9,10,3,0,5,2,4] [] [] t190937 = true := by
  decide +kernel
def t190936 : CertTree := (.dual 10000 [(1111,p 0x2a51cc1ce5122082),(1667,p 0x1884)] [])
theorem t190936_ok : checkTreeNode 11 72 13 [1,0,8,9,10,3,0,5,2,4] [12] [] t190936 = true := by
  decide +kernel
def t190935 : CertTree := (.conflictDup 1 3 6 8)
theorem t190935_ok : checkTreeNode 11 72 13 [1,9,8,0,0,3,12,5,2,4] [] [] t190935 = true := by
  decide +kernel
def t190934 : CertTree := (.branch false t211602 [(3,t211603),(6,t211604)])
theorem t190934_ok : checkTreeNode 11 72 13 [1,9,8,0,12,3,0,5,2,4] [] [] t190934 = true := by
  dsimp only [t190934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211602_ok,t211603_ok,t211604_ok]
  decide +kernel
def t190933 : CertTree := (.branch false t211599 [(4,t211600),(6,t211601)])
theorem t190933_ok : checkTreeNode 11 72 13 [1,9,8,12,0,3,0,5,2,4] [] [] t190933 = true := by
  dsimp only [t190933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211599_ok,t211600_ok,t211601_ok]
  decide +kernel
def t190932 : CertTree := (.dual 10000 [(455,p 0x1524e61a68841842082102),(227,p 0x1320e61a68841842082102),(454,p 0x990730d34420c2104),(1591,p 0x20e71a2908),(228,p 0x1ce71a2108),(227,p 0x162108)] [])
theorem t190932_ok : checkTreeNode 11 72 13 [1,9,8,0,0,3,0,5,2,4] [12] [] t190932 = true := by
  decide +kernel
def t190931 : CertTree := (.conflictDup 3 6 6 9)
theorem t190931_ok : checkTreeNode 11 72 13 [1,0,11,9,7,3,5,12,2,4] [] [] t190931 = true := by
  decide +kernel
def t190930 : CertTree := (.conflictDup 0 3 3 7)
theorem t190930_ok : checkTreeNode 11 72 13 [1,12,11,9,7,3,5,0,2,4] [] [] t190930 = true := by
  decide +kernel
def t190929 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190929_ok : checkTreeNode 11 72 13 [1,0,11,9,7,3,5,0,2,4] [12] [] t190929 = true := by
  decide +kernel
def t190928 : CertTree := (.branch false t211596 [(2,t211597),(7,t211598)])
theorem t190928_ok : checkTreeNode 11 72 13 [1,11,0,9,7,3,5,0,2,4] [] [] t190928 = true := by
  dsimp only [t190928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211596_ok,t211597_ok,t211598_ok]
  decide +kernel
def t190927 : CertTree := (.conflictDup 3 5 7 10)
theorem t190927_ok : checkTreeNode 11 72 13 [1,0,9,11,7,3,5,12,2,4] [] [] t190927 = true := by
  decide +kernel
def t190926 : CertTree := (.conflictDup 1 3 3 6)
theorem t190926_ok : checkTreeNode 11 72 13 [1,12,9,11,7,3,5,0,2,4] [] [] t190926 = true := by
  decide +kernel
def t190925 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190925_ok : checkTreeNode 11 72 13 [1,0,9,11,7,3,5,0,2,4] [12] [] t190925 = true := by
  decide +kernel
def t190924 : CertTree := (.branch false t211593 [(3,t211594),(7,t211595)])
theorem t190924_ok : checkTreeNode 11 72 13 [1,11,9,0,7,3,5,0,2,4] [] [] t190924 = true := by
  dsimp only [t190924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211593_ok,t211594_ok,t211595_ok]
  decide +kernel
def t190923 : CertTree := (.branch false t211590 [(2,t211591),(7,t211592)])
theorem t190923_ok : checkTreeNode 11 72 13 [1,10,0,7,9,3,5,0,2,4] [] [] t190923 = true := by
  dsimp only [t190923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211590_ok,t211591_ok,t211592_ok]
  decide +kernel
def t190922 : CertTree := (.conflictDup 1 3 6 9)
theorem t190922_ok : checkTreeNode 11 72 13 [1,10,9,7,0,3,5,12,2,4] [] [] t190922 = true := by
  decide +kernel
def t190921 : CertTree := (.conflictDup 0 3 4 7)
theorem t190921_ok : checkTreeNode 11 72 13 [1,10,9,7,12,3,5,0,2,4] [] [] t190921 = true := by
  decide +kernel
def t190920 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t190920_ok : checkTreeNode 11 72 13 [1,10,9,7,0,3,5,0,2,4] [12] [] t190920 = true := by
  decide +kernel
def t190919 : CertTree := (.conflictDup 3 5 7 10)
theorem t190919_ok : checkTreeNode 11 72 13 [1,9,0,7,11,3,5,12,2,4] [] [] t190919 = true := by
  decide +kernel
def t190918 : CertTree := (.conflictDup 2 4 4 7)
theorem t190918_ok : checkTreeNode 11 72 13 [1,9,12,7,11,3,5,0,2,4] [] [] t190918 = true := by
  decide +kernel
def t190917 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t190917_ok : checkTreeNode 11 72 13 [1,9,0,7,11,3,5,0,2,4] [12] [] t190917 = true := by
  decide +kernel
def t190916 : CertTree := (.conflictDup 2 4 7 10)
theorem t190916_ok : checkTreeNode 11 72 13 [1,9,11,7,0,3,5,12,2,4] [] [] t190916 = true := by
  decide +kernel
def t190915 : CertTree := (.conflictDup 1 3 4 7)
theorem t190915_ok : checkTreeNode 11 72 13 [1,9,11,7,12,3,5,0,2,4] [] [] t190915 = true := by
  decide +kernel
def t190914 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t190914_ok : checkTreeNode 11 72 13 [1,9,11,7,0,3,5,0,2,4] [12] [] t190914 = true := by
  decide +kernel
def t190913 : CertTree := (.conflictDup 0 3 7 10)
theorem t190913_ok : checkTreeNode 11 72 13 [1,10,7,9,0,3,5,12,2,4] [] [] t190913 = true := by
  decide +kernel
def t190912 : CertTree := (.branch false t211588 [(7,t211589)])
theorem t190912_ok : checkTreeNode 11 72 13 [1,10,7,9,12,3,5,0,2,4] [] [] t190912 = true := by
  dsimp only [t190912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211588_ok,t211589_ok]
  decide +kernel
def t190911 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t190911_ok : checkTreeNode 11 72 13 [1,10,7,9,0,3,5,0,2,4] [12] [] t190911 = true := by
  decide +kernel
def t190910 : CertTree := (.conflictDup 4 6 7 9)
theorem t190910_ok : checkTreeNode 11 72 13 [1,9,7,0,11,3,5,12,2,4] [] [] t190910 = true := by
  decide +kernel
def t190909 : CertTree := (.conflictDup 2 4 4 7)
theorem t190909_ok : checkTreeNode 11 72 13 [1,9,7,12,11,3,5,0,2,4] [] [] t190909 = true := by
  decide +kernel
def t190908 : CertTree := (.dual 9 [(1,p 0xa94838a41878a41842082102)] [])
theorem t190908_ok : checkTreeNode 11 72 13 [1,9,7,0,11,3,5,0,2,4] [12] [] t190908 = true := by
  decide +kernel
def t190907 : CertTree := (.conflictDup 2 4 7 10)
theorem t190907_ok : checkTreeNode 11 72 13 [1,9,7,11,0,3,5,12,2,4] [] [] t190907 = true := by
  decide +kernel
def t190906 : CertTree := (.branch false t211586 [(7,t211587)])
theorem t190906_ok : checkTreeNode 11 72 13 [1,9,7,11,12,3,5,0,2,4] [] [] t190906 = true := by
  dsimp only [t190906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211586_ok,t211587_ok]
  decide +kernel
def t190905 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t190905_ok : checkTreeNode 11 72 13 [1,9,7,11,0,3,5,0,2,4] [12] [] t190905 = true := by
  decide +kernel
def t161486 : CertTree := (.conflictDup 3 5 7 10)
theorem t161486_ok : checkTreeNode 11 72 12 [1,0,5,9,8,7,3,11,2,4] [] [] t161486 = true := by
  decide +kernel
def t161485 : CertTree := (.conflictDup 0 3 3 5)
theorem t161485_ok : checkTreeNode 11 72 12 [1,11,5,9,8,7,3,0,2,4] [] [] t161485 = true := by
  decide +kernel
def t161484 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161484_ok : checkTreeNode 11 72 12 [1,0,5,9,8,7,3,0,2,4] [11] [] t161484 = true := by
  decide +kernel
def t161483 : CertTree := (.conflictDup 3 5 7 10)
theorem t161483_ok : checkTreeNode 11 72 12 [1,0,5,8,9,7,3,11,2,4] [] [] t161483 = true := by
  decide +kernel
def t161482 : CertTree := (.conflictDup 1 3 4 6)
theorem t161482_ok : checkTreeNode 11 72 12 [1,11,5,8,9,7,3,0,2,4] [] [] t161482 = true := by
  decide +kernel
def t161481 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161481_ok : checkTreeNode 11 72 12 [1,0,5,8,9,7,3,0,2,4] [11] [] t161481 = true := by
  decide +kernel
def t161480 : CertTree := (.conflictDup 1 3 7 9)
theorem t161480_ok : checkTreeNode 11 72 12 [1,8,5,0,0,7,3,11,2,4] [] [] t161480 = true := by
  decide +kernel
def t161479 : CertTree := (.branch false t191091 [(3,t191092),(7,t191093)])
theorem t161479_ok : checkTreeNode 11 72 12 [1,8,5,0,11,7,3,0,2,4] [] [] t161479 = true := by
  dsimp only [t161479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191091_ok,t191092_ok,t191093_ok]
  decide +kernel
def t161478 : CertTree := (.branch false t191088 [(4,t191089),(7,t191090)])
theorem t161478_ok : checkTreeNode 11 72 12 [1,8,5,11,0,7,3,0,2,4] [] [] t161478 = true := by
  dsimp only [t161478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191088_ok,t191089_ok,t191090_ok]
  decide +kernel
def t161477 : CertTree := (.dual 8 [(1,p 0x2a520e21061e68a41842082102),(1,p 0x21081a2108)] [])
theorem t161477_ok : checkTreeNode 11 72 12 [1,8,5,0,0,7,3,0,2,4] [11] [] t161477 = true := by
  decide +kernel
def t161476 : CertTree := (.conflictDup 3 5 7 10)
theorem t161476_ok : checkTreeNode 11 72 12 [1,8,5,10,7,0,3,11,2,4] [] [] t161476 = true := by
  decide +kernel
def t161475 : CertTree := (.conflictDup 0 3 5 7)
theorem t161475_ok : checkTreeNode 11 72 12 [1,8,5,10,7,11,3,0,2,4] [] [] t161475 = true := by
  decide +kernel
def t161474 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t161474_ok : checkTreeNode 11 72 12 [1,8,5,10,7,0,3,0,2,4] [11] [] t161474 = true := by
  decide +kernel
def t161473 : CertTree := (.advance 2 4 t191087)
theorem t161473_ok : checkTreeNode 11 72 12 [1,9,5,7,0,8,3,0,2,4] [] [] t161473 = true := by
  dsimp only [t161473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191087_ok]
  decide +kernel
def t161472 : CertTree := (.conflictDup 3 5 7 10)
theorem t161472_ok : checkTreeNode 11 72 12 [1,8,5,7,10,0,3,11,2,4] [] [] t161472 = true := by
  decide +kernel
def t161471 : CertTree := (.conflictDup 0 3 5 7)
theorem t161471_ok : checkTreeNode 11 72 12 [1,8,5,7,10,11,3,0,2,4] [] [] t161471 = true := by
  decide +kernel
def t161470 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161470_ok : checkTreeNode 11 72 12 [1,8,5,7,10,0,3,0,2,4] [11] [] t161470 = true := by
  decide +kernel
def t161469 : CertTree := (.conflictDup 0 3 7 9)
theorem t161469_ok : checkTreeNode 11 72 12 [1,7,5,10,9,0,3,11,2,4] [] [] t161469 = true := by
  decide +kernel
def t161468 : CertTree := (.conflictDup 0 4 4 7)
theorem t161468_ok : checkTreeNode 11 72 12 [1,7,5,10,9,11,3,0,2,4] [] [] t161468 = true := by
  decide +kernel
def t161467 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t161467_ok : checkTreeNode 11 72 12 [1,7,5,10,9,0,3,0,2,4] [11] [] t161467 = true := by
  decide +kernel
def t161466 : CertTree := (.conflictDup 0 3 7 9)
theorem t161466_ok : checkTreeNode 11 72 12 [1,7,5,9,10,0,3,11,2,4] [] [] t161466 = true := by
  decide +kernel
def t161465 : CertTree := (.conflictDup 2 4 5 7)
theorem t161465_ok : checkTreeNode 11 72 12 [1,7,5,9,10,11,3,0,2,4] [] [] t161465 = true := by
  decide +kernel
def t161464 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t161464_ok : checkTreeNode 11 72 12 [1,7,5,9,10,0,3,0,2,4] [11] [] t161464 = true := by
  decide +kernel
def t161275 : CertTree := (.advance 4 6 t190947)
theorem t161275_ok : checkTreeNode 11 72 12 [1,0,10,8,9,3,0,5,2,4] [] [] t161275 = true := by
  dsimp only [t161275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190947_ok]
  decide +kernel
def t161274 : CertTree := (.branch false t190944 [(1,t190945),(6,t190946)])
theorem t161274_ok : checkTreeNode 11 72 12 [1,0,9,8,10,3,0,5,2,4] [] [] t161274 = true := by
  dsimp only [t161274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190944_ok,t190945_ok,t190946_ok]
  decide +kernel
def t161273 : CertTree := (.branch false t190940 [(2,t190941),(4,t190942),(6,t190943)])
theorem t161273_ok : checkTreeNode 11 72 12 [1,9,0,8,0,3,0,5,2,4] [] [] t161273 = true := by
  dsimp only [t161273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190940_ok,t190941_ok,t190942_ok,t190943_ok]
  decide +kernel
def t161272 : CertTree := (.advance 4 6 t190939)
theorem t161272_ok : checkTreeNode 11 72 12 [1,0,8,10,9,3,0,5,2,4] [] [] t161272 = true := by
  dsimp only [t161272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190939_ok]
  decide +kernel
def t161271 : CertTree := (.branch false t190936 [(1,t190937),(6,t190938)])
theorem t161271_ok : checkTreeNode 11 72 12 [1,0,8,9,10,3,0,5,2,4] [] [] t161271 = true := by
  dsimp only [t161271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190936_ok,t190937_ok,t190938_ok]
  decide +kernel
def t161270 : CertTree := (.branch false t190932 [(3,t190933),(4,t190934),(6,t190935)])
theorem t161270_ok : checkTreeNode 11 72 12 [1,9,8,0,0,3,0,5,2,4] [] [] t161270 = true := by
  dsimp only [t161270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190932_ok,t190933_ok,t190934_ok,t190935_ok]
  decide +kernel
def t161269 : CertTree := (.conflictDup 3 5 6 8)
theorem t161269_ok : checkTreeNode 11 72 12 [1,0,0,9,7,3,5,11,2,4] [] [] t161269 = true := by
  decide +kernel
def t161268 : CertTree := (.branch false t190929 [(1,t190930),(7,t190931)])
theorem t161268_ok : checkTreeNode 11 72 12 [1,0,11,9,7,3,5,0,2,4] [] [] t161268 = true := by
  dsimp only [t161268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190929_ok,t190930_ok,t190931_ok]
  decide +kernel
def t161267 : CertTree := (.advance 0 2 t190928)
theorem t161267_ok : checkTreeNode 11 72 12 [1,11,0,9,7,3,5,0,2,4] [] [] t161267 = true := by
  dsimp only [t161267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190928_ok]
  decide +kernel
def t161266 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t161266_ok : checkTreeNode 11 72 12 [1,0,0,9,7,3,5,0,2,4] [11] [] t161266 = true := by
  decide +kernel
def t161265 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t161265_ok : checkTreeNode 11 72 12 [1,0,9,0,7,3,5,11,2,4] [] [] t161265 = true := by
  decide +kernel
def t161264 : CertTree := (.branch false t190925 [(1,t190926),(7,t190927)])
theorem t161264_ok : checkTreeNode 11 72 12 [1,0,9,11,7,3,5,0,2,4] [] [] t161264 = true := by
  dsimp only [t161264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190925_ok,t190926_ok,t190927_ok]
  decide +kernel
def t161263 : CertTree := (.advance 0 2 t190924)
theorem t161263_ok : checkTreeNode 11 72 12 [1,11,9,0,7,3,5,0,2,4] [] [] t161263 = true := by
  dsimp only [t161263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190924_ok]
  decide +kernel
def t161262 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t161262_ok : checkTreeNode 11 72 12 [1,0,9,0,7,3,5,0,2,4] [11] [] t161262 = true := by
  decide +kernel
def t161261 : CertTree := (.advance 4 6 t190923)
theorem t161261_ok : checkTreeNode 11 72 12 [1,10,0,7,9,3,5,0,2,4] [] [] t161261 = true := by
  dsimp only [t161261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190923_ok]
  decide +kernel
def t161260 : CertTree := (.conflictDup 3 5 7 10)
theorem t161260_ok : checkTreeNode 11 72 12 [1,0,9,7,10,3,5,11,2,4] [] [] t161260 = true := by
  decide +kernel
def t161259 : CertTree := (.conflictDup 1 3 3 6)
theorem t161259_ok : checkTreeNode 11 72 12 [1,11,9,7,10,3,5,0,2,4] [] [] t161259 = true := by
  decide +kernel
def t161258 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161258_ok : checkTreeNode 11 72 12 [1,0,9,7,10,3,5,0,2,4] [11] [] t161258 = true := by
  decide +kernel
def t161257 : CertTree := (.branch false t190920 [(4,t190921),(7,t190922)])
theorem t161257_ok : checkTreeNode 11 72 12 [1,10,9,7,0,3,5,0,2,4] [] [] t161257 = true := by
  dsimp only [t161257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190920_ok,t190921_ok,t190922_ok]
  decide +kernel
def t161256 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t161256_ok : checkTreeNode 11 72 12 [1,9,0,7,0,3,5,11,2,4] [] [] t161256 = true := by
  decide +kernel
def t161255 : CertTree := (.branch false t190917 [(2,t190918),(7,t190919)])
theorem t161255_ok : checkTreeNode 11 72 12 [1,9,0,7,11,3,5,0,2,4] [] [] t161255 = true := by
  dsimp only [t161255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190917_ok,t190918_ok,t190919_ok]
  decide +kernel
def t161254 : CertTree := (.branch false t190914 [(4,t190915),(7,t190916)])
theorem t161254_ok : checkTreeNode 11 72 12 [1,9,11,7,0,3,5,0,2,4] [] [] t161254 = true := by
  dsimp only [t161254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190914_ok,t190915_ok,t190916_ok]
  decide +kernel
def t161253 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t161253_ok : checkTreeNode 11 72 12 [1,9,0,7,0,3,5,0,2,4] [11] [] t161253 = true := by
  decide +kernel
def t161252 : CertTree := (.conflictDup 4 6 7 9)
theorem t161252_ok : checkTreeNode 11 72 12 [1,0,7,9,10,3,5,11,2,4] [] [] t161252 = true := by
  decide +kernel
def t161251 : CertTree := (.conflictDup 1 3 4 7)
theorem t161251_ok : checkTreeNode 11 72 12 [1,11,7,9,10,3,5,0,2,4] [] [] t161251 = true := by
  decide +kernel
def t161250 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161250_ok : checkTreeNode 11 72 12 [1,0,7,9,10,3,5,0,2,4] [11] [] t161250 = true := by
  decide +kernel
def t161249 : CertTree := (.branch false t190911 [(4,t190912),(7,t190913)])
theorem t161249_ok : checkTreeNode 11 72 12 [1,10,7,9,0,3,5,0,2,4] [] [] t161249 = true := by
  dsimp only [t161249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190911_ok,t190912_ok,t190913_ok]
  decide +kernel
def t161248 : CertTree := (.conflictDup 0 3 7 10)
theorem t161248_ok : checkTreeNode 11 72 12 [1,9,7,0,0,3,5,11,2,4] [] [] t161248 = true := by
  decide +kernel
def t161247 : CertTree := (.branch false t190908 [(3,t190909),(7,t190910)])
theorem t161247_ok : checkTreeNode 11 72 12 [1,9,7,0,11,3,5,0,2,4] [] [] t161247 = true := by
  dsimp only [t161247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190908_ok,t190909_ok,t190910_ok]
  decide +kernel
def t161246 : CertTree := (.branch false t190905 [(4,t190906),(7,t190907)])
theorem t161246_ok : checkTreeNode 11 72 12 [1,9,7,11,0,3,5,0,2,4] [] [] t161246 = true := by
  dsimp only [t161246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190905_ok,t190906_ok,t190907_ok]
  decide +kernel
def t161245 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t161245_ok : checkTreeNode 11 72 12 [1,9,7,0,0,3,5,0,2,4] [11] [] t161245 = true := by
  decide +kernel
def t125134 : CertTree := (.branch false t161484 [(1,t161485),(7,t161486)])
theorem t125134_ok : checkTreeNode 11 72 11 [1,0,5,9,8,7,3,0,2,4] [] [] t125134 = true := by
  dsimp only [t125134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161484_ok,t161485_ok,t161486_ok]
  decide +kernel
def t125133 : CertTree := (.branch false t161481 [(1,t161482),(7,t161483)])
theorem t125133_ok : checkTreeNode 11 72 11 [1,0,5,8,9,7,3,0,2,4] [] [] t125133 = true := by
  dsimp only [t125133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161481_ok,t161482_ok,t161483_ok]
  decide +kernel
def t125132 : CertTree := (.branch false t161477 [(3,t161478),(4,t161479),(7,t161480)])
theorem t125132_ok : checkTreeNode 11 72 11 [1,8,5,0,0,7,3,0,2,4] [] [] t125132 = true := by
  dsimp only [t125132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161477_ok,t161478_ok,t161479_ok,t161480_ok]
  decide +kernel
def t125131 : CertTree := (.conflictDup 3 5 7 10)
theorem t125131_ok : checkTreeNode 11 72 11 [1,0,5,9,7,8,3,10,2,4] [] [] t125131 = true := by
  decide +kernel
def t125130 : CertTree := (.conflictDup 0 2 5 7)
theorem t125130_ok : checkTreeNode 11 72 11 [1,10,5,9,7,8,3,0,2,4] [] [] t125130 = true := by
  decide +kernel
def t125129 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125129_ok : checkTreeNode 11 72 11 [1,0,5,9,7,8,3,0,2,4] [10] [] t125129 = true := by
  decide +kernel
def t125128 : CertTree := (.conflictDup 4 6 7 10)
theorem t125128_ok : checkTreeNode 11 72 11 [1,0,5,8,7,9,3,10,2,4] [] [] t125128 = true := by
  decide +kernel
def t125127 : CertTree := (.conflictDup 0 3 4 6)
theorem t125127_ok : checkTreeNode 11 72 11 [1,10,5,8,7,9,3,0,2,4] [] [] t125127 = true := by
  decide +kernel
def t125126 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125126_ok : checkTreeNode 11 72 11 [1,0,5,8,7,9,3,0,2,4] [10] [] t125126 = true := by
  decide +kernel
def t125125 : CertTree := (.conflictDup 1 3 6 8)
theorem t125125_ok : checkTreeNode 11 72 11 [1,8,5,0,7,0,3,10,2,4] [] [] t125125 = true := by
  decide +kernel
def t125124 : CertTree := (.conflictDup 1 3 5 7)
theorem t125124_ok : checkTreeNode 11 72 11 [1,8,5,0,7,10,3,0,2,4] [] [] t125124 = true := by
  decide +kernel
def t125123 : CertTree := (.branch false t161474 [(5,t161475),(7,t161476)])
theorem t125123_ok : checkTreeNode 11 72 11 [1,8,5,10,7,0,3,0,2,4] [] [] t125123 = true := by
  dsimp only [t125123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161474_ok,t161475_ok,t161476_ok]
  decide +kernel
def t125122 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t125122_ok : checkTreeNode 11 72 11 [1,8,5,0,7,0,3,0,2,4] [10] [] t125122 = true := by
  decide +kernel
def t125121 : CertTree := (.conflictDup 3 5 7 10)
theorem t125121_ok : checkTreeNode 11 72 11 [1,0,5,7,9,8,3,10,2,4] [] [] t125121 = true := by
  decide +kernel
def t125120 : CertTree := (.conflictDup 0 2 5 7)
theorem t125120_ok : checkTreeNode 11 72 11 [1,10,5,7,9,8,3,0,2,4] [] [] t125120 = true := by
  decide +kernel
def t125119 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125119_ok : checkTreeNode 11 72 11 [1,0,5,7,9,8,3,0,2,4] [10] [] t125119 = true := by
  decide +kernel
def t125118 : CertTree := (.advance 5 7 t161473)
theorem t125118_ok : checkTreeNode 11 72 11 [1,9,5,7,0,8,3,0,2,4] [] [] t125118 = true := by
  dsimp only [t125118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161473_ok]
  decide +kernel
def t125117 : CertTree := (.conflictDup 2 4 7 9)
theorem t125117_ok : checkTreeNode 11 72 11 [1,8,5,7,0,0,3,10,2,4] [] [] t125117 = true := by
  decide +kernel
def t125116 : CertTree := (.conflictDup 1 3 5 7)
theorem t125116_ok : checkTreeNode 11 72 11 [1,8,5,7,0,10,3,0,2,4] [] [] t125116 = true := by
  decide +kernel
def t125115 : CertTree := (.branch false t161470 [(5,t161471),(7,t161472)])
theorem t125115_ok : checkTreeNode 11 72 11 [1,8,5,7,10,0,3,0,2,4] [] [] t125115 = true := by
  dsimp only [t125115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161470_ok,t161471_ok,t161472_ok]
  decide +kernel
def t125114 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t125114_ok : checkTreeNode 11 72 11 [1,8,5,7,0,0,3,0,2,4] [10] [] t125114 = true := by
  decide +kernel
def t125113 : CertTree := (.conflictDup 1 3 7 9)
theorem t125113_ok : checkTreeNode 11 72 11 [1,7,5,0,9,0,3,10,2,4] [] [] t125113 = true := by
  decide +kernel
def t125112 : CertTree := (.conflictDup 0 3 5 7)
theorem t125112_ok : checkTreeNode 11 72 11 [1,7,5,0,9,10,3,0,2,4] [] [] t125112 = true := by
  decide +kernel
def t125111 : CertTree := (.branch false t161467 [(5,t161468),(7,t161469)])
theorem t125111_ok : checkTreeNode 11 72 11 [1,7,5,10,9,0,3,0,2,4] [] [] t125111 = true := by
  dsimp only [t125111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161467_ok,t161468_ok,t161469_ok]
  decide +kernel
def t125110 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t125110_ok : checkTreeNode 11 72 11 [1,7,5,0,9,0,3,0,2,4] [10] [] t125110 = true := by
  decide +kernel
def t125109 : CertTree := (.conflictDup 1 3 7 9)
theorem t125109_ok : checkTreeNode 11 72 11 [1,7,5,9,0,0,3,10,2,4] [] [] t125109 = true := by
  decide +kernel
def t125108 : CertTree := (.conflictDup 0 3 5 7)
theorem t125108_ok : checkTreeNode 11 72 11 [1,7,5,9,0,10,3,0,2,4] [] [] t125108 = true := by
  decide +kernel
def t125107 : CertTree := (.branch false t161464 [(5,t161465),(7,t161466)])
theorem t125107_ok : checkTreeNode 11 72 11 [1,7,5,9,10,0,3,0,2,4] [] [] t125107 = true := by
  dsimp only [t125107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161464_ok,t161465_ok,t161466_ok]
  decide +kernel
def t125106 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t125106_ok : checkTreeNode 11 72 11 [1,7,5,9,0,0,3,0,2,4] [10] [] t125106 = true := by
  decide +kernel
def t124925 : CertTree := (.conflictDup 3 5 6 9)
theorem t124925_ok : checkTreeNode 11 72 11 [1,0,0,8,9,3,10,5,2,4] [] [] t124925 = true := by
  decide +kernel
def t124924 : CertTree := (.advance 7 10 t161275)
theorem t124924_ok : checkTreeNode 11 72 11 [1,0,10,8,9,3,0,5,2,4] [] [] t124924 = true := by
  dsimp only [t124924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161275_ok]
  decide +kernel
def t124923 : CertTree := (.conflictDup 0 2 7 10)
theorem t124923_ok : checkTreeNode 11 72 11 [1,10,0,8,9,3,0,5,2,4] [] [] t124923 = true := by
  decide +kernel
def t124922 : CertTree := (.dual 10004 [(78,p 0x1528e612728939069a2882),(310,p 0xa9273073945922082),(620,p 0x5493985922082),(310,p 0x5483985922082),(232,p 0x739c48a1082),(698,p 0xa1082)] [])
theorem t124922_ok : checkTreeNode 11 72 11 [1,0,0,8,9,3,0,5,2,4] [10] [] t124922 = true := by
  decide +kernel
def t124921 : CertTree := (.conflictDup 2 4 6 9)
theorem t124921_ok : checkTreeNode 11 72 11 [1,0,9,8,0,3,10,5,2,4] [] [] t124921 = true := by
  decide +kernel
def t124920 : CertTree := (.advance 7 10 t161274)
theorem t124920_ok : checkTreeNode 11 72 11 [1,0,9,8,10,3,0,5,2,4] [] [] t124920 = true := by
  dsimp only [t124920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161274_ok]
  decide +kernel
def t124919 : CertTree := (.conflictDup 0 2 7 10)
theorem t124919_ok : checkTreeNode 11 72 11 [1,10,9,8,0,3,0,5,2,4] [] [] t124919 = true := by
  decide +kernel
def t124918 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t124918_ok : checkTreeNode 11 72 11 [1,0,9,8,0,3,0,5,2,4] [10] [] t124918 = true := by
  decide +kernel
def t124917 : CertTree := (.advance 7 10 t161273)
theorem t124917_ok : checkTreeNode 11 72 11 [1,9,0,8,0,3,0,5,2,4] [] [] t124917 = true := by
  dsimp only [t124917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161273_ok]
  decide +kernel
def t124916 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t124916_ok : checkTreeNode 11 72 11 [1,0,8,0,9,3,10,5,2,4] [] [] t124916 = true := by
  decide +kernel
def t124915 : CertTree := (.advance 7 10 t161272)
theorem t124915_ok : checkTreeNode 11 72 11 [1,0,8,10,9,3,0,5,2,4] [] [] t124915 = true := by
  dsimp only [t124915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161272_ok]
  decide +kernel
def t124914 : CertTree := (.conflictDup 0 2 7 10)
theorem t124914_ok : checkTreeNode 11 72 11 [1,10,8,0,9,3,0,5,2,4] [] [] t124914 = true := by
  decide +kernel
def t124913 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124913_ok : checkTreeNode 11 72 11 [1,0,8,0,9,3,0,5,2,4] [10] [] t124913 = true := by
  decide +kernel
def t124912 : CertTree := (.conflictDup 2 4 6 9)
theorem t124912_ok : checkTreeNode 11 72 11 [1,0,8,9,0,3,10,5,2,4] [] [] t124912 = true := by
  decide +kernel
def t124911 : CertTree := (.advance 7 10 t161271)
theorem t124911_ok : checkTreeNode 11 72 11 [1,0,8,9,10,3,0,5,2,4] [] [] t124911 = true := by
  dsimp only [t124911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161271_ok]
  decide +kernel
def t124910 : CertTree := (.conflictDup 0 2 7 10)
theorem t124910_ok : checkTreeNode 11 72 11 [1,10,8,9,0,3,0,5,2,4] [] [] t124910 = true := by
  decide +kernel
def t124909 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t124909_ok : checkTreeNode 11 72 11 [1,0,8,9,0,3,0,5,2,4] [10] [] t124909 = true := by
  decide +kernel
def t124908 : CertTree := (.advance 7 10 t161270)
theorem t124908_ok : checkTreeNode 11 72 11 [1,9,8,0,0,3,0,5,2,4] [] [] t124908 = true := by
  dsimp only [t124908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161270_ok]
  decide +kernel
def t124907 : CertTree := (.branch false t161266 [(1,t161267),(2,t161268),(7,t161269)])
theorem t124907_ok : checkTreeNode 11 72 11 [1,0,0,9,7,3,5,0,2,4] [] [] t124907 = true := by
  dsimp only [t124907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161266_ok,t161267_ok,t161268_ok,t161269_ok]
  decide +kernel
def t124906 : CertTree := (.branch false t161262 [(1,t161263),(3,t161264),(7,t161265)])
theorem t124906_ok : checkTreeNode 11 72 11 [1,0,9,0,7,3,5,0,2,4] [] [] t124906 = true := by
  dsimp only [t124906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161262_ok,t161263_ok,t161264_ok,t161265_ok]
  decide +kernel
def t124905 : CertTree := (.conflictDup 3 5 7 10)
theorem t124905_ok : checkTreeNode 11 72 11 [1,0,0,7,9,3,5,10,2,4] [] [] t124905 = true := by
  decide +kernel
def t124904 : CertTree := (.conflictDup 2 4 4 7)
theorem t124904_ok : checkTreeNode 11 72 11 [1,0,10,7,9,3,5,0,2,4] [] [] t124904 = true := by
  decide +kernel
def t124903 : CertTree := (.advance 0 2 t161261)
theorem t124903_ok : checkTreeNode 11 72 11 [1,10,0,7,9,3,5,0,2,4] [] [] t124903 = true := by
  dsimp only [t124903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161261_ok]
  decide +kernel
def t124902 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t124902_ok : checkTreeNode 11 72 11 [1,0,0,7,9,3,5,0,2,4] [10] [] t124902 = true := by
  decide +kernel
def t124901 : CertTree := (.conflictDup 2 4 7 10)
theorem t124901_ok : checkTreeNode 11 72 11 [1,0,9,7,0,3,5,10,2,4] [] [] t124901 = true := by
  decide +kernel
def t124900 : CertTree := (.branch false t161258 [(1,t161259),(7,t161260)])
theorem t124900_ok : checkTreeNode 11 72 11 [1,0,9,7,10,3,5,0,2,4] [] [] t124900 = true := by
  dsimp only [t124900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161258_ok,t161259_ok,t161260_ok]
  decide +kernel
def t124899 : CertTree := (.advance 0 2 t161257)
theorem t124899_ok : checkTreeNode 11 72 11 [1,10,9,7,0,3,5,0,2,4] [] [] t124899 = true := by
  dsimp only [t124899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161257_ok]
  decide +kernel
def t124898 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t124898_ok : checkTreeNode 11 72 11 [1,0,9,7,0,3,5,0,2,4] [10] [] t124898 = true := by
  decide +kernel
def t124897 : CertTree := (.branch false t161253 [(2,t161254),(4,t161255),(7,t161256)])
theorem t124897_ok : checkTreeNode 11 72 11 [1,9,0,7,0,3,5,0,2,4] [] [] t124897 = true := by
  dsimp only [t124897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161253_ok,t161254_ok,t161255_ok,t161256_ok]
  decide +kernel
def t124896 : CertTree := (.conflictDup 4 6 7 9)
theorem t124896_ok : checkTreeNode 11 72 11 [1,0,7,0,9,3,5,10,2,4] [] [] t124896 = true := by
  decide +kernel
def t124895 : CertTree := (.conflictDup 2 4 4 7)
theorem t124895_ok : checkTreeNode 11 72 11 [1,0,7,10,9,3,5,0,2,4] [] [] t124895 = true := by
  decide +kernel
def t124894 : CertTree := (.conflictDup 1 3 4 7)
theorem t124894_ok : checkTreeNode 11 72 11 [1,10,7,0,9,3,5,0,2,4] [] [] t124894 = true := by
  decide +kernel
def t124893 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1483122082),(2,p 0x10840a1082)] [])
theorem t124893_ok : checkTreeNode 11 72 11 [1,0,7,0,9,3,5,0,2,4] [10] [] t124893 = true := by
  decide +kernel
def t124892 : CertTree := (.conflictDup 2 4 7 10)
theorem t124892_ok : checkTreeNode 11 72 11 [1,0,7,9,0,3,5,10,2,4] [] [] t124892 = true := by
  decide +kernel
def t124891 : CertTree := (.branch false t161250 [(1,t161251),(7,t161252)])
theorem t124891_ok : checkTreeNode 11 72 11 [1,0,7,9,10,3,5,0,2,4] [] [] t124891 = true := by
  dsimp only [t124891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161250_ok,t161251_ok,t161252_ok]
  decide +kernel
def t124890 : CertTree := (.advance 0 2 t161249)
theorem t124890_ok : checkTreeNode 11 72 11 [1,10,7,9,0,3,5,0,2,4] [] [] t124890 = true := by
  dsimp only [t124890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161249_ok]
  decide +kernel
def t124889 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t124889_ok : checkTreeNode 11 72 11 [1,0,7,9,0,3,5,0,2,4] [10] [] t124889 = true := by
  decide +kernel
def t124888 : CertTree := (.branch false t161245 [(3,t161246),(4,t161247),(7,t161248)])
theorem t124888_ok : checkTreeNode 11 72 11 [1,9,7,0,0,3,5,0,2,4] [] [] t124888 = true := by
  dsimp only [t124888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161245_ok,t161246_ok,t161247_ok,t161248_ok]
  decide +kernel
def t86234 : CertTree := (.conflictDup 4 6 7 10)
theorem t86234_ok : checkTreeNode 11 72 10 [1,0,5,0,8,7,3,9,2,4] [] [] t86234 = true := by
  decide +kernel
def t86233 : CertTree := (.advance 5 7 t125134)
theorem t86233_ok : checkTreeNode 11 72 10 [1,0,5,9,8,7,3,0,2,4] [] [] t86233 = true := by
  dsimp only [t86233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125134_ok]
  decide +kernel
def t86232 : CertTree := (.conflictDup 0 2 5 7)
theorem t86232_ok : checkTreeNode 11 72 10 [1,9,5,0,8,7,3,0,2,4] [] [] t86232 = true := by
  decide +kernel
def t86231 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(1667,p 0xa1082)] [])
theorem t86231_ok : checkTreeNode 11 72 10 [1,0,5,0,8,7,3,0,2,4] [9] [] t86231 = true := by
  decide +kernel
def t86230 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86230_ok : checkTreeNode 11 72 10 [1,0,5,8,0,7,3,9,2,4] [] [] t86230 = true := by
  decide +kernel
def t86229 : CertTree := (.advance 5 7 t125133)
theorem t86229_ok : checkTreeNode 11 72 10 [1,0,5,8,9,7,3,0,2,4] [] [] t86229 = true := by
  dsimp only [t86229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125133_ok]
  decide +kernel
def t86228 : CertTree := (.conflictDup 0 2 5 7)
theorem t86228_ok : checkTreeNode 11 72 10 [1,9,5,8,0,7,3,0,2,4] [] [] t86228 = true := by
  decide +kernel
def t86227 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86227_ok : checkTreeNode 11 72 10 [1,0,5,8,0,7,3,0,2,4] [9] [] t86227 = true := by
  decide +kernel
def t86226 : CertTree := (.advance 5 7 t125132)
theorem t86226_ok : checkTreeNode 11 72 10 [1,8,5,0,0,7,3,0,2,4] [] [] t86226 = true := by
  dsimp only [t86226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125132_ok]
  decide +kernel
def t86225 : CertTree := (.conflictDup 4 6 7 10)
theorem t86225_ok : checkTreeNode 11 72 10 [1,0,5,0,7,8,3,9,2,4] [] [] t86225 = true := by
  decide +kernel
def t86224 : CertTree := (.branch false t125129 [(1,t125130),(7,t125131)])
theorem t86224_ok : checkTreeNode 11 72 10 [1,0,5,9,7,8,3,0,2,4] [] [] t86224 = true := by
  dsimp only [t86224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125129_ok,t125130_ok,t125131_ok]
  decide +kernel
def t86223 : CertTree := (.conflictDup 0 3 4 6)
theorem t86223_ok : checkTreeNode 11 72 10 [1,9,5,0,7,8,3,0,2,4] [] [] t86223 = true := by
  decide +kernel
def t86222 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(1667,p 0xa1082)] [])
theorem t86222_ok : checkTreeNode 11 72 10 [1,0,5,0,7,8,3,0,2,4] [9] [] t86222 = true := by
  decide +kernel
def t86221 : CertTree := (.conflictDup 3 5 7 10)
theorem t86221_ok : checkTreeNode 11 72 10 [1,0,5,8,7,0,3,9,2,4] [] [] t86221 = true := by
  decide +kernel
def t86220 : CertTree := (.branch false t125126 [(1,t125127),(7,t125128)])
theorem t86220_ok : checkTreeNode 11 72 10 [1,0,5,8,7,9,3,0,2,4] [] [] t86220 = true := by
  dsimp only [t86220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125126_ok,t125127_ok,t125128_ok]
  decide +kernel
def t86219 : CertTree := (.conflictDup 0 3 3 5)
theorem t86219_ok : checkTreeNode 11 72 10 [1,9,5,8,7,0,3,0,2,4] [] [] t86219 = true := by
  decide +kernel
def t86218 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86218_ok : checkTreeNode 11 72 10 [1,0,5,8,7,0,3,0,2,4] [9] [] t86218 = true := by
  decide +kernel
def t86217 : CertTree := (.branch false t125122 [(3,t125123),(5,t125124),(7,t125125)])
theorem t86217_ok : checkTreeNode 11 72 10 [1,8,5,0,7,0,3,0,2,4] [] [] t86217 = true := by
  dsimp only [t86217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125122_ok,t125123_ok,t125124_ok,t125125_ok]
  decide +kernel
def t86216 : CertTree := (.conflictDup 5 7 7 9)
theorem t86216_ok : checkTreeNode 11 72 10 [1,0,5,7,0,8,3,9,2,4] [] [] t86216 = true := by
  decide +kernel
def t86215 : CertTree := (.branch false t125119 [(1,t125120),(7,t125121)])
theorem t86215_ok : checkTreeNode 11 72 10 [1,0,5,7,9,8,3,0,2,4] [] [] t86215 = true := by
  dsimp only [t86215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125119_ok,t125120_ok,t125121_ok]
  decide +kernel
def t86214 : CertTree := (.advance 0 2 t125118)
theorem t86214_ok : checkTreeNode 11 72 10 [1,9,5,7,0,8,3,0,2,4] [] [] t86214 = true := by
  dsimp only [t86214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125118_ok]
  decide +kernel
def t86213 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86213_ok : checkTreeNode 11 72 10 [1,0,5,7,0,8,3,0,2,4] [9] [] t86213 = true := by
  decide +kernel
def t86212 : CertTree := (.conflictDup 3 5 7 10)
theorem t86212_ok : checkTreeNode 11 72 10 [1,0,5,7,8,0,3,9,2,4] [] [] t86212 = true := by
  decide +kernel
def t86211 : CertTree := (.conflictDup 2 4 5 7)
theorem t86211_ok : checkTreeNode 11 72 10 [1,0,5,7,8,9,3,0,2,4] [] [] t86211 = true := by
  decide +kernel
def t86210 : CertTree := (.conflictDup 0 3 3 5)
theorem t86210_ok : checkTreeNode 11 72 10 [1,9,5,7,8,0,3,0,2,4] [] [] t86210 = true := by
  decide +kernel
def t86209 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86209_ok : checkTreeNode 11 72 10 [1,0,5,7,8,0,3,0,2,4] [9] [] t86209 = true := by
  decide +kernel
def t86208 : CertTree := (.branch false t125114 [(4,t125115),(5,t125116),(7,t125117)])
theorem t86208_ok : checkTreeNode 11 72 10 [1,8,5,7,0,0,3,0,2,4] [] [] t86208 = true := by
  dsimp only [t86208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125114_ok,t125115_ok,t125116_ok,t125117_ok]
  decide +kernel
def t86207 : CertTree := (.conflictDup 1 3 6 8)
theorem t86207_ok : checkTreeNode 11 72 10 [1,7,5,0,0,0,3,9,2,4] [] [] t86207 = true := by
  decide +kernel
def t86206 : CertTree := (.conflictDup 1 3 5 7)
theorem t86206_ok : checkTreeNode 11 72 10 [1,7,5,0,0,9,3,0,2,4] [] [] t86206 = true := by
  decide +kernel
def t86205 : CertTree := (.branch false t125110 [(3,t125111),(5,t125112),(7,t125113)])
theorem t86205_ok : checkTreeNode 11 72 10 [1,7,5,0,9,0,3,0,2,4] [] [] t86205 = true := by
  dsimp only [t86205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125110_ok,t125111_ok,t125112_ok,t125113_ok]
  decide +kernel
def t86204 : CertTree := (.branch false t125106 [(4,t125107),(5,t125108),(7,t125109)])
theorem t86204_ok : checkTreeNode 11 72 10 [1,7,5,9,0,0,3,0,2,4] [] [] t86204 = true := by
  dsimp only [t86204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125106_ok,t125107_ok,t125108_ok,t125109_ok]
  decide +kernel
def t86203 : CertTree := (.dual 9 [(1,p 0x54a41c89e58841842082102),(2,p 0x84207962108)] [])
theorem t86203_ok : checkTreeNode 11 72 10 [1,7,5,0,0,0,3,0,2,4] [9] [] t86203 = true := by
  decide +kernel
def t86011 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082)] [])
theorem t86011_ok : checkTreeNode 11 72 10 [1,0,0,8,0,3,9,5,2,4] [] [] t86011 = true := by
  decide +kernel
def t86010 : CertTree := (.branch false t124922 [(1,t124923),(2,t124924),(6,t124925)])
theorem t86010_ok : checkTreeNode 11 72 10 [1,0,0,8,9,3,0,5,2,4] [] [] t86010 = true := by
  dsimp only [t86010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124922_ok,t124923_ok,t124924_ok,t124925_ok]
  decide +kernel
def t86009 : CertTree := (.branch false t124918 [(1,t124919),(4,t124920),(6,t124921)])
theorem t86009_ok : checkTreeNode 11 72 10 [1,0,9,8,0,3,0,5,2,4] [] [] t86009 = true := by
  dsimp only [t86009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124918_ok,t124919_ok,t124920_ok,t124921_ok]
  decide +kernel
def t86008 : CertTree := (.advance 0 2 t124917)
theorem t86008_ok : checkTreeNode 11 72 10 [1,9,0,8,0,3,0,5,2,4] [] [] t86008 = true := by
  dsimp only [t86008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124917_ok]
  decide +kernel
def t86007 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t86007_ok : checkTreeNode 11 72 10 [1,0,0,8,0,3,0,5,2,4] [9] [] t86007 = true := by
  decide +kernel
def t86006 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t86006_ok : checkTreeNode 11 72 10 [1,0,8,0,0,3,9,5,2,4] [] [] t86006 = true := by
  decide +kernel
def t86005 : CertTree := (.branch false t124913 [(1,t124914),(3,t124915),(6,t124916)])
theorem t86005_ok : checkTreeNode 11 72 10 [1,0,8,0,9,3,0,5,2,4] [] [] t86005 = true := by
  dsimp only [t86005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124913_ok,t124914_ok,t124915_ok,t124916_ok]
  decide +kernel
def t86004 : CertTree := (.branch false t124909 [(1,t124910),(4,t124911),(6,t124912)])
theorem t86004_ok : checkTreeNode 11 72 10 [1,0,8,9,0,3,0,5,2,4] [] [] t86004 = true := by
  dsimp only [t86004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124909_ok,t124910_ok,t124911_ok,t124912_ok]
  decide +kernel
def t86003 : CertTree := (.advance 0 2 t124908)
theorem t86003_ok : checkTreeNode 11 72 10 [1,9,8,0,0,3,0,5,2,4] [] [] t86003 = true := by
  dsimp only [t86003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124908_ok]
  decide +kernel
def t86002 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t86002_ok : checkTreeNode 11 72 10 [1,0,8,0,0,3,0,5,2,4] [9] [] t86002 = true := by
  decide +kernel
def t86001 : CertTree := (.conflictDup 4 7 7 10)
theorem t86001_ok : checkTreeNode 11 72 10 [1,0,0,0,7,3,5,9,2,4] [] [] t86001 = true := by
  decide +kernel
def t86000 : CertTree := (.advance 4 6 t124907)
theorem t86000_ok : checkTreeNode 11 72 10 [1,0,0,9,7,3,5,0,2,4] [] [] t86000 = true := by
  dsimp only [t86000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124907_ok]
  decide +kernel
def t85999 : CertTree := (.advance 4 6 t124906)
theorem t85999_ok : checkTreeNode 11 72 10 [1,0,9,0,7,3,5,0,2,4] [] [] t85999 = true := by
  dsimp only [t85999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124906_ok]
  decide +kernel
def t85998 : CertTree := (.conflictDup 0 2 4 6)
theorem t85998_ok : checkTreeNode 11 72 10 [1,9,0,0,7,3,5,0,2,4] [] [] t85998 = true := by
  decide +kernel
def t85997 : CertTree := (.dual 8 [(1,p 0x2a520e21061a5922082),(1,p 0x21081238a1082)] [])
theorem t85997_ok : checkTreeNode 11 72 10 [1,0,0,0,7,3,5,0,2,4] [9] [] t85997 = true := by
  decide +kernel
def t85996 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082)] [])
theorem t85996_ok : checkTreeNode 11 72 10 [1,0,0,7,0,3,5,9,2,4] [] [] t85996 = true := by
  decide +kernel
def t85995 : CertTree := (.branch false t124902 [(1,t124903),(2,t124904),(7,t124905)])
theorem t85995_ok : checkTreeNode 11 72 10 [1,0,0,7,9,3,5,0,2,4] [] [] t85995 = true := by
  dsimp only [t85995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124902_ok,t124903_ok,t124904_ok,t124905_ok]
  decide +kernel
def t85994 : CertTree := (.branch false t124898 [(1,t124899),(4,t124900),(7,t124901)])
theorem t85994_ok : checkTreeNode 11 72 10 [1,0,9,7,0,3,5,0,2,4] [] [] t85994 = true := by
  dsimp only [t85994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124898_ok,t124899_ok,t124900_ok,t124901_ok]
  decide +kernel
def t85993 : CertTree := (.advance 0 2 t124897)
theorem t85993_ok : checkTreeNode 11 72 10 [1,9,0,7,0,3,5,0,2,4] [] [] t85993 = true := by
  dsimp only [t85993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124897_ok]
  decide +kernel
def t85992 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t85992_ok : checkTreeNode 11 72 10 [1,0,0,7,0,3,5,0,2,4] [9] [] t85992 = true := by
  decide +kernel
def t85991 : CertTree := (.dual 10000 [(833,p 0x44d10830e1882),(1667,p 0x3c910830e1882)] [])
theorem t85991_ok : checkTreeNode 11 72 10 [1,0,7,0,0,3,5,9,2,4] [] [] t85991 = true := by
  decide +kernel
def t85990 : CertTree := (.branch false t124893 [(1,t124894),(3,t124895),(7,t124896)])
theorem t85990_ok : checkTreeNode 11 72 10 [1,0,7,0,9,3,5,0,2,4] [] [] t85990 = true := by
  dsimp only [t85990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124893_ok,t124894_ok,t124895_ok,t124896_ok]
  decide +kernel
def t85989 : CertTree := (.branch false t124889 [(1,t124890),(4,t124891),(7,t124892)])
theorem t85989_ok : checkTreeNode 11 72 10 [1,0,7,9,0,3,5,0,2,4] [] [] t85989 = true := by
  dsimp only [t85989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124889_ok,t124890_ok,t124891_ok,t124892_ok]
  decide +kernel
def t85988 : CertTree := (.advance 0 2 t124888)
theorem t85988_ok : checkTreeNode 11 72 10 [1,9,7,0,0,3,5,0,2,4] [] [] t85988 = true := by
  dsimp only [t85988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124888_ok]
  decide +kernel
def t85987 : CertTree := (.dual 10000 [(909,p 0x54a41c520c3cf1883122082),(682,p 0x4a1034910830e1882),(454,p 0x10840d10840a1082),(455,p 0x14a50a1082)] [])
theorem t85987_ok : checkTreeNode 11 72 10 [1,0,7,0,0,3,5,0,2,4] [9] [] t85987 = true := by
  decide +kernel
def t51792 : CertTree := (.conflictDup 5 7 7 9)
theorem t51792_ok : checkTreeNode 11 72 9 [1,0,5,0,0,7,3,8,2,4] [] [] t51792 = true := by
  decide +kernel
def t51791 : CertTree := (.branch false t86231 [(1,t86232),(3,t86233),(7,t86234)])
theorem t51791_ok : checkTreeNode 11 72 9 [1,0,5,0,8,7,3,0,2,4] [] [] t51791 = true := by
  dsimp only [t51791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86231_ok,t86232_ok,t86233_ok,t86234_ok]
  decide +kernel
def t51790 : CertTree := (.branch false t86227 [(1,t86228),(4,t86229),(7,t86230)])
theorem t51790_ok : checkTreeNode 11 72 9 [1,0,5,8,0,7,3,0,2,4] [] [] t51790 = true := by
  dsimp only [t51790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86227_ok,t86228_ok,t86229_ok,t86230_ok]
  decide +kernel
def t51789 : CertTree := (.advance 0 2 t86226)
theorem t51789_ok : checkTreeNode 11 72 9 [1,8,5,0,0,7,3,0,2,4] [] [] t51789 = true := by
  dsimp only [t51789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86226_ok]
  decide +kernel
def t51788 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a1034910830e1882)] [])
theorem t51788_ok : checkTreeNode 11 72 9 [1,0,5,0,0,7,3,0,2,4] [8] [] t51788 = true := by
  decide +kernel
def t51787 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t51787_ok : checkTreeNode 11 72 9 [1,0,5,0,7,0,3,8,2,4] [] [] t51787 = true := by
  decide +kernel
def t51786 : CertTree := (.branch false t86222 [(1,t86223),(3,t86224),(7,t86225)])
theorem t51786_ok : checkTreeNode 11 72 9 [1,0,5,0,7,8,3,0,2,4] [] [] t51786 = true := by
  dsimp only [t51786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86222_ok,t86223_ok,t86224_ok,t86225_ok]
  decide +kernel
def t51785 : CertTree := (.branch false t86218 [(1,t86219),(5,t86220),(7,t86221)])
theorem t51785_ok : checkTreeNode 11 72 9 [1,0,5,8,7,0,3,0,2,4] [] [] t51785 = true := by
  dsimp only [t51785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86218_ok,t86219_ok,t86220_ok,t86221_ok]
  decide +kernel
def t51784 : CertTree := (.advance 0 2 t86217)
theorem t51784_ok : checkTreeNode 11 72 9 [1,8,5,0,7,0,3,0,2,4] [] [] t51784 = true := by
  dsimp only [t51784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86217_ok]
  decide +kernel
def t51783 : CertTree := (.dual 10001 [(714,p 0x54a41c88e628d1483122082),(715,p 0x54941c78e628b14830e1882),(714,p 0x44841c78e628b10830e1882)] [])
theorem t51783_ok : checkTreeNode 11 72 9 [1,0,5,0,7,0,3,0,2,4] [8] [] t51783 = true := by
  decide +kernel
def t51782 : CertTree := (.dual 2 [(1,p 0x3cb14a40a1082)] [])
theorem t51782_ok : checkTreeNode 11 72 9 [1,0,5,7,0,0,3,8,2,4] [] [] t51782 = true := by
  decide +kernel
def t51781 : CertTree := (.branch false t86213 [(1,t86214),(4,t86215),(7,t86216)])
theorem t51781_ok : checkTreeNode 11 72 9 [1,0,5,7,0,8,3,0,2,4] [] [] t51781 = true := by
  dsimp only [t51781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86213_ok,t86214_ok,t86215_ok,t86216_ok]
  decide +kernel
def t51780 : CertTree := (.branch false t86209 [(1,t86210),(5,t86211),(7,t86212)])
theorem t51780_ok : checkTreeNode 11 72 9 [1,0,5,7,8,0,3,0,2,4] [] [] t51780 = true := by
  dsimp only [t51780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86209_ok,t86210_ok,t86211_ok,t86212_ok]
  decide +kernel
def t51779 : CertTree := (.advance 0 2 t86208)
theorem t51779_ok : checkTreeNode 11 72 9 [1,8,5,7,0,0,3,0,2,4] [] [] t51779 = true := by
  dsimp only [t51779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86208_ok]
  decide +kernel
def t51778 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t51778_ok : checkTreeNode 11 72 9 [1,0,5,7,0,0,3,0,2,4] [8] [] t51778 = true := by
  decide +kernel
def t51777 : CertTree := (.branch false t86203 [(3,t86204),(4,t86205),(5,t86206),(7,t86207)])
theorem t51777_ok : checkTreeNode 11 72 9 [1,7,5,0,0,0,3,0,2,4] [] [] t51777 = true := by
  dsimp only [t51777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86203_ok,t86204_ok,t86205_ok,t86206_ok,t86207_ok]
  decide +kernel
def t51590 : CertTree := (.conflictDup 5 7 7 10)
theorem t51590_ok : checkTreeNode 11 72 9 [1,0,0,0,0,3,8,5,2,4] [] [] t51590 = true := by
  decide +kernel
def t51589 : CertTree := (.conflictDup 4 6 7 10)
theorem t51589_ok : checkTreeNode 11 72 9 [1,0,0,0,8,3,0,5,2,4] [] [] t51589 = true := by
  decide +kernel
def t51588 : CertTree := (.branch false t86007 [(1,t86008),(2,t86009),(4,t86010),(6,t86011)])
theorem t51588_ok : checkTreeNode 11 72 9 [1,0,0,8,0,3,0,5,2,4] [] [] t51588 = true := by
  dsimp only [t51588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86007_ok,t86008_ok,t86009_ok,t86010_ok,t86011_ok]
  decide +kernel
def t51587 : CertTree := (.branch false t86002 [(1,t86003),(3,t86004),(4,t86005),(6,t86006)])
theorem t51587_ok : checkTreeNode 11 72 9 [1,0,8,0,0,3,0,5,2,4] [] [] t51587 = true := by
  dsimp only [t51587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86002_ok,t86003_ok,t86004_ok,t86005_ok,t86006_ok]
  decide +kernel
def t51586 : CertTree := (.dual 1 [(1,p 0x739c59218c6)] [])
theorem t51586_ok : checkTreeNode 11 72 9 [1,8,0,0,0,3,0,5,2,4] [] [] t51586 = true := by
  decide +kernel
def t51585 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t51585_ok : checkTreeNode 11 72 9 [1,0,0,0,0,3,0,5,2,4] [8] [] t51585 = true := by
  decide +kernel
def t51584 : CertTree := (.branch false t85997 [(1,t85998),(2,t85999),(3,t86000),(7,t86001)])
theorem t51584_ok : checkTreeNode 11 72 9 [1,0,0,0,7,3,5,0,2,4] [] [] t51584 = true := by
  dsimp only [t51584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85997_ok,t85998_ok,t85999_ok,t86000_ok,t86001_ok]
  decide +kernel
def t51583 : CertTree := (.branch false t85992 [(1,t85993),(2,t85994),(4,t85995),(7,t85996)])
theorem t51583_ok : checkTreeNode 11 72 9 [1,0,0,7,0,3,5,0,2,4] [] [] t51583 = true := by
  dsimp only [t51583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85992_ok,t85993_ok,t85994_ok,t85995_ok,t85996_ok]
  decide +kernel
def t51582 : CertTree := (.branch false t85987 [(1,t85988),(3,t85989),(4,t85990),(7,t85991)])
theorem t51582_ok : checkTreeNode 11 72 9 [1,0,7,0,0,3,5,0,2,4] [] [] t51582 = true := by
  dsimp only [t51582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85987_ok,t85988_ok,t85989_ok,t85990_ok,t85991_ok]
  decide +kernel
def t26567 : CertTree := (.dual 40 [(1,p 0x1544b1483122082),(1,p 0x153cb1483122082),(1,p 0x153cb14830e1882),(6,p 0xf34b14830e1882)] [])
theorem t26567_ok : checkTreeNode 11 72 8 [1,0,5,0,0,0,3,7,2,4] [] [] t26567 = true := by
  decide +kernel
def t26566 : CertTree := (.branch false t51788 [(1,t51789),(3,t51790),(4,t51791),(7,t51792)])
theorem t26566_ok : checkTreeNode 11 72 8 [1,0,5,0,0,7,3,0,2,4] [] [] t26566 = true := by
  dsimp only [t26566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51788_ok,t51789_ok,t51790_ok,t51791_ok,t51792_ok]
  decide +kernel
def t26565 : CertTree := (.branch false t51783 [(1,t51784),(3,t51785),(5,t51786),(7,t51787)])
theorem t26565_ok : checkTreeNode 11 72 8 [1,0,5,0,7,0,3,0,2,4] [] [] t26565 = true := by
  dsimp only [t26565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51783_ok,t51784_ok,t51785_ok,t51786_ok,t51787_ok]
  decide +kernel
def t26564 : CertTree := (.branch false t51778 [(1,t51779),(4,t51780),(5,t51781),(7,t51782)])
theorem t26564_ok : checkTreeNode 11 72 8 [1,0,5,7,0,0,3,0,2,4] [] [] t26564 = true := by
  dsimp only [t26564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51778_ok,t51779_ok,t51780_ok,t51781_ok,t51782_ok]
  decide +kernel
def t26563 : CertTree := (.advance 0 2 t51777)
theorem t26563_ok : checkTreeNode 11 72 8 [1,7,5,0,0,0,3,0,2,4] [] [] t26563 = true := by
  dsimp only [t26563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51777_ok]
  decide +kernel
def t26562 : CertTree := (.dual 7 [(1,p 0xa9483913cd1483122082)] [])
theorem t26562_ok : checkTreeNode 11 72 8 [1,0,5,0,0,0,3,0,2,4] [7] [] t26562 = true := by
  decide +kernel
def t26457 : CertTree := (.branch false t51585 [(1,t51586),(2,t51587),(3,t51588),(4,t51589),(6,t51590)])
theorem t26457_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,0,5,2,4] [] [] t26457 = true := by
  dsimp only [t26457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51585_ok,t51586_ok,t51587_ok,t51588_ok,t51589_ok,t51590_ok]
  decide +kernel
def t26456 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t26456_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,5,7,2,4] [] [] t26456 = true := by
  decide +kernel
def t26455 : CertTree := (.advance 5 7 t51584)
theorem t26455_ok : checkTreeNode 11 72 8 [1,0,0,0,7,3,5,0,2,4] [] [] t26455 = true := by
  dsimp only [t26455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51584_ok]
  decide +kernel
def t26454 : CertTree := (.advance 5 7 t51583)
theorem t26454_ok : checkTreeNode 11 72 8 [1,0,0,7,0,3,5,0,2,4] [] [] t26454 = true := by
  dsimp only [t26454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51583_ok]
  decide +kernel
def t26453 : CertTree := (.advance 5 7 t51582)
theorem t26453_ok : checkTreeNode 11 72 8 [1,0,7,0,0,3,5,0,2,4] [] [] t26453 = true := by
  dsimp only [t26453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51582_ok]
  decide +kernel
def t26452 : CertTree := (.conflictDup 0 2 5 7)
theorem t26452_ok : checkTreeNode 11 72 8 [1,7,0,0,0,3,5,0,2,4] [] [] t26452 = true := by
  decide +kernel
def t26451 : CertTree := (.dual 8 [(1,p 0xa94838841879a5922082),(1,p 0x842069238a1082)] [])
theorem t26451_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,5,0,2,4] [7] [] t26451 = true := by
  decide +kernel
def t10982 : CertTree := (.branch false t26562 [(1,t26563),(3,t26564),(4,t26565),(5,t26566),(7,t26567)])
theorem t10982_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,3,0,2,4] [] [] t10982 = true := by
  dsimp only [t10982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26562_ok,t26563_ok,t26564_ok,t26565_ok,t26566_ok,t26567_ok]
  decide +kernel
def t10892 : CertTree := (.advance 7 9 t26457)
theorem t10892_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,0,5,2,4] [] [] t10892 = true := by
  dsimp only [t10892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26457_ok]
  decide +kernel
def t10891 : CertTree := (.branch false t26451 [(1,t26452),(2,t26453),(3,t26454),(4,t26455),(7,t26456)])
theorem t10891_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,5,0,2,4] [] [] t10891 = true := by
  dsimp only [t10891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26451_ok,t26452_ok,t26453_ok,t26454_ok,t26455_ok,t26456_ok]
  decide +kernel
def t3514 : CertTree := (.advance 8 10 t10982)
theorem t3514_ok : checkTreeNode 11 72 6 [1,0,5,0,0,0,3,0,2,4] [] [] t3514 = true := by
  dsimp only [t3514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10982_ok]
  decide +kernel
def t3513 : CertTree := (.conflictDup 0 2 8 10)
theorem t3513_ok : checkTreeNode 11 72 6 [1,5,0,0,0,0,3,0,2,4] [] [] t3513 = true := by
  decide +kernel
def t3512 : CertTree := (.dual 30 [(1,p 0x1529072a89e6962882),(2,p 0x1529072279a5922082),(2,p 0x29081e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t3512_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,3,0,2,4] [5] [] t3512 = true := by
  decide +kernel
def t3482 : CertTree := (.advance 8 10 t10892)
theorem t3482_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,0,5,2,4] [] [] t3482 = true := by
  dsimp only [t3482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10892_ok]
  decide +kernel
def t3481 : CertTree := (.advance 8 10 t10891)
theorem t3481_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,5,0,2,4] [] [] t3481 = true := by
  dsimp only [t3481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10891_ok]
  decide +kernel
end Pure11L72
