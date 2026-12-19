import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225273 : CertTree := (.conflictDup 1 4 7 10)
theorem t225273_ok : checkTreeNode 11 72 15 [5,4,14,1,12,3,7,11,6,2] [] [] t225273 = true := by
  decide +kernel
def t225272 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225272_ok : checkTreeNode 11 72 15 [5,4,0,1,12,3,7,11,6,2] [14] [] t225272 = true := by
  decide +kernel
def t219083 : CertTree := (.conflictDup 0 4 7 10)
theorem t219083_ok : checkTreeNode 11 72 14 [6,4,11,1,0,3,5,13,7,2] [] [] t219083 = true := by
  decide +kernel
def t219082 : CertTree := (.conflictDup 0 3 4 7)
theorem t219082_ok : checkTreeNode 11 72 14 [6,4,11,1,13,3,5,0,7,2] [] [] t219082 = true := by
  decide +kernel
def t219081 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t219081_ok : checkTreeNode 11 72 14 [6,4,11,1,0,3,5,0,7,2] [13] [] t219081 = true := by
  decide +kernel
def t219080 : CertTree := (.branch false t225272 [(2,t225273)])
theorem t219080_ok : checkTreeNode 11 72 14 [5,4,0,1,12,3,7,11,6,2] [] [] t219080 = true := by
  dsimp only [t219080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225272_ok,t225273_ok]
  decide +kernel
def t219079 : CertTree := (.conflictDup 4 7 7 10)
theorem t219079_ok : checkTreeNode 11 72 14 [5,4,0,1,11,3,7,13,6,2] [] [] t219079 = true := by
  decide +kernel
def t219078 : CertTree := (.conflictDup 2 4 4 6)
theorem t219078_ok : checkTreeNode 11 72 14 [5,4,13,1,11,3,7,0,6,2] [] [] t219078 = true := by
  decide +kernel
def t219077 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219077_ok : checkTreeNode 11 72 14 [5,4,0,1,11,3,7,0,6,2] [13] [] t219077 = true := by
  decide +kernel
def t219076 : CertTree := (.conflictDup 0 4 7 10)
theorem t219076_ok : checkTreeNode 11 72 14 [5,4,11,1,0,3,7,13,6,2] [] [] t219076 = true := by
  decide +kernel
def t219075 : CertTree := (.conflictDup 1 4 4 6)
theorem t219075_ok : checkTreeNode 11 72 14 [5,4,11,1,13,3,7,0,6,2] [] [] t219075 = true := by
  decide +kernel
def t219074 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t219074_ok : checkTreeNode 11 72 14 [5,4,11,1,0,3,7,0,6,2] [13] [] t219074 = true := by
  decide +kernel
def t205497 : CertTree := (.branch false t219081 [(4,t219082),(7,t219083)])
theorem t205497_ok : checkTreeNode 11 72 13 [6,4,11,1,0,3,5,0,7,2] [] [] t205497 = true := by
  dsimp only [t205497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219081_ok,t219082_ok,t219083_ok]
  decide +kernel
def t205496 : CertTree := (.advance 3 5 t219080)
theorem t205496_ok : checkTreeNode 11 72 13 [5,4,0,1,12,3,7,11,6,2] [] [] t205496 = true := by
  dsimp only [t205496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219080_ok]
  decide +kernel
def t205495 : CertTree := (.conflictDup 1 4 7 9)
theorem t205495_ok : checkTreeNode 11 72 13 [5,4,12,1,0,3,7,11,6,2] [] [] t205495 = true := by
  decide +kernel
def t205494 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205494_ok : checkTreeNode 11 72 13 [5,4,0,1,0,3,7,11,6,2] [12] [] t205494 = true := by
  decide +kernel
def t205493 : CertTree := (.branch false t219077 [(2,t219078),(7,t219079)])
theorem t205493_ok : checkTreeNode 11 72 13 [5,4,0,1,11,3,7,0,6,2] [] [] t205493 = true := by
  dsimp only [t205493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219077_ok,t219078_ok,t219079_ok]
  decide +kernel
def t205492 : CertTree := (.branch false t219074 [(4,t219075),(7,t219076)])
theorem t205492_ok : checkTreeNode 11 72 13 [5,4,11,1,0,3,7,0,6,2] [] [] t205492 = true := by
  dsimp only [t205492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219074_ok,t219075_ok,t219076_ok]
  decide +kernel
def t180491 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t180491_ok : checkTreeNode 11 72 12 [6,4,0,1,0,3,5,11,7,2] [] [] t180491 = true := by
  decide +kernel
def t180490 : CertTree := (.dual 9997 [(141,p 0x15290714830a41452083c718838c2),(422,p 0x15290714830a41452083c718830c2),(141,p 0x15290714830841442083c718830c2)] [])
theorem t180490_ok : checkTreeNode 11 72 12 [6,4,0,1,11,3,5,0,7,2] [] [] t180490 = true := by
  decide +kernel
def t180489 : CertTree := (.advance 2 4 t205497)
theorem t180489_ok : checkTreeNode 11 72 12 [6,4,11,1,0,3,5,0,7,2] [] [] t180489 = true := by
  dsimp only [t180489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205497_ok]
  decide +kernel
def t180488 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180488_ok : checkTreeNode 11 72 12 [6,4,0,1,0,3,5,0,7,2] [11] [] t180488 = true := by
  decide +kernel
def t180487 : CertTree := (.branch false t205494 [(2,t205495),(4,t205496)])
theorem t180487_ok : checkTreeNode 11 72 12 [5,4,0,1,0,3,7,11,6,2] [] [] t180487 = true := by
  dsimp only [t180487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205494_ok,t205495_ok,t205496_ok]
  decide +kernel
def t180486 : CertTree := (.advance 3 5 t205493)
theorem t180486_ok : checkTreeNode 11 72 12 [5,4,0,1,11,3,7,0,6,2] [] [] t180486 = true := by
  dsimp only [t180486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205493_ok]
  decide +kernel
def t180485 : CertTree := (.advance 2 4 t205492)
theorem t180485_ok : checkTreeNode 11 72 12 [5,4,11,1,0,3,7,0,6,2] [] [] t180485 = true := by
  dsimp only [t180485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205492_ok]
  decide +kernel
def t180484 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180484_ok : checkTreeNode 11 72 12 [5,4,0,1,0,3,7,0,6,2] [11] [] t180484 = true := by
  decide +kernel
def t146817 : CertTree := (.conflictDup 0 2 6 8)
theorem t146817_ok : checkTreeNode 11 72 11 [6,8,0,1,0,3,10,4,5,2] [] [] t146817 = true := by
  decide +kernel
def t146816 : CertTree := (.conflictDup 3 5 7 10)
theorem t146816_ok : checkTreeNode 11 72 11 [6,8,0,1,10,3,0,4,5,2] [] [] t146816 = true := by
  decide +kernel
def t146815 : CertTree := (.conflictDup 2 4 7 10)
theorem t146815_ok : checkTreeNode 11 72 11 [6,8,10,1,0,3,0,4,5,2] [] [] t146815 = true := by
  decide +kernel
def t146814 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t146814_ok : checkTreeNode 11 72 11 [6,8,0,1,0,3,0,4,5,2] [10] [] t146814 = true := by
  decide +kernel
def t146813 : CertTree := (.branch false t180488 [(2,t180489),(4,t180490),(7,t180491)])
theorem t146813_ok : checkTreeNode 11 72 11 [6,4,0,1,0,3,5,0,7,2] [] [] t146813 = true := by
  dsimp only [t146813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180488_ok,t180489_ok,t180490_ok,t180491_ok]
  decide +kernel
def t146812 : CertTree := (.conflictDup 5 7 7 9)
theorem t146812_ok : checkTreeNode 11 72 11 [5,4,0,1,0,3,10,7,6,2] [] [] t146812 = true := by
  decide +kernel
def t146811 : CertTree := (.conflictDup 4 6 7 9)
theorem t146811_ok : checkTreeNode 11 72 11 [5,4,0,1,10,3,0,7,6,2] [] [] t146811 = true := by
  decide +kernel
def t146810 : CertTree := (.conflictDup 1 4 7 10)
theorem t146810_ok : checkTreeNode 11 72 11 [5,4,10,1,0,3,0,7,6,2] [] [] t146810 = true := by
  decide +kernel
def t146809 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146809_ok : checkTreeNode 11 72 11 [5,4,0,1,0,3,0,7,6,2] [10] [] t146809 = true := by
  decide +kernel
def t146808 : CertTree := (.branch false t180484 [(2,t180485),(4,t180486),(7,t180487)])
theorem t146808_ok : checkTreeNode 11 72 11 [5,4,0,1,0,3,7,0,6,2] [] [] t146808 = true := by
  dsimp only [t146808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180484_ok,t180485_ok,t180486_ok,t180487_ok]
  decide +kernel
def t107613 : CertTree := (.branch false t146814 [(2,t146815),(4,t146816),(6,t146817)])
theorem t107613_ok : checkTreeNode 11 72 10 [6,8,0,1,0,3,0,4,5,2] [] [] t107613 = true := by
  dsimp only [t107613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146814_ok,t146815_ok,t146816_ok,t146817_ok]
  decide +kernel
def t107612 : CertTree := (.conflictDup 0 2 5 7)
theorem t107612_ok : checkTreeNode 11 72 10 [8,4,0,1,0,3,9,6,5,2] [] [] t107612 = true := by
  decide +kernel
def t107611 : CertTree := (.conflictDup 3 6 7 10)
theorem t107611_ok : checkTreeNode 11 72 10 [8,4,0,1,9,3,0,6,5,2] [] [] t107611 = true := by
  decide +kernel
def t107610 : CertTree := (.conflictDup 1 3 7 10)
theorem t107610_ok : checkTreeNode 11 72 10 [8,4,9,1,0,3,0,6,5,2] [] [] t107610 = true := by
  decide +kernel
def t107609 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107609_ok : checkTreeNode 11 72 10 [8,4,0,1,0,3,0,6,5,2] [9] [] t107609 = true := by
  decide +kernel
def t107608 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107608_ok : checkTreeNode 11 72 10 [6,4,0,1,0,3,9,8,5,2] [] [] t107608 = true := by
  decide +kernel
def t107607 : CertTree := (.conflictDup 3 6 7 9)
theorem t107607_ok : checkTreeNode 11 72 10 [6,4,0,1,9,3,0,8,5,2] [] [] t107607 = true := by
  decide +kernel
def t107606 : CertTree := (.conflictDup 1 3 7 9)
theorem t107606_ok : checkTreeNode 11 72 10 [6,4,9,1,0,3,0,8,5,2] [] [] t107606 = true := by
  decide +kernel
def t107605 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107605_ok : checkTreeNode 11 72 10 [6,4,0,1,0,3,0,8,5,2] [9] [] t107605 = true := by
  decide +kernel
def t107604 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107604_ok : checkTreeNode 11 72 10 [6,4,0,1,0,3,8,9,5,2] [] [] t107604 = true := by
  decide +kernel
def t107603 : CertTree := (.conflictDup 0 2 3 5)
theorem t107603_ok : checkTreeNode 11 72 10 [6,4,0,1,9,3,8,0,5,2] [] [] t107603 = true := by
  decide +kernel
def t107602 : CertTree := (.conflictDup 0 2 2 4)
theorem t107602_ok : checkTreeNode 11 72 10 [6,4,9,1,0,3,8,0,5,2] [] [] t107602 = true := by
  decide +kernel
def t107601 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107601_ok : checkTreeNode 11 72 10 [6,4,0,1,0,3,8,0,5,2] [9] [] t107601 = true := by
  decide +kernel
def t107600 : CertTree := (.advance 0 2 t146813)
theorem t107600_ok : checkTreeNode 11 72 10 [6,4,0,1,0,3,5,0,7,2] [] [] t107600 = true := by
  dsimp only [t107600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146813_ok]
  decide +kernel
def t107599 : CertTree := (.branch false t146809 [(2,t146810),(4,t146811),(6,t146812)])
theorem t107599_ok : checkTreeNode 11 72 10 [5,4,0,1,0,3,0,7,6,2] [] [] t107599 = true := by
  dsimp only [t107599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146809_ok,t146810_ok,t146811_ok,t146812_ok]
  decide +kernel
def t107598 : CertTree := (.advance 5 7 t146808)
theorem t107598_ok : checkTreeNode 11 72 10 [5,4,0,1,0,3,7,0,6,2] [] [] t107598 = true := by
  dsimp only [t107598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146808_ok]
  decide +kernel
def t68184 : CertTree := (.conflictDup 5 7 7 10)
theorem t68184_ok : checkTreeNode 11 72 9 [6,0,0,1,0,3,8,4,5,2] [] [] t68184 = true := by
  decide +kernel
def t68183 : CertTree := (.conflictDup 4 6 7 10)
theorem t68183_ok : checkTreeNode 11 72 9 [6,0,0,1,8,3,0,4,5,2] [] [] t68183 = true := by
  decide +kernel
def t68182 : CertTree := (.conflictDup 2 4 7 9)
theorem t68182_ok : checkTreeNode 11 72 9 [6,0,8,1,0,3,0,4,5,2] [] [] t68182 = true := by
  decide +kernel
def t68181 : CertTree := (.advance 7 9 t107613)
theorem t68181_ok : checkTreeNode 11 72 9 [6,8,0,1,0,3,0,4,5,2] [] [] t68181 = true := by
  dsimp only [t68181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107613_ok]
  decide +kernel
def t68180 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68180_ok : checkTreeNode 11 72 9 [6,0,0,1,0,3,0,4,5,2] [8] [] t68180 = true := by
  decide +kernel
def t68179 : CertTree := (.conflictDup 5 7 7 9)
theorem t68179_ok : checkTreeNode 11 72 9 [0,4,0,1,0,3,8,6,5,2] [] [] t68179 = true := by
  decide +kernel
def t68178 : CertTree := (.conflictDup 4 6 7 9)
theorem t68178_ok : checkTreeNode 11 72 9 [0,4,0,1,8,3,0,6,5,2] [] [] t68178 = true := by
  decide +kernel
def t68177 : CertTree := (.conflictDup 1 4 7 10)
theorem t68177_ok : checkTreeNode 11 72 9 [0,4,8,1,0,3,0,6,5,2] [] [] t68177 = true := by
  decide +kernel
def t68176 : CertTree := (.branch false t107609 [(2,t107610),(4,t107611),(6,t107612)])
theorem t68176_ok : checkTreeNode 11 72 9 [8,4,0,1,0,3,0,6,5,2] [] [] t68176 = true := by
  dsimp only [t68176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107609_ok,t107610_ok,t107611_ok,t107612_ok]
  decide +kernel
def t68175 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t68175_ok : checkTreeNode 11 72 9 [0,4,0,1,0,3,0,6,5,2] [8] [] t68175 = true := by
  decide +kernel
def t68174 : CertTree := (.branch false t107605 [(2,t107606),(4,t107607),(6,t107608)])
theorem t68174_ok : checkTreeNode 11 72 9 [6,4,0,1,0,3,0,8,5,2] [] [] t68174 = true := by
  dsimp only [t68174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107605_ok,t107606_ok,t107607_ok,t107608_ok]
  decide +kernel
def t68173 : CertTree := (.branch false t107601 [(2,t107602),(4,t107603),(7,t107604)])
theorem t68173_ok : checkTreeNode 11 72 9 [6,4,0,1,0,3,8,0,5,2] [] [] t68173 = true := by
  dsimp only [t68173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107601_ok,t107602_ok,t107603_ok,t107604_ok]
  decide +kernel
def t68172 : CertTree := (.dual 10001 [(1667,p 0x54f1ce61220c4),(1666,p 0x113c739820c6),(3334,p 0x2239ce)] [])
theorem t68172_ok : checkTreeNode 11 72 9 [6,4,0,1,8,3,0,0,5,2] [] [] t68172 = true := by
  decide +kernel
def t68171 : CertTree := (.dual 5 [(1,p 0xaa239cc3462902946),(1,p 0x89e39cc)] [])
theorem t68171_ok : checkTreeNode 11 72 9 [6,4,8,1,0,3,0,0,5,2] [] [] t68171 = true := by
  decide +kernel
def t68170 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68170_ok : checkTreeNode 11 72 9 [6,4,0,1,0,3,0,0,5,2] [8] [] t68170 = true := by
  decide +kernel
def t68169 : CertTree := (.dual 16 [(2,p 0x1e31482c418820c2),(1,p 0x34629020c6)] [])
theorem t68169_ok : checkTreeNode 11 72 9 [6,4,0,1,0,3,8,5,7,2] [] [] t68169 = true := by
  decide +kernel
def t68168 : CertTree := (.conflictDup 3 5 8 10)
theorem t68168_ok : checkTreeNode 11 72 9 [6,4,0,1,8,3,0,5,7,2] [] [] t68168 = true := by
  decide +kernel
def t68167 : CertTree := (.conflictDup 2 4 8 10)
theorem t68167_ok : checkTreeNode 11 72 9 [6,4,8,1,0,3,0,5,7,2] [] [] t68167 = true := by
  decide +kernel
def t68166 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68166_ok : checkTreeNode 11 72 9 [6,4,0,1,0,3,0,5,7,2] [8] [] t68166 = true := by
  decide +kernel
def t68165 : CertTree := (.advance 8 10 t107600)
theorem t68165_ok : checkTreeNode 11 72 9 [6,4,0,1,0,3,5,0,7,2] [] [] t68165 = true := by
  dsimp only [t68165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107600_ok]
  decide +kernel
def t68164 : CertTree := (.advance 0 2 t107599)
theorem t68164_ok : checkTreeNode 11 72 9 [5,4,0,1,0,3,0,7,6,2] [] [] t68164 = true := by
  dsimp only [t68164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107599_ok]
  decide +kernel
def t68163 : CertTree := (.advance 0 2 t107598)
theorem t68163_ok : checkTreeNode 11 72 9 [5,4,0,1,0,3,7,0,6,2] [] [] t68163 = true := by
  dsimp only [t68163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107598_ok]
  decide +kernel
def t36611 : CertTree := (.branch false t68180 [(1,t68181),(2,t68182),(4,t68183),(6,t68184)])
theorem t36611_ok : checkTreeNode 11 72 8 [6,0,0,1,0,3,0,4,5,2] [] [] t36611 = true := by
  dsimp only [t36611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68180_ok,t68181_ok,t68182_ok,t68183_ok,t68184_ok]
  decide +kernel
def t36610 : CertTree := (.conflictDup 5 7 7 9)
theorem t36610_ok : checkTreeNode 11 72 8 [0,5,0,1,0,3,7,4,6,2] [] [] t36610 = true := by
  decide +kernel
def t36609 : CertTree := (.conflictDup 3 5 8 10)
theorem t36609_ok : checkTreeNode 11 72 8 [0,5,0,1,7,3,0,4,6,2] [] [] t36609 = true := by
  decide +kernel
def t36608 : CertTree := (.conflictDup 2 4 8 10)
theorem t36608_ok : checkTreeNode 11 72 8 [0,5,7,1,0,3,0,4,6,2] [] [] t36608 = true := by
  decide +kernel
def t36607 : CertTree := (.conflictDup 0 2 7 10)
theorem t36607_ok : checkTreeNode 11 72 8 [7,5,0,1,0,3,0,4,6,2] [] [] t36607 = true := by
  decide +kernel
def t36606 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36606_ok : checkTreeNode 11 72 8 [0,5,0,1,0,3,0,4,6,2] [7] [] t36606 = true := by
  decide +kernel
def t36605 : CertTree := (.conflictDup 0 2 7 9)
theorem t36605_ok : checkTreeNode 11 72 8 [6,5,0,1,0,3,0,4,7,2] [] [] t36605 = true := by
  decide +kernel
def t36604 : CertTree := (.conflictDup 0 2 6 8)
theorem t36604_ok : checkTreeNode 11 72 8 [6,5,0,1,0,3,7,4,0,2] [] [] t36604 = true := by
  decide +kernel
def t36603 : CertTree := (.conflictDup 0 2 3 6)
theorem t36603_ok : checkTreeNode 11 72 8 [6,5,0,1,7,3,0,4,0,2] [] [] t36603 = true := by
  decide +kernel
def t36602 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36602_ok : checkTreeNode 11 72 8 [6,5,7,1,0,3,0,4,0,2] [] [] t36602 = true := by
  decide +kernel
def t36601 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36601_ok : checkTreeNode 11 72 8 [6,5,0,1,0,3,0,4,0,2] [7] [] t36601 = true := by
  decide +kernel
def t36600 : CertTree := (.conflictDup 5 7 7 9)
theorem t36600_ok : checkTreeNode 11 72 8 [5,0,0,1,0,3,7,4,6,2] [] [] t36600 = true := by
  decide +kernel
def t36599 : CertTree := (.conflictDup 3 5 8 10)
theorem t36599_ok : checkTreeNode 11 72 8 [5,0,0,1,7,3,0,4,6,2] [] [] t36599 = true := by
  decide +kernel
def t36598 : CertTree := (.conflictDup 2 4 8 10)
theorem t36598_ok : checkTreeNode 11 72 8 [5,0,7,1,0,3,0,4,6,2] [] [] t36598 = true := by
  decide +kernel
def t36597 : CertTree := (.conflictDup 0 2 7 10)
theorem t36597_ok : checkTreeNode 11 72 8 [5,7,0,1,0,3,0,4,6,2] [] [] t36597 = true := by
  decide +kernel
def t36596 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36596_ok : checkTreeNode 11 72 8 [5,0,0,1,0,3,0,4,6,2] [7] [] t36596 = true := by
  decide +kernel
def t36595 : CertTree := (.conflictDup 0 2 7 9)
theorem t36595_ok : checkTreeNode 11 72 8 [5,6,0,1,0,3,0,4,7,2] [] [] t36595 = true := by
  decide +kernel
def t36594 : CertTree := (.conflictDup 0 2 6 8)
theorem t36594_ok : checkTreeNode 11 72 8 [5,6,0,1,0,3,7,4,0,2] [] [] t36594 = true := by
  decide +kernel
def t36593 : CertTree := (.conflictDup 0 2 3 6)
theorem t36593_ok : checkTreeNode 11 72 8 [5,6,0,1,7,3,0,4,0,2] [] [] t36593 = true := by
  decide +kernel
def t36592 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36592_ok : checkTreeNode 11 72 8 [5,6,7,1,0,3,0,4,0,2] [] [] t36592 = true := by
  decide +kernel
def t36591 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36591_ok : checkTreeNode 11 72 8 [5,6,0,1,0,3,0,4,0,2] [7] [] t36591 = true := by
  decide +kernel
def t36590 : CertTree := (.branch false t68175 [(0,t68176),(2,t68177),(4,t68178),(6,t68179)])
theorem t36590_ok : checkTreeNode 11 72 8 [0,4,0,1,0,3,0,6,5,2] [] [] t36590 = true := by
  dsimp only [t36590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68175_ok,t68176_ok,t68177_ok,t68178_ok,t68179_ok]
  decide +kernel
def t36589 : CertTree := (.branch false t68170 [(2,t68171),(4,t68172),(6,t68173),(7,t68174)])
theorem t36589_ok : checkTreeNode 11 72 8 [6,4,0,1,0,3,0,0,5,2] [] [] t36589 = true := by
  dsimp only [t36589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68170_ok,t68171_ok,t68172_ok,t68173_ok,t68174_ok]
  decide +kernel
def t36588 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t36588_ok : checkTreeNode 11 72 8 [0,4,0,1,0,3,7,5,6,2] [] [] t36588 = true := by
  decide +kernel
def t36587 : CertTree := (.conflictDup 3 5 8 10)
theorem t36587_ok : checkTreeNode 11 72 8 [0,4,0,1,7,3,0,5,6,2] [] [] t36587 = true := by
  decide +kernel
def t36586 : CertTree := (.conflictDup 2 4 8 10)
theorem t36586_ok : checkTreeNode 11 72 8 [0,4,7,1,0,3,0,5,6,2] [] [] t36586 = true := by
  decide +kernel
def t36585 : CertTree := (.conflictDup 0 2 7 9)
theorem t36585_ok : checkTreeNode 11 72 8 [7,4,0,1,0,3,0,5,6,2] [] [] t36585 = true := by
  decide +kernel
def t36584 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36584_ok : checkTreeNode 11 72 8 [0,4,0,1,0,3,0,5,6,2] [7] [] t36584 = true := by
  decide +kernel
def t36583 : CertTree := (.branch false t68166 [(2,t68167),(4,t68168),(6,t68169)])
theorem t36583_ok : checkTreeNode 11 72 8 [6,4,0,1,0,3,0,5,7,2] [] [] t36583 = true := by
  dsimp only [t36583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68166_ok,t68167_ok,t68168_ok,t68169_ok]
  decide +kernel
def t36582 : CertTree := (.conflictDup 0 2 5 7)
theorem t36582_ok : checkTreeNode 11 72 8 [6,4,0,1,0,3,7,5,0,2] [] [] t36582 = true := by
  decide +kernel
def t36581 : CertTree := (.conflictDup 0 2 4 6)
theorem t36581_ok : checkTreeNode 11 72 8 [6,4,0,1,7,3,0,5,0,2] [] [] t36581 = true := by
  decide +kernel
def t36580 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36580_ok : checkTreeNode 11 72 8 [6,4,7,1,0,3,0,5,0,2] [] [] t36580 = true := by
  decide +kernel
def t36579 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36579_ok : checkTreeNode 11 72 8 [6,4,0,1,0,3,0,5,0,2] [7] [] t36579 = true := by
  decide +kernel
def t36578 : CertTree := (.advance 5 7 t68165)
theorem t36578_ok : checkTreeNode 11 72 8 [6,4,0,1,0,3,5,0,7,2] [] [] t36578 = true := by
  dsimp only [t36578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68165_ok]
  decide +kernel
def t36577 : CertTree := (.dual 10001 [(278,p 0x54a4a0524e292622414834518820c2),(833,p 0x54a4a0524e29261e39482c418820c2),(278,p 0x1529281a314824418820c2)] [])
theorem t36577_ok : checkTreeNode 11 72 8 [6,4,0,1,0,3,5,7,0,2] [] [] t36577 = true := by
  decide +kernel
def t36576 : CertTree := (.conflictDup 3 5 5 7)
theorem t36576_ok : checkTreeNode 11 72 8 [6,4,0,1,7,3,5,0,0,2] [] [] t36576 = true := by
  decide +kernel
def t36575 : CertTree := (.conflictDup 2 4 5 7)
theorem t36575_ok : checkTreeNode 11 72 8 [6,4,7,1,0,3,5,0,0,2] [] [] t36575 = true := by
  decide +kernel
def t36574 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t36574_ok : checkTreeNode 11 72 8 [6,4,0,1,0,3,5,0,0,2] [7] [] t36574 = true := by
  decide +kernel
def t36573 : CertTree := (.advance 8 10 t68164)
theorem t36573_ok : checkTreeNode 11 72 8 [5,4,0,1,0,3,0,7,6,2] [] [] t36573 = true := by
  dsimp only [t36573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68164_ok]
  decide +kernel
def t36572 : CertTree := (.advance 8 10 t68163)
theorem t36572_ok : checkTreeNode 11 72 8 [5,4,0,1,0,3,7,0,6,2] [] [] t36572 = true := by
  dsimp only [t36572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68163_ok]
  decide +kernel
def t36571 : CertTree := (.conflictDup 3 5 8 10)
theorem t36571_ok : checkTreeNode 11 72 8 [5,4,0,1,7,3,0,0,6,2] [] [] t36571 = true := by
  decide +kernel
def t36570 : CertTree := (.conflictDup 2 4 8 10)
theorem t36570_ok : checkTreeNode 11 72 8 [5,4,7,1,0,3,0,0,6,2] [] [] t36570 = true := by
  decide +kernel
def t36569 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t36569_ok : checkTreeNode 11 72 8 [5,4,0,1,0,3,0,0,6,2] [7] [] t36569 = true := by
  decide +kernel
def t36568 : CertTree := (.conflictDup 0 2 8 10)
theorem t36568_ok : checkTreeNode 11 72 8 [5,4,0,1,0,3,0,6,7,2] [] [] t36568 = true := by
  decide +kernel
def t36567 : CertTree := (.dual 10001 [(278,p 0x54a4a0524e292622414834518820c2),(833,p 0x54a4a0524e29261e39482c418820c2),(278,p 0x1529281a314824418820c2)] [])
theorem t36567_ok : checkTreeNode 11 72 8 [5,4,0,1,0,3,7,6,0,2] [] [] t36567 = true := by
  decide +kernel
def t36566 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t36566_ok : checkTreeNode 11 72 8 [5,4,0,1,7,3,0,6,0,2] [] [] t36566 = true := by
  decide +kernel
def t36565 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36565_ok : checkTreeNode 11 72 8 [5,4,7,1,0,3,0,6,0,2] [] [] t36565 = true := by
  decide +kernel
def t36564 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36564_ok : checkTreeNode 11 72 8 [5,4,0,1,0,3,0,6,0,2] [7] [] t36564 = true := by
  decide +kernel
def t17019 : CertTree := (.conflictDup 5 7 7 9)
theorem t17019_ok : checkTreeNode 11 72 7 [0,0,0,1,0,3,6,4,5,2] [] [] t17019 = true := by
  decide +kernel
def t17018 : CertTree := (.conflictDup 3 5 8 10)
theorem t17018_ok : checkTreeNode 11 72 7 [0,0,0,1,6,3,0,4,5,2] [] [] t17018 = true := by
  decide +kernel
def t17017 : CertTree := (.conflictDup 2 4 8 10)
theorem t17017_ok : checkTreeNode 11 72 7 [0,0,6,1,0,3,0,4,5,2] [] [] t17017 = true := by
  decide +kernel
def t17016 : CertTree := (.dual 10000 [(833,p 0x2a41cc3462904883105),(1667,p 0x2239cc3462904883105),(5000,p 0x3)] [])
theorem t17016_ok : checkTreeNode 11 72 7 [0,6,0,1,0,3,0,4,5,2] [] [] t17016 = true := by
  decide +kernel
def t17015 : CertTree := (.advance 8 10 t36611)
theorem t17015_ok : checkTreeNode 11 72 7 [6,0,0,1,0,3,0,4,5,2] [] [] t17015 = true := by
  dsimp only [t17015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36611_ok]
  decide +kernel
def t17014 : CertTree := (.dual 30 [(1,p 0x54a39888e520d2cb),(2,p 0x54839878c520b249),(2,p 0x3c739868a52071c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t17014_ok : checkTreeNode 11 72 7 [0,0,0,1,0,3,0,4,5,2] [6] [] t17014 = true := by
  decide +kernel
def t17013 : CertTree := (.branch false t36606 [(0,t36607),(2,t36608),(4,t36609),(6,t36610)])
theorem t17013_ok : checkTreeNode 11 72 7 [0,5,0,1,0,3,0,4,6,2] [] [] t17013 = true := by
  dsimp only [t17013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36606_ok,t36607_ok,t36608_ok,t36609_ok,t36610_ok]
  decide +kernel
def t17012 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905883109),(1,p 0x54a4a0524e3c62905883109),(1,p 0x54a4a0524e3c62904883109)] [])
theorem t17012_ok : checkTreeNode 11 72 7 [0,5,0,1,0,3,6,4,0,2] [] [] t17012 = true := by
  decide +kernel
def t17011 : CertTree := (.dual 10 [(1,p 0xa94941520e610728839068a310b),(4,p 0x129483)] [])
theorem t17011_ok : checkTreeNode 11 72 7 [0,5,0,1,6,3,0,4,0,2] [] [] t17011 = true := by
  decide +kernel
def t17010 : CertTree := (.dual 9999 [(833,p 0xa94941524e61e314818a30a5109),(417,p 0x54a4a0990730d18a40c5189),(208,p 0x54a4a088e730d14a40a5189),(625,p 0x29290e7383),(3542,p 0x3)] [])
theorem t17010_ok : checkTreeNode 11 72 7 [0,5,6,1,0,3,0,4,0,2] [] [] t17010 = true := by
  decide +kernel
def t17009 : CertTree := (.branch false t36601 [(2,t36602),(4,t36603),(6,t36604),(8,t36605)])
theorem t17009_ok : checkTreeNode 11 72 7 [6,5,0,1,0,3,0,4,0,2] [] [] t17009 = true := by
  dsimp only [t17009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36601_ok,t36602_ok,t36603_ok,t36604_ok,t36605_ok]
  decide +kernel
def t17008 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t17008_ok : checkTreeNode 11 72 7 [0,5,0,1,0,3,0,4,0,2] [6] [] t17008 = true := by
  decide +kernel
def t17007 : CertTree := (.branch false t36596 [(1,t36597),(2,t36598),(4,t36599),(6,t36600)])
theorem t17007_ok : checkTreeNode 11 72 7 [5,0,0,1,0,3,0,4,6,2] [] [] t17007 = true := by
  dsimp only [t17007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36596_ok,t36597_ok,t36598_ok,t36599_ok,t36600_ok]
  decide +kernel
def t17006 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c4482906922082),(833,p 0xa94940a49c524c3c72905922082),(417,p 0x48a1082)] [])
theorem t17006_ok : checkTreeNode 11 72 7 [5,0,0,1,0,3,6,4,0,2] [] [] t17006 = true := by
  decide +kernel
def t17005 : CertTree := (.dual 10000 [(312,p 0xa94941528e612728939079a3082),(313,p 0xa94941524e610728839069a3082),(938,p 0xa92940739c48a1082),(156,p 0x14948739c48a1082),(781,p 0x52521ce70a1082)] [])
theorem t17005_ok : checkTreeNode 11 72 7 [5,0,0,1,6,3,0,4,0,2] [] [] t17005 = true := by
  decide +kernel
def t17004 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t17004_ok : checkTreeNode 11 72 7 [5,0,6,1,0,3,0,4,0,2] [] [] t17004 = true := by
  decide +kernel
def t17003 : CertTree := (.branch false t36591 [(2,t36592),(4,t36593),(6,t36594),(8,t36595)])
theorem t17003_ok : checkTreeNode 11 72 7 [5,6,0,1,0,3,0,4,0,2] [] [] t17003 = true := by
  dsimp only [t17003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36591_ok,t36592_ok,t36593_ok,t36594_ok,t36595_ok]
  decide +kernel
def t17002 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t17002_ok : checkTreeNode 11 72 7 [5,0,0,1,0,3,0,4,0,2] [6] [] t17002 = true := by
  decide +kernel
def t17001 : CertTree := (.advance 8 10 t36590)
theorem t17001_ok : checkTreeNode 11 72 7 [0,4,0,1,0,3,0,6,5,2] [] [] t17001 = true := by
  dsimp only [t17001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36590_ok]
  decide +kernel
def t17000 : CertTree := (.dual 10000 [(1111,p 0x54a41c520c3c729068a3109),(5556,p 0x3)] [])
theorem t17000_ok : checkTreeNode 11 72 7 [0,4,0,1,0,3,6,0,5,2] [] [] t17000 = true := by
  decide +kernel
def t16999 : CertTree := (.conflictDup 3 5 8 10)
theorem t16999_ok : checkTreeNode 11 72 7 [0,4,0,1,6,3,0,0,5,2] [] [] t16999 = true := by
  decide +kernel
def t16998 : CertTree := (.conflictDup 2 4 8 10)
theorem t16998_ok : checkTreeNode 11 72 7 [0,4,6,1,0,3,0,0,5,2] [] [] t16998 = true := by
  decide +kernel
def t16997 : CertTree := (.advance 8 10 t36589)
theorem t16997_ok : checkTreeNode 11 72 7 [6,4,0,1,0,3,0,0,5,2] [] [] t16997 = true := by
  dsimp only [t16997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36589_ok]
  decide +kernel
def t16996 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16996_ok : checkTreeNode 11 72 7 [0,4,0,1,0,3,0,0,5,2] [6] [] t16996 = true := by
  decide +kernel
def t16995 : CertTree := (.branch false t36584 [(0,t36585),(2,t36586),(4,t36587),(6,t36588)])
theorem t16995_ok : checkTreeNode 11 72 7 [0,4,0,1,0,3,0,5,6,2] [] [] t16995 = true := by
  dsimp only [t16995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36584_ok,t36585_ok,t36586_ok,t36587_ok,t36588_ok]
  decide +kernel
def t16994 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905883109),(1,p 0x54a4a0524e3c62905883109),(1,p 0x54a4a0524e3c62904883109)] [])
theorem t16994_ok : checkTreeNode 11 72 7 [0,4,0,1,0,3,6,5,0,2] [] [] t16994 = true := by
  decide +kernel
def t16993 : CertTree := (.dual 10 [(1,p 0xa94941520e610728839068a310b),(4,p 0x129483)] [])
theorem t16993_ok : checkTreeNode 11 72 7 [0,4,0,1,6,3,0,5,0,2] [] [] t16993 = true := by
  decide +kernel
def t16992 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16992_ok : checkTreeNode 11 72 7 [0,4,6,1,0,3,0,5,0,2] [] [] t16992 = true := by
  decide +kernel
def t16991 : CertTree := (.branch false t36579 [(2,t36580),(4,t36581),(6,t36582),(8,t36583)])
theorem t16991_ok : checkTreeNode 11 72 7 [6,4,0,1,0,3,0,5,0,2] [] [] t16991 = true := by
  dsimp only [t16991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36579_ok,t36580_ok,t36581_ok,t36582_ok,t36583_ok]
  decide +kernel
def t16990 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16990_ok : checkTreeNode 11 72 7 [0,4,0,1,0,3,0,5,0,2] [6] [] t16990 = true := by
  decide +kernel
def t16989 : CertTree := (.conflictDup 5 7 8 10)
theorem t16989_ok : checkTreeNode 11 72 7 [0,4,0,1,0,3,5,0,6,2] [] [] t16989 = true := by
  decide +kernel
def t16988 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905883109),(1,p 0x54a4a0524e3c62905883109),(1,p 0x54a4a0524e3c62904883109)] [])
theorem t16988_ok : checkTreeNode 11 72 7 [0,4,0,1,0,3,5,6,0,2] [] [] t16988 = true := by
  decide +kernel
def t16987 : CertTree := (.dual 30 [(1,p 0x555290714830841468a310b),(2,p 0x2aa9483884185883109),(2,p 0x54a4203863107),(1,p 0x149485),(9,p 0x3)] [])
theorem t16987_ok : checkTreeNode 11 72 7 [0,4,0,1,6,3,5,0,0,2] [] [] t16987 = true := by
  decide +kernel
def t16986 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a30a510b),(2,p 0x555290710830f18a40a5189),(2,p 0x54a42068a5207),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t16986_ok : checkTreeNode 11 72 7 [0,4,6,1,0,3,5,0,0,2] [] [] t16986 = true := by
  decide +kernel
def t16985 : CertTree := (.branch false t36574 [(2,t36575),(4,t36576),(7,t36577),(8,t36578)])
theorem t16985_ok : checkTreeNode 11 72 7 [6,4,0,1,0,3,5,0,0,2] [] [] t16985 = true := by
  dsimp only [t16985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36574_ok,t36575_ok,t36576_ok,t36577_ok,t36578_ok]
  decide +kernel
def t16984 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t16984_ok : checkTreeNode 11 72 7 [0,4,0,1,0,3,5,0,0,2] [6] [] t16984 = true := by
  decide +kernel
def t16983 : CertTree := (.branch false t36569 [(2,t36570),(4,t36571),(6,t36572),(7,t36573)])
theorem t16983_ok : checkTreeNode 11 72 7 [5,4,0,1,0,3,0,0,6,2] [] [] t16983 = true := by
  dsimp only [t16983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36569_ok,t36570_ok,t36571_ok,t36572_ok,t36573_ok]
  decide +kernel
def t16982 : CertTree := (.branch false t36564 [(2,t36565),(4,t36566),(6,t36567),(8,t36568)])
theorem t16982_ok : checkTreeNode 11 72 7 [5,4,0,1,0,3,0,6,0,2] [] [] t16982 = true := by
  dsimp only [t16982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36564_ok,t36565_ok,t36566_ok,t36567_ok,t36568_ok]
  decide +kernel
def t16981 : CertTree := (.conflictDup 0 2 5 7)
theorem t16981_ok : checkTreeNode 11 72 7 [5,4,0,1,0,3,6,0,0,2] [] [] t16981 = true := by
  decide +kernel
def t16980 : CertTree := (.conflictDup 0 2 4 6)
theorem t16980_ok : checkTreeNode 11 72 7 [5,4,0,1,6,3,0,0,0,2] [] [] t16980 = true := by
  decide +kernel
def t16979 : CertTree := (.dual 10000 [(227,p 0x2aaa241cc3c72903146),(909,p 0x1555120e61a3148),(455,p 0x154d120e61a3148),(909,p 0x154cf1ce61a2948),(682,p 0x2a89e39cc)] [])
theorem t16979_ok : checkTreeNode 11 72 7 [5,4,6,1,0,3,0,0,0,2] [] [] t16979 = true := by
  decide +kernel
def t16978 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t16978_ok : checkTreeNode 11 72 7 [5,4,0,1,0,3,0,0,0,2] [6] [] t16978 = true := by
  decide +kernel
def t6008 : CertTree := (.branch false t17014 [(0,t17015),(1,t17016),(2,t17017),(4,t17018),(6,t17019)])
theorem t6008_ok : checkTreeNode 11 72 6 [0,0,0,1,0,3,0,4,5,2] [] [] t6008 = true := by
  dsimp only [t6008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17014_ok,t17015_ok,t17016_ok,t17017_ok,t17018_ok,t17019_ok]
  decide +kernel
def t6007 : CertTree := (.dual 10001 [(159,p 0x15292814938a49878e520f3cf),(952,p 0x15292814938a49878e520d249),(1111,p 0x4a52145),(2857,p 0x3)] [])
theorem t6007_ok : checkTreeNode 11 72 6 [0,0,0,1,0,3,5,4,0,2] [] [] t6007 = true := by
  decide +kernel
def t6006 : CertTree := (.dual 10000 [(588,p 0x1529282a49cc20e510720d2cb),(294,p 0x1529282a41cc1ce50e720b2cb),(491,p 0x15292810738b145),(196,p 0xa4a439ce143),(1764,p 0x4a52143)] [])
theorem t6006_ok : checkTreeNode 11 72 6 [0,0,0,1,5,3,0,4,0,2] [] [] t6006 = true := by
  decide +kernel
def t6005 : CertTree := (.dual 9999 [(833,p 0x1529282a49cc3c629031462c9),(417,p 0x1529282641cc3462903146249),(208,p 0x1529282239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t6005_ok : checkTreeNode 11 72 6 [0,0,5,1,0,3,0,4,0,2] [] [] t6005 = true := by
  decide +kernel
def t6004 : CertTree := (.branch false t17008 [(0,t17009),(2,t17010),(4,t17011),(6,t17012),(8,t17013)])
theorem t6004_ok : checkTreeNode 11 72 6 [0,5,0,1,0,3,0,4,0,2] [] [] t6004 = true := by
  dsimp only [t6004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17008_ok,t17009_ok,t17010_ok,t17011_ok,t17012_ok,t17013_ok]
  decide +kernel
def t6003 : CertTree := (.branch false t17002 [(1,t17003),(2,t17004),(4,t17005),(6,t17006),(8,t17007)])
theorem t6003_ok : checkTreeNode 11 72 6 [5,0,0,1,0,3,0,4,0,2] [] [] t6003 = true := by
  dsimp only [t6003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17002_ok,t17003_ok,t17004_ok,t17005_ok,t17006_ok,t17007_ok]
  decide +kernel
def t6002 : CertTree := (.dual 30 [(1,p 0x2a525054a39888e520d2cb),(2,p 0x2a525054839878c520b249),(2,p 0x2a52503c739868a52071c7),(1,p 0x14948739c294a145),(9,p 0x3)] [])
theorem t6002_ok : checkTreeNode 11 72 6 [0,0,0,1,0,3,0,4,0,2] [5] [] t6002 = true := by
  decide +kernel
def t6001 : CertTree := (.branch false t16996 [(0,t16997),(2,t16998),(4,t16999),(6,t17000),(7,t17001)])
theorem t6001_ok : checkTreeNode 11 72 6 [0,4,0,1,0,3,0,0,5,2] [] [] t6001 = true := by
  dsimp only [t6001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16996_ok,t16997_ok,t16998_ok,t16999_ok,t17000_ok,t17001_ok]
  decide +kernel
def t6000 : CertTree := (.branch false t16990 [(0,t16991),(2,t16992),(4,t16993),(6,t16994),(8,t16995)])
theorem t6000_ok : checkTreeNode 11 72 6 [0,4,0,1,0,3,0,5,0,2] [] [] t6000 = true := by
  dsimp only [t6000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16990_ok,t16991_ok,t16992_ok,t16993_ok,t16994_ok,t16995_ok]
  decide +kernel
def t5999 : CertTree := (.branch false t16984 [(0,t16985),(2,t16986),(4,t16987),(7,t16988),(8,t16989)])
theorem t5999_ok : checkTreeNode 11 72 6 [0,4,0,1,0,3,5,0,0,2] [] [] t5999 = true := by
  dsimp only [t5999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16984_ok,t16985_ok,t16986_ok,t16987_ok,t16988_ok,t16989_ok]
  decide +kernel
def t5998 : CertTree := (.dual 10002 [(370,p 0x1555524e610728839068c310d),(618,p 0x1555520e60e728739058a310b),(308,p 0x2a98e7385),(679,p 0x2a88e7385),(62,p 0xa908405),(617,p 0x9908405),(679,p 0x129485)] [])
theorem t5998_ok : checkTreeNode 11 72 6 [0,4,0,1,5,3,0,0,0,2] [] [] t5998 = true := by
  decide +kernel
def t5997 : CertTree := (.dual 9999 [(833,p 0x1555524e61e314818a30a5109),(417,p 0xaaa990730d18a40c5189),(208,p 0xaaa88e730d14a40a5189),(625,p 0x29290e7383),(3542,p 0x3)] [])
theorem t5997_ok : checkTreeNode 11 72 6 [0,4,5,1,0,3,0,0,0,2] [] [] t5997 = true := by
  decide +kernel
def t5996 : CertTree := (.branch false t16978 [(2,t16979),(4,t16980),(6,t16981),(7,t16982),(8,t16983)])
theorem t5996_ok : checkTreeNode 11 72 6 [5,4,0,1,0,3,0,0,0,2] [] [] t5996 = true := by
  dsimp only [t5996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16978_ok,t16979_ok,t16980_ok,t16981_ok,t16982_ok,t16983_ok]
  decide +kernel
def t5995 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44729068a310b),(2,p 0x2aaaa41cc3c62905883109),(2,p 0x2aa9e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t5995_ok : checkTreeNode 11 72 6 [0,4,0,1,0,3,0,0,0,2] [5] [] t5995 = true := by
  decide +kernel
def t1657 : CertTree := (.branch false t6002 [(0,t6003),(1,t6004),(2,t6005),(4,t6006),(6,t6007),(8,t6008)])
theorem t1657_ok : checkTreeNode 11 72 5 [0,0,0,1,0,3,0,4,0,2] [] [] t1657 = true := by
  dsimp only [t1657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6002_ok,t6003_ok,t6004_ok,t6005_ok,t6006_ok,t6007_ok,t6008_ok]
  decide +kernel
def t1656 : CertTree := (.dual 9999 [(370,p 0x2aa94838a41878e520f349),(741,p 0x2aa94838a41878e520d249),(1111,p 0x4a52143),(1482,p 0x143)] [])
theorem t1656_ok : checkTreeNode 11 72 5 [0,0,0,1,0,3,4,0,0,2] [] [] t1656 = true := by
  decide +kernel
def t1655 : CertTree := (.dual 50 [(2,p 0x2aaaa51cc24e512720d34b),(1,p 0x2aaaa41cc1ce50e720d2cb),(2,p 0x2aaaa39cc1ce50e720b2cb),(3,p 0x2a4210143),(2,p 0x264210143),(3,p 0x4a52143),(17,p 0x3)] [])
theorem t1655_ok : checkTreeNode 11 72 5 [0,0,0,1,4,3,0,0,0,2] [] [] t1655 = true := by
  decide +kernel
def t1654 : CertTree := (.dual 9999 [(833,p 0x2aaaa49cc3c629031462c9),(417,p 0x2aaa641cc3462903146249),(208,p 0x2aaa239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t1654_ok : checkTreeNode 11 72 5 [0,0,4,1,0,3,0,0,0,2] [] [] t1654 = true := by
  decide +kernel
def t1653 : CertTree := (.branch false t5995 [(0,t5996),(2,t5997),(4,t5998),(6,t5999),(7,t6000),(8,t6001)])
theorem t1653_ok : checkTreeNode 11 72 5 [0,4,0,1,0,3,0,0,0,2] [] [] t1653 = true := by
  dsimp only [t1653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5995_ok,t5996_ok,t5997_ok,t5998_ok,t5999_ok,t6000_ok,t6001_ok]
  decide +kernel
end Pure11L72
