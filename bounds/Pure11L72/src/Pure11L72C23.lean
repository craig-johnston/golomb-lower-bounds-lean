import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228149 : CertTree := (.conflictDup 2 5 6 10)
theorem t228149_ok : checkTreeNode 11 72 16 [5,2,15,1,11,8,14,3,6,4] [] [] t228149 = true := by
  decide +kernel
def t228148 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228148_ok : checkTreeNode 11 72 16 [5,2,0,1,11,8,14,3,6,4] [15] [] t228148 = true := by
  decide +kernel
def t225146 : CertTree := (.branch false t228148 [(2,t228149)])
theorem t225146_ok : checkTreeNode 11 72 15 [5,2,0,1,11,8,14,3,6,4] [] [] t225146 = true := by
  dsimp only [t225146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228148_ok,t228149_ok]
  decide +kernel
def t225145 : CertTree := (.dual 5 [(1,p 0x2641cc)] [])
theorem t225145_ok : checkTreeNode 11 72 15 [5,2,14,1,11,8,0,3,6,4] [] [] t225145 = true := by
  decide +kernel
def t225144 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t225144_ok : checkTreeNode 11 72 15 [5,2,0,1,11,8,0,3,6,4] [14] [] t225144 = true := by
  decide +kernel
def t225143 : CertTree := (.conflictDup 2 4 7 10)
theorem t225143_ok : checkTreeNode 11 72 15 [4,2,14,1,8,11,13,3,7,5] [] [] t225143 = true := by
  decide +kernel
def t225142 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225142_ok : checkTreeNode 11 72 15 [4,2,0,1,8,11,13,3,7,5] [14] [] t225142 = true := by
  decide +kernel
def t218635 : CertTree := (.branch false t225144 [(2,t225145),(6,t225146)])
theorem t218635_ok : checkTreeNode 11 72 14 [5,2,0,1,11,8,0,3,6,4] [] [] t218635 = true := by
  dsimp only [t218635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225144_ok,t225145_ok,t225146_ok]
  decide +kernel
def t218634 : CertTree := (.conflictDup 4 6 6 9)
theorem t218634_ok : checkTreeNode 11 72 14 [4,2,0,1,8,13,11,3,7,5] [] [] t218634 = true := by
  decide +kernel
def t218633 : CertTree := (.conflictDup 1 3 7 10)
theorem t218633_ok : checkTreeNode 11 72 14 [4,2,13,1,8,0,11,3,7,5] [] [] t218633 = true := by
  decide +kernel
def t218632 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218632_ok : checkTreeNode 11 72 14 [4,2,0,1,8,0,11,3,7,5] [13] [] t218632 = true := by
  decide +kernel
def t218631 : CertTree := (.branch false t225142 [(2,t225143)])
theorem t218631_ok : checkTreeNode 11 72 14 [4,2,0,1,8,11,13,3,7,5] [] [] t218631 = true := by
  dsimp only [t218631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225142_ok,t225143_ok]
  decide +kernel
def t218630 : CertTree := (.conflictDup 1 3 7 10)
theorem t218630_ok : checkTreeNode 11 72 14 [4,2,13,1,8,11,0,3,7,5] [] [] t218630 = true := by
  decide +kernel
def t218629 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t218629_ok : checkTreeNode 11 72 14 [4,2,0,1,8,11,0,3,7,5] [13] [] t218629 = true := by
  decide +kernel
def t204623 : CertTree := (.advance 7 10 t218635)
theorem t204623_ok : checkTreeNode 11 72 13 [5,2,0,1,11,8,0,3,6,4] [] [] t204623 = true := by
  dsimp only [t204623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218635_ok]
  decide +kernel
def t204622 : CertTree := (.branch false t218632 [(2,t218633),(5,t218634)])
theorem t204622_ok : checkTreeNode 11 72 13 [4,2,0,1,8,0,11,3,7,5] [] [] t204622 = true := by
  dsimp only [t204622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218632_ok,t218633_ok,t218634_ok]
  decide +kernel
def t204621 : CertTree := (.branch false t218629 [(2,t218630),(6,t218631)])
theorem t204621_ok : checkTreeNode 11 72 13 [4,2,0,1,8,11,0,3,7,5] [] [] t204621 = true := by
  dsimp only [t204621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218629_ok,t218630_ok,t218631_ok]
  decide +kernel
def t204620 : CertTree := (.conflictDup 3 6 7 10)
theorem t204620_ok : checkTreeNode 11 72 13 [5,2,0,1,8,12,3,11,6,4] [] [] t204620 = true := by
  decide +kernel
def t204619 : CertTree := (.conflictDup 2 5 7 10)
theorem t204619_ok : checkTreeNode 11 72 13 [5,2,12,1,8,0,3,11,6,4] [] [] t204619 = true := by
  decide +kernel
def t204618 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204618_ok : checkTreeNode 11 72 13 [5,2,0,1,8,0,3,11,6,4] [12] [] t204618 = true := by
  decide +kernel
def t204617 : CertTree := (.conflictDup 4 7 7 10)
theorem t204617_ok : checkTreeNode 11 72 13 [5,2,0,1,8,11,3,12,6,4] [] [] t204617 = true := by
  decide +kernel
def t204616 : CertTree := (.conflictDup 1 3 5 7)
theorem t204616_ok : checkTreeNode 11 72 13 [5,2,12,1,8,11,3,0,6,4] [] [] t204616 = true := by
  decide +kernel
def t204615 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204615_ok : checkTreeNode 11 72 13 [5,2,0,1,8,11,3,0,6,4] [12] [] t204615 = true := by
  decide +kernel
def t179325 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(1666,p 0x162948)] [])
theorem t179325_ok : checkTreeNode 11 72 12 [5,2,0,1,0,8,11,3,6,4] [] [] t179325 = true := by
  decide +kernel
def t179324 : CertTree := (.advance 3 5 t204623)
theorem t179324_ok : checkTreeNode 11 72 12 [5,2,0,1,11,8,0,3,6,4] [] [] t179324 = true := by
  dsimp only [t179324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204623_ok]
  decide +kernel
def t179323 : CertTree := (.conflictDup 1 3 7 10)
theorem t179323_ok : checkTreeNode 11 72 12 [5,2,11,1,0,8,0,3,6,4] [] [] t179323 = true := by
  decide +kernel
def t179322 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t179322_ok : checkTreeNode 11 72 12 [5,2,0,1,0,8,0,3,6,4] [11] [] t179322 = true := by
  decide +kernel
def t179321 : CertTree := (.advance 8 10 t204622)
theorem t179321_ok : checkTreeNode 11 72 12 [4,2,0,1,8,0,11,3,7,5] [] [] t179321 = true := by
  dsimp only [t179321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204622_ok]
  decide +kernel
def t179320 : CertTree := (.advance 8 10 t204621)
theorem t179320_ok : checkTreeNode 11 72 12 [4,2,0,1,8,11,0,3,7,5] [] [] t179320 = true := by
  dsimp only [t179320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204621_ok]
  decide +kernel
def t179319 : CertTree := (.conflictDup 2 4 8 10)
theorem t179319_ok : checkTreeNode 11 72 12 [4,2,11,1,8,0,0,3,7,5] [] [] t179319 = true := by
  decide +kernel
def t179318 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t179318_ok : checkTreeNode 11 72 12 [4,2,0,1,8,0,0,3,7,5] [11] [] t179318 = true := by
  decide +kernel
def t179317 : CertTree := (.dual 9999 [(1111,p 0x2c518828c2)] [])
theorem t179317_ok : checkTreeNode 11 72 12 [4,2,0,1,7,11,10,3,9,5] [] [] t179317 = true := by
  decide +kernel
def t179316 : CertTree := (.conflictDup 1 4 8 10)
theorem t179316_ok : checkTreeNode 11 72 12 [4,2,11,1,7,0,10,3,9,5] [] [] t179316 = true := by
  decide +kernel
def t179315 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179315_ok : checkTreeNode 11 72 12 [4,2,0,1,7,0,10,3,9,5] [11] [] t179315 = true := by
  decide +kernel
def t179314 : CertTree := (.branch false t204618 [(2,t204619),(5,t204620)])
theorem t179314_ok : checkTreeNode 11 72 12 [5,2,0,1,8,0,3,11,6,4] [] [] t179314 = true := by
  dsimp only [t179314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204618_ok,t204619_ok,t204620_ok]
  decide +kernel
def t179313 : CertTree := (.branch false t204615 [(2,t204616),(7,t204617)])
theorem t179313_ok : checkTreeNode 11 72 12 [5,2,0,1,8,11,3,0,6,4] [] [] t179313 = true := by
  dsimp only [t179313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204615_ok,t204616_ok,t204617_ok]
  decide +kernel
def t179312 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t179312_ok : checkTreeNode 11 72 12 [5,2,11,1,8,0,3,0,6,4] [] [] t179312 = true := by
  decide +kernel
def t179311 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179311_ok : checkTreeNode 11 72 12 [5,2,0,1,8,0,3,0,6,4] [11] [] t179311 = true := by
  decide +kernel
def t145497 : CertTree := (.branch false t179322 [(2,t179323),(4,t179324),(6,t179325)])
theorem t145497_ok : checkTreeNode 11 72 11 [5,2,0,1,0,8,0,3,6,4] [] [] t145497 = true := by
  dsimp only [t145497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179322_ok,t179323_ok,t179324_ok,t179325_ok]
  decide +kernel
def t145496 : CertTree := (.branch false t179318 [(2,t179319),(5,t179320),(6,t179321)])
theorem t145496_ok : checkTreeNode 11 72 11 [4,2,0,1,8,0,0,3,7,5] [] [] t145496 = true := by
  dsimp only [t145496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179318_ok,t179319_ok,t179320_ok,t179321_ok]
  decide +kernel
def t145495 : CertTree := (.branch false t179315 [(2,t179316),(5,t179317)])
theorem t145495_ok : checkTreeNode 11 72 11 [4,2,0,1,7,0,10,3,9,5] [] [] t145495 = true := by
  dsimp only [t145495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179315_ok,t179316_ok,t179317_ok]
  decide +kernel
def t145494 : CertTree := (.conflictDup 4 6 7 10)
theorem t145494_ok : checkTreeNode 11 72 11 [4,2,0,1,7,10,0,3,9,5] [] [] t145494 = true := by
  decide +kernel
def t145493 : CertTree := (.conflictDup 0 4 7 10)
theorem t145493_ok : checkTreeNode 11 72 11 [4,2,10,1,7,0,0,3,9,5] [] [] t145493 = true := by
  decide +kernel
def t145492 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t145492_ok : checkTreeNode 11 72 11 [4,2,0,1,7,0,0,3,9,5] [10] [] t145492 = true := by
  decide +kernel
def t145491 : CertTree := (.branch false t179311 [(2,t179312),(5,t179313),(7,t179314)])
theorem t145491_ok : checkTreeNode 11 72 11 [5,2,0,1,8,0,3,0,6,4] [] [] t145491 = true := by
  dsimp only [t145491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179311_ok,t179312_ok,t179313_ok,t179314_ok]
  decide +kernel
def t106343 : CertTree := (.conflictDup 5 7 7 10)
theorem t106343_ok : checkTreeNode 11 72 10 [6,2,0,1,0,5,9,3,7,4] [] [] t106343 = true := by
  decide +kernel
def t106342 : CertTree := (.conflictDup 4 6 7 10)
theorem t106342_ok : checkTreeNode 11 72 10 [6,2,0,1,9,5,0,3,7,4] [] [] t106342 = true := by
  decide +kernel
def t106341 : CertTree := (.conflictDup 1 3 8 10)
theorem t106341_ok : checkTreeNode 11 72 10 [6,2,9,1,0,5,0,3,7,4] [] [] t106341 = true := by
  decide +kernel
def t106340 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106340_ok : checkTreeNode 11 72 10 [6,2,0,1,0,5,0,3,7,4] [9] [] t106340 = true := by
  decide +kernel
def t106339 : CertTree := (.advance 8 10 t145497)
theorem t106339_ok : checkTreeNode 11 72 10 [5,2,0,1,0,8,0,3,6,4] [] [] t106339 = true := by
  dsimp only [t106339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145497_ok]
  decide +kernel
def t106338 : CertTree := (.conflictDup 6 8 8 10)
theorem t106338_ok : checkTreeNode 11 72 10 [5,2,0,1,0,6,9,3,8,4] [] [] t106338 = true := by
  decide +kernel
def t106337 : CertTree := (.conflictDup 4 6 7 10)
theorem t106337_ok : checkTreeNode 11 72 10 [5,2,0,1,9,6,0,3,8,4] [] [] t106337 = true := by
  decide +kernel
def t106336 : CertTree := (.conflictDup 1 4 8 10)
theorem t106336_ok : checkTreeNode 11 72 10 [5,2,9,1,0,6,0,3,8,4] [] [] t106336 = true := by
  decide +kernel
def t106335 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106335_ok : checkTreeNode 11 72 10 [5,2,0,1,0,6,0,3,8,4] [9] [] t106335 = true := by
  decide +kernel
def t106334 : CertTree := (.conflictDup 6 8 8 10)
theorem t106334_ok : checkTreeNode 11 72 10 [4,2,0,1,0,8,9,3,7,5] [] [] t106334 = true := by
  decide +kernel
def t106333 : CertTree := (.conflictDup 3 5 7 9)
theorem t106333_ok : checkTreeNode 11 72 10 [4,2,0,1,9,8,0,3,7,5] [] [] t106333 = true := by
  decide +kernel
def t106332 : CertTree := (.conflictDup 1 4 8 10)
theorem t106332_ok : checkTreeNode 11 72 10 [4,2,9,1,0,8,0,3,7,5] [] [] t106332 = true := by
  decide +kernel
def t106331 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106331_ok : checkTreeNode 11 72 10 [4,2,0,1,0,8,0,3,7,5] [9] [] t106331 = true := by
  decide +kernel
def t106330 : CertTree := (.advance 7 9 t145496)
theorem t106330_ok : checkTreeNode 11 72 10 [4,2,0,1,8,0,0,3,7,5] [] [] t106330 = true := by
  dsimp only [t106330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145496_ok]
  decide +kernel
def t106329 : CertTree := (.conflictDup 5 7 7 10)
theorem t106329_ok : checkTreeNode 11 72 10 [4,2,0,1,0,7,9,3,8,5] [] [] t106329 = true := by
  decide +kernel
def t106328 : CertTree := (.conflictDup 4 6 7 10)
theorem t106328_ok : checkTreeNode 11 72 10 [4,2,0,1,9,7,0,3,8,5] [] [] t106328 = true := by
  decide +kernel
def t106327 : CertTree := (.conflictDup 0 4 7 10)
theorem t106327_ok : checkTreeNode 11 72 10 [4,2,9,1,0,7,0,3,8,5] [] [] t106327 = true := by
  decide +kernel
def t106326 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106326_ok : checkTreeNode 11 72 10 [4,2,0,1,0,7,0,3,8,5] [9] [] t106326 = true := by
  decide +kernel
def t106325 : CertTree := (.branch false t145492 [(2,t145493),(5,t145494),(6,t145495)])
theorem t106325_ok : checkTreeNode 11 72 10 [4,2,0,1,7,0,0,3,9,5] [] [] t106325 = true := by
  dsimp only [t106325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145492_ok,t145493_ok,t145494_ok,t145495_ok]
  decide +kernel
def t106324 : CertTree := (.dual 17 [(1,p 0x54a4a0524e44831441882c518828c2),(1,p 0x54a4a0524e44831439882c518820c2)] [])
theorem t106324_ok : checkTreeNode 11 72 10 [4,2,0,1,7,0,9,3,0,5] [] [] t106324 = true := by
  decide +kernel
def t106323 : CertTree := (.dual 10000 [(455,p 0x54a4a0a92730839441c834618830c2),(454,p 0x54a4a0a92730839441c834518828c2)] [])
theorem t106323_ok : checkTreeNode 11 72 10 [4,2,0,1,7,9,0,3,0,5] [] [] t106323 = true := by
  decide +kernel
def t106322 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t106322_ok : checkTreeNode 11 72 10 [4,2,9,1,7,0,0,3,0,5] [] [] t106322 = true := by
  decide +kernel
def t106321 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t106321_ok : checkTreeNode 11 72 10 [4,2,0,1,7,0,0,3,0,5] [9] [] t106321 = true := by
  decide +kernel
def t106320 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106320_ok : checkTreeNode 11 72 10 [5,2,0,1,0,9,3,8,6,4] [] [] t106320 = true := by
  decide +kernel
def t106319 : CertTree := (.conflictDup 3 5 8 10)
theorem t106319_ok : checkTreeNode 11 72 10 [5,2,0,1,9,0,3,8,6,4] [] [] t106319 = true := by
  decide +kernel
def t106318 : CertTree := (.conflictDup 2 4 8 10)
theorem t106318_ok : checkTreeNode 11 72 10 [5,2,9,1,0,0,3,8,6,4] [] [] t106318 = true := by
  decide +kernel
def t106317 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106317_ok : checkTreeNode 11 72 10 [5,2,0,1,0,0,3,8,6,4] [9] [] t106317 = true := by
  decide +kernel
def t106316 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106316_ok : checkTreeNode 11 72 10 [5,2,0,1,0,8,3,9,6,4] [] [] t106316 = true := by
  decide +kernel
def t106315 : CertTree := (.conflictDup 3 5 8 10)
theorem t106315_ok : checkTreeNode 11 72 10 [5,2,0,1,9,8,3,0,6,4] [] [] t106315 = true := by
  decide +kernel
def t106314 : CertTree := (.conflictDup 2 4 8 10)
theorem t106314_ok : checkTreeNode 11 72 10 [5,2,9,1,0,8,3,0,6,4] [] [] t106314 = true := by
  decide +kernel
def t106313 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106313_ok : checkTreeNode 11 72 10 [5,2,0,1,0,8,3,0,6,4] [9] [] t106313 = true := by
  decide +kernel
def t106312 : CertTree := (.advance 8 10 t145491)
theorem t106312_ok : checkTreeNode 11 72 10 [5,2,0,1,8,0,3,0,6,4] [] [] t106312 = true := by
  dsimp only [t106312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145491_ok]
  decide +kernel
def t67076 : CertTree := (.branch false t106340 [(2,t106341),(4,t106342),(6,t106343)])
theorem t67076_ok : checkTreeNode 11 72 9 [6,2,0,1,0,5,0,3,7,4] [] [] t67076 = true := by
  dsimp only [t67076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106340_ok,t106341_ok,t106342_ok,t106343_ok]
  decide +kernel
def t67075 : CertTree := (.dual 2 [(1,p 0xd2c529020c6),(1,p 0x318c)] [])
theorem t67075_ok : checkTreeNode 11 72 9 [5,2,0,1,0,0,8,3,6,4] [] [] t67075 = true := by
  decide +kernel
def t67074 : CertTree := (.advance 7 9 t106339)
theorem t67074_ok : checkTreeNode 11 72 9 [5,2,0,1,0,8,0,3,6,4] [] [] t67074 = true := by
  dsimp only [t67074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106339_ok]
  decide +kernel
def t67073 : CertTree := (.conflictDup 3 5 7 9)
theorem t67073_ok : checkTreeNode 11 72 9 [5,2,0,1,8,0,0,3,6,4] [] [] t67073 = true := by
  decide +kernel
def t67072 : CertTree := (.conflictDup 1 3 8 10)
theorem t67072_ok : checkTreeNode 11 72 9 [5,2,8,1,0,0,0,3,6,4] [] [] t67072 = true := by
  decide +kernel
def t67071 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t67071_ok : checkTreeNode 11 72 9 [5,2,0,1,0,0,0,3,6,4] [8] [] t67071 = true := by
  decide +kernel
def t67070 : CertTree := (.branch false t106335 [(2,t106336),(4,t106337),(6,t106338)])
theorem t67070_ok : checkTreeNode 11 72 9 [5,2,0,1,0,6,0,3,8,4] [] [] t67070 = true := by
  dsimp only [t67070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106335_ok,t106336_ok,t106337_ok,t106338_ok]
  decide +kernel
def t67069 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67069_ok : checkTreeNode 11 72 9 [5,2,0,1,0,6,8,3,0,4] [] [] t67069 = true := by
  decide +kernel
def t67068 : CertTree := (.dual 4999 [(147,p 0x54a4a0a94730839441c834618830c2),(147,p 0x54a4a0a92730839441c834618830c2),(147,p 0x54a4a0a92730839441c834518828c2),(1765,p 0x4a52)] [])
theorem t67068_ok : checkTreeNode 11 72 9 [5,2,0,1,8,6,0,3,0,4] [] [] t67068 = true := by
  decide +kernel
def t67067 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t67067_ok : checkTreeNode 11 72 9 [5,2,8,1,0,6,0,3,0,4] [] [] t67067 = true := by
  decide +kernel
def t67066 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67066_ok : checkTreeNode 11 72 9 [5,2,0,1,0,6,0,3,0,4] [8] [] t67066 = true := by
  decide +kernel
def t67065 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x6962948)] [])
theorem t67065_ok : checkTreeNode 11 72 9 [4,2,0,1,0,0,8,3,7,5] [] [] t67065 = true := by
  decide +kernel
def t67064 : CertTree := (.branch false t106331 [(2,t106332),(4,t106333),(6,t106334)])
theorem t67064_ok : checkTreeNode 11 72 9 [4,2,0,1,0,8,0,3,7,5] [] [] t67064 = true := by
  dsimp only [t67064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106331_ok,t106332_ok,t106333_ok,t106334_ok]
  decide +kernel
def t67063 : CertTree := (.advance 3 5 t106330)
theorem t67063_ok : checkTreeNode 11 72 9 [4,2,0,1,8,0,0,3,7,5] [] [] t67063 = true := by
  dsimp only [t67063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106330_ok]
  decide +kernel
def t67062 : CertTree := (.conflictDup 0 4 7 10)
theorem t67062_ok : checkTreeNode 11 72 9 [4,2,8,1,0,0,0,3,7,5] [] [] t67062 = true := by
  decide +kernel
def t67061 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t67061_ok : checkTreeNode 11 72 9 [4,2,0,1,0,0,0,3,7,5] [8] [] t67061 = true := by
  decide +kernel
def t67060 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x6962948)] [])
theorem t67060_ok : checkTreeNode 11 72 9 [4,2,0,1,0,0,7,3,8,5] [] [] t67060 = true := by
  decide +kernel
def t67059 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67059_ok : checkTreeNode 11 72 9 [4,2,0,1,0,8,7,3,0,5] [] [] t67059 = true := by
  decide +kernel
def t67058 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t67058_ok : checkTreeNode 11 72 9 [4,2,0,1,8,0,7,3,0,5] [] [] t67058 = true := by
  decide +kernel
def t67057 : CertTree := (.conflictDup 1 3 6 8)
theorem t67057_ok : checkTreeNode 11 72 9 [4,2,8,1,0,0,7,3,0,5] [] [] t67057 = true := by
  decide +kernel
def t67056 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t67056_ok : checkTreeNode 11 72 9 [4,2,0,1,0,0,7,3,0,5] [8] [] t67056 = true := by
  decide +kernel
def t67055 : CertTree := (.branch false t106326 [(2,t106327),(4,t106328),(6,t106329)])
theorem t67055_ok : checkTreeNode 11 72 9 [4,2,0,1,0,7,0,3,8,5] [] [] t67055 = true := by
  dsimp only [t67055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106326_ok,t106327_ok,t106328_ok,t106329_ok]
  decide +kernel
def t67054 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67054_ok : checkTreeNode 11 72 9 [4,2,0,1,0,7,8,3,0,5] [] [] t67054 = true := by
  decide +kernel
def t67053 : CertTree := (.dual 4999 [(147,p 0x54a4a0a94730839441c834618830c2),(147,p 0x54a4a0a92730839441c834618830c2),(147,p 0x54a4a0a92730839441c834518828c2),(1765,p 0x4a52)] [])
theorem t67053_ok : checkTreeNode 11 72 9 [4,2,0,1,8,7,0,3,0,5] [] [] t67053 = true := by
  decide +kernel
def t67052 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t67052_ok : checkTreeNode 11 72 9 [4,2,8,1,0,7,0,3,0,5] [] [] t67052 = true := by
  decide +kernel
def t67051 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67051_ok : checkTreeNode 11 72 9 [4,2,0,1,0,7,0,3,0,5] [8] [] t67051 = true := by
  decide +kernel
def t67050 : CertTree := (.branch false t106321 [(2,t106322),(5,t106323),(6,t106324),(8,t106325)])
theorem t67050_ok : checkTreeNode 11 72 9 [4,2,0,1,7,0,0,3,0,5] [] [] t67050 = true := by
  dsimp only [t67050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106321_ok,t106322_ok,t106323_ok,t106324_ok,t106325_ok]
  decide +kernel
def t67049 : CertTree := (.branch false t106317 [(2,t106318),(4,t106319),(5,t106320)])
theorem t67049_ok : checkTreeNode 11 72 9 [5,2,0,1,0,0,3,8,6,4] [] [] t67049 = true := by
  dsimp only [t67049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106317_ok,t106318_ok,t106319_ok,t106320_ok]
  decide +kernel
def t67048 : CertTree := (.branch false t106313 [(2,t106314),(4,t106315),(7,t106316)])
theorem t67048_ok : checkTreeNode 11 72 9 [5,2,0,1,0,8,3,0,6,4] [] [] t67048 = true := by
  dsimp only [t67048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106313_ok,t106314_ok,t106315_ok,t106316_ok]
  decide +kernel
def t67047 : CertTree := (.advance 3 5 t106312)
theorem t67047_ok : checkTreeNode 11 72 9 [5,2,0,1,8,0,3,0,6,4] [] [] t67047 = true := by
  dsimp only [t67047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106312_ok]
  decide +kernel
def t67046 : CertTree := (.conflictDup 1 3 8 10)
theorem t67046_ok : checkTreeNode 11 72 9 [5,2,8,1,0,0,3,0,6,4] [] [] t67046 = true := by
  decide +kernel
def t67045 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t67045_ok : checkTreeNode 11 72 9 [5,2,0,1,0,0,3,0,6,4] [8] [] t67045 = true := by
  decide +kernel
def t35574 : CertTree := (.advance 0 2 t67076)
theorem t35574_ok : checkTreeNode 11 72 8 [6,2,0,1,0,5,0,3,7,4] [] [] t35574 = true := by
  dsimp only [t35574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67076_ok]
  decide +kernel
def t35573 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35573_ok : checkTreeNode 11 72 8 [6,2,0,1,0,5,7,3,0,4] [] [] t35573 = true := by
  decide +kernel
def t35572 : CertTree := (.conflictDup 0 2 3 5)
theorem t35572_ok : checkTreeNode 11 72 8 [6,2,0,1,7,5,0,3,0,4] [] [] t35572 = true := by
  decide +kernel
def t35571 : CertTree := (.conflictDup 0 2 2 4)
theorem t35571_ok : checkTreeNode 11 72 8 [6,2,7,1,0,5,0,3,0,4] [] [] t35571 = true := by
  decide +kernel
def t35570 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35570_ok : checkTreeNode 11 72 8 [6,2,0,1,0,5,0,3,0,4] [7] [] t35570 = true := by
  decide +kernel
def t35569 : CertTree := (.branch false t67071 [(2,t67072),(4,t67073),(5,t67074),(6,t67075)])
theorem t35569_ok : checkTreeNode 11 72 8 [5,2,0,1,0,0,0,3,6,4] [] [] t35569 = true := by
  dsimp only [t35569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67071_ok,t67072_ok,t67073_ok,t67074_ok,t67075_ok]
  decide +kernel
def t35568 : CertTree := (.branch false t67066 [(2,t67067),(4,t67068),(6,t67069),(8,t67070)])
theorem t35568_ok : checkTreeNode 11 72 8 [5,2,0,1,0,6,0,3,0,4] [] [] t35568 = true := by
  dsimp only [t35568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67066_ok,t67067_ok,t67068_ok,t67069_ok,t67070_ok]
  decide +kernel
def t35567 : CertTree := (.branch false t67061 [(2,t67062),(4,t67063),(5,t67064),(6,t67065)])
theorem t35567_ok : checkTreeNode 11 72 8 [4,2,0,1,0,0,0,3,7,5] [] [] t35567 = true := by
  dsimp only [t35567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67061_ok,t67062_ok,t67063_ok,t67064_ok,t67065_ok]
  decide +kernel
def t35566 : CertTree := (.branch false t67056 [(2,t67057),(4,t67058),(5,t67059),(8,t67060)])
theorem t35566_ok : checkTreeNode 11 72 8 [4,2,0,1,0,0,7,3,0,5] [] [] t35566 = true := by
  dsimp only [t35566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67056_ok,t67057_ok,t67058_ok,t67059_ok,t67060_ok]
  decide +kernel
def t35565 : CertTree := (.branch false t67051 [(2,t67052),(4,t67053),(6,t67054),(8,t67055)])
theorem t35565_ok : checkTreeNode 11 72 8 [4,2,0,1,0,7,0,3,0,5] [] [] t35565 = true := by
  dsimp only [t35565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67051_ok,t67052_ok,t67053_ok,t67054_ok,t67055_ok]
  decide +kernel
def t35564 : CertTree := (.advance 3 5 t67050)
theorem t35564_ok : checkTreeNode 11 72 8 [4,2,0,1,7,0,0,3,0,5] [] [] t35564 = true := by
  dsimp only [t35564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67050_ok]
  decide +kernel
def t35563 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t35563_ok : checkTreeNode 11 72 8 [4,2,7,1,0,0,0,3,0,5] [] [] t35563 = true := by
  decide +kernel
def t35562 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t35562_ok : checkTreeNode 11 72 8 [4,2,0,1,0,0,0,3,0,5] [7] [] t35562 = true := by
  decide +kernel
def t35561 : CertTree := (.branch false t67045 [(2,t67046),(4,t67047),(5,t67048),(7,t67049)])
theorem t35561_ok : checkTreeNode 11 72 8 [5,2,0,1,0,0,3,0,6,4] [] [] t35561 = true := by
  dsimp only [t35561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67045_ok,t67046_ok,t67047_ok,t67048_ok,t67049_ok]
  decide +kernel
def t16033 : CertTree := (.dual 4 [(1,p 0x2241cc3462904883105)] [])
theorem t16033_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,0,3,6,4] [] [] t16033 = true := by
  decide +kernel
def t16032 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c44729068a310b),(1053,p 0x54a4a0524e3c62905883109),(789,p 0x29290a5285),(2895,p 0x3)] [])
theorem t16032_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,6,3,0,4] [] [] t16032 = true := by
  decide +kernel
def t16031 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t16031_ok : checkTreeNode 11 72 7 [0,2,0,1,6,5,0,3,0,4] [] [] t16031 = true := by
  decide +kernel
def t16030 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16030_ok : checkTreeNode 11 72 7 [0,2,6,1,0,5,0,3,0,4] [] [] t16030 = true := by
  decide +kernel
def t16029 : CertTree := (.branch false t35570 [(2,t35571),(4,t35572),(6,t35573),(8,t35574)])
theorem t16029_ok : checkTreeNode 11 72 7 [6,2,0,1,0,5,0,3,0,4] [] [] t16029 = true := by
  dsimp only [t16029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35570_ok,t35571_ok,t35572_ok,t35573_ok,t35574_ok]
  decide +kernel
def t16028 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16028_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,0,3,0,4] [6] [] t16028 = true := by
  decide +kernel
def t16027 : CertTree := (.advance 0 2 t35569)
theorem t16027_ok : checkTreeNode 11 72 7 [5,2,0,1,0,0,0,3,6,4] [] [] t16027 = true := by
  dsimp only [t16027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35569_ok]
  decide +kernel
def t16026 : CertTree := (.dual 10004 [(278,p 0xa94940a49caa241482c518828c2),(278,p 0xa94940a49c9a241482c518828c2),(833,p 0xa94940a49c89a314824418820c2),(278,p 0x152528162948)] [])
theorem t16026_ok : checkTreeNode 11 72 7 [5,2,0,1,0,0,6,3,0,4] [] [] t16026 = true := by
  decide +kernel
def t16025 : CertTree := (.advance 0 2 t35568)
theorem t16025_ok : checkTreeNode 11 72 7 [5,2,0,1,0,6,0,3,0,4] [] [] t16025 = true := by
  dsimp only [t16025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35568_ok]
  decide +kernel
def t16024 : CertTree := (.conflictDup 0 2 3 5)
theorem t16024_ok : checkTreeNode 11 72 7 [5,2,0,1,6,0,0,3,0,4] [] [] t16024 = true := by
  decide +kernel
def t16023 : CertTree := (.conflictDup 0 2 2 4)
theorem t16023_ok : checkTreeNode 11 72 7 [5,2,6,1,0,0,0,3,0,4] [] [] t16023 = true := by
  decide +kernel
def t16022 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t16022_ok : checkTreeNode 11 72 7 [5,2,0,1,0,0,0,3,0,4] [6] [] t16022 = true := by
  decide +kernel
def t16021 : CertTree := (.branch false t35562 [(2,t35563),(4,t35564),(5,t35565),(6,t35566),(8,t35567)])
theorem t16021_ok : checkTreeNode 11 72 7 [4,2,0,1,0,0,0,3,0,5] [] [] t16021 = true := by
  dsimp only [t16021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35562_ok,t35563_ok,t35564_ok,t35565_ok,t35566_ok,t35567_ok]
  decide +kernel
def t16020 : CertTree := (.advance 0 2 t35561)
theorem t16020_ok : checkTreeNode 11 72 7 [5,2,0,1,0,0,3,0,6,4] [] [] t16020 = true := by
  dsimp only [t16020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35561_ok]
  decide +kernel
def t16019 : CertTree := (.dual 9999 [(667,p 0xa94940a49c99e39482c518820c2),(666,p 0xa94940a49c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t16019_ok : checkTreeNode 11 72 7 [5,2,0,1,0,0,3,6,0,4] [] [] t16019 = true := by
  decide +kernel
def t16018 : CertTree := (.dual 20 [(1,p 0xaaa520e25061e39482c418820c2),(1,p 0xaaa4a0e21061e39482c418820c2),(1,p 0xaaa4a0e21061e394824418820c2),(3,p 0x4a52)] [])
theorem t16018_ok : checkTreeNode 11 72 7 [5,2,0,1,0,6,3,0,0,4] [] [] t16018 = true := by
  decide +kernel
def t16017 : CertTree := (.conflictDup 0 2 3 5)
theorem t16017_ok : checkTreeNode 11 72 7 [5,2,0,1,6,0,3,0,0,4] [] [] t16017 = true := by
  decide +kernel
def t16016 : CertTree := (.conflictDup 0 2 2 4)
theorem t16016_ok : checkTreeNode 11 72 7 [5,2,6,1,0,0,3,0,0,4] [] [] t16016 = true := by
  decide +kernel
def t16015 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t16015_ok : checkTreeNode 11 72 7 [5,2,0,1,0,0,3,0,0,4] [6] [] t16015 = true := by
  decide +kernel
def t5530 : CertTree := (.dual 10002 [(1667,p 0x5513462904883109),(1666,p 0x1a58a5205)] [])
theorem t5530_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,0,3,5,4] [] [] t5530 = true := by
  decide +kernel
def t5529 : CertTree := (.dual 9999 [(385,p 0x15292814939544729058a3109),(384,p 0x15292814939144729058a3109),(769,p 0x1529281493913452904883107),(770,p 0xa5285),(1538,p 0x5)] [])
theorem t5529_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,5,3,0,4] [] [] t5529 = true := by
  decide +kernel
def t5528 : CertTree := (.branch false t16028 [(0,t16029),(2,t16030),(4,t16031),(6,t16032),(8,t16033)])
theorem t5528_ok : checkTreeNode 11 72 6 [0,2,0,1,0,5,0,3,0,4] [] [] t5528 = true := by
  dsimp only [t5528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16028_ok,t16029_ok,t16030_ok,t16031_ok,t16032_ok,t16033_ok]
  decide +kernel
def t5527 : CertTree := (.dual 10002 [(426,p 0x1529282a990628831068c310b),(212,p 0x1529282a990628831058a310b),(426,p 0x1529282a88e628631058a3109),(213,p 0x1525280c6305),(2340,p 0x129485)] [])
theorem t5527_ok : checkTreeNode 11 72 6 [0,2,0,1,5,0,0,3,0,4] [] [] t5527 = true := by
  decide +kernel
def t5526 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t5526_ok : checkTreeNode 11 72 6 [0,2,5,1,0,0,0,3,0,4] [] [] t5526 = true := by
  decide +kernel
def t5525 : CertTree := (.branch false t16022 [(2,t16023),(4,t16024),(5,t16025),(6,t16026),(8,t16027)])
theorem t5525_ok : checkTreeNode 11 72 6 [5,2,0,1,0,0,0,3,0,4] [] [] t5525 = true := by
  dsimp only [t5525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16022_ok,t16023_ok,t16024_ok,t16025_ok,t16026_ok,t16027_ok]
  decide +kernel
def t5524 : CertTree := (.dual 30 [(1,p 0x2a525055544729068a310b),(2,p 0x2a52505513c62905883109),(2,p 0x2a52503cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t5524_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,0,3,0,4] [5] [] t5524 = true := by
  decide +kernel
def t5523 : CertTree := (.advance 0 2 t16021)
theorem t5523_ok : checkTreeNode 11 72 6 [4,2,0,1,0,0,0,3,0,5] [] [] t5523 = true := by
  dsimp only [t5523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16021_ok]
  decide +kernel
def t5522 : CertTree := (.dual 10002 [(1667,p 0x2a529229482689a314824418820c2),(1666,p 0x1529491e6962948),(1667,p 0x5294)] [])
theorem t5522_ok : checkTreeNode 11 72 6 [4,2,0,1,0,0,0,3,5,0] [] [] t5522 = true := by
  decide +kernel
def t5521 : CertTree := (.dual 10002 [(714,p 0x2aa94940a49c9a239482c518820c2),(715,p 0x2aa94940a49c89e294824418820c2),(714,p 0x5494a4294a)] [])
theorem t5521_ok : checkTreeNode 11 72 6 [4,2,0,1,0,0,5,3,0,0] [] [] t5521 = true := by
  decide +kernel
def t5520 : CertTree := (.dual 10000 [(227,p 0x2aa94941528e622414834618830c2),(455,p 0x2aa94941528e622394834518828c2),(454,p 0x2aa94941320e61a314824418820c2),(2273,p 0x2a4a52),(2955,p 0x5294)] [])
theorem t5520_ok : checkTreeNode 11 72 6 [4,2,0,1,0,5,0,3,0,0] [] [] t5520 = true := by
  decide +kernel
def t5519 : CertTree := (.conflictDup 0 2 3 5)
theorem t5519_ok : checkTreeNode 11 72 6 [4,2,0,1,5,0,0,3,0,0] [] [] t5519 = true := by
  decide +kernel
def t5518 : CertTree := (.conflictDup 0 2 2 4)
theorem t5518_ok : checkTreeNode 11 72 6 [4,2,5,1,0,0,0,3,0,0] [] [] t5518 = true := by
  decide +kernel
def t5517 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t5517_ok : checkTreeNode 11 72 6 [4,2,0,1,0,0,0,3,0,0] [5] [] t5517 = true := by
  decide +kernel
def t5516 : CertTree := (.dual 8 [(1,p 0xa9483933c729058a3109)] [])
theorem t5516_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,3,0,5,4] [] [] t5516 = true := by
  decide +kernel
def t5515 : CertTree := (.dual 9999 [(385,p 0x15292814939544729058a3109),(384,p 0x15292814939144729058a3109),(769,p 0x1529281493913452904883107),(770,p 0xa5285),(1538,p 0x5)] [])
theorem t5515_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,3,5,0,4] [] [] t5515 = true := by
  decide +kernel
def t5514 : CertTree := (.dual 8 [(1,p 0x1554a41c4a0c3c729058a3109),(1,p 0x129485)] [])
theorem t5514_ok : checkTreeNode 11 72 6 [0,2,0,1,0,5,3,0,0,4] [] [] t5514 = true := by
  decide +kernel
def t5513 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(2,p 0x129485)] [])
theorem t5513_ok : checkTreeNode 11 72 6 [0,2,0,1,5,0,3,0,0,4] [] [] t5513 = true := by
  decide +kernel
def t5512 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a30a510b),(2,p 0xaaa520e44f18a40a5189),(2,p 0x1529081e68a5207),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t5512_ok : checkTreeNode 11 72 6 [0,2,5,1,0,0,3,0,0,4] [] [] t5512 = true := by
  decide +kernel
def t5511 : CertTree := (.branch false t16015 [(2,t16016),(4,t16017),(5,t16018),(7,t16019),(8,t16020)])
theorem t5511_ok : checkTreeNode 11 72 6 [5,2,0,1,0,0,3,0,0,4] [] [] t5511 = true := by
  dsimp only [t5511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16015_ok,t16016_ok,t16017_ok,t16018_ok,t16019_ok,t16020_ok]
  decide +kernel
def t5510 : CertTree := (.dual 30 [(1,p 0x2aa94839544729068a310b),(2,p 0x2aa9483913c62905883109),(2,p 0xa94840f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t5510_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,3,0,0,4] [5] [] t5510 = true := by
  decide +kernel
def t1489 : CertTree := (.branch false t5524 [(0,t5525),(2,t5526),(4,t5527),(5,t5528),(6,t5529),(8,t5530)])
theorem t1489_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,0,3,0,4] [] [] t1489 = true := by
  dsimp only [t1489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5524_ok,t5525_ok,t5526_ok,t5527_ok,t5528_ok,t5529_ok,t5530_ok]
  decide +kernel
def t1488 : CertTree := (.dual 10002 [(1667,p 0x54a52452904d13462904883109),(833,p 0xa94a48a52089a58a5205),(833,p 0x1529491a58a5205)] [])
theorem t1488_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,0,3,4,0] [] [] t1488 = true := by
  decide +kernel
def t1487 : CertTree := (.dual 10001 [(263,p 0x555292814939544729068a310b),(1053,p 0x55529281493913c62905883109),(789,p 0x54a4a468a5285),(2895,p 0x14a503)] [])
theorem t1487_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,4,3,0,0] [] [] t1487 = true := by
  decide +kernel
def t1486 : CertTree := (.dual 10006 [(455,p 0x55529282a51cc44829068c310d),(909,p 0x55529282641cc3462904883107),(1818,p 0xa929485),(909,p 0x14a503)] [])
theorem t1486_ok : checkTreeNode 11 72 5 [0,2,0,1,0,4,0,3,0,0] [] [] t1486 = true := by
  decide +kernel
def t1485 : CertTree := (.dual 10003 [(667,p 0x55529282a990628831068c310b),(666,p 0x55529282268c62863104883105),(1334,p 0x55325280e7385),(2666,p 0x14a503)] [])
theorem t1485_ok : checkTreeNode 11 72 5 [0,2,0,1,4,0,0,3,0,0] [] [] t1485 = true := by
  decide +kernel
def t1484 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394818a30a510b),(2,p 0x2aa94941544f18a40a5189),(2,p 0x1554a4a079e68a5207),(1,p 0x1529291e68a5285),(9,p 0x14a503)] [])
theorem t1484_ok : checkTreeNode 11 72 5 [0,2,4,1,0,0,0,3,0,0] [] [] t1484 = true := by
  decide +kernel
def t1483 : CertTree := (.branch false t5517 [(2,t5518),(4,t5519),(5,t5520),(6,t5521),(8,t5522),(9,t5523)])
theorem t1483_ok : checkTreeNode 11 72 5 [4,2,0,1,0,0,0,3,0,0] [] [] t1483 = true := by
  dsimp only [t1483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5517_ok,t5518_ok,t5519_ok,t5520_ok,t5521_ok,t5522_ok,t5523_ok]
  decide +kernel
def t1482 : CertTree := (.dual 30 [(1,p 0xaaa525055544729068a310b),(2,p 0xaaa52505513c62905883109),(2,p 0xaaa52503cf3452903863107),(1,p 0x1529291e68a5285),(9,p 0x14a503)] [])
theorem t1482_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,0,3,0,0] [4] [] t1482 = true := by
  decide +kernel
def t1481 : CertTree := (.branch false t5510 [(0,t5511),(2,t5512),(4,t5513),(5,t5514),(7,t5515),(8,t5516)])
theorem t1481_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,3,0,0,4] [] [] t1481 = true := by
  dsimp only [t1481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5510_ok,t5511_ok,t5512_ok,t5513_ok,t5514_ok,t5515_ok,t5516_ok]
  decide +kernel
def t1480 : CertTree := (.dual 8 [(1,p 0x54a524a9483933c729058a3109),(2,p 0xa94a485)] [])
theorem t1480_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,3,0,4,0] [] [] t1480 = true := by
  decide +kernel
def t1479 : CertTree := (.dual 10001 [(263,p 0x555292814939544729068a310b),(1053,p 0x55529281493913c62905883109),(789,p 0x54a4a468a5285),(2895,p 0x14a503)] [])
theorem t1479_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,3,4,0,0] [] [] t1479 = true := by
  decide +kernel
def t1478 : CertTree := (.dual 9999 [(667,p 0x55554a41c4a0c3c729058a3109),(666,p 0x55554a41c420c3c72905883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t1478_ok : checkTreeNode 11 72 5 [0,2,0,1,0,4,3,0,0,0] [] [] t1478 = true := by
  decide +kernel
def t1477 : CertTree := (.dual 9999 [(667,p 0x55554a41c98e628731058a3109),(666,p 0x55554a41c88e62873105883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t1477_ok : checkTreeNode 11 72 5 [0,2,0,1,4,0,3,0,0,0] [] [] t1477 = true := by
  decide +kernel
def t1476 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394818a30a510b),(2,p 0x2aaaa520e44f18a40a5189),(2,p 0x55529081e68a5207),(1,p 0x54a4a468a5285),(9,p 0x14a503)] [])
theorem t1476_ok : checkTreeNode 11 72 5 [0,2,4,1,0,0,3,0,0,0] [] [] t1476 = true := by
  decide +kernel
def t1475 : CertTree := (.dual 9999 [(667,p 0x55554a41c99e39482c518820c2),(666,p 0x55554a41c89e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t1475_ok : checkTreeNode 11 72 5 [4,2,0,1,0,0,3,0,0,0] [] [] t1475 = true := by
  decide +kernel
def t1474 : CertTree := (.dual 30 [(1,p 0xaaaa94839544729068a310b),(2,p 0xaaaa9483913c62905883109),(2,p 0x2aa94840f3452903863107),(1,p 0x54a4a468a5285),(9,p 0x14a503)] [])
theorem t1474_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,3,0,0,0] [4] [] t1474 = true := by
  decide +kernel
def t275 : CertTree := (.dual 30 [(1,p 0x1555554a39888e520d2cb),(2,p 0x1555554839878c520b249),(2,p 0x155553c739868a52071c7),(1,p 0xa94948739c294a145),(9,p 0x14a503)] [])
theorem t275_ok : checkTreeNode 11 72 4 [0,0,0,1,0,2,0,0,0,0] [3] [] t275 = true := by
  decide +kernel
def t272 : CertTree := (.branch false t1482 [(0,t1483),(2,t1484),(4,t1485),(5,t1486),(6,t1487),(8,t1488),(9,t1489)])
theorem t272_ok : checkTreeNode 11 72 4 [0,2,0,1,0,0,0,3,0,0] [] [] t272 = true := by
  dsimp only [t272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1482_ok,t1483_ok,t1484_ok,t1485_ok,t1486_ok,t1487_ok,t1488_ok,t1489_ok]
  decide +kernel
def t271 : CertTree := (.branch false t1474 [(0,t1475),(2,t1476),(4,t1477),(5,t1478),(7,t1479),(8,t1480),(9,t1481)])
theorem t271_ok : checkTreeNode 11 72 4 [0,2,0,1,0,0,3,0,0,0] [] [] t271 = true := by
  dsimp only [t271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1474_ok,t1475_ok,t1476_ok,t1477_ok,t1478_ok,t1479_ok,t1480_ok,t1481_ok]
  decide +kernel
end Pure11L72
