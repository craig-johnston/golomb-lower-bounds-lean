import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186919 : CertTree := (.conflictDup 4 6 7 10)
theorem t186919_ok : checkTreeNode 12 85 14 [1,2,0,8,12,11,7,13,6,4,5] [] [] t186919 = true := by
  decide +kernel
def t186918 : CertTree := (.conflictDup 1 3 8 11)
theorem t186918_ok : checkTreeNode 12 85 14 [1,2,13,8,12,11,7,0,6,4,5] [] [] t186918 = true := by
  decide +kernel
def t186917 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186917_ok : checkTreeNode 12 85 14 [1,2,0,8,12,11,7,0,6,4,5] [13] [] t186917 = true := by
  decide +kernel
def t186916 : CertTree := (.conflictDup 4 6 7 9)
theorem t186916_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,11,13,6,4,5] [] [] t186916 = true := by
  decide +kernel
def t186915 : CertTree := (.conflictDup 1 3 8 11)
theorem t186915_ok : checkTreeNode 12 85 14 [1,2,13,8,12,7,11,0,6,4,5] [] [] t186915 = true := by
  decide +kernel
def t186914 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186914_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,11,0,6,4,5] [13] [] t186914 = true := by
  decide +kernel
def t186913 : CertTree := (.conflictDup 4 6 7 9)
theorem t186913_ok : checkTreeNode 12 85 14 [1,2,0,11,7,12,8,13,6,4,5] [] [] t186913 = true := by
  decide +kernel
def t186912 : CertTree := (.conflictDup 1 3 8 11)
theorem t186912_ok : checkTreeNode 12 85 14 [1,2,13,11,7,12,8,0,6,4,5] [] [] t186912 = true := by
  decide +kernel
def t186911 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186911_ok : checkTreeNode 12 85 14 [1,2,0,11,7,12,8,0,6,4,5] [13] [] t186911 = true := by
  decide +kernel
def t186910 : CertTree := (.conflictDup 4 6 7 10)
theorem t186910_ok : checkTreeNode 12 85 14 [1,2,0,7,11,12,8,13,6,4,5] [] [] t186910 = true := by
  decide +kernel
def t186909 : CertTree := (.conflictDup 1 3 8 11)
theorem t186909_ok : checkTreeNode 12 85 14 [1,2,13,7,11,12,8,0,6,4,5] [] [] t186909 = true := by
  decide +kernel
def t186908 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186908_ok : checkTreeNode 12 85 14 [1,2,0,7,11,12,8,0,6,4,5] [13] [] t186908 = true := by
  decide +kernel
def t158594 : CertTree := (.conflictDup 3 5 6 8)
theorem t158594_ok : checkTreeNode 12 85 13 [1,2,0,11,8,0,7,12,6,4,5] [] [] t158594 = true := by
  decide +kernel
def t158593 : CertTree := (.conflictDup 3 5 5 7)
theorem t158593_ok : checkTreeNode 12 85 13 [1,2,0,11,8,12,7,0,6,4,5] [] [] t158593 = true := by
  decide +kernel
def t158592 : CertTree := (.conflictDup 0 3 8 11)
theorem t158592_ok : checkTreeNode 12 85 13 [1,2,12,11,8,0,7,0,6,4,5] [] [] t158592 = true := by
  decide +kernel
def t158591 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t158591_ok : checkTreeNode 12 85 13 [1,2,0,11,8,0,7,0,6,4,5] [12] [] t158591 = true := by
  decide +kernel
def t158590 : CertTree := (.conflictDup 5 7 7 9)
theorem t158590_ok : checkTreeNode 12 85 13 [1,2,0,8,0,11,7,12,6,4,5] [] [] t158590 = true := by
  decide +kernel
def t158589 : CertTree := (.branch false t186917 [(2,t186918),(7,t186919)])
theorem t158589_ok : checkTreeNode 12 85 13 [1,2,0,8,12,11,7,0,6,4,5] [] [] t158589 = true := by
  dsimp only [t158589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186917_ok,t186918_ok,t186919_ok]
  decide +kernel
def t158588 : CertTree := (.conflictDup 0 3 8 11)
theorem t158588_ok : checkTreeNode 12 85 13 [1,2,12,8,0,11,7,0,6,4,5] [] [] t158588 = true := by
  decide +kernel
def t158587 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158587_ok : checkTreeNode 12 85 13 [1,2,0,8,0,11,7,0,6,4,5] [12] [] t158587 = true := by
  decide +kernel
def t158586 : CertTree := (.conflictDup 3 5 6 8)
theorem t158586_ok : checkTreeNode 12 85 13 [1,2,0,8,11,0,7,12,6,4,5] [] [] t158586 = true := by
  decide +kernel
def t158585 : CertTree := (.conflictDup 3 5 5 7)
theorem t158585_ok : checkTreeNode 12 85 13 [1,2,0,8,11,12,7,0,6,4,5] [] [] t158585 = true := by
  decide +kernel
def t158584 : CertTree := (.conflictDup 0 3 8 11)
theorem t158584_ok : checkTreeNode 12 85 13 [1,2,12,8,11,0,7,0,6,4,5] [] [] t158584 = true := by
  decide +kernel
def t158583 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t158583_ok : checkTreeNode 12 85 13 [1,2,0,8,11,0,7,0,6,4,5] [12] [] t158583 = true := by
  decide +kernel
def t158582 : CertTree := (.conflictDup 5 7 7 9)
theorem t158582_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,11,12,6,4,5] [] [] t158582 = true := by
  decide +kernel
def t158581 : CertTree := (.branch false t186914 [(2,t186915),(7,t186916)])
theorem t158581_ok : checkTreeNode 12 85 13 [1,2,0,8,12,7,11,0,6,4,5] [] [] t158581 = true := by
  dsimp only [t158581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186914_ok,t186915_ok,t186916_ok]
  decide +kernel
def t158580 : CertTree := (.conflictDup 0 3 8 11)
theorem t158580_ok : checkTreeNode 12 85 13 [1,2,12,8,0,7,11,0,6,4,5] [] [] t158580 = true := by
  decide +kernel
def t158579 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158579_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,11,0,6,4,5] [12] [] t158579 = true := by
  decide +kernel
def t158578 : CertTree := (.conflictDup 4 6 7 9)
theorem t158578_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,0,12,6,4,5] [] [] t158578 = true := by
  decide +kernel
def t158577 : CertTree := (.conflictDup 3 5 5 7)
theorem t158577_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,12,0,6,4,5] [] [] t158577 = true := by
  decide +kernel
def t158576 : CertTree := (.conflictDup 0 3 8 11)
theorem t158576_ok : checkTreeNode 12 85 13 [1,2,12,8,11,7,0,0,6,4,5] [] [] t158576 = true := by
  decide +kernel
def t158575 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t158575_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,0,0,6,4,5] [12] [] t158575 = true := by
  decide +kernel
def t158574 : CertTree := (.conflictDup 3 5 7 9)
theorem t158574_ok : checkTreeNode 12 85 13 [1,2,0,11,7,0,8,12,6,4,5] [] [] t158574 = true := by
  decide +kernel
def t158573 : CertTree := (.branch false t186911 [(2,t186912),(7,t186913)])
theorem t158573_ok : checkTreeNode 12 85 13 [1,2,0,11,7,12,8,0,6,4,5] [] [] t158573 = true := by
  dsimp only [t158573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186911_ok,t186912_ok,t186913_ok]
  decide +kernel
def t158572 : CertTree := (.conflictDup 0 3 8 11)
theorem t158572_ok : checkTreeNode 12 85 13 [1,2,12,11,7,0,8,0,6,4,5] [] [] t158572 = true := by
  decide +kernel
def t158571 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t158571_ok : checkTreeNode 12 85 13 [1,2,0,11,7,0,8,0,6,4,5] [12] [] t158571 = true := by
  decide +kernel
def t158570 : CertTree := (.dual 6 [(1,p 0x1a294824418820c2)] [])
theorem t158570_ok : checkTreeNode 12 85 13 [1,2,0,7,0,11,8,12,6,4,5] [] [] t158570 = true := by
  decide +kernel
def t158569 : CertTree := (.conflictDup 3 5 5 7)
theorem t158569_ok : checkTreeNode 12 85 13 [1,2,0,7,12,11,8,0,6,4,5] [] [] t158569 = true := by
  decide +kernel
def t158568 : CertTree := (.conflictDup 0 3 8 11)
theorem t158568_ok : checkTreeNode 12 85 13 [1,2,12,7,0,11,8,0,6,4,5] [] [] t158568 = true := by
  decide +kernel
def t158567 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158567_ok : checkTreeNode 12 85 13 [1,2,0,7,0,11,8,0,6,4,5] [12] [] t158567 = true := by
  decide +kernel
def t158566 : CertTree := (.conflictDup 3 5 7 9)
theorem t158566_ok : checkTreeNode 12 85 13 [1,2,0,7,11,0,8,12,6,4,5] [] [] t158566 = true := by
  decide +kernel
def t158565 : CertTree := (.branch false t186908 [(2,t186909),(7,t186910)])
theorem t158565_ok : checkTreeNode 12 85 13 [1,2,0,7,11,12,8,0,6,4,5] [] [] t158565 = true := by
  dsimp only [t158565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186908_ok,t186909_ok,t186910_ok]
  decide +kernel
def t158564 : CertTree := (.conflictDup 0 3 8 11)
theorem t158564_ok : checkTreeNode 12 85 13 [1,2,12,7,11,0,8,0,6,4,5] [] [] t158564 = true := by
  decide +kernel
def t158563 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t158563_ok : checkTreeNode 12 85 13 [1,2,0,7,11,0,8,0,6,4,5] [12] [] t158563 = true := by
  decide +kernel
def t158562 : CertTree := (.dual 6 [(1,p 0x1a294824418820c2)] [])
theorem t158562_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,11,12,6,4,5] [] [] t158562 = true := by
  decide +kernel
def t158561 : CertTree := (.conflictDup 3 5 5 7)
theorem t158561_ok : checkTreeNode 12 85 13 [1,2,0,7,12,8,11,0,6,4,5] [] [] t158561 = true := by
  decide +kernel
def t158560 : CertTree := (.conflictDup 0 3 8 11)
theorem t158560_ok : checkTreeNode 12 85 13 [1,2,12,7,0,8,11,0,6,4,5] [] [] t158560 = true := by
  decide +kernel
def t158559 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158559_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,11,0,6,4,5] [12] [] t158559 = true := by
  decide +kernel
def t119320 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t119320_ok : checkTreeNode 12 85 12 [1,2,0,0,8,0,7,11,6,4,5] [] [] t119320 = true := by
  decide +kernel
def t119319 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t119319_ok : checkTreeNode 12 85 12 [1,2,0,0,8,11,7,0,6,4,5] [] [] t119319 = true := by
  decide +kernel
def t119318 : CertTree := (.branch false t158591 [(2,t158592),(5,t158593),(7,t158594)])
theorem t119318_ok : checkTreeNode 12 85 12 [1,2,0,11,8,0,7,0,6,4,5] [] [] t119318 = true := by
  dsimp only [t119318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158591_ok,t158592_ok,t158593_ok,t158594_ok]
  decide +kernel
def t119317 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t119317_ok : checkTreeNode 12 85 12 [1,2,11,0,8,0,7,0,6,4,5] [] [] t119317 = true := by
  decide +kernel
def t119316 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t119316_ok : checkTreeNode 12 85 12 [1,2,0,0,8,0,7,0,6,4,5] [11] [] t119316 = true := by
  decide +kernel
def t119315 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t119315_ok : checkTreeNode 12 85 12 [1,2,0,8,0,0,7,11,6,4,5] [] [] t119315 = true := by
  decide +kernel
def t119314 : CertTree := (.branch false t158587 [(2,t158588),(4,t158589),(7,t158590)])
theorem t119314_ok : checkTreeNode 12 85 12 [1,2,0,8,0,11,7,0,6,4,5] [] [] t119314 = true := by
  dsimp only [t119314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158587_ok,t158588_ok,t158589_ok,t158590_ok]
  decide +kernel
def t119313 : CertTree := (.branch false t158583 [(2,t158584),(5,t158585),(7,t158586)])
theorem t119313_ok : checkTreeNode 12 85 12 [1,2,0,8,11,0,7,0,6,4,5] [] [] t119313 = true := by
  dsimp only [t119313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158583_ok,t158584_ok,t158585_ok,t158586_ok]
  decide +kernel
def t119312 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t119312_ok : checkTreeNode 12 85 12 [1,2,11,8,0,0,7,0,6,4,5] [] [] t119312 = true := by
  decide +kernel
def t119311 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t119311_ok : checkTreeNode 12 85 12 [1,2,0,8,0,0,7,0,6,4,5] [11] [] t119311 = true := by
  decide +kernel
def t119310 : CertTree := (.dual 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t119310_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,0,11,6,4,5] [] [] t119310 = true := by
  decide +kernel
def t119309 : CertTree := (.branch false t158579 [(2,t158580),(4,t158581),(7,t158582)])
theorem t119309_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,11,0,6,4,5] [] [] t119309 = true := by
  dsimp only [t119309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158579_ok,t158580_ok,t158581_ok,t158582_ok]
  decide +kernel
def t119308 : CertTree := (.branch false t158575 [(2,t158576),(6,t158577),(7,t158578)])
theorem t119308_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,0,0,6,4,5] [] [] t119308 = true := by
  dsimp only [t119308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158575_ok,t158576_ok,t158577_ok,t158578_ok]
  decide +kernel
def t119307 : CertTree := (.dual 2 [(1,p 0x113c7398314a)] [])
theorem t119307_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,0,0,6,4,5] [] [] t119307 = true := by
  decide +kernel
def t119306 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t119306_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,0,0,6,4,5] [11] [] t119306 = true := by
  decide +kernel
def t119305 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t119305_ok : checkTreeNode 12 85 12 [1,2,0,0,7,0,8,11,6,4,5] [] [] t119305 = true := by
  decide +kernel
def t119304 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t119304_ok : checkTreeNode 12 85 12 [1,2,0,0,7,11,8,0,6,4,5] [] [] t119304 = true := by
  decide +kernel
def t119303 : CertTree := (.branch false t158571 [(2,t158572),(5,t158573),(7,t158574)])
theorem t119303_ok : checkTreeNode 12 85 12 [1,2,0,11,7,0,8,0,6,4,5] [] [] t119303 = true := by
  dsimp only [t119303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158571_ok,t158572_ok,t158573_ok,t158574_ok]
  decide +kernel
def t119302 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t119302_ok : checkTreeNode 12 85 12 [1,2,11,0,7,0,8,0,6,4,5] [] [] t119302 = true := by
  decide +kernel
def t119301 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t119301_ok : checkTreeNode 12 85 12 [1,2,0,0,7,0,8,0,6,4,5] [11] [] t119301 = true := by
  decide +kernel
def t119300 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t119300_ok : checkTreeNode 12 85 12 [1,2,0,7,0,0,8,11,6,4,5] [] [] t119300 = true := by
  decide +kernel
def t119299 : CertTree := (.branch false t158567 [(2,t158568),(4,t158569),(7,t158570)])
theorem t119299_ok : checkTreeNode 12 85 12 [1,2,0,7,0,11,8,0,6,4,5] [] [] t119299 = true := by
  dsimp only [t119299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158567_ok,t158568_ok,t158569_ok,t158570_ok]
  decide +kernel
def t119298 : CertTree := (.branch false t158563 [(2,t158564),(5,t158565),(7,t158566)])
theorem t119298_ok : checkTreeNode 12 85 12 [1,2,0,7,11,0,8,0,6,4,5] [] [] t119298 = true := by
  dsimp only [t119298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158563_ok,t158564_ok,t158565_ok,t158566_ok]
  decide +kernel
def t119297 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t119297_ok : checkTreeNode 12 85 12 [1,2,11,7,0,0,8,0,6,4,5] [] [] t119297 = true := by
  decide +kernel
def t119296 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t119296_ok : checkTreeNode 12 85 12 [1,2,0,7,0,0,8,0,6,4,5] [11] [] t119296 = true := by
  decide +kernel
def t119295 : CertTree := (.dual 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t119295_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,0,11,6,4,5] [] [] t119295 = true := by
  decide +kernel
def t119294 : CertTree := (.branch false t158559 [(2,t158560),(4,t158561),(7,t158562)])
theorem t119294_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,11,0,6,4,5] [] [] t119294 = true := by
  dsimp only [t119294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158559_ok,t158560_ok,t158561_ok,t158562_ok]
  decide +kernel
def t119293 : CertTree := (.dual 10002 [(1667,p 0xba239cc24418820c2),(1666,p 0x2239ce)] [])
theorem t119293_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,0,0,6,4,5] [] [] t119293 = true := by
  decide +kernel
def t119292 : CertTree := (.dual 2 [(1,p 0x113c7398314a)] [])
theorem t119292_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,0,0,6,4,5] [] [] t119292 = true := by
  decide +kernel
def t119291 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t119291_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,0,0,6,4,5] [11] [] t119291 = true := by
  decide +kernel
def t81288 : CertTree := (.branch false t119316 [(2,t119317),(3,t119318),(5,t119319),(7,t119320)])
theorem t81288_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,7,0,6,4,5] [] [] t81288 = true := by
  dsimp only [t81288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119316_ok,t119317_ok,t119318_ok,t119319_ok,t119320_ok]
  decide +kernel
def t81287 : CertTree := (.branch false t119311 [(2,t119312),(4,t119313),(5,t119314),(7,t119315)])
theorem t81287_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,7,0,6,4,5] [] [] t81287 = true := by
  dsimp only [t81287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119311_ok,t119312_ok,t119313_ok,t119314_ok,t119315_ok]
  decide +kernel
def t81286 : CertTree := (.branch false t119306 [(2,t119307),(4,t119308),(6,t119309),(7,t119310)])
theorem t81286_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,0,0,6,4,5] [] [] t81286 = true := by
  dsimp only [t81286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119306_ok,t119307_ok,t119308_ok,t119309_ok,t119310_ok]
  decide +kernel
def t81285 : CertTree := (.branch false t119301 [(2,t119302),(3,t119303),(5,t119304),(7,t119305)])
theorem t81285_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,8,0,6,4,5] [] [] t81285 = true := by
  dsimp only [t81285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119301_ok,t119302_ok,t119303_ok,t119304_ok,t119305_ok]
  decide +kernel
def t81284 : CertTree := (.branch false t119296 [(2,t119297),(4,t119298),(5,t119299),(7,t119300)])
theorem t81284_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,8,0,6,4,5] [] [] t81284 = true := by
  dsimp only [t81284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119296_ok,t119297_ok,t119298_ok,t119299_ok,t119300_ok]
  decide +kernel
def t81283 : CertTree := (.branch false t119291 [(2,t119292),(4,t119293),(6,t119294),(7,t119295)])
theorem t81283_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,0,0,6,4,5] [] [] t81283 = true := by
  dsimp only [t81283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119291_ok,t119292_ok,t119293_ok,t119294_ok,t119295_ok]
  decide +kernel
def t45458 : CertTree := (.advance 8 10 t81288)
theorem t45458_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,0,6,4,5] [] [] t45458 = true := by
  dsimp only [t45458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81288_ok]
  decide +kernel
def t45457 : CertTree := (.advance 8 10 t81287)
theorem t45457_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,7,0,6,4,5] [] [] t45457 = true := by
  dsimp only [t45457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81287_ok]
  decide +kernel
def t45456 : CertTree := (.advance 8 10 t81286)
theorem t45456_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,0,6,4,5] [] [] t45456 = true := by
  dsimp only [t45456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81286_ok]
  decide +kernel
def t45455 : CertTree := (.advance 8 10 t81285)
theorem t45455_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,0,6,4,5] [] [] t45455 = true := by
  dsimp only [t45455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81285_ok]
  decide +kernel
def t45454 : CertTree := (.advance 8 10 t81284)
theorem t45454_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,0,6,4,5] [] [] t45454 = true := by
  dsimp only [t45454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81284_ok]
  decide +kernel
def t45453 : CertTree := (.advance 8 10 t81283)
theorem t45453_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,0,6,4,5] [] [] t45453 = true := by
  dsimp only [t45453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81283_ok]
  decide +kernel
def t23168 : CertTree := (.conflictDup 6 8 8 11)
theorem t23168_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,8,6,4,5] [] [] t23168 = true := by
  decide +kernel
def t23167 : CertTree := (.conflictDup 5 7 8 11)
theorem t23167_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,7,0,6,4,5] [] [] t23167 = true := by
  decide +kernel
def t23166 : CertTree := (.advance 9 11 t45458)
theorem t23166_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,7,0,6,4,5] [] [] t23166 = true := by
  dsimp only [t23166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45458_ok]
  decide +kernel
def t23165 : CertTree := (.advance 9 11 t45457)
theorem t23165_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,7,0,6,4,5] [] [] t23165 = true := by
  dsimp only [t23165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45457_ok]
  decide +kernel
def t23164 : CertTree := (.conflictDup 1 3 8 10)
theorem t23164_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,7,0,6,4,5] [] [] t23164 = true := by
  decide +kernel
def t23163 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t23163_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,0,6,4,5] [8] [] t23163 = true := by
  decide +kernel
def t23162 : CertTree := (.dual 10000 [(3333,p 0x2239cc34b1c318818c2),(3334,p 0x2108)] [])
theorem t23162_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,8,6,4,5] [] [] t23162 = true := by
  decide +kernel
def t23161 : CertTree := (.conflictDup 5 7 8 11)
theorem t23161_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,0,6,4,5] [] [] t23161 = true := by
  decide +kernel
def t23160 : CertTree := (.conflictDup 4 6 8 11)
theorem t23160_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,0,6,4,5] [] [] t23160 = true := by
  decide +kernel
def t23159 : CertTree := (.advance 9 11 t45456)
theorem t23159_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,0,6,4,5] [] [] t23159 = true := by
  dsimp only [t23159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45456_ok]
  decide +kernel
def t23158 : CertTree := (.conflictDup 1 3 8 10)
theorem t23158_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,0,6,4,5] [] [] t23158 = true := by
  decide +kernel
def t23157 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t23157_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,0,6,4,5] [8] [] t23157 = true := by
  decide +kernel
def t23156 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t23156_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,8,6,4,5] [] [] t23156 = true := by
  decide +kernel
def t23155 : CertTree := (.advance 9 11 t45455)
theorem t23155_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,0,6,4,5] [] [] t23155 = true := by
  dsimp only [t23155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45455_ok]
  decide +kernel
def t23154 : CertTree := (.conflictDup 4 6 8 11)
theorem t23154_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,0,6,4,5] [] [] t23154 = true := by
  decide +kernel
def t23153 : CertTree := (.conflictDup 3 5 8 11)
theorem t23153_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,0,6,4,5] [] [] t23153 = true := by
  decide +kernel
def t23152 : CertTree := (.conflictDup 1 3 8 10)
theorem t23152_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,0,6,4,5] [] [] t23152 = true := by
  decide +kernel
def t23151 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t23151_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,0,6,4,5] [8] [] t23151 = true := by
  decide +kernel
def t23150 : CertTree := (.dual 9998 [(769,p 0x2a89a31482c418820c2),(769,p 0x2279a314824418820c2),(3077,p 0x79a294a)] [])
theorem t23150_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,8,6,4,5] [] [] t23150 = true := by
  decide +kernel
def t23149 : CertTree := (.advance 9 11 t45454)
theorem t23149_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,8,0,6,4,5] [] [] t23149 = true := by
  dsimp only [t23149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45454_ok]
  decide +kernel
def t23148 : CertTree := (.advance 9 11 t45453)
theorem t23148_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,0,0,6,4,5] [] [] t23148 = true := by
  dsimp only [t23148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45453_ok]
  decide +kernel
def t23147 : CertTree := (.conflictDup 3 5 8 11)
theorem t23147_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,0,0,6,4,5] [] [] t23147 = true := by
  decide +kernel
def t23146 : CertTree := (.conflictDup 2 4 8 11)
theorem t23146_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,0,0,6,4,5] [] [] t23146 = true := by
  decide +kernel
def t23145 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t23145_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,0,6,4,5] [8] [] t23145 = true := by
  decide +kernel
def t11210 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t11210_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,7,6,4,5] [] [] t11210 = true := by
  decide +kernel
def t11209 : CertTree := (.branch false t23163 [(2,t23164),(3,t23165),(4,t23166),(5,t23167),(7,t23168)])
theorem t11209_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,0,6,4,5] [] [] t11209 = true := by
  dsimp only [t11209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23163_ok,t23164_ok,t23165_ok,t23166_ok,t23167_ok,t23168_ok]
  decide +kernel
def t11208 : CertTree := (.branch false t23157 [(2,t23158),(3,t23159),(4,t23160),(6,t23161),(7,t23162)])
theorem t11208_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,0,6,4,5] [] [] t11208 = true := by
  dsimp only [t11208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23157_ok,t23158_ok,t23159_ok,t23160_ok,t23161_ok,t23162_ok]
  decide +kernel
def t11207 : CertTree := (.branch false t23151 [(2,t23152),(3,t23153),(5,t23154),(6,t23155),(7,t23156)])
theorem t11207_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,0,6,4,5] [] [] t11207 = true := by
  dsimp only [t11207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23151_ok,t23152_ok,t23153_ok,t23154_ok,t23155_ok,t23156_ok]
  decide +kernel
def t11206 : CertTree := (.branch false t23145 [(2,t23146),(4,t23147),(5,t23148),(6,t23149),(7,t23150)])
theorem t11206_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,0,6,4,5] [] [] t11206 = true := by
  dsimp only [t11206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23145_ok,t23146_ok,t23147_ok,t23148_ok,t23149_ok,t23150_ok]
  decide +kernel
def t11205 : CertTree := (.conflictDup 1 3 9 11)
theorem t11205_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,0,6,4,5] [] [] t11205 = true := by
  decide +kernel
def t11204 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t11204_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,0,6,4,5] [7] [] t11204 = true := by
  decide +kernel
def t4549 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t4549_ok : checkTreeNode 12 85 7 [1,2,6,5,0,0,0,0,0,0,4] [] [] t4549 = true := by
  decide +kernel
def t4548 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t4548_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,0,0,0,0,4] [6] [] t4548 = true := by
  decide +kernel
def t4547 : CertTree := (.branch false t11204 [(2,t11205),(3,t11206),(4,t11207),(5,t11208),(6,t11209),(7,t11210)])
theorem t4547_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,0,6,4,5] [] [] t4547 = true := by
  dsimp only [t4547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11204_ok,t11205_ok,t11206_ok,t11207_ok,t11208_ok,t11209_ok,t11210_ok]
  decide +kernel
end Pure12L85
