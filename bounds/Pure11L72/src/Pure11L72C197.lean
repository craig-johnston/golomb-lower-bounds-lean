import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t216187 : CertTree := (.conflictDup 5 7 7 10)
theorem t216187_ok : checkTreeNode 11 72 14 [5,1,0,10,7,2,13,4,8,3] [] [] t216187 = true := by
  decide +kernel
def t216186 : CertTree := (.conflictDup 0 3 3 6)
theorem t216186_ok : checkTreeNode 11 72 14 [5,1,13,10,7,2,0,4,8,3] [] [] t216186 = true := by
  decide +kernel
def t216185 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216185_ok : checkTreeNode 11 72 14 [5,1,0,10,7,2,0,4,8,3] [13] [] t216185 = true := by
  decide +kernel
def t199756 : CertTree := (.branch false t216185 [(2,t216186),(6,t216187)])
theorem t199756_ok : checkTreeNode 11 72 13 [5,1,0,10,7,2,0,4,8,3] [] [] t199756 = true := by
  dsimp only [t199756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216185_ok,t216186_ok,t216187_ok]
  decide +kernel
def t172546 : CertTree := (.conflictDup 5 7 7 10)
theorem t172546_ok : checkTreeNode 11 72 12 [7,1,0,5,0,2,11,4,6,3] [] [] t172546 = true := by
  decide +kernel
def t172545 : CertTree := (.conflictDup 4 6 7 10)
theorem t172545_ok : checkTreeNode 11 72 12 [7,1,0,5,11,2,0,4,6,3] [] [] t172545 = true := by
  decide +kernel
def t172544 : CertTree := (.dual 4 [(1,p 0x1120e61a3148)] [])
theorem t172544_ok : checkTreeNode 11 72 12 [7,1,11,5,0,2,0,4,6,3] [] [] t172544 = true := by
  decide +kernel
def t172543 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t172543_ok : checkTreeNode 11 72 12 [7,1,0,5,0,2,0,4,6,3] [11] [] t172543 = true := by
  decide +kernel
def t172542 : CertTree := (.advance 7 9 t199756)
theorem t172542_ok : checkTreeNode 11 72 12 [5,1,0,10,7,2,0,4,8,3] [] [] t172542 = true := by
  dsimp only [t172542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199756_ok]
  decide +kernel
def t172541 : CertTree := (.conflictDup 5 7 7 9)
theorem t172541_ok : checkTreeNode 11 72 12 [5,1,0,7,8,2,11,4,9,3] [] [] t172541 = true := by
  decide +kernel
def t172540 : CertTree := (.conflictDup 1 3 8 10)
theorem t172540_ok : checkTreeNode 11 72 12 [5,1,11,7,8,2,0,4,9,3] [] [] t172540 = true := by
  decide +kernel
def t172539 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172539_ok : checkTreeNode 11 72 12 [5,1,0,7,8,2,0,4,9,3] [11] [] t172539 = true := by
  decide +kernel
def t137461 : CertTree := (.branch false t172543 [(2,t172544),(4,t172545),(6,t172546)])
theorem t137461_ok : checkTreeNode 11 72 11 [7,1,0,5,0,2,0,4,6,3] [] [] t137461 = true := by
  dsimp only [t137461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172543_ok,t172544_ok,t172545_ok,t172546_ok]
  decide +kernel
def t137460 : CertTree := (.conflictDup 5 7 7 9)
theorem t137460_ok : checkTreeNode 11 72 11 [5,1,0,0,7,2,10,4,8,3] [] [] t137460 = true := by
  decide +kernel
def t137459 : CertTree := (.advance 8 10 t172542)
theorem t137459_ok : checkTreeNode 11 72 11 [5,1,0,10,7,2,0,4,8,3] [] [] t137459 = true := by
  dsimp only [t137459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172542_ok]
  decide +kernel
def t137458 : CertTree := (.conflictDup 1 3 8 10)
theorem t137458_ok : checkTreeNode 11 72 11 [5,1,10,0,7,2,0,4,8,3] [] [] t137458 = true := by
  decide +kernel
def t137457 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137457_ok : checkTreeNode 11 72 11 [5,1,0,0,7,2,0,4,8,3] [10] [] t137457 = true := by
  decide +kernel
def t137456 : CertTree := (.conflictDup 3 6 7 10)
theorem t137456_ok : checkTreeNode 11 72 11 [5,1,0,8,7,2,0,4,10,3] [] [] t137456 = true := by
  decide +kernel
def t137455 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t137455_ok : checkTreeNode 11 72 11 [5,1,0,8,7,2,10,4,0,3] [] [] t137455 = true := by
  decide +kernel
def t137454 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t137454_ok : checkTreeNode 11 72 11 [5,1,10,8,7,2,0,4,0,3] [] [] t137454 = true := by
  decide +kernel
def t137453 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t137453_ok : checkTreeNode 11 72 11 [5,1,0,8,7,2,0,4,0,3] [10] [] t137453 = true := by
  decide +kernel
def t137452 : CertTree := (.branch false t172539 [(2,t172540),(6,t172541)])
theorem t137452_ok : checkTreeNode 11 72 11 [5,1,0,7,8,2,0,4,9,3] [] [] t137452 = true := by
  dsimp only [t137452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172539_ok,t172540_ok,t172541_ok]
  decide +kernel
def t137451 : CertTree := (.conflictDup 0 3 8 10)
theorem t137451_ok : checkTreeNode 11 72 11 [5,1,7,0,9,2,0,4,10,3] [] [] t137451 = true := by
  decide +kernel
def t137450 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t137450_ok : checkTreeNode 11 72 11 [5,1,7,0,9,2,10,4,0,3] [] [] t137450 = true := by
  decide +kernel
def t137449 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t137449_ok : checkTreeNode 11 72 11 [5,1,7,10,9,2,0,4,0,3] [] [] t137449 = true := by
  decide +kernel
def t137448 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t137448_ok : checkTreeNode 11 72 11 [5,1,7,0,9,2,0,4,0,3] [10] [] t137448 = true := by
  decide +kernel
def t98616 : CertTree := (.advance 7 9 t137461)
theorem t98616_ok : checkTreeNode 11 72 10 [7,1,0,5,0,2,0,4,6,3] [] [] t98616 = true := by
  dsimp only [t98616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137461_ok]
  decide +kernel
def t98615 : CertTree := (.conflictDup 5 7 8 10)
theorem t98615_ok : checkTreeNode 11 72 10 [6,1,0,5,0,2,9,4,8,3] [] [] t98615 = true := by
  decide +kernel
def t98614 : CertTree := (.conflictDup 4 6 8 10)
theorem t98614_ok : checkTreeNode 11 72 10 [6,1,0,5,9,2,0,4,8,3] [] [] t98614 = true := by
  decide +kernel
def t98613 : CertTree := (.conflictDup 1 4 7 10)
theorem t98613_ok : checkTreeNode 11 72 10 [6,1,9,5,0,2,0,4,8,3] [] [] t98613 = true := by
  decide +kernel
def t98612 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98612_ok : checkTreeNode 11 72 10 [6,1,0,5,0,2,0,4,8,3] [9] [] t98612 = true := by
  decide +kernel
def t98611 : CertTree := (.conflictDup 3 5 7 9)
theorem t98611_ok : checkTreeNode 11 72 10 [6,1,0,5,8,2,0,4,9,3] [] [] t98611 = true := by
  decide +kernel
def t98610 : CertTree := (.conflictDup 3 5 6 8)
theorem t98610_ok : checkTreeNode 11 72 10 [6,1,0,5,8,2,9,4,0,3] [] [] t98610 = true := by
  decide +kernel
def t98609 : CertTree := (.conflictDup 1 3 4 6)
theorem t98609_ok : checkTreeNode 11 72 10 [6,1,9,5,8,2,0,4,0,3] [] [] t98609 = true := by
  decide +kernel
def t98608 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t98608_ok : checkTreeNode 11 72 10 [6,1,0,5,8,2,0,4,0,3] [9] [] t98608 = true := by
  decide +kernel
def t98607 : CertTree := (.conflictDup 5 7 7 9)
theorem t98607_ok : checkTreeNode 11 72 10 [5,1,0,8,0,2,9,4,7,3] [] [] t98607 = true := by
  decide +kernel
def t98606 : CertTree := (.conflictDup 4 6 7 9)
theorem t98606_ok : checkTreeNode 11 72 10 [5,1,0,8,9,2,0,4,7,3] [] [] t98606 = true := by
  decide +kernel
def t98605 : CertTree := (.conflictDup 1 3 8 10)
theorem t98605_ok : checkTreeNode 11 72 10 [5,1,9,8,0,2,0,4,7,3] [] [] t98605 = true := by
  decide +kernel
def t98604 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98604_ok : checkTreeNode 11 72 10 [5,1,0,8,0,2,0,4,7,3] [9] [] t98604 = true := by
  decide +kernel
def t98603 : CertTree := (.branch false t137457 [(2,t137458),(3,t137459),(6,t137460)])
theorem t98603_ok : checkTreeNode 11 72 10 [5,1,0,0,7,2,0,4,8,3] [] [] t98603 = true := by
  dsimp only [t98603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137457_ok,t137458_ok,t137459_ok,t137460_ok]
  decide +kernel
def t98602 : CertTree := (.branch false t137453 [(2,t137454),(6,t137455),(8,t137456)])
theorem t98602_ok : checkTreeNode 11 72 10 [5,1,0,8,7,2,0,4,0,3] [] [] t98602 = true := by
  dsimp only [t98602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137453_ok,t137454_ok,t137455_ok,t137456_ok]
  decide +kernel
def t98601 : CertTree := (.conflictDup 5 7 8 10)
theorem t98601_ok : checkTreeNode 11 72 10 [5,1,0,7,0,2,9,4,8,3] [] [] t98601 = true := by
  decide +kernel
def t98600 : CertTree := (.conflictDup 4 6 8 10)
theorem t98600_ok : checkTreeNode 11 72 10 [5,1,0,7,9,2,0,4,8,3] [] [] t98600 = true := by
  decide +kernel
def t98599 : CertTree := (.conflictDup 0 3 7 10)
theorem t98599_ok : checkTreeNode 11 72 10 [5,1,9,7,0,2,0,4,8,3] [] [] t98599 = true := by
  decide +kernel
def t98598 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98598_ok : checkTreeNode 11 72 10 [5,1,0,7,0,2,0,4,8,3] [9] [] t98598 = true := by
  decide +kernel
def t98597 : CertTree := (.advance 4 6 t137452)
theorem t98597_ok : checkTreeNode 11 72 10 [5,1,0,7,8,2,0,4,9,3] [] [] t98597 = true := by
  dsimp only [t98597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137452_ok]
  decide +kernel
def t98596 : CertTree := (.conflictDup 3 5 5 8)
theorem t98596_ok : checkTreeNode 11 72 10 [5,1,0,7,8,2,9,4,0,3] [] [] t98596 = true := by
  decide +kernel
def t98595 : CertTree := (.conflictDup 1 3 4 6)
theorem t98595_ok : checkTreeNode 11 72 10 [5,1,9,7,8,2,0,4,0,3] [] [] t98595 = true := by
  decide +kernel
def t98594 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t98594_ok : checkTreeNode 11 72 10 [5,1,0,7,8,2,0,4,0,3] [9] [] t98594 = true := by
  decide +kernel
def t98593 : CertTree := (.conflictDup 0 3 7 9)
theorem t98593_ok : checkTreeNode 11 72 10 [5,1,7,0,0,2,0,4,9,3] [] [] t98593 = true := by
  decide +kernel
def t98592 : CertTree := (.conflictDup 0 3 6 8)
theorem t98592_ok : checkTreeNode 11 72 10 [5,1,7,0,0,2,9,4,0,3] [] [] t98592 = true := by
  decide +kernel
def t98591 : CertTree := (.branch false t137448 [(3,t137449),(6,t137450),(8,t137451)])
theorem t98591_ok : checkTreeNode 11 72 10 [5,1,7,0,9,2,0,4,0,3] [] [] t98591 = true := by
  dsimp only [t98591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137448_ok,t137449_ok,t137450_ok,t137451_ok]
  decide +kernel
def t98590 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t98590_ok : checkTreeNode 11 72 10 [5,1,7,9,0,2,0,4,0,3] [] [] t98590 = true := by
  decide +kernel
def t98589 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t98589_ok : checkTreeNode 11 72 10 [5,1,7,0,0,2,0,4,0,3] [9] [] t98589 = true := by
  decide +kernel
def t60623 : CertTree := (.advance 8 10 t98616)
theorem t60623_ok : checkTreeNode 11 72 9 [7,1,0,5,0,2,0,4,6,3] [] [] t60623 = true := by
  dsimp only [t60623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98616_ok]
  decide +kernel
def t60622 : CertTree := (.branch false t98612 [(2,t98613),(4,t98614),(6,t98615)])
theorem t60622_ok : checkTreeNode 11 72 9 [6,1,0,5,0,2,0,4,8,3] [] [] t60622 = true := by
  dsimp only [t60622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98612_ok,t98613_ok,t98614_ok,t98615_ok]
  decide +kernel
def t60621 : CertTree := (.dual 10001 [(217,p 0x54a4a0524e292622414834618820c2),(870,p 0x54a4a0524e252622314824418820c2),(435,p 0x2a525025271e314824418820c2)] [])
theorem t60621_ok : checkTreeNode 11 72 9 [6,1,0,5,0,2,8,4,0,3] [] [] t60621 = true := by
  decide +kernel
def t60620 : CertTree := (.branch false t98608 [(2,t98609),(6,t98610),(8,t98611)])
theorem t60620_ok : checkTreeNode 11 72 9 [6,1,0,5,8,2,0,4,0,3] [] [] t60620 = true := by
  dsimp only [t60620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98608_ok,t98609_ok,t98610_ok,t98611_ok]
  decide +kernel
def t60619 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60619_ok : checkTreeNode 11 72 9 [6,1,8,5,0,2,0,4,0,3] [] [] t60619 = true := by
  decide +kernel
def t60618 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60618_ok : checkTreeNode 11 72 9 [6,1,0,5,0,2,0,4,0,3] [8] [] t60618 = true := by
  decide +kernel
def t60617 : CertTree := (.conflictDup 5 7 8 10)
theorem t60617_ok : checkTreeNode 11 72 9 [5,1,0,0,0,2,8,4,7,3] [] [] t60617 = true := by
  decide +kernel
def t60616 : CertTree := (.conflictDup 4 6 8 10)
theorem t60616_ok : checkTreeNode 11 72 9 [5,1,0,0,8,2,0,4,7,3] [] [] t60616 = true := by
  decide +kernel
def t60615 : CertTree := (.branch false t98604 [(2,t98605),(4,t98606),(6,t98607)])
theorem t60615_ok : checkTreeNode 11 72 9 [5,1,0,8,0,2,0,4,7,3] [] [] t60615 = true := by
  dsimp only [t60615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98604_ok,t98605_ok,t98606_ok,t98607_ok]
  decide +kernel
def t60614 : CertTree := (.conflictDup 0 3 7 10)
theorem t60614_ok : checkTreeNode 11 72 9 [5,1,8,0,0,2,0,4,7,3] [] [] t60614 = true := by
  decide +kernel
def t60613 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60613_ok : checkTreeNode 11 72 9 [5,1,0,0,0,2,0,4,7,3] [8] [] t60613 = true := by
  decide +kernel
def t60612 : CertTree := (.advance 4 6 t98603)
theorem t60612_ok : checkTreeNode 11 72 9 [5,1,0,0,7,2,0,4,8,3] [] [] t60612 = true := by
  dsimp only [t60612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98603_ok]
  decide +kernel
def t60611 : CertTree := (.dual 9999 [(1333,p 0x2a5250292712930f24418820c2),(667,p 0x1294891c318818c2)] [])
theorem t60611_ok : checkTreeNode 11 72 9 [5,1,0,0,7,2,8,4,0,3] [] [] t60611 = true := by
  decide +kernel
def t60610 : CertTree := (.advance 4 6 t98602)
theorem t60610_ok : checkTreeNode 11 72 9 [5,1,0,8,7,2,0,4,0,3] [] [] t60610 = true := by
  dsimp only [t60610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98602_ok]
  decide +kernel
def t60609 : CertTree := (.conflictDup 1 3 4 6)
theorem t60609_ok : checkTreeNode 11 72 9 [5,1,8,0,7,2,0,4,0,3] [] [] t60609 = true := by
  decide +kernel
def t60608 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t60608_ok : checkTreeNode 11 72 9 [5,1,0,0,7,2,0,4,0,3] [8] [] t60608 = true := by
  decide +kernel
def t60607 : CertTree := (.branch false t98598 [(2,t98599),(4,t98600),(6,t98601)])
theorem t60607_ok : checkTreeNode 11 72 9 [5,1,0,7,0,2,0,4,8,3] [] [] t60607 = true := by
  dsimp only [t60607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98598_ok,t98599_ok,t98600_ok,t98601_ok]
  decide +kernel
def t60606 : CertTree := (.dual 10001 [(217,p 0x54a4a0524e292622414834618820c2),(870,p 0x54a4a0524e252622314824418820c2),(435,p 0x2a525025271e314824418820c2)] [])
theorem t60606_ok : checkTreeNode 11 72 9 [5,1,0,7,0,2,8,4,0,3] [] [] t60606 = true := by
  decide +kernel
def t60605 : CertTree := (.branch false t98594 [(2,t98595),(6,t98596),(8,t98597)])
theorem t60605_ok : checkTreeNode 11 72 9 [5,1,0,7,8,2,0,4,0,3] [] [] t60605 = true := by
  dsimp only [t60605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98594_ok,t98595_ok,t98596_ok,t98597_ok]
  decide +kernel
def t60604 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t60604_ok : checkTreeNode 11 72 9 [5,1,8,7,0,2,0,4,0,3] [] [] t60604 = true := by
  decide +kernel
def t60603 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60603_ok : checkTreeNode 11 72 9 [5,1,0,7,0,2,0,4,0,3] [8] [] t60603 = true := by
  decide +kernel
def t60602 : CertTree := (.branch false t98589 [(3,t98590),(4,t98591),(6,t98592),(8,t98593)])
theorem t60602_ok : checkTreeNode 11 72 9 [5,1,7,0,0,2,0,4,0,3] [] [] t60602 = true := by
  dsimp only [t60602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98589_ok,t98590_ok,t98591_ok,t98592_ok,t98593_ok]
  decide +kernel
def t30938 : CertTree := (.conflictDup 5 7 7 9)
theorem t30938_ok : checkTreeNode 11 72 8 [0,1,0,6,0,2,7,4,5,3] [] [] t30938 = true := by
  decide +kernel
def t30937 : CertTree := (.conflictDup 4 6 7 9)
theorem t30937_ok : checkTreeNode 11 72 8 [0,1,0,6,7,2,0,4,5,3] [] [] t30937 = true := by
  decide +kernel
def t30936 : CertTree := (.conflictDup 1 3 8 10)
theorem t30936_ok : checkTreeNode 11 72 8 [0,1,7,6,0,2,0,4,5,3] [] [] t30936 = true := by
  decide +kernel
def t30935 : CertTree := (.conflictDup 0 2 8 10)
theorem t30935_ok : checkTreeNode 11 72 8 [7,1,0,6,0,2,0,4,5,3] [] [] t30935 = true := by
  decide +kernel
def t30934 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30934_ok : checkTreeNode 11 72 8 [0,1,0,6,0,2,0,4,5,3] [7] [] t30934 = true := by
  decide +kernel
def t30933 : CertTree := (.conflictDup 5 7 8 10)
theorem t30933_ok : checkTreeNode 11 72 8 [0,1,0,5,0,2,7,4,6,3] [] [] t30933 = true := by
  decide +kernel
def t30932 : CertTree := (.conflictDup 4 6 8 10)
theorem t30932_ok : checkTreeNode 11 72 8 [0,1,0,5,7,2,0,4,6,3] [] [] t30932 = true := by
  decide +kernel
def t30931 : CertTree := (.conflictDup 1 4 7 10)
theorem t30931_ok : checkTreeNode 11 72 8 [0,1,7,5,0,2,0,4,6,3] [] [] t30931 = true := by
  decide +kernel
def t30930 : CertTree := (.advance 0 2 t60623)
theorem t30930_ok : checkTreeNode 11 72 8 [7,1,0,5,0,2,0,4,6,3] [] [] t30930 = true := by
  dsimp only [t30930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60623_ok]
  decide +kernel
def t30929 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30929_ok : checkTreeNode 11 72 8 [0,1,0,5,0,2,0,4,6,3] [7] [] t30929 = true := by
  decide +kernel
def t30928 : CertTree := (.branch false t60618 [(2,t60619),(4,t60620),(6,t60621),(8,t60622)])
theorem t30928_ok : checkTreeNode 11 72 8 [6,1,0,5,0,2,0,4,0,3] [] [] t30928 = true := by
  dsimp only [t30928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60618_ok,t60619_ok,t60620_ok,t60621_ok,t60622_ok]
  decide +kernel
def t30927 : CertTree := (.branch false t60613 [(2,t60614),(3,t60615),(4,t60616),(6,t60617)])
theorem t30927_ok : checkTreeNode 11 72 8 [5,1,0,0,0,2,0,4,7,3] [] [] t30927 = true := by
  dsimp only [t30927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60613_ok,t60614_ok,t60615_ok,t60616_ok,t60617_ok]
  decide +kernel
def t30926 : CertTree := (.dual 5001 [(139,p 0xa94940a49c524c45134618830c2),(347,p 0xa94940a49c524c44d24418820c2),(139,p 0x54a4a04a4e3cd24418820c2),(139,p 0x2a4a503491c318818c2)] [])
theorem t30926_ok : checkTreeNode 11 72 8 [5,1,0,0,0,2,7,4,0,3] [] [] t30926 = true := by
  decide +kernel
def t30925 : CertTree := (.branch false t60608 [(2,t60609),(3,t60610),(6,t60611),(8,t60612)])
theorem t30925_ok : checkTreeNode 11 72 8 [5,1,0,0,7,2,0,4,0,3] [] [] t30925 = true := by
  dsimp only [t30925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60608_ok,t60609_ok,t60610_ok,t60611_ok,t60612_ok]
  decide +kernel
def t30924 : CertTree := (.branch false t60603 [(2,t60604),(4,t60605),(6,t60606),(8,t60607)])
theorem t30924_ok : checkTreeNode 11 72 8 [5,1,0,7,0,2,0,4,0,3] [] [] t30924 = true := by
  dsimp only [t30924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60603_ok,t60604_ok,t60605_ok,t60606_ok,t60607_ok]
  decide +kernel
def t30923 : CertTree := (.advance 1 3 t60602)
theorem t30923_ok : checkTreeNode 11 72 8 [5,1,7,0,0,2,0,4,0,3] [] [] t30923 = true := by
  dsimp only [t30923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60602_ok]
  decide +kernel
def t30922 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t30922_ok : checkTreeNode 11 72 8 [5,1,0,0,0,2,0,4,0,3] [7] [] t30922 = true := by
  decide +kernel
def t12892 : CertTree := (.conflictDup 5 7 8 10)
theorem t12892_ok : checkTreeNode 11 72 7 [0,1,0,0,0,2,6,4,5,3] [] [] t12892 = true := by
  decide +kernel
def t12891 : CertTree := (.conflictDup 4 6 8 10)
theorem t12891_ok : checkTreeNode 11 72 7 [0,1,0,0,6,2,0,4,5,3] [] [] t12891 = true := by
  decide +kernel
def t12890 : CertTree := (.branch false t30934 [(0,t30935),(2,t30936),(4,t30937),(6,t30938)])
theorem t12890_ok : checkTreeNode 11 72 7 [0,1,0,6,0,2,0,4,5,3] [] [] t12890 = true := by
  dsimp only [t12890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30934_ok,t30935_ok,t30936_ok,t30937_ok,t30938_ok]
  decide +kernel
def t12889 : CertTree := (.dual 10000 [(526,p 0x2a49cc3cd18830c4109),(1579,p 0x1e39cc3491083084107),(1053,p 0xf1ce60c5287)] [])
theorem t12889_ok : checkTreeNode 11 72 7 [0,1,6,0,0,2,0,4,5,3] [] [] t12889 = true := by
  decide +kernel
def t12888 : CertTree := (.dual 2 [(1,p 0xf1ce61a48e18c4),(1,p 0x2108)] [])
theorem t12888_ok : checkTreeNode 11 72 7 [6,1,0,0,0,2,0,4,5,3] [] [] t12888 = true := by
  decide +kernel
def t12887 : CertTree := (.dual 30 [(1,p 0x54a39889e68a310b),(2,p 0x54839879a5883109),(2,p 0x3c73986963863107),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t12887_ok : checkTreeNode 11 72 7 [0,1,0,0,0,2,0,4,5,3] [6] [] t12887 = true := by
  decide +kernel
def t12886 : CertTree := (.dual 16 [(1,p 0x2a51cc28e51e68c310b),(1,p 0xf1ce6163863107),(1,p 0x1ce7163863105),(3,p 0x5)] [])
theorem t12886_ok : checkTreeNode 11 72 7 [0,1,0,0,5,2,0,4,6,3] [] [] t12886 = true := by
  decide +kernel
def t12885 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t12885_ok : checkTreeNode 11 72 7 [0,1,0,0,5,2,6,4,0,3] [] [] t12885 = true := by
  decide +kernel
def t12884 : CertTree := (.dual 9997 [(583,p 0xa94941528e614728939068c310d),(250,p 0x54a4a0890730739468c310d),(646,p 0xa949405)] [])
theorem t12884_ok : checkTreeNode 11 72 7 [0,1,0,6,5,2,0,4,0,3] [] [] t12884 = true := by
  decide +kernel
def t12883 : CertTree := (.conflictDup 1 3 4 6)
theorem t12883_ok : checkTreeNode 11 72 7 [0,1,6,0,5,2,0,4,0,3] [] [] t12883 = true := by
  decide +kernel
def t12882 : CertTree := (.conflictDup 0 2 4 6)
theorem t12882_ok : checkTreeNode 11 72 7 [6,1,0,0,5,2,0,4,0,3] [] [] t12882 = true := by
  decide +kernel
def t12881 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t12881_ok : checkTreeNode 11 72 7 [0,1,0,0,5,2,0,4,0,3] [6] [] t12881 = true := by
  decide +kernel
def t12880 : CertTree := (.branch false t30929 [(0,t30930),(2,t30931),(4,t30932),(6,t30933)])
theorem t12880_ok : checkTreeNode 11 72 7 [0,1,0,5,0,2,0,4,6,3] [] [] t12880 = true := by
  dsimp only [t12880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30929_ok,t30930_ok,t30931_ok,t30932_ok,t30933_ok]
  decide +kernel
def t12879 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t12879_ok : checkTreeNode 11 72 7 [0,1,0,5,0,2,6,4,0,3] [] [] t12879 = true := by
  decide +kernel
def t12878 : CertTree := (.dual 9997 [(583,p 0xa94941528e614728939068c310d),(250,p 0x54a4a0890730739468c310d),(646,p 0xa949405)] [])
theorem t12878_ok : checkTreeNode 11 72 7 [0,1,0,5,6,2,0,4,0,3] [] [] t12878 = true := by
  decide +kernel
def t12877 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12877_ok : checkTreeNode 11 72 7 [0,1,6,5,0,2,0,4,0,3] [] [] t12877 = true := by
  decide +kernel
def t12876 : CertTree := (.advance 0 2 t30928)
theorem t12876_ok : checkTreeNode 11 72 7 [6,1,0,5,0,2,0,4,0,3] [] [] t12876 = true := by
  dsimp only [t12876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30928_ok]
  decide +kernel
def t12875 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12875_ok : checkTreeNode 11 72 7 [0,1,0,5,0,2,0,4,0,3] [6] [] t12875 = true := by
  decide +kernel
def t12874 : CertTree := (.branch false t30922 [(2,t30923),(3,t30924),(4,t30925),(6,t30926),(8,t30927)])
theorem t12874_ok : checkTreeNode 11 72 7 [5,1,0,0,0,2,0,4,0,3] [] [] t12874 = true := by
  dsimp only [t12874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30922_ok,t30923_ok,t30924_ok,t30925_ok,t30926_ok,t30927_ok]
  decide +kernel
def t4106 : CertTree := (.branch false t12887 [(0,t12888),(2,t12889),(3,t12890),(4,t12891),(6,t12892)])
theorem t4106_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,0,4,5,3] [] [] t4106 = true := by
  dsimp only [t4106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12887_ok,t12888_ok,t12889_ok,t12890_ok,t12891_ok,t12892_ok]
  decide +kernel
def t4105 : CertTree := (.dual 10002 [(313,p 0x15292814938a49889e68a310b),(937,p 0x15292814938a49889e4883109),(4688,p 0x3)] [])
theorem t4105_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,5,4,0,3] [] [] t4105 = true := by
  decide +kernel
def t4104 : CertTree := (.branch false t12881 [(0,t12882),(2,t12883),(3,t12884),(6,t12885),(8,t12886)])
theorem t4104_ok : checkTreeNode 11 72 6 [0,1,0,0,5,2,0,4,0,3] [] [] t4104 = true := by
  dsimp only [t4104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12881_ok,t12882_ok,t12883_ok,t12884_ok,t12885_ok,t12886_ok]
  decide +kernel
def t4103 : CertTree := (.branch false t12875 [(0,t12876),(2,t12877),(4,t12878),(6,t12879),(8,t12880)])
theorem t4103_ok : checkTreeNode 11 72 6 [0,1,0,5,0,2,0,4,0,3] [] [] t4103 = true := by
  dsimp only [t4103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12875_ok,t12876_ok,t12877_ok,t12878_ok,t12879_ok,t12880_ok]
  decide +kernel
def t4102 : CertTree := (.dual 50 [(1,p 0x1529282a51cc44d18830c4109),(10,p 0x1529282241cc34b1083084107),(2,p 0x25290c5285),(6,p 0xa5285)] [])
theorem t4102_ok : checkTreeNode 11 72 6 [0,1,5,0,0,2,0,4,0,3] [] [] t4102 = true := by
  decide +kernel
def t4101 : CertTree := (.advance 0 2 t12874)
theorem t4101_ok : checkTreeNode 11 72 6 [5,1,0,0,0,2,0,4,0,3] [] [] t4101 = true := by
  dsimp only [t4101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12874_ok]
  decide +kernel
def t4100 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e68a310b),(2,p 0x2a525054839879a5883109),(2,p 0x2a52503c73986963863107),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t4100_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,0,4,0,3] [5] [] t4100 = true := by
  decide +kernel
def t969 : CertTree := (.branch false t4100 [(0,t4101),(2,t4102),(3,t4103),(4,t4104),(6,t4105),(8,t4106)])
theorem t969_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,0,4,0,3] [] [] t969 = true := by
  dsimp only [t969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4100_ok,t4101_ok,t4102_ok,t4103_ok,t4104_ok,t4105_ok,t4106_ok]
  decide +kernel
end Pure11L72
