import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206123 : CertTree := (.conflictDup 4 7 7 11)
theorem t206123_ok : checkTreeNode 12 85 15 [1,4,6,0,8,7,13,9,3,14,2] [] [] t206123 = true := by
  decide +kernel
def t206122 : CertTree := (.conflictDup 0 4 6 9)
theorem t206122_ok : checkTreeNode 12 85 15 [1,4,6,14,8,7,13,9,3,0,2] [] [] t206122 = true := by
  decide +kernel
def t206121 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t206121_ok : checkTreeNode 12 85 15 [1,4,6,0,8,7,13,9,3,0,2] [14] [] t206121 = true := by
  decide +kernel
def t206120 : CertTree := (.conflictDup 4 7 7 11)
theorem t206120_ok : checkTreeNode 12 85 15 [1,4,6,0,7,8,13,9,3,14,2] [] [] t206120 = true := by
  decide +kernel
def t206119 : CertTree := (.conflictDup 0 4 6 9)
theorem t206119_ok : checkTreeNode 12 85 15 [1,4,6,14,7,8,13,9,3,0,2] [] [] t206119 = true := by
  decide +kernel
def t206118 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t206118_ok : checkTreeNode 12 85 15 [1,4,6,0,7,8,13,9,3,0,2] [14] [] t206118 = true := by
  decide +kernel
def t196681 : CertTree := (.conflictDup 7 9 9 11)
theorem t196681_ok : checkTreeNode 12 85 14 [1,4,6,0,8,9,7,12,3,13,2] [] [] t196681 = true := by
  decide +kernel
def t196680 : CertTree := (.conflictDup 2 4 6 8)
theorem t196680_ok : checkTreeNode 12 85 14 [1,4,6,13,8,9,7,12,3,0,2] [] [] t196680 = true := by
  decide +kernel
def t196679 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t196679_ok : checkTreeNode 12 85 14 [1,4,6,0,8,9,7,12,3,0,2] [13] [] t196679 = true := by
  decide +kernel
def t196678 : CertTree := (.conflictDup 4 6 9 11)
theorem t196678_ok : checkTreeNode 12 85 14 [1,4,6,0,8,7,0,9,3,13,2] [] [] t196678 = true := by
  decide +kernel
def t196677 : CertTree := (.branch false t206121 [(3,t206122),(9,t206123)])
theorem t196677_ok : checkTreeNode 12 85 14 [1,4,6,0,8,7,13,9,3,0,2] [] [] t196677 = true := by
  dsimp only [t196677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206121_ok,t206122_ok,t206123_ok]
  decide +kernel
def t196676 : CertTree := (.dual 7 [(1,p 0x5cb5245a904c939839ca)] [])
theorem t196676_ok : checkTreeNode 12 85 14 [1,4,6,13,8,7,0,9,3,0,2] [] [] t196676 = true := by
  decide +kernel
def t196675 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t196675_ok : checkTreeNode 12 85 14 [1,4,6,0,8,7,0,9,3,0,2] [13] [] t196675 = true := by
  decide +kernel
def t196674 : CertTree := (.dual 10001 [(1429,p 0x1e398a2c520c2104),(1428,p 0xf18c5122106)] [])
theorem t196674_ok : checkTreeNode 12 85 14 [1,4,6,0,7,0,8,9,3,13,2] [] [] t196674 = true := by
  decide +kernel
def t196673 : CertTree := (.conflictDup 4 6 6 9)
theorem t196673_ok : checkTreeNode 12 85 14 [1,4,6,0,7,13,8,9,3,0,2] [] [] t196673 = true := by
  decide +kernel
def t196672 : CertTree := (.conflictDup 3 5 6 9)
theorem t196672_ok : checkTreeNode 12 85 14 [1,4,6,13,7,0,8,9,3,0,2] [] [] t196672 = true := by
  decide +kernel
def t196671 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t196671_ok : checkTreeNode 12 85 14 [1,4,6,0,7,0,8,9,3,0,2] [13] [] t196671 = true := by
  decide +kernel
def t196670 : CertTree := (.conflictDup 7 9 9 11)
theorem t196670_ok : checkTreeNode 12 85 14 [1,4,6,0,7,9,8,12,3,13,2] [] [] t196670 = true := by
  decide +kernel
def t196669 : CertTree := (.conflictDup 1 4 6 9)
theorem t196669_ok : checkTreeNode 12 85 14 [1,4,6,13,7,9,8,12,3,0,2] [] [] t196669 = true := by
  decide +kernel
def t196668 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t196668_ok : checkTreeNode 12 85 14 [1,4,6,0,7,9,8,12,3,0,2] [13] [] t196668 = true := by
  decide +kernel
def t196667 : CertTree := (.conflictDup 4 6 9 11)
theorem t196667_ok : checkTreeNode 12 85 14 [1,4,6,0,7,8,0,9,3,13,2] [] [] t196667 = true := by
  decide +kernel
def t196666 : CertTree := (.branch false t206118 [(3,t206119),(9,t206120)])
theorem t196666_ok : checkTreeNode 12 85 14 [1,4,6,0,7,8,13,9,3,0,2] [] [] t196666 = true := by
  dsimp only [t196666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206118_ok,t206119_ok,t206120_ok]
  decide +kernel
def t196665 : CertTree := (.dual 7 [(1,p 0x5cb5245a904c939839ca)] [])
theorem t196665_ok : checkTreeNode 12 85 14 [1,4,6,13,7,8,0,9,3,0,2] [] [] t196665 = true := by
  decide +kernel
def t196664 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t196664_ok : checkTreeNode 12 85 14 [1,4,6,0,7,8,0,9,3,0,2] [13] [] t196664 = true := by
  decide +kernel
def t176615 : CertTree := (.conflictDup 4 6 8 11)
theorem t176615_ok : checkTreeNode 12 85 13 [1,4,6,0,9,8,7,0,3,12,2] [] [] t176615 = true := by
  decide +kernel
def t176614 : CertTree := (.conflictDup 5 7 7 9)
theorem t176614_ok : checkTreeNode 12 85 13 [1,4,6,0,9,8,7,12,3,0,2] [] [] t176614 = true := by
  decide +kernel
def t176613 : CertTree := (.dual 4 [(1,p 0x172d49264a0e)] [])
theorem t176613_ok : checkTreeNode 12 85 13 [1,4,6,12,9,8,7,0,3,0,2] [] [] t176613 = true := by
  decide +kernel
def t176612 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176612_ok : checkTreeNode 12 85 13 [1,4,6,0,9,8,7,0,3,0,2] [12] [] t176612 = true := by
  decide +kernel
def t176611 : CertTree := (.conflictDup 4 6 8 11)
theorem t176611_ok : checkTreeNode 12 85 13 [1,4,6,0,8,9,7,0,3,12,2] [] [] t176611 = true := by
  decide +kernel
def t176610 : CertTree := (.branch false t196679 [(3,t196680),(9,t196681)])
theorem t176610_ok : checkTreeNode 12 85 13 [1,4,6,0,8,9,7,12,3,0,2] [] [] t176610 = true := by
  dsimp only [t176610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196679_ok,t196680_ok,t196681_ok]
  decide +kernel
def t176609 : CertTree := (.dual 4 [(1,p 0x172d49264a0e)] [])
theorem t176609_ok : checkTreeNode 12 85 13 [1,4,6,12,8,9,7,0,3,0,2] [] [] t176609 = true := by
  decide +kernel
def t176608 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176608_ok : checkTreeNode 12 85 13 [1,4,6,0,8,9,7,0,3,0,2] [12] [] t176608 = true := by
  decide +kernel
def t176607 : CertTree := (.conflictDup 5 7 8 10)
theorem t176607_ok : checkTreeNode 12 85 13 [1,4,6,0,9,7,8,0,3,12,2] [] [] t176607 = true := by
  decide +kernel
def t176606 : CertTree := (.conflictDup 5 7 7 9)
theorem t176606_ok : checkTreeNode 12 85 13 [1,4,6,0,9,7,8,12,3,0,2] [] [] t176606 = true := by
  decide +kernel
def t176605 : CertTree := (.dual 4 [(1,p 0x172d49264a0e)] [])
theorem t176605_ok : checkTreeNode 12 85 13 [1,4,6,12,9,7,8,0,3,0,2] [] [] t176605 = true := by
  decide +kernel
def t176604 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176604_ok : checkTreeNode 12 85 13 [1,4,6,0,9,7,8,0,3,0,2] [12] [] t176604 = true := by
  decide +kernel
def t176603 : CertTree := (.branch false t196675 [(3,t196676),(6,t196677),(9,t196678)])
theorem t176603_ok : checkTreeNode 12 85 13 [1,4,6,0,8,7,0,9,3,0,2] [] [] t176603 = true := by
  dsimp only [t176603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196675_ok,t196676_ok,t196677_ok,t196678_ok]
  decide +kernel
def t176602 : CertTree := (.conflictDup 4 6 8 10)
theorem t176602_ok : checkTreeNode 12 85 13 [1,4,6,0,8,7,9,0,3,12,2] [] [] t176602 = true := by
  decide +kernel
def t176601 : CertTree := (.conflictDup 4 6 7 9)
theorem t176601_ok : checkTreeNode 12 85 13 [1,4,6,0,8,7,9,12,3,0,2] [] [] t176601 = true := by
  decide +kernel
def t176600 : CertTree := (.dual 4 [(1,p 0x172d49264a0e)] [])
theorem t176600_ok : checkTreeNode 12 85 13 [1,4,6,12,8,7,9,0,3,0,2] [] [] t176600 = true := by
  decide +kernel
def t176599 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176599_ok : checkTreeNode 12 85 13 [1,4,6,0,8,7,9,0,3,0,2] [12] [] t176599 = true := by
  decide +kernel
def t176598 : CertTree := (.branch false t196671 [(3,t196672),(5,t196673),(9,t196674)])
theorem t176598_ok : checkTreeNode 12 85 13 [1,4,6,0,7,0,8,9,3,0,2] [] [] t176598 = true := by
  dsimp only [t176598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196671_ok,t196672_ok,t196673_ok,t196674_ok]
  decide +kernel
def t176597 : CertTree := (.conflictDup 5 7 8 11)
theorem t176597_ok : checkTreeNode 12 85 13 [1,4,6,0,7,9,8,0,3,12,2] [] [] t176597 = true := by
  decide +kernel
def t176596 : CertTree := (.branch false t196668 [(3,t196669),(9,t196670)])
theorem t176596_ok : checkTreeNode 12 85 13 [1,4,6,0,7,9,8,12,3,0,2] [] [] t176596 = true := by
  dsimp only [t176596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196668_ok,t196669_ok,t196670_ok]
  decide +kernel
def t176595 : CertTree := (.dual 4 [(1,p 0x172d49264a0e)] [])
theorem t176595_ok : checkTreeNode 12 85 13 [1,4,6,12,7,9,8,0,3,0,2] [] [] t176595 = true := by
  decide +kernel
def t176594 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176594_ok : checkTreeNode 12 85 13 [1,4,6,0,7,9,8,0,3,0,2] [12] [] t176594 = true := by
  decide +kernel
def t176593 : CertTree := (.branch false t196664 [(3,t196665),(6,t196666),(9,t196667)])
theorem t176593_ok : checkTreeNode 12 85 13 [1,4,6,0,7,8,0,9,3,0,2] [] [] t176593 = true := by
  dsimp only [t176593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196664_ok,t196665_ok,t196666_ok,t196667_ok]
  decide +kernel
def t176592 : CertTree := (.conflictDup 5 7 8 11)
theorem t176592_ok : checkTreeNode 12 85 13 [1,4,6,0,7,8,9,0,3,12,2] [] [] t176592 = true := by
  decide +kernel
def t176591 : CertTree := (.conflictDup 4 6 7 9)
theorem t176591_ok : checkTreeNode 12 85 13 [1,4,6,0,7,8,9,12,3,0,2] [] [] t176591 = true := by
  decide +kernel
def t176590 : CertTree := (.dual 4 [(1,p 0x172d49264a0e)] [])
theorem t176590_ok : checkTreeNode 12 85 13 [1,4,6,12,7,8,9,0,3,0,2] [] [] t176590 = true := by
  decide +kernel
def t176589 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176589_ok : checkTreeNode 12 85 13 [1,4,6,0,7,8,9,0,3,0,2] [12] [] t176589 = true := by
  decide +kernel
def t175919 : CertTree := (.conflictDup 5 7 8 11)
theorem t175919_ok : checkTreeNode 12 85 13 [1,4,0,10,8,7,12,3,6,11,2] [] [] t175919 = true := by
  decide +kernel
def t175918 : CertTree := (.conflictDup 0 3 8 10)
theorem t175918_ok : checkTreeNode 12 85 13 [1,4,12,10,8,7,0,3,6,11,2] [] [] t175918 = true := by
  decide +kernel
def t175917 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t175917_ok : checkTreeNode 12 85 13 [1,4,0,10,8,7,0,3,6,11,2] [12] [] t175917 = true := by
  decide +kernel
def t175916 : CertTree := (.conflictDup 5 7 7 11)
theorem t175916_ok : checkTreeNode 12 85 13 [1,4,0,7,8,10,12,3,6,11,2] [] [] t175916 = true := by
  decide +kernel
def t175915 : CertTree := (.conflictDup 2 4 8 11)
theorem t175915_ok : checkTreeNode 12 85 13 [1,4,12,7,8,10,0,3,6,11,2] [] [] t175915 = true := by
  decide +kernel
def t175914 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t175914_ok : checkTreeNode 12 85 13 [1,4,0,7,8,10,0,3,6,11,2] [12] [] t175914 = true := by
  decide +kernel
def t143372 : CertTree := (.branch false t176612 [(3,t176613),(7,t176614),(9,t176615)])
theorem t143372_ok : checkTreeNode 12 85 12 [1,4,6,0,9,8,7,0,3,0,2] [] [] t143372 = true := by
  dsimp only [t143372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176612_ok,t176613_ok,t176614_ok,t176615_ok]
  decide +kernel
def t143371 : CertTree := (.branch false t176608 [(3,t176609),(7,t176610),(9,t176611)])
theorem t143371_ok : checkTreeNode 12 85 12 [1,4,6,0,8,9,7,0,3,0,2] [] [] t143371 = true := by
  dsimp only [t143371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176608_ok,t176609_ok,t176610_ok,t176611_ok]
  decide +kernel
def t143370 : CertTree := (.branch false t176604 [(3,t176605),(7,t176606),(9,t176607)])
theorem t143370_ok : checkTreeNode 12 85 12 [1,4,6,0,9,7,8,0,3,0,2] [] [] t143370 = true := by
  dsimp only [t143370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176604_ok,t176605_ok,t176606_ok,t176607_ok]
  decide +kernel
def t143369 : CertTree := (.advance 7 9 t176603)
theorem t143369_ok : checkTreeNode 12 85 12 [1,4,6,0,8,7,0,9,3,0,2] [] [] t143369 = true := by
  dsimp only [t143369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176603_ok]
  decide +kernel
def t143368 : CertTree := (.branch false t176599 [(3,t176600),(7,t176601),(9,t176602)])
theorem t143368_ok : checkTreeNode 12 85 12 [1,4,6,0,8,7,9,0,3,0,2] [] [] t143368 = true := by
  dsimp only [t143368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176599_ok,t176600_ok,t176601_ok,t176602_ok]
  decide +kernel
def t143367 : CertTree := (.advance 7 9 t176598)
theorem t143367_ok : checkTreeNode 12 85 12 [1,4,6,0,7,0,8,9,3,0,2] [] [] t143367 = true := by
  dsimp only [t143367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176598_ok]
  decide +kernel
def t143366 : CertTree := (.branch false t176594 [(3,t176595),(7,t176596),(9,t176597)])
theorem t143366_ok : checkTreeNode 12 85 12 [1,4,6,0,7,9,8,0,3,0,2] [] [] t143366 = true := by
  dsimp only [t143366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176594_ok,t176595_ok,t176596_ok,t176597_ok]
  decide +kernel
def t143365 : CertTree := (.advance 7 9 t176593)
theorem t143365_ok : checkTreeNode 12 85 12 [1,4,6,0,7,8,0,9,3,0,2] [] [] t143365 = true := by
  dsimp only [t143365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176593_ok]
  decide +kernel
def t143364 : CertTree := (.branch false t176589 [(3,t176590),(7,t176591),(9,t176592)])
theorem t143364_ok : checkTreeNode 12 85 12 [1,4,6,0,7,8,9,0,3,0,2] [] [] t143364 = true := by
  dsimp only [t143364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176589_ok,t176590_ok,t176591_ok,t176592_ok]
  decide +kernel
def t142333 : CertTree := (.conflictDup 5 7 8 11)
theorem t142333_ok : checkTreeNode 12 85 12 [1,4,0,0,8,7,11,3,6,10,2] [] [] t142333 = true := by
  decide +kernel
def t142332 : CertTree := (.conflictDup 3 5 7 10)
theorem t142332_ok : checkTreeNode 12 85 12 [1,4,0,11,8,7,0,3,6,10,2] [] [] t142332 = true := by
  decide +kernel
def t142331 : CertTree := (.conflictDup 0 3 8 10)
theorem t142331_ok : checkTreeNode 12 85 12 [1,4,11,0,8,7,0,3,6,10,2] [] [] t142331 = true := by
  decide +kernel
def t142330 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t142330_ok : checkTreeNode 12 85 12 [1,4,0,0,8,7,0,3,6,10,2] [11] [] t142330 = true := by
  decide +kernel
def t142329 : CertTree := (.branch false t175917 [(2,t175918),(6,t175919)])
theorem t142329_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,0,3,6,11,2] [] [] t142329 = true := by
  dsimp only [t142329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175917_ok,t175918_ok,t175919_ok]
  decide +kernel
def t142328 : CertTree := (.conflictDup 3 5 5 7)
theorem t142328_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,11,3,6,0,2] [] [] t142328 = true := by
  decide +kernel
def t142327 : CertTree := (.conflictDup 1 3 4 6)
theorem t142327_ok : checkTreeNode 12 85 12 [1,4,11,10,8,7,0,3,6,0,2] [] [] t142327 = true := by
  decide +kernel
def t142326 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142326_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,0,3,6,0,2] [11] [] t142326 = true := by
  decide +kernel
def t142325 : CertTree := (.conflictDup 4 6 8 10)
theorem t142325_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,0,3,6,11,2] [] [] t142325 = true := by
  decide +kernel
def t142324 : CertTree := (.conflictDup 3 5 5 7)
theorem t142324_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,11,3,6,0,2] [] [] t142324 = true := by
  decide +kernel
def t142323 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t142323_ok : checkTreeNode 12 85 12 [1,4,11,8,10,7,0,3,6,0,2] [] [] t142323 = true := by
  decide +kernel
def t142322 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142322_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,0,3,6,0,2] [11] [] t142322 = true := by
  decide +kernel
def t142321 : CertTree := (.conflictDup 5 7 7 10)
theorem t142321_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,11,3,6,10,2] [] [] t142321 = true := by
  decide +kernel
def t142320 : CertTree := (.conflictDup 3 5 8 11)
theorem t142320_ok : checkTreeNode 12 85 12 [1,4,0,11,7,8,0,3,6,10,2] [] [] t142320 = true := by
  decide +kernel
def t142319 : CertTree := (.conflictDup 0 3 8 10)
theorem t142319_ok : checkTreeNode 12 85 12 [1,4,11,0,7,8,0,3,6,10,2] [] [] t142319 = true := by
  decide +kernel
def t142318 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t142318_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,0,3,6,10,2] [11] [] t142318 = true := by
  decide +kernel
def t142317 : CertTree := (.conflictDup 3 5 8 10)
theorem t142317_ok : checkTreeNode 12 85 12 [1,4,0,10,7,8,0,3,6,11,2] [] [] t142317 = true := by
  decide +kernel
def t142316 : CertTree := (.dual 10002 [(714,p 0xb96a48b5205a8e2c418820c2),(715,p 0x5cb5245a9024418820c2)] [])
theorem t142316_ok : checkTreeNode 12 85 12 [1,4,0,10,7,8,11,3,6,0,2] [] [] t142316 = true := by
  decide +kernel
def t142315 : CertTree := (.conflictDup 1 3 4 6)
theorem t142315_ok : checkTreeNode 12 85 12 [1,4,11,10,7,8,0,3,6,0,2] [] [] t142315 = true := by
  decide +kernel
def t142314 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142314_ok : checkTreeNode 12 85 12 [1,4,0,10,7,8,0,3,6,0,2] [11] [] t142314 = true := by
  decide +kernel
def t142313 : CertTree := (.dual 10003 [(714,p 0x4c831431882c418820c2),(715,p 0x44731431882c418820c2)] [])
theorem t142313_ok : checkTreeNode 12 85 12 [1,4,0,8,7,0,11,3,6,10,2] [] [] t142313 = true := by
  decide +kernel
def t142312 : CertTree := (.conflictDup 4 6 8 11)
theorem t142312_ok : checkTreeNode 12 85 12 [1,4,0,8,7,11,0,3,6,10,2] [] [] t142312 = true := by
  decide +kernel
def t142311 : CertTree := (.conflictDup 0 3 8 10)
theorem t142311_ok : checkTreeNode 12 85 12 [1,4,11,8,7,0,0,3,6,10,2] [] [] t142311 = true := by
  decide +kernel
def t142310 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t142310_ok : checkTreeNode 12 85 12 [1,4,0,8,7,0,0,3,6,10,2] [11] [] t142310 = true := by
  decide +kernel
def t142309 : CertTree := (.conflictDup 4 6 8 10)
theorem t142309_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,0,3,6,11,2] [] [] t142309 = true := by
  decide +kernel
def t142308 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t142308_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,11,3,6,0,2] [] [] t142308 = true := by
  decide +kernel
def t142307 : CertTree := (.conflictDup 1 3 3 5)
theorem t142307_ok : checkTreeNode 12 85 12 [1,4,11,8,7,10,0,3,6,0,2] [] [] t142307 = true := by
  decide +kernel
def t142306 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142306_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,0,3,6,0,2] [11] [] t142306 = true := by
  decide +kernel
def t142305 : CertTree := (.conflictDup 0 3 9 11)
theorem t142305_ok : checkTreeNode 12 85 12 [1,4,8,0,7,10,0,3,6,11,2] [] [] t142305 = true := by
  decide +kernel
def t142304 : CertTree := (.dual 10000 [(833,p 0x172d4916a40a51c68a41852082902),(417,p 0x172d4916a40a51c68841842082102),(1250,p 0x5294)] [])
theorem t142304_ok : checkTreeNode 12 85 12 [1,4,8,0,7,10,11,3,6,0,2] [] [] t142304 = true := by
  decide +kernel
def t142303 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t142303_ok : checkTreeNode 12 85 12 [1,4,8,11,7,10,0,3,6,0,2] [] [] t142303 = true := by
  decide +kernel
def t142302 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t142302_ok : checkTreeNode 12 85 12 [1,4,8,0,7,10,0,3,6,0,2] [11] [] t142302 = true := by
  decide +kernel
def t142301 : CertTree := (.conflictDup 3 5 8 10)
theorem t142301_ok : checkTreeNode 12 85 12 [1,4,0,7,10,8,0,3,6,11,2] [] [] t142301 = true := by
  decide +kernel
def t142300 : CertTree := (.dual 10002 [(714,p 0xb96a48b5205a8e2c418820c2),(715,p 0x5cb5245a9024418820c2)] [])
theorem t142300_ok : checkTreeNode 12 85 12 [1,4,0,7,10,8,11,3,6,0,2] [] [] t142300 = true := by
  decide +kernel
def t142299 : CertTree := (.conflictDup 2 4 4 6)
theorem t142299_ok : checkTreeNode 12 85 12 [1,4,11,7,10,8,0,3,6,0,2] [] [] t142299 = true := by
  decide +kernel
def t142298 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142298_ok : checkTreeNode 12 85 12 [1,4,0,7,10,8,0,3,6,0,2] [11] [] t142298 = true := by
  decide +kernel
def t142297 : CertTree := (.dual 10003 [(714,p 0x4c831431882c418820c2),(715,p 0x44731431882c418820c2)] [])
theorem t142297_ok : checkTreeNode 12 85 12 [1,4,0,7,8,0,11,3,6,10,2] [] [] t142297 = true := by
  decide +kernel
def t142296 : CertTree := (.conflictDup 4 6 7 10)
theorem t142296_ok : checkTreeNode 12 85 12 [1,4,0,7,8,11,0,3,6,10,2] [] [] t142296 = true := by
  decide +kernel
def t142295 : CertTree := (.conflictDup 2 4 8 11)
theorem t142295_ok : checkTreeNode 12 85 12 [1,4,11,7,8,0,0,3,6,10,2] [] [] t142295 = true := by
  decide +kernel
def t142294 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t142294_ok : checkTreeNode 12 85 12 [1,4,0,7,8,0,0,3,6,10,2] [11] [] t142294 = true := by
  decide +kernel
def t142293 : CertTree := (.branch false t175914 [(2,t175915),(6,t175916)])
theorem t142293_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,0,3,6,11,2] [] [] t142293 = true := by
  dsimp only [t142293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175914_ok,t175915_ok,t175916_ok]
  decide +kernel
def t142292 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t142292_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,11,3,6,0,2] [] [] t142292 = true := by
  decide +kernel
def t142291 : CertTree := (.conflictDup 2 4 4 6)
theorem t142291_ok : checkTreeNode 12 85 12 [1,4,11,7,8,10,0,3,6,0,2] [] [] t142291 = true := by
  decide +kernel
def t142290 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142290_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,0,3,6,0,2] [11] [] t142290 = true := by
  decide +kernel
def t104070 : CertTree := (.advance 0 3 t143372)
theorem t104070_ok : checkTreeNode 12 85 11 [1,4,6,0,9,8,7,0,3,0,2] [] [] t104070 = true := by
  dsimp only [t104070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143372_ok]
  decide +kernel
def t104069 : CertTree := (.advance 0 3 t143371)
theorem t104069_ok : checkTreeNode 12 85 11 [1,4,6,0,8,9,7,0,3,0,2] [] [] t104069 = true := by
  dsimp only [t104069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143371_ok]
  decide +kernel
def t104068 : CertTree := (.advance 0 3 t143370)
theorem t104068_ok : checkTreeNode 12 85 11 [1,4,6,0,9,7,8,0,3,0,2] [] [] t104068 = true := by
  dsimp only [t104068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143370_ok]
  decide +kernel
def t104067 : CertTree := (.advance 0 3 t143369)
theorem t104067_ok : checkTreeNode 12 85 11 [1,4,6,0,8,7,0,9,3,0,2] [] [] t104067 = true := by
  dsimp only [t104067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143369_ok]
  decide +kernel
def t104066 : CertTree := (.advance 0 3 t143368)
theorem t104066_ok : checkTreeNode 12 85 11 [1,4,6,0,8,7,9,0,3,0,2] [] [] t104066 = true := by
  dsimp only [t104066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143368_ok]
  decide +kernel
def t104065 : CertTree := (.advance 0 3 t143367)
theorem t104065_ok : checkTreeNode 12 85 11 [1,4,6,0,7,0,8,9,3,0,2] [] [] t104065 = true := by
  dsimp only [t104065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143367_ok]
  decide +kernel
def t104064 : CertTree := (.advance 0 3 t143366)
theorem t104064_ok : checkTreeNode 12 85 11 [1,4,6,0,7,9,8,0,3,0,2] [] [] t104064 = true := by
  dsimp only [t104064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143366_ok]
  decide +kernel
def t104063 : CertTree := (.advance 0 3 t143365)
theorem t104063_ok : checkTreeNode 12 85 11 [1,4,6,0,7,8,0,9,3,0,2] [] [] t104063 = true := by
  dsimp only [t104063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143365_ok]
  decide +kernel
def t104062 : CertTree := (.advance 0 3 t143364)
theorem t104062_ok : checkTreeNode 12 85 11 [1,4,6,0,7,8,9,0,3,0,2] [] [] t104062 = true := by
  dsimp only [t104062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143364_ok]
  decide +kernel
def t103327 : CertTree := (.branch false t142330 [(2,t142331),(3,t142332),(6,t142333)])
theorem t103327_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,0,3,6,10,2] [] [] t103327 = true := by
  dsimp only [t103327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142330_ok,t142331_ok,t142332_ok,t142333_ok]
  decide +kernel
def t103326 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t103326_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,10,3,6,0,2] [] [] t103326 = true := by
  decide +kernel
def t103325 : CertTree := (.branch false t142326 [(2,t142327),(6,t142328),(9,t142329)])
theorem t103325_ok : checkTreeNode 12 85 11 [1,4,0,10,8,7,0,3,6,0,2] [] [] t103325 = true := by
  dsimp only [t103325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142326_ok,t142327_ok,t142328_ok,t142329_ok]
  decide +kernel
def t103324 : CertTree := (.conflictDup 0 3 4 6)
theorem t103324_ok : checkTreeNode 12 85 11 [1,4,10,0,8,7,0,3,6,0,2] [] [] t103324 = true := by
  decide +kernel
def t103323 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t103323_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,0,3,6,0,2] [10] [] t103323 = true := by
  decide +kernel
def t103322 : CertTree := (.dual 6 [(1,p 0x1324e61a314824418820c2)] [])
theorem t103322_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,0,3,6,10,2] [] [] t103322 = true := by
  decide +kernel
def t103321 : CertTree := (.dual 10002 [(556,p 0x5cb5245a902d4722394824418820c2),(555,p 0x2e5a922d481e394824418820c2),(556,p 0x172d491e314824418820c2)] [])
theorem t103321_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,10,3,6,0,2] [] [] t103321 = true := by
  decide +kernel
def t103320 : CertTree := (.branch false t142322 [(2,t142323),(6,t142324),(9,t142325)])
theorem t103320_ok : checkTreeNode 12 85 11 [1,4,0,8,10,7,0,3,6,0,2] [] [] t103320 = true := by
  dsimp only [t103320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142322_ok,t142323_ok,t142324_ok,t142325_ok]
  decide +kernel
def t103319 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t103319_ok : checkTreeNode 12 85 11 [1,4,10,8,0,7,0,3,6,0,2] [] [] t103319 = true := by
  decide +kernel
def t103318 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t103318_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,0,3,6,0,2] [10] [] t103318 = true := by
  decide +kernel
def t103317 : CertTree := (.branch false t142318 [(2,t142319),(3,t142320),(6,t142321)])
theorem t103317_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,0,3,6,10,2] [] [] t103317 = true := by
  dsimp only [t103317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142318_ok,t142319_ok,t142320_ok,t142321_ok]
  decide +kernel
def t103316 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t103316_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,10,3,6,0,2] [] [] t103316 = true := by
  decide +kernel
def t103315 : CertTree := (.branch false t142314 [(2,t142315),(6,t142316),(9,t142317)])
theorem t103315_ok : checkTreeNode 12 85 11 [1,4,0,10,7,8,0,3,6,0,2] [] [] t103315 = true := by
  dsimp only [t103315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142314_ok,t142315_ok,t142316_ok,t142317_ok]
  decide +kernel
def t103314 : CertTree := (.conflictDup 0 3 4 6)
theorem t103314_ok : checkTreeNode 12 85 11 [1,4,10,0,7,8,0,3,6,0,2] [] [] t103314 = true := by
  decide +kernel
def t103313 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t103313_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,0,3,6,0,2] [10] [] t103313 = true := by
  decide +kernel
def t103312 : CertTree := (.branch false t142310 [(2,t142311),(5,t142312),(6,t142313)])
theorem t103312_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,0,3,6,10,2] [] [] t103312 = true := by
  dsimp only [t103312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142310_ok,t142311_ok,t142312_ok,t142313_ok]
  decide +kernel
def t103311 : CertTree := (.dual 10000 [(313,p 0xb96a48b5205a8e4c931439882c518828c2),(312,p 0xb96a48b5205a8e4c831431882c518828c2),(312,p 0xb96a48b5205a8e4c831431882c418820c2),(313,p 0xb96a48b5205a8e44731431882c418820c2)] [])
theorem t103311_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,10,3,6,0,2] [] [] t103311 = true := by
  decide +kernel
def t103310 : CertTree := (.branch false t142306 [(2,t142307),(6,t142308),(9,t142309)])
theorem t103310_ok : checkTreeNode 12 85 11 [1,4,0,8,7,10,0,3,6,0,2] [] [] t103310 = true := by
  dsimp only [t103310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142306_ok,t142307_ok,t142308_ok,t142309_ok]
  decide +kernel
def t103309 : CertTree := (.conflictDup 0 3 3 5)
theorem t103309_ok : checkTreeNode 12 85 11 [1,4,10,8,7,0,0,3,6,0,2] [] [] t103309 = true := by
  decide +kernel
def t103308 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t103308_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,0,3,6,0,2] [10] [] t103308 = true := by
  decide +kernel
def t103307 : CertTree := (.conflictDup 1 3 9 11)
theorem t103307_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,0,3,6,10,2] [] [] t103307 = true := by
  decide +kernel
def t103306 : CertTree := (.conflictDup 0 3 6 8)
theorem t103306_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,10,3,6,0,2] [] [] t103306 = true := by
  decide +kernel
def t103305 : CertTree := (.branch false t142302 [(3,t142303),(6,t142304),(9,t142305)])
theorem t103305_ok : checkTreeNode 12 85 11 [1,4,8,0,7,10,0,3,6,0,2] [] [] t103305 = true := by
  dsimp only [t103305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142302_ok,t142303_ok,t142304_ok,t142305_ok]
  decide +kernel
def t103304 : CertTree := (.dual 10000 [(1250,p 0x172d4916a4154483143188),(1250,p 0xa528318c)] [])
theorem t103304_ok : checkTreeNode 12 85 11 [1,4,8,10,7,0,0,3,6,0,2] [] [] t103304 = true := by
  decide +kernel
def t103303 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t103303_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,0,3,6,0,2] [10] [] t103303 = true := by
  decide +kernel
def t103302 : CertTree := (.dual 6 [(1,p 0x1324e61a314824418820c2)] [])
theorem t103302_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,0,3,6,10,2] [] [] t103302 = true := by
  decide +kernel
def t103301 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t103301_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,10,3,6,0,2] [] [] t103301 = true := by
  decide +kernel
def t103300 : CertTree := (.branch false t142298 [(2,t142299),(6,t142300),(9,t142301)])
theorem t103300_ok : checkTreeNode 12 85 11 [1,4,0,7,10,8,0,3,6,0,2] [] [] t103300 = true := by
  dsimp only [t103300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142298_ok,t142299_ok,t142300_ok,t142301_ok]
  decide +kernel
def t103299 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t103299_ok : checkTreeNode 12 85 11 [1,4,10,7,0,8,0,3,6,0,2] [] [] t103299 = true := by
  decide +kernel
def t103298 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t103298_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,0,3,6,0,2] [10] [] t103298 = true := by
  decide +kernel
def t103297 : CertTree := (.branch false t142294 [(2,t142295),(5,t142296),(6,t142297)])
theorem t103297_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,0,3,6,10,2] [] [] t103297 = true := by
  dsimp only [t103297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142294_ok,t142295_ok,t142296_ok,t142297_ok]
  decide +kernel
def t103296 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t103296_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,10,3,6,0,2] [] [] t103296 = true := by
  decide +kernel
def t103295 : CertTree := (.branch false t142290 [(2,t142291),(6,t142292),(9,t142293)])
theorem t103295_ok : checkTreeNode 12 85 11 [1,4,0,7,8,10,0,3,6,0,2] [] [] t103295 = true := by
  dsimp only [t103295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142290_ok,t142291_ok,t142292_ok,t142293_ok]
  decide +kernel
def t103294 : CertTree := (.conflictDup 0 3 3 5)
theorem t103294_ok : checkTreeNode 12 85 11 [1,4,10,7,8,0,0,3,6,0,2] [] [] t103294 = true := by
  decide +kernel
def t103293 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t103293_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,0,3,6,0,2] [10] [] t103293 = true := by
  decide +kernel
def t66162 : CertTree := (.conflictDup 0 3 9 11)
theorem t66162_ok : checkTreeNode 12 85 10 [1,4,6,0,0,8,7,0,3,9,2] [] [] t66162 = true := by
  decide +kernel
def t66161 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e68841842082102)] [])
theorem t66161_ok : checkTreeNode 12 85 10 [1,4,6,0,0,8,7,9,3,0,2] [] [] t66161 = true := by
  decide +kernel
def t66160 : CertTree := (.advance 1 3 t104070)
theorem t66160_ok : checkTreeNode 12 85 10 [1,4,6,0,9,8,7,0,3,0,2] [] [] t66160 = true := by
  dsimp only [t66160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104070_ok]
  decide +kernel
def t66159 : CertTree := (.conflictDup 2 4 5 7)
theorem t66159_ok : checkTreeNode 12 85 10 [1,4,6,9,0,8,7,0,3,0,2] [] [] t66159 = true := by
  decide +kernel
def t66158 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t66158_ok : checkTreeNode 12 85 10 [1,4,6,0,0,8,7,0,3,0,2] [9] [] t66158 = true := by
  decide +kernel
def t66157 : CertTree := (.conflictDup 0 3 9 11)
theorem t66157_ok : checkTreeNode 12 85 10 [1,4,6,0,8,0,7,0,3,9,2] [] [] t66157 = true := by
  decide +kernel
def t66156 : CertTree := (.dual 6 [(1,p 0x5cb5245a904c731458a41842082102)] [])
theorem t66156_ok : checkTreeNode 12 85 10 [1,4,6,0,8,0,7,9,3,0,2] [] [] t66156 = true := by
  decide +kernel
def t66155 : CertTree := (.advance 1 3 t104069)
theorem t66155_ok : checkTreeNode 12 85 10 [1,4,6,0,8,9,7,0,3,0,2] [] [] t66155 = true := by
  dsimp only [t66155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104069_ok]
  decide +kernel
def t66154 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66154_ok : checkTreeNode 12 85 10 [1,4,6,9,8,0,7,0,3,0,2] [] [] t66154 = true := by
  decide +kernel
def t66153 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66153_ok : checkTreeNode 12 85 10 [1,4,6,0,8,0,7,0,3,0,2] [9] [] t66153 = true := by
  decide +kernel
def t66152 : CertTree := (.conflictDup 0 3 9 11)
theorem t66152_ok : checkTreeNode 12 85 10 [1,4,6,0,0,7,8,0,3,9,2] [] [] t66152 = true := by
  decide +kernel
def t66151 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e68841842082102)] [])
theorem t66151_ok : checkTreeNode 12 85 10 [1,4,6,0,0,7,8,9,3,0,2] [] [] t66151 = true := by
  decide +kernel
def t66150 : CertTree := (.advance 1 3 t104068)
theorem t66150_ok : checkTreeNode 12 85 10 [1,4,6,0,9,7,8,0,3,0,2] [] [] t66150 = true := by
  dsimp only [t66150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104068_ok]
  decide +kernel
def t66149 : CertTree := (.conflictDup 2 4 5 7)
theorem t66149_ok : checkTreeNode 12 85 10 [1,4,6,9,0,7,8,0,3,0,2] [] [] t66149 = true := by
  decide +kernel
def t66148 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t66148_ok : checkTreeNode 12 85 10 [1,4,6,0,0,7,8,0,3,0,2] [9] [] t66148 = true := by
  decide +kernel
def t66147 : CertTree := (.conflictDup 0 3 9 11)
theorem t66147_ok : checkTreeNode 12 85 10 [1,4,6,0,8,7,0,0,3,9,2] [] [] t66147 = true := by
  decide +kernel
def t66146 : CertTree := (.advance 1 3 t104067)
theorem t66146_ok : checkTreeNode 12 85 10 [1,4,6,0,8,7,0,9,3,0,2] [] [] t66146 = true := by
  dsimp only [t66146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104067_ok]
  decide +kernel
def t66145 : CertTree := (.advance 1 3 t104066)
theorem t66145_ok : checkTreeNode 12 85 10 [1,4,6,0,8,7,9,0,3,0,2] [] [] t66145 = true := by
  dsimp only [t66145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104066_ok]
  decide +kernel
def t66144 : CertTree := (.conflictDup 2 4 4 6)
theorem t66144_ok : checkTreeNode 12 85 10 [1,4,6,9,8,7,0,0,3,0,2] [] [] t66144 = true := by
  decide +kernel
def t66143 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t66143_ok : checkTreeNode 12 85 10 [1,4,6,0,8,7,0,0,3,0,2] [9] [] t66143 = true := by
  decide +kernel
def t66142 : CertTree := (.conflictDup 0 3 9 11)
theorem t66142_ok : checkTreeNode 12 85 10 [1,4,6,0,7,0,8,0,3,9,2] [] [] t66142 = true := by
  decide +kernel
def t66141 : CertTree := (.advance 1 3 t104065)
theorem t66141_ok : checkTreeNode 12 85 10 [1,4,6,0,7,0,8,9,3,0,2] [] [] t66141 = true := by
  dsimp only [t66141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104065_ok]
  decide +kernel
def t66140 : CertTree := (.advance 1 3 t104064)
theorem t66140_ok : checkTreeNode 12 85 10 [1,4,6,0,7,9,8,0,3,0,2] [] [] t66140 = true := by
  dsimp only [t66140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104064_ok]
  decide +kernel
def t66139 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t66139_ok : checkTreeNode 12 85 10 [1,4,6,9,7,0,8,0,3,0,2] [] [] t66139 = true := by
  decide +kernel
def t66138 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66138_ok : checkTreeNode 12 85 10 [1,4,6,0,7,0,8,0,3,0,2] [9] [] t66138 = true := by
  decide +kernel
def t66137 : CertTree := (.conflictDup 0 3 9 11)
theorem t66137_ok : checkTreeNode 12 85 10 [1,4,6,0,7,8,0,0,3,9,2] [] [] t66137 = true := by
  decide +kernel
def t66136 : CertTree := (.advance 1 3 t104063)
theorem t66136_ok : checkTreeNode 12 85 10 [1,4,6,0,7,8,0,9,3,0,2] [] [] t66136 = true := by
  dsimp only [t66136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104063_ok]
  decide +kernel
def t66135 : CertTree := (.advance 1 3 t104062)
theorem t66135_ok : checkTreeNode 12 85 10 [1,4,6,0,7,8,9,0,3,0,2] [] [] t66135 = true := by
  dsimp only [t66135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104062_ok]
  decide +kernel
def t66134 : CertTree := (.conflictDup 2 4 4 6)
theorem t66134_ok : checkTreeNode 12 85 10 [1,4,6,9,7,8,0,0,3,0,2] [] [] t66134 = true := by
  decide +kernel
def t66133 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t66133_ok : checkTreeNode 12 85 10 [1,4,6,0,7,8,0,0,3,0,2] [9] [] t66133 = true := by
  decide +kernel
def t65363 : CertTree := (.branch false t103323 [(2,t103324),(3,t103325),(6,t103326),(9,t103327)])
theorem t65363_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,0,3,6,0,2] [] [] t65363 = true := by
  dsimp only [t65363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103323_ok,t103324_ok,t103325_ok,t103326_ok,t103327_ok]
  decide +kernel
def t65362 : CertTree := (.branch false t103318 [(2,t103319),(4,t103320),(6,t103321),(9,t103322)])
theorem t65362_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,0,3,6,0,2] [] [] t65362 = true := by
  dsimp only [t65362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103318_ok,t103319_ok,t103320_ok,t103321_ok,t103322_ok]
  decide +kernel
def t65361 : CertTree := (.branch false t103313 [(2,t103314),(3,t103315),(6,t103316),(9,t103317)])
theorem t65361_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,0,3,6,0,2] [] [] t65361 = true := by
  dsimp only [t65361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103313_ok,t103314_ok,t103315_ok,t103316_ok,t103317_ok]
  decide +kernel
def t65360 : CertTree := (.branch false t103308 [(2,t103309),(5,t103310),(6,t103311),(9,t103312)])
theorem t65360_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,0,3,6,0,2] [] [] t65360 = true := by
  dsimp only [t65360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103308_ok,t103309_ok,t103310_ok,t103311_ok,t103312_ok]
  decide +kernel
def t65359 : CertTree := (.branch false t103303 [(3,t103304),(5,t103305),(6,t103306),(9,t103307)])
theorem t65359_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,0,3,6,0,2] [] [] t65359 = true := by
  dsimp only [t65359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103303_ok,t103304_ok,t103305_ok,t103306_ok,t103307_ok]
  decide +kernel
def t65358 : CertTree := (.branch false t103298 [(2,t103299),(4,t103300),(6,t103301),(9,t103302)])
theorem t65358_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,0,3,6,0,2] [] [] t65358 = true := by
  dsimp only [t65358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103298_ok,t103299_ok,t103300_ok,t103301_ok,t103302_ok]
  decide +kernel
def t65357 : CertTree := (.branch false t103293 [(2,t103294),(5,t103295),(6,t103296),(9,t103297)])
theorem t65357_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,0,3,6,0,2] [] [] t65357 = true := by
  dsimp only [t65357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103293_ok,t103294_ok,t103295_ok,t103296_ok,t103297_ok]
  decide +kernel
def t35513 : CertTree := (.conflictDup 1 3 9 11)
theorem t35513_ok : checkTreeNode 12 85 9 [1,4,6,0,0,0,7,0,3,8,2] [] [] t35513 = true := by
  decide +kernel
def t35512 : CertTree := (.conflictDup 0 3 7 9)
theorem t35512_ok : checkTreeNode 12 85 9 [1,4,6,0,0,0,7,8,3,0,2] [] [] t35512 = true := by
  decide +kernel
def t35511 : CertTree := (.branch false t66158 [(3,t66159),(4,t66160),(7,t66161),(9,t66162)])
theorem t35511_ok : checkTreeNode 12 85 9 [1,4,6,0,0,8,7,0,3,0,2] [] [] t35511 = true := by
  dsimp only [t35511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66158_ok,t66159_ok,t66160_ok,t66161_ok,t66162_ok]
  decide +kernel
def t35510 : CertTree := (.branch false t66153 [(3,t66154),(5,t66155),(7,t66156),(9,t66157)])
theorem t35510_ok : checkTreeNode 12 85 9 [1,4,6,0,8,0,7,0,3,0,2] [] [] t35510 = true := by
  dsimp only [t35510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66153_ok,t66154_ok,t66155_ok,t66156_ok,t66157_ok]
  decide +kernel
def t35509 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t35509_ok : checkTreeNode 12 85 9 [1,4,6,8,0,0,7,0,3,0,2] [] [] t35509 = true := by
  decide +kernel
def t35508 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t35508_ok : checkTreeNode 12 85 9 [1,4,6,0,0,0,7,0,3,0,2] [8] [] t35508 = true := by
  decide +kernel
def t35507 : CertTree := (.conflictDup 1 3 9 11)
theorem t35507_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,0,0,3,8,2] [] [] t35507 = true := by
  decide +kernel
def t35506 : CertTree := (.conflictDup 0 3 7 9)
theorem t35506_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,0,8,3,0,2] [] [] t35506 = true := by
  decide +kernel
def t35505 : CertTree := (.branch false t66148 [(3,t66149),(4,t66150),(7,t66151),(9,t66152)])
theorem t35505_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,8,0,3,0,2] [] [] t35505 = true := by
  dsimp only [t35505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66148_ok,t66149_ok,t66150_ok,t66151_ok,t66152_ok]
  decide +kernel
def t35504 : CertTree := (.branch false t66143 [(3,t66144),(6,t66145),(7,t66146),(9,t66147)])
theorem t35504_ok : checkTreeNode 12 85 9 [1,4,6,0,8,7,0,0,3,0,2] [] [] t35504 = true := by
  dsimp only [t35504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66143_ok,t66144_ok,t66145_ok,t66146_ok,t66147_ok]
  decide +kernel
def t35503 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t35503_ok : checkTreeNode 12 85 9 [1,4,6,8,0,7,0,0,3,0,2] [] [] t35503 = true := by
  decide +kernel
def t35502 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t35502_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,0,0,3,0,2] [8] [] t35502 = true := by
  decide +kernel
def t35501 : CertTree := (.conflictDup 1 3 9 11)
theorem t35501_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,0,0,3,8,2] [] [] t35501 = true := by
  decide +kernel
def t35500 : CertTree := (.conflictDup 0 3 7 9)
theorem t35500_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,0,8,3,0,2] [] [] t35500 = true := by
  decide +kernel
def t35499 : CertTree := (.branch false t66138 [(3,t66139),(5,t66140),(7,t66141),(9,t66142)])
theorem t35499_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,8,0,3,0,2] [] [] t35499 = true := by
  dsimp only [t35499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66138_ok,t66139_ok,t66140_ok,t66141_ok,t66142_ok]
  decide +kernel
def t35498 : CertTree := (.branch false t66133 [(3,t66134),(6,t66135),(7,t66136),(9,t66137)])
theorem t35498_ok : checkTreeNode 12 85 9 [1,4,6,0,7,8,0,0,3,0,2] [] [] t35498 = true := by
  dsimp only [t35498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66133_ok,t66134_ok,t66135_ok,t66136_ok,t66137_ok]
  decide +kernel
def t35497 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t35497_ok : checkTreeNode 12 85 9 [1,4,6,8,7,0,0,0,3,0,2] [] [] t35497 = true := by
  decide +kernel
def t35496 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t35496_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,0,0,3,0,2] [8] [] t35496 = true := by
  decide +kernel
def t35045 : CertTree := (.dual 8 [(1,p 0x2641cc34d24318818c2),(1,p 0x2239cc34d24318818c2)] [])
theorem t35045_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,0,3,6,8,2] [] [] t35045 = true := by
  decide +kernel
def t35044 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t35044_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,8,3,6,0,2] [] [] t35044 = true := by
  decide +kernel
def t35043 : CertTree := (.advance 7 9 t65363)
theorem t35043_ok : checkTreeNode 12 85 9 [1,4,0,0,8,7,0,3,6,0,2] [] [] t35043 = true := by
  dsimp only [t35043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65363_ok]
  decide +kernel
def t35042 : CertTree := (.advance 7 9 t65362)
theorem t35042_ok : checkTreeNode 12 85 9 [1,4,0,8,0,7,0,3,6,0,2] [] [] t35042 = true := by
  dsimp only [t35042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65362_ok]
  decide +kernel
def t35041 : CertTree := (.dual 10002 [(833,p 0x172d4916a41324e61e68a41842082102),(834,p 0x172d4916a41320e61a58841842082102),(2500,p 0x294a)] [])
theorem t35041_ok : checkTreeNode 12 85 9 [1,4,8,0,0,7,0,3,6,0,2] [] [] t35041 = true := by
  decide +kernel
def t35040 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t35040_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,0,3,6,0,2] [8] [] t35040 = true := by
  decide +kernel
def t35039 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t35039_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,0,3,6,8,2] [] [] t35039 = true := by
  decide +kernel
def t35038 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t35038_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,8,3,6,0,2] [] [] t35038 = true := by
  decide +kernel
def t35037 : CertTree := (.advance 7 9 t65361)
theorem t35037_ok : checkTreeNode 12 85 9 [1,4,0,0,7,8,0,3,6,0,2] [] [] t35037 = true := by
  dsimp only [t35037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65361_ok]
  decide +kernel
def t35036 : CertTree := (.advance 7 9 t65360)
theorem t35036_ok : checkTreeNode 12 85 9 [1,4,0,8,7,0,0,3,6,0,2] [] [] t35036 = true := by
  dsimp only [t35036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65360_ok]
  decide +kernel
def t35035 : CertTree := (.advance 7 9 t65359)
theorem t35035_ok : checkTreeNode 12 85 9 [1,4,8,0,7,0,0,3,6,0,2] [] [] t35035 = true := by
  dsimp only [t35035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65359_ok]
  decide +kernel
def t35034 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t35034_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,0,3,6,0,2] [8] [] t35034 = true := by
  decide +kernel
def t35033 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t35033_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,0,3,6,8,2] [] [] t35033 = true := by
  decide +kernel
def t35032 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t35032_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,8,3,6,0,2] [] [] t35032 = true := by
  decide +kernel
def t35031 : CertTree := (.advance 7 9 t65358)
theorem t35031_ok : checkTreeNode 12 85 9 [1,4,0,7,0,8,0,3,6,0,2] [] [] t35031 = true := by
  dsimp only [t35031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65358_ok]
  decide +kernel
def t35030 : CertTree := (.advance 7 9 t65357)
theorem t35030_ok : checkTreeNode 12 85 9 [1,4,0,7,8,0,0,3,6,0,2] [] [] t35030 = true := by
  dsimp only [t35030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65357_ok]
  decide +kernel
def t35029 : CertTree := (.dual 10002 [(55,p 0x172d4916a4174d11ca40c51862883142),(164,p 0x172d4916a4174d11ca40c51852882942),(54,p 0x172d4916a41345118a40c51852882942),(765,p 0x5cb5245a904d13c62902946),(55,p 0x5cb52452904513c62902946),(492,p 0x172d492279a2948),(328,p 0xb52879e294a),(218,p 0xb52879a294a)] [])
theorem t35029_ok : checkTreeNode 12 85 9 [1,4,8,7,0,0,0,3,6,0,2] [] [] t35029 = true := by
  decide +kernel
def t35028 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t35028_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,0,3,6,0,2] [8] [] t35028 = true := by
  decide +kernel
def t17967 : CertTree := (.conflictDup 1 3 8 10)
theorem t17967_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,0,0,3,7,2] [] [] t17967 = true := by
  decide +kernel
def t17966 : CertTree := (.conflictDup 1 3 7 9)
theorem t17966_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,0,7,3,0,2] [] [] t17966 = true := by
  decide +kernel
def t17965 : CertTree := (.branch false t35508 [(3,t35509),(4,t35510),(5,t35511),(7,t35512),(9,t35513)])
theorem t17965_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,7,0,3,0,2] [] [] t17965 = true := by
  dsimp only [t17965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35508_ok,t35509_ok,t35510_ok,t35511_ok,t35512_ok,t35513_ok]
  decide +kernel
def t17964 : CertTree := (.branch false t35502 [(3,t35503),(4,t35504),(6,t35505),(7,t35506),(9,t35507)])
theorem t17964_ok : checkTreeNode 12 85 8 [1,4,6,0,0,7,0,0,3,0,2] [] [] t17964 = true := by
  dsimp only [t17964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35502_ok,t35503_ok,t35504_ok,t35505_ok,t35506_ok,t35507_ok]
  decide +kernel
def t17963 : CertTree := (.branch false t35496 [(3,t35497),(5,t35498),(6,t35499),(7,t35500),(9,t35501)])
theorem t17963_ok : checkTreeNode 12 85 8 [1,4,6,0,7,0,0,0,3,0,2] [] [] t17963 = true := by
  dsimp only [t17963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35496_ok,t35497_ok,t35498_ok,t35499_ok,t35500_ok,t35501_ok]
  decide +kernel
def t17962 : CertTree := (.dual 10000 [(111,p 0x2e5a925d34cf1ca40c51862883142),(1111,p 0xb96a4974d13c62902946),(667,p 0x5cb5248a279a2948)] [])
theorem t17962_ok : checkTreeNode 12 85 8 [1,4,6,7,0,0,0,0,3,0,2] [] [] t17962 = true := by
  decide +kernel
def t17961 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a278c41852082902),(1,p 0x5cb524ba689e68a41842082102),(2,p 0x5cb524ba289e68841842082102),(3,p 0x5cb5248a279a2908),(1,p 0xb52889e6962108)] [])
theorem t17961_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,0,0,3,0,2] [7] [] t17961 = true := by
  decide +kernel
def t17697 : CertTree := (.conflictDup 7 9 9 11)
theorem t17697_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,3,6,7,2] [] [] t17697 = true := by
  decide +kernel
def t17696 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t17696_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,7,3,6,0,2] [] [] t17696 = true := by
  decide +kernel
def t17695 : CertTree := (.branch false t35040 [(2,t35041),(3,t35042),(4,t35043),(6,t35044),(9,t35045)])
theorem t17695_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,0,3,6,0,2] [] [] t17695 = true := by
  dsimp only [t17695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35040_ok,t35041_ok,t35042_ok,t35043_ok,t35044_ok,t35045_ok]
  decide +kernel
def t17694 : CertTree := (.branch false t35034 [(2,t35035),(3,t35036),(5,t35037),(6,t35038),(9,t35039)])
theorem t17694_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,0,3,6,0,2] [] [] t17694 = true := by
  dsimp only [t17694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35034_ok,t35035_ok,t35036_ok,t35037_ok,t35038_ok,t35039_ok]
  decide +kernel
def t17693 : CertTree := (.branch false t35028 [(2,t35029),(4,t35030),(5,t35031),(6,t35032),(9,t35033)])
theorem t17693_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,0,3,6,0,2] [] [] t17693 = true := by
  dsimp only [t17693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35028_ok,t35029_ok,t35030_ok,t35031_ok,t35032_ok,t35033_ok]
  decide +kernel
def t17692 : CertTree := (.dual 10000 [(526,p 0x2e5a922d482a9a268a41852082902),(1053,p 0x2e5a922d482689a58841842082102),(1579,p 0x1a294a)] [])
theorem t17692_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,0,3,6,0,2] [] [] t17692 = true := by
  decide +kernel
def t17691 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d344f34518828c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904513cd24418820c2),(3,p 0x2e5a9244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t17691_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,3,6,0,2] [7] [] t17691 = true := by
  decide +kernel
def t8417 : CertTree := (.branch false t17961 [(3,t17962),(4,t17963),(5,t17964),(6,t17965),(7,t17966),(9,t17967)])
theorem t8417_ok : checkTreeNode 12 85 7 [1,4,6,0,0,0,0,0,3,0,2] [] [] t8417 = true := by
  dsimp only [t8417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17961_ok,t17962_ok,t17963_ok,t17964_ok,t17965_ok,t17966_ok,t17967_ok]
  decide +kernel
def t8416 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f34518828c2),(1,p 0xb96a4974d13cd2c418820c2),(2,p 0xb96a4974513cd24418820c2),(3,p 0xb96a49144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t8416_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,0,3,0,2] [6] [] t8416 = true := by
  decide +kernel
def t8243 : CertTree := (.branch false t17691 [(2,t17692),(3,t17693),(4,t17694),(5,t17695),(6,t17696),(9,t17697)])
theorem t8243_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,3,6,0,2] [] [] t8243 = true := by
  dsimp only [t8243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17691_ok,t17692_ok,t17693_ok,t17694_ok,t17695_ok,t17696_ok,t17697_ok]
  decide +kernel
end Pure12L85
