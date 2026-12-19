import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228593 : CertTree := (.conflictDup 2 4 7 10)
theorem t228593_ok : checkTreeNode 11 72 17 [1,3,9,16,2,5,10,11,8,6] [] [] t228593 = true := by
  decide +kernel
def t228592 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228592_ok : checkTreeNode 11 72 17 [1,3,9,0,2,5,10,11,8,6] [16] [] t228592 = true := by
  decide +kernel
def t226047 : CertTree := (.branch false t228592 [(3,t228593)])
theorem t226047_ok : checkTreeNode 11 72 16 [1,3,9,0,2,5,10,11,8,6] [] [] t226047 = true := by
  dsimp only [t226047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228592_ok,t228593_ok]
  decide +kernel
def t220762 : CertTree := (.advance 5 7 t226047)
theorem t220762_ok : checkTreeNode 11 72 15 [1,3,9,0,2,5,10,11,8,6] [] [] t220762 = true := by
  dsimp only [t220762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226047_ok]
  decide +kernel
def t220761 : CertTree := (.conflictDup 1 4 7 10)
theorem t220761_ok : checkTreeNode 11 72 15 [1,3,8,14,2,5,13,10,9,6] [] [] t220761 = true := by
  decide +kernel
def t220760 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220760_ok : checkTreeNode 11 72 15 [1,3,8,0,2,5,13,10,9,6] [14] [] t220760 = true := by
  decide +kernel
def t220759 : CertTree := (.conflictDup 3 5 8 10)
theorem t220759_ok : checkTreeNode 11 72 15 [1,3,8,14,2,5,13,9,10,6] [] [] t220759 = true := by
  decide +kernel
def t220758 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220758_ok : checkTreeNode 11 72 15 [1,3,8,0,2,5,13,9,10,6] [14] [] t220758 = true := by
  decide +kernel
def t208744 : CertTree := (.conflictDup 2 5 7 10)
theorem t208744_ok : checkTreeNode 11 72 14 [1,3,13,9,2,5,12,10,8,6] [] [] t208744 = true := by
  decide +kernel
def t208743 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208743_ok : checkTreeNode 11 72 14 [1,3,0,9,2,5,12,10,8,6] [13] [] t208743 = true := by
  decide +kernel
def t208742 : CertTree := (.advance 8 10 t220762)
theorem t208742_ok : checkTreeNode 11 72 14 [1,3,9,0,2,5,10,11,8,6] [] [] t208742 = true := by
  dsimp only [t208742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220762_ok]
  decide +kernel
def t208741 : CertTree := (.branch false t220760 [(3,t220761)])
theorem t208741_ok : checkTreeNode 11 72 14 [1,3,8,0,2,5,13,10,9,6] [] [] t208741 = true := by
  dsimp only [t208741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220760_ok,t220761_ok]
  decide +kernel
def t208740 : CertTree := (.conflictDup 3 5 8 10)
theorem t208740_ok : checkTreeNode 11 72 14 [1,3,8,13,2,5,0,10,9,6] [] [] t208740 = true := by
  decide +kernel
def t208739 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t208739_ok : checkTreeNode 11 72 14 [1,3,8,0,2,5,0,10,9,6] [13] [] t208739 = true := by
  decide +kernel
def t208738 : CertTree := (.branch false t220758 [(3,t220759)])
theorem t208738_ok : checkTreeNode 11 72 14 [1,3,8,0,2,5,13,9,10,6] [] [] t208738 = true := by
  dsimp only [t208738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220758_ok,t220759_ok]
  decide +kernel
def t208737 : CertTree := (.conflictDup 0 4 7 10)
theorem t208737_ok : checkTreeNode 11 72 14 [1,3,8,13,2,5,0,9,10,6] [] [] t208737 = true := by
  decide +kernel
def t208736 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t208736_ok : checkTreeNode 11 72 14 [1,3,8,0,2,5,0,9,10,6] [13] [] t208736 = true := by
  decide +kernel
def t185929 : CertTree := (.branch false t208743 [(2,t208744)])
theorem t185929_ok : checkTreeNode 11 72 13 [1,3,0,9,2,5,12,10,8,6] [] [] t185929 = true := by
  dsimp only [t185929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208743_ok,t208744_ok]
  decide +kernel
def t185928 : CertTree := (.conflictDup 1 4 7 10)
theorem t185928_ok : checkTreeNode 11 72 13 [1,3,12,9,2,5,0,10,8,6] [] [] t185928 = true := by
  decide +kernel
def t185927 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t185927_ok : checkTreeNode 11 72 13 [1,3,0,9,2,5,0,10,8,6] [12] [] t185927 = true := by
  decide +kernel
def t185926 : CertTree := (.conflictDup 3 7 7 10)
theorem t185926_ok : checkTreeNode 11 72 13 [1,3,0,9,2,5,10,12,8,6] [] [] t185926 = true := by
  decide +kernel
def t185925 : CertTree := (.conflictDup 1 3 5 7)
theorem t185925_ok : checkTreeNode 11 72 13 [1,3,12,9,2,5,10,0,8,6] [] [] t185925 = true := by
  decide +kernel
def t185924 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185924_ok : checkTreeNode 11 72 13 [1,3,0,9,2,5,10,0,8,6] [12] [] t185924 = true := by
  decide +kernel
def t185923 : CertTree := (.advance 0 3 t208742)
theorem t185923_ok : checkTreeNode 11 72 13 [1,3,9,0,2,5,10,11,8,6] [] [] t185923 = true := by
  dsimp only [t185923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208742_ok]
  decide +kernel
def t185922 : CertTree := (.conflictDup 0 5 6 9)
theorem t185922_ok : checkTreeNode 11 72 13 [1,3,10,12,2,5,11,8,9,6] [] [] t185922 = true := by
  decide +kernel
def t185921 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t185921_ok : checkTreeNode 11 72 13 [1,3,10,0,2,5,11,8,9,6] [12] [] t185921 = true := by
  decide +kernel
def t185920 : CertTree := (.branch false t208739 [(3,t208740),(6,t208741)])
theorem t185920_ok : checkTreeNode 11 72 13 [1,3,8,0,2,5,0,10,9,6] [] [] t185920 = true := by
  dsimp only [t185920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208739_ok,t208740_ok,t208741_ok]
  decide +kernel
def t185919 : CertTree := (.branch false t208736 [(3,t208737),(6,t208738)])
theorem t185919_ok : checkTreeNode 11 72 13 [1,3,8,0,2,5,0,9,10,6] [] [] t185919 = true := by
  dsimp only [t185919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208736_ok,t208737_ok,t208738_ok]
  decide +kernel
def t154430 : CertTree := (.branch false t185927 [(2,t185928),(6,t185929)])
theorem t154430_ok : checkTreeNode 11 72 12 [1,3,0,9,2,5,0,10,8,6] [] [] t154430 = true := by
  dsimp only [t154430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185927_ok,t185928_ok,t185929_ok]
  decide +kernel
def t154429 : CertTree := (.branch false t185924 [(2,t185925),(7,t185926)])
theorem t154429_ok : checkTreeNode 11 72 12 [1,3,0,9,2,5,10,0,8,6] [] [] t154429 = true := by
  dsimp only [t154429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185924_ok,t185925_ok,t185926_ok]
  decide +kernel
def t154428 : CertTree := (.conflictDup 4 7 7 9)
theorem t154428_ok : checkTreeNode 11 72 12 [1,3,9,0,2,5,11,10,8,6] [] [] t154428 = true := by
  decide +kernel
def t154427 : CertTree := (.conflictDup 0 4 7 10)
theorem t154427_ok : checkTreeNode 11 72 12 [1,3,9,11,2,5,0,10,8,6] [] [] t154427 = true := by
  decide +kernel
def t154426 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t154426_ok : checkTreeNode 11 72 12 [1,3,9,0,2,5,0,10,8,6] [11] [] t154426 = true := by
  decide +kernel
def t154425 : CertTree := (.advance 1 3 t185923)
theorem t154425_ok : checkTreeNode 11 72 12 [1,3,9,0,2,5,10,11,8,6] [] [] t154425 = true := by
  dsimp only [t154425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185923_ok]
  decide +kernel
def t154424 : CertTree := (.conflictDup 0 3 3 5)
theorem t154424_ok : checkTreeNode 11 72 12 [1,3,9,11,2,5,10,0,8,6] [] [] t154424 = true := by
  decide +kernel
def t154423 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t154423_ok : checkTreeNode 11 72 12 [1,3,9,0,2,5,10,0,8,6] [11] [] t154423 = true := by
  decide +kernel
def t154422 : CertTree := (.branch false t185921 [(3,t185922)])
theorem t154422_ok : checkTreeNode 11 72 12 [1,3,10,0,2,5,11,8,9,6] [] [] t154422 = true := by
  dsimp only [t154422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185921_ok,t185922_ok]
  decide +kernel
def t154421 : CertTree := (.conflictDup 2 5 7 10)
theorem t154421_ok : checkTreeNode 11 72 12 [1,3,10,11,2,5,0,8,9,6] [] [] t154421 = true := by
  decide +kernel
def t154420 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t154420_ok : checkTreeNode 11 72 12 [1,3,10,0,2,5,0,8,9,6] [11] [] t154420 = true := by
  decide +kernel
def t154419 : CertTree := (.conflictDup 5 7 8 10)
theorem t154419_ok : checkTreeNode 11 72 12 [1,3,9,0,2,5,11,8,10,6] [] [] t154419 = true := by
  decide +kernel
def t154418 : CertTree := (.conflictDup 0 4 7 10)
theorem t154418_ok : checkTreeNode 11 72 12 [1,3,9,11,2,5,0,8,10,6] [] [] t154418 = true := by
  decide +kernel
def t154417 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t154417_ok : checkTreeNode 11 72 12 [1,3,9,0,2,5,0,8,10,6] [11] [] t154417 = true := by
  decide +kernel
def t154416 : CertTree := (.conflictDup 4 7 8 10)
theorem t154416_ok : checkTreeNode 11 72 12 [1,3,9,0,2,5,10,8,11,6] [] [] t154416 = true := by
  decide +kernel
def t154415 : CertTree := (.conflictDup 3 6 6 8)
theorem t154415_ok : checkTreeNode 11 72 12 [1,3,9,11,2,5,10,8,0,6] [] [] t154415 = true := by
  decide +kernel
def t154414 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t154414_ok : checkTreeNode 11 72 12 [1,3,9,0,2,5,10,8,0,6] [11] [] t154414 = true := by
  decide +kernel
def t154413 : CertTree := (.conflictDup 3 5 5 7)
theorem t154413_ok : checkTreeNode 11 72 12 [1,3,0,11,2,5,8,9,10,6] [] [] t154413 = true := by
  decide +kernel
def t154412 : CertTree := (.conflictDup 0 3 4 7)
theorem t154412_ok : checkTreeNode 11 72 12 [1,3,11,0,2,5,8,9,10,6] [] [] t154412 = true := by
  decide +kernel
def t154411 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t154411_ok : checkTreeNode 11 72 12 [1,3,0,0,2,5,8,9,10,6] [11] [] t154411 = true := by
  decide +kernel
def t154410 : CertTree := (.advance 0 3 t185920)
theorem t154410_ok : checkTreeNode 11 72 12 [1,3,8,0,2,5,0,10,9,6] [] [] t154410 = true := by
  dsimp only [t154410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185920_ok]
  decide +kernel
def t154409 : CertTree := (.advance 0 3 t185919)
theorem t154409_ok : checkTreeNode 11 72 12 [1,3,8,0,2,5,0,9,10,6] [] [] t154409 = true := by
  dsimp only [t154409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185919_ok]
  decide +kernel
def t154408 : CertTree := (.conflictDup 5 7 7 9)
theorem t154408_ok : checkTreeNode 11 72 12 [1,3,9,0,2,5,11,10,6,8] [] [] t154408 = true := by
  decide +kernel
def t154407 : CertTree := (.conflictDup 0 4 7 10)
theorem t154407_ok : checkTreeNode 11 72 12 [1,3,9,11,2,5,0,10,6,8] [] [] t154407 = true := by
  decide +kernel
def t154406 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t154406_ok : checkTreeNode 11 72 12 [1,3,9,0,2,5,0,10,6,8] [11] [] t154406 = true := by
  decide +kernel
def t154405 : CertTree := (.conflictDup 6 8 8 10)
theorem t154405_ok : checkTreeNode 11 72 12 [1,3,10,0,2,5,11,6,9,8] [] [] t154405 = true := by
  decide +kernel
def t154404 : CertTree := (.conflictDup 2 5 7 10)
theorem t154404_ok : checkTreeNode 11 72 12 [1,3,10,11,2,5,0,6,9,8] [] [] t154404 = true := by
  decide +kernel
def t154403 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t154403_ok : checkTreeNode 11 72 12 [1,3,10,0,2,5,0,6,9,8] [11] [] t154403 = true := by
  decide +kernel
def t116764 : CertTree := (.conflictDup 4 7 7 9)
theorem t116764_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,10,9,8,6] [] [] t116764 = true := by
  decide +kernel
def t116763 : CertTree := (.conflictDup 3 6 7 9)
theorem t116763_ok : checkTreeNode 11 72 11 [1,3,0,10,2,5,0,9,8,6] [] [] t116763 = true := by
  decide +kernel
def t116762 : CertTree := (.conflictDup 0 3 8 10)
theorem t116762_ok : checkTreeNode 11 72 11 [1,3,10,0,2,5,0,9,8,6] [] [] t116762 = true := by
  decide +kernel
def t116761 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116761_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,0,9,8,6] [10] [] t116761 = true := by
  decide +kernel
def t116760 : CertTree := (.advance 3 5 t154430)
theorem t116760_ok : checkTreeNode 11 72 11 [1,3,0,9,2,5,0,10,8,6] [] [] t116760 = true := by
  dsimp only [t116760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154430_ok]
  decide +kernel
def t116759 : CertTree := (.advance 3 5 t154429)
theorem t116759_ok : checkTreeNode 11 72 11 [1,3,0,9,2,5,10,0,8,6] [] [] t116759 = true := by
  dsimp only [t116759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154429_ok]
  decide +kernel
def t116758 : CertTree := (.conflictDup 0 3 8 10)
theorem t116758_ok : checkTreeNode 11 72 11 [1,3,10,9,2,5,0,0,8,6] [] [] t116758 = true := by
  decide +kernel
def t116757 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t116757_ok : checkTreeNode 11 72 11 [1,3,0,9,2,5,0,0,8,6] [10] [] t116757 = true := by
  decide +kernel
def t116756 : CertTree := (.branch false t154426 [(3,t154427),(6,t154428)])
theorem t116756_ok : checkTreeNode 11 72 11 [1,3,9,0,2,5,0,10,8,6] [] [] t116756 = true := by
  dsimp only [t116756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154426_ok,t154427_ok,t154428_ok]
  decide +kernel
def t116755 : CertTree := (.branch false t154423 [(3,t154424),(7,t154425)])
theorem t116755_ok : checkTreeNode 11 72 11 [1,3,9,0,2,5,10,0,8,6] [] [] t116755 = true := by
  dsimp only [t116755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154423_ok,t154424_ok,t154425_ok]
  decide +kernel
def t116754 : CertTree := (.conflictDup 1 3 3 5)
theorem t116754_ok : checkTreeNode 11 72 11 [1,3,9,10,2,5,0,0,8,6] [] [] t116754 = true := by
  decide +kernel
def t116753 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t116753_ok : checkTreeNode 11 72 11 [1,3,9,0,2,5,0,0,8,6] [10] [] t116753 = true := by
  decide +kernel
def t116752 : CertTree := (.conflictDup 5 7 8 10)
theorem t116752_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,10,8,9,6] [] [] t116752 = true := by
  decide +kernel
def t116751 : CertTree := (.conflictDup 3 6 7 9)
theorem t116751_ok : checkTreeNode 11 72 11 [1,3,0,10,2,5,0,8,9,6] [] [] t116751 = true := by
  decide +kernel
def t116750 : CertTree := (.branch false t154420 [(3,t154421),(6,t154422)])
theorem t116750_ok : checkTreeNode 11 72 11 [1,3,10,0,2,5,0,8,9,6] [] [] t116750 = true := by
  dsimp only [t116750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154420_ok,t154421_ok,t154422_ok]
  decide +kernel
def t116749 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116749_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,0,8,9,6] [10] [] t116749 = true := by
  decide +kernel
def t116748 : CertTree := (.conflictDup 4 7 8 10)
theorem t116748_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,9,8,10,6] [] [] t116748 = true := by
  decide +kernel
def t116747 : CertTree := (.conflictDup 3 6 6 8)
theorem t116747_ok : checkTreeNode 11 72 11 [1,3,0,10,2,5,9,8,0,6] [] [] t116747 = true := by
  decide +kernel
def t116746 : CertTree := (.conflictDup 0 3 5 7)
theorem t116746_ok : checkTreeNode 11 72 11 [1,3,10,0,2,5,9,8,0,6] [] [] t116746 = true := by
  decide +kernel
def t116745 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t116745_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,9,8,0,6] [10] [] t116745 = true := by
  decide +kernel
def t116744 : CertTree := (.branch false t154417 [(3,t154418),(6,t154419)])
theorem t116744_ok : checkTreeNode 11 72 11 [1,3,9,0,2,5,0,8,10,6] [] [] t116744 = true := by
  dsimp only [t116744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154417_ok,t154418_ok,t154419_ok]
  decide +kernel
def t116743 : CertTree := (.branch false t154414 [(3,t154415),(8,t154416)])
theorem t116743_ok : checkTreeNode 11 72 11 [1,3,9,0,2,5,10,8,0,6] [] [] t116743 = true := by
  dsimp only [t116743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154414_ok,t154415_ok,t154416_ok]
  decide +kernel
def t116742 : CertTree := (.conflictDup 1 3 3 5)
theorem t116742_ok : checkTreeNode 11 72 11 [1,3,9,10,2,5,0,8,0,6] [] [] t116742 = true := by
  decide +kernel
def t116741 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t116741_ok : checkTreeNode 11 72 11 [1,3,9,0,2,5,0,8,0,6] [10] [] t116741 = true := by
  decide +kernel
def t116740 : CertTree := (.branch false t154411 [(2,t154412),(3,t154413)])
theorem t116740_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,8,9,10,6] [] [] t116740 = true := by
  dsimp only [t116740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154411_ok,t154412_ok,t154413_ok]
  decide +kernel
def t116739 : CertTree := (.conflictDup 3 6 6 8)
theorem t116739_ok : checkTreeNode 11 72 11 [1,3,0,10,2,5,8,9,0,6] [] [] t116739 = true := by
  decide +kernel
def t116738 : CertTree := (.conflictDup 1 3 5 7)
theorem t116738_ok : checkTreeNode 11 72 11 [1,3,10,0,2,5,8,9,0,6] [] [] t116738 = true := by
  decide +kernel
def t116737 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t116737_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,8,9,0,6] [10] [] t116737 = true := by
  decide +kernel
def t116736 : CertTree := (.advance 1 3 t154410)
theorem t116736_ok : checkTreeNode 11 72 11 [1,3,8,0,2,5,0,10,9,6] [] [] t116736 = true := by
  dsimp only [t116736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154410_ok]
  decide +kernel
def t116735 : CertTree := (.conflictDup 5 7 8 10)
theorem t116735_ok : checkTreeNode 11 72 11 [1,3,8,0,2,5,10,0,9,6] [] [] t116735 = true := by
  decide +kernel
def t116734 : CertTree := (.conflictDup 0 3 3 5)
theorem t116734_ok : checkTreeNode 11 72 11 [1,3,8,10,2,5,0,0,9,6] [] [] t116734 = true := by
  decide +kernel
def t116733 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t116733_ok : checkTreeNode 11 72 11 [1,3,8,0,2,5,0,0,9,6] [10] [] t116733 = true := by
  decide +kernel
def t116732 : CertTree := (.advance 1 3 t154409)
theorem t116732_ok : checkTreeNode 11 72 11 [1,3,8,0,2,5,0,9,10,6] [] [] t116732 = true := by
  dsimp only [t116732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154409_ok]
  decide +kernel
def t116731 : CertTree := (.dual 9998 [(769,p 0x2a5250292712930949478c41862083102),(3846,p 0x4a52)] [])
theorem t116731_ok : checkTreeNode 11 72 11 [1,3,8,0,2,5,10,9,0,6] [] [] t116731 = true := by
  decide +kernel
def t116730 : CertTree := (.conflictDup 0 3 3 5)
theorem t116730_ok : checkTreeNode 11 72 11 [1,3,8,10,2,5,0,9,0,6] [] [] t116730 = true := by
  decide +kernel
def t116729 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t116729_ok : checkTreeNode 11 72 11 [1,3,8,0,2,5,0,9,0,6] [10] [] t116729 = true := by
  decide +kernel
def t116728 : CertTree := (.conflictDup 5 7 7 9)
theorem t116728_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,10,9,6,8] [] [] t116728 = true := by
  decide +kernel
def t116727 : CertTree := (.dual 12 [(1,p 0xa92730939441c834618830c2)] [])
theorem t116727_ok : checkTreeNode 11 72 11 [1,3,0,10,2,5,0,9,6,8] [] [] t116727 = true := by
  decide +kernel
def t116726 : CertTree := (.conflictDup 0 3 8 10)
theorem t116726_ok : checkTreeNode 11 72 11 [1,3,10,0,2,5,0,9,6,8] [] [] t116726 = true := by
  decide +kernel
def t116725 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116725_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,0,9,6,8] [10] [] t116725 = true := by
  decide +kernel
def t116724 : CertTree := (.branch false t154406 [(3,t154407),(6,t154408)])
theorem t116724_ok : checkTreeNode 11 72 11 [1,3,9,0,2,5,0,10,6,8] [] [] t116724 = true := by
  dsimp only [t116724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154406_ok,t154407_ok,t154408_ok]
  decide +kernel
def t116723 : CertTree := (.dual 4 [(2,p 0x94202908)] [])
theorem t116723_ok : checkTreeNode 11 72 11 [1,3,9,0,2,5,10,0,6,8] [] [] t116723 = true := by
  decide +kernel
def t116722 : CertTree := (.conflictDup 1 3 3 5)
theorem t116722_ok : checkTreeNode 11 72 11 [1,3,9,10,2,5,0,0,6,8] [] [] t116722 = true := by
  decide +kernel
def t116721 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t116721_ok : checkTreeNode 11 72 11 [1,3,9,0,2,5,0,0,6,8] [10] [] t116721 = true := by
  decide +kernel
def t116720 : CertTree := (.conflictDup 5 7 8 10)
theorem t116720_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,10,8,6,9] [] [] t116720 = true := by
  decide +kernel
def t116719 : CertTree := (.dual 12 [(1,p 0xa92730939441c834618830c2)] [])
theorem t116719_ok : checkTreeNode 11 72 11 [1,3,0,10,2,5,0,8,6,9] [] [] t116719 = true := by
  decide +kernel
def t116718 : CertTree := (.conflictDup 0 3 7 9)
theorem t116718_ok : checkTreeNode 11 72 11 [1,3,10,0,2,5,0,8,6,9] [] [] t116718 = true := by
  decide +kernel
def t116717 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116717_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,0,8,6,9] [10] [] t116717 = true := by
  decide +kernel
def t116716 : CertTree := (.conflictDup 4 7 8 10)
theorem t116716_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,10,6,9,8] [] [] t116716 = true := by
  decide +kernel
def t116715 : CertTree := (.conflictDup 3 6 8 10)
theorem t116715_ok : checkTreeNode 11 72 11 [1,3,0,10,2,5,0,6,9,8] [] [] t116715 = true := by
  decide +kernel
def t116714 : CertTree := (.branch false t154403 [(3,t154404),(6,t154405)])
theorem t116714_ok : checkTreeNode 11 72 11 [1,3,10,0,2,5,0,6,9,8] [] [] t116714 = true := by
  dsimp only [t116714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154403_ok,t154404_ok,t154405_ok]
  decide +kernel
def t116713 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116713_ok : checkTreeNode 11 72 11 [1,3,0,0,2,5,0,6,9,8] [10] [] t116713 = true := by
  decide +kernel
def t78208 : CertTree := (.branch false t116761 [(2,t116762),(3,t116763),(6,t116764)])
theorem t78208_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,0,9,8,6] [] [] t78208 = true := by
  dsimp only [t78208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116761_ok,t116762_ok,t116763_ok,t116764_ok]
  decide +kernel
def t78207 : CertTree := (.conflictDup 5 7 8 10)
theorem t78207_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,9,0,8,6] [] [] t78207 = true := by
  decide +kernel
def t78206 : CertTree := (.branch false t116757 [(2,t116758),(6,t116759),(7,t116760)])
theorem t78206_ok : checkTreeNode 11 72 10 [1,3,0,9,2,5,0,0,8,6] [] [] t78206 = true := by
  dsimp only [t78206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116757_ok,t116758_ok,t116759_ok,t116760_ok]
  decide +kernel
def t78205 : CertTree := (.branch false t116753 [(3,t116754),(6,t116755),(7,t116756)])
theorem t78205_ok : checkTreeNode 11 72 10 [1,3,9,0,2,5,0,0,8,6] [] [] t78205 = true := by
  dsimp only [t78205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116753_ok,t116754_ok,t116755_ok,t116756_ok]
  decide +kernel
def t78204 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t78204_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,0,0,8,6] [9] [] t78204 = true := by
  decide +kernel
def t78203 : CertTree := (.branch false t116749 [(2,t116750),(3,t116751),(6,t116752)])
theorem t78203_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,0,8,9,6] [] [] t78203 = true := by
  dsimp only [t78203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116749_ok,t116750_ok,t116751_ok,t116752_ok]
  decide +kernel
def t78202 : CertTree := (.branch false t116745 [(2,t116746),(3,t116747),(8,t116748)])
theorem t78202_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,9,8,0,6] [] [] t78202 = true := by
  dsimp only [t78202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116745_ok,t116746_ok,t116747_ok,t116748_ok]
  decide +kernel
def t78201 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t78201_ok : checkTreeNode 11 72 10 [1,3,0,9,2,5,0,8,0,6] [] [] t78201 = true := by
  decide +kernel
def t78200 : CertTree := (.branch false t116741 [(3,t116742),(6,t116743),(8,t116744)])
theorem t78200_ok : checkTreeNode 11 72 10 [1,3,9,0,2,5,0,8,0,6] [] [] t78200 = true := by
  dsimp only [t78200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116741_ok,t116742_ok,t116743_ok,t116744_ok]
  decide +kernel
def t78199 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t78199_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,0,8,0,6] [9] [] t78199 = true := by
  decide +kernel
def t78198 : CertTree := (.conflictDup 4 7 8 10)
theorem t78198_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,8,0,9,6] [] [] t78198 = true := by
  decide +kernel
def t78197 : CertTree := (.branch false t116737 [(2,t116738),(3,t116739),(8,t116740)])
theorem t78197_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,8,9,0,6] [] [] t78197 = true := by
  dsimp only [t78197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116737_ok,t116738_ok,t116739_ok,t116740_ok]
  decide +kernel
def t78196 : CertTree := (.dual 10005 [(667,p 0x555290714830a4144a083c718838c2),(666,p 0x2a4210)] [])
theorem t78196_ok : checkTreeNode 11 72 10 [1,3,0,9,2,5,8,0,0,6] [] [] t78196 = true := by
  decide +kernel
def t78195 : CertTree := (.conflictDup 0 3 5 7)
theorem t78195_ok : checkTreeNode 11 72 10 [1,3,9,0,2,5,8,0,0,6] [] [] t78195 = true := by
  decide +kernel
def t78194 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t78194_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,8,0,0,6] [9] [] t78194 = true := by
  decide +kernel
def t78193 : CertTree := (.branch false t116733 [(3,t116734),(6,t116735),(7,t116736)])
theorem t78193_ok : checkTreeNode 11 72 10 [1,3,8,0,2,5,0,0,9,6] [] [] t78193 = true := by
  dsimp only [t78193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116733_ok,t116734_ok,t116735_ok,t116736_ok]
  decide +kernel
def t78192 : CertTree := (.branch false t116729 [(3,t116730),(6,t116731),(8,t116732)])
theorem t78192_ok : checkTreeNode 11 72 10 [1,3,8,0,2,5,0,9,0,6] [] [] t78192 = true := by
  dsimp only [t78192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116729_ok,t116730_ok,t116731_ok,t116732_ok]
  decide +kernel
def t78191 : CertTree := (.dual 9999 [(588,p 0x555290712830941478c41862083102),(1177,p 0x5484202908),(2941,p 0x264210)] [])
theorem t78191_ok : checkTreeNode 11 72 10 [1,3,8,0,2,5,9,0,0,6] [] [] t78191 = true := by
  decide +kernel
def t78190 : CertTree := (.conflictDup 1 3 3 5)
theorem t78190_ok : checkTreeNode 11 72 10 [1,3,8,9,2,5,0,0,0,6] [] [] t78190 = true := by
  decide +kernel
def t78189 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t78189_ok : checkTreeNode 11 72 10 [1,3,8,0,2,5,0,0,0,6] [9] [] t78189 = true := by
  decide +kernel
def t78188 : CertTree := (.branch false t116725 [(2,t116726),(3,t116727),(6,t116728)])
theorem t78188_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,0,9,6,8] [] [] t78188 = true := by
  dsimp only [t78188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116725_ok,t116726_ok,t116727_ok,t116728_ok]
  decide +kernel
def t78187 : CertTree := (.conflictDup 5 7 8 10)
theorem t78187_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,9,0,6,8] [] [] t78187 = true := by
  decide +kernel
def t78186 : CertTree := (.dual 9999 [(667,p 0x2aa94730939441c834618830c2),(166,p 0x2a990730839439c834618830c2)] [])
theorem t78186_ok : checkTreeNode 11 72 10 [1,3,0,9,2,5,0,0,6,8] [] [] t78186 = true := by
  decide +kernel
def t78185 : CertTree := (.branch false t116721 [(3,t116722),(6,t116723),(7,t116724)])
theorem t78185_ok : checkTreeNode 11 72 10 [1,3,9,0,2,5,0,0,6,8] [] [] t78185 = true := by
  dsimp only [t78185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116721_ok,t116722_ok,t116723_ok,t116724_ok]
  decide +kernel
def t78184 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t78184_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,0,0,6,8] [9] [] t78184 = true := by
  decide +kernel
def t78183 : CertTree := (.branch false t116717 [(2,t116718),(3,t116719),(6,t116720)])
theorem t78183_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,0,8,6,9] [] [] t78183 = true := by
  dsimp only [t78183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116717_ok,t116718_ok,t116719_ok,t116720_ok]
  decide +kernel
def t78182 : CertTree := (.conflictDup 5 7 7 9)
theorem t78182_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,9,8,6,0] [] [] t78182 = true := by
  decide +kernel
def t78181 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t78181_ok : checkTreeNode 11 72 10 [1,3,0,9,2,5,0,8,6,0] [] [] t78181 = true := by
  decide +kernel
def t78180 : CertTree := (.dual 10003 [(667,p 0xa94a48a520a92730939478c41862083102),(666,p 0x54a52488e73073942908)] [])
theorem t78180_ok : checkTreeNode 11 72 10 [1,3,9,0,2,5,0,8,6,0] [] [] t78180 = true := by
  decide +kernel
def t78179 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t78179_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,0,8,6,0] [9] [] t78179 = true := by
  decide +kernel
def t78178 : CertTree := (.branch false t116713 [(2,t116714),(3,t116715),(6,t116716)])
theorem t78178_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,0,6,9,8] [] [] t78178 = true := by
  dsimp only [t78178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116713_ok,t116714_ok,t116715_ok,t116716_ok]
  decide +kernel
def t78177 : CertTree := (.dual 10000 [(588,p 0x54a4a0524e292614929134618828c2),(883,p 0xa94940b1c318818c2),(294,p 0x14948b1c318818c2)] [])
theorem t78177_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,9,6,0,8] [] [] t78177 = true := by
  decide +kernel
def t78176 : CertTree := (.dual 9997 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t78176_ok : checkTreeNode 11 72 10 [1,3,0,9,2,5,0,6,0,8] [] [] t78176 = true := by
  decide +kernel
def t78175 : CertTree := (.dual 9998 [(769,p 0x54a4a0a92730939478c41862083102),(1539,p 0x94a439ce)] [])
theorem t78175_ok : checkTreeNode 11 72 10 [1,3,9,0,2,5,0,6,0,8] [] [] t78175 = true := by
  decide +kernel
def t78174 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t78174_ok : checkTreeNode 11 72 10 [1,3,0,0,2,5,0,6,0,8] [9] [] t78174 = true := by
  decide +kernel
def t44831 : CertTree := (.branch false t78204 [(2,t78205),(3,t78206),(6,t78207),(7,t78208)])
theorem t44831_ok : checkTreeNode 11 72 9 [1,3,0,0,2,5,0,0,8,6] [] [] t44831 = true := by
  dsimp only [t44831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78204_ok,t78205_ok,t78206_ok,t78207_ok,t78208_ok]
  decide +kernel
def t44830 : CertTree := (.branch false t78199 [(2,t78200),(3,t78201),(6,t78202),(8,t78203)])
theorem t44830_ok : checkTreeNode 11 72 9 [1,3,0,0,2,5,0,8,0,6] [] [] t44830 = true := by
  dsimp only [t44830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78199_ok,t78200_ok,t78201_ok,t78202_ok,t78203_ok]
  decide +kernel
def t44829 : CertTree := (.branch false t78194 [(2,t78195),(3,t78196),(7,t78197),(8,t78198)])
theorem t44829_ok : checkTreeNode 11 72 9 [1,3,0,0,2,5,8,0,0,6] [] [] t44829 = true := by
  dsimp only [t44829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78194_ok,t78195_ok,t78196_ok,t78197_ok,t78198_ok]
  decide +kernel
def t44828 : CertTree := (.dual 12 [(1,p 0xaaaa92730939441c834618830c2)] [])
theorem t44828_ok : checkTreeNode 11 72 9 [1,3,0,8,2,5,0,0,0,6] [] [] t44828 = true := by
  decide +kernel
def t44827 : CertTree := (.branch false t78189 [(3,t78190),(6,t78191),(7,t78192),(8,t78193)])
theorem t44827_ok : checkTreeNode 11 72 9 [1,3,8,0,2,5,0,0,0,6] [] [] t44827 = true := by
  dsimp only [t44827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78189_ok,t78190_ok,t78191_ok,t78192_ok,t78193_ok]
  decide +kernel
def t44826 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t44826_ok : checkTreeNode 11 72 9 [1,3,0,0,2,5,0,0,0,6] [8] [] t44826 = true := by
  decide +kernel
def t44825 : CertTree := (.branch false t78184 [(2,t78185),(3,t78186),(6,t78187),(7,t78188)])
theorem t44825_ok : checkTreeNode 11 72 9 [1,3,0,0,2,5,0,0,6,8] [] [] t44825 = true := by
  dsimp only [t44825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78184_ok,t78185_ok,t78186_ok,t78187_ok,t78188_ok]
  decide +kernel
def t44824 : CertTree := (.branch false t78179 [(2,t78180),(3,t78181),(6,t78182),(9,t78183)])
theorem t44824_ok : checkTreeNode 11 72 9 [1,3,0,0,2,5,0,8,6,0] [] [] t44824 = true := by
  dsimp only [t44824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78179_ok,t78180_ok,t78181_ok,t78182_ok,t78183_ok]
  decide +kernel
def t44823 : CertTree := (.dual 10003 [(667,p 0x1529492a520e290612828f34618830c2),(666,p 0x54a524990838b1c318818c2)] [])
theorem t44823_ok : checkTreeNode 11 72 9 [1,3,0,0,2,5,8,0,6,0] [] [] t44823 = true := by
  decide +kernel
def t44822 : CertTree := (.dual 12 [(1,p 0x1529492aa92730939441c834618830c2)] [])
theorem t44822_ok : checkTreeNode 11 72 9 [1,3,0,8,2,5,0,0,6,0] [] [] t44822 = true := by
  decide +kernel
def t44821 : CertTree := (.dual 9998 [(769,p 0x1529492aa92730939478c41862083102),(1539,p 0x294a2239ce)] [])
theorem t44821_ok : checkTreeNode 11 72 9 [1,3,8,0,2,5,0,0,6,0] [] [] t44821 = true := by
  decide +kernel
def t44820 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t44820_ok : checkTreeNode 11 72 9 [1,3,0,0,2,5,0,0,6,0] [8] [] t44820 = true := by
  decide +kernel
def t44819 : CertTree := (.branch false t78174 [(2,t78175),(3,t78176),(6,t78177),(8,t78178)])
theorem t44819_ok : checkTreeNode 11 72 9 [1,3,0,0,2,5,0,6,0,8] [] [] t44819 = true := by
  dsimp only [t44819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78174_ok,t78175_ok,t78176_ok,t78177_ok,t78178_ok]
  decide +kernel
def t44818 : CertTree := (.dual 10003 [(667,p 0x15294914a41524e612728f34618830c2),(666,p 0xa94a4911ce60e728b1c318818c2)] [])
theorem t44818_ok : checkTreeNode 11 72 9 [1,3,0,0,2,5,0,6,8,0] [] [] t44818 = true := by
  decide +kernel
def t44817 : CertTree := (.dual 9998 [(571,p 0x1554a4a0524e292614928f34618830c2),(858,p 0x2aa94940d1c318818c2),(285,p 0x1529290e18c4),(286,p 0x2a4a52),(2857,p 0x5294)] [])
theorem t44817_ok : checkTreeNode 11 72 9 [1,3,0,0,2,5,8,6,0,0] [] [] t44817 = true := by
  decide +kernel
def t44816 : CertTree := (.dual 10002 [(370,p 0x1554a4a0a92730839441c834618830c2),(618,p 0x1554a4a0a90730739439c82c518828c2),(308,p 0x155494a039ce),(679,p 0x54a4a439ce),(62,p 0x2a5252),(1296,p 0x2a4a52)] [])
theorem t44816_ok : checkTreeNode 11 72 9 [1,3,0,8,2,5,0,6,0,0] [] [] t44816 = true := by
  decide +kernel
def t44815 : CertTree := (.dual 9998 [(769,p 0x1554a4a0a92730939478c41862083102),(1539,p 0x5494a439ce)] [])
theorem t44815_ok : checkTreeNode 11 72 9 [1,3,8,0,2,5,0,6,0,0] [] [] t44815 = true := by
  decide +kernel
def t44814 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t44814_ok : checkTreeNode 11 72 9 [1,3,0,0,2,5,0,6,0,0] [8] [] t44814 = true := by
  decide +kernel
def t22005 : CertTree := (.branch false t44826 [(2,t44827),(3,t44828),(6,t44829),(7,t44830),(8,t44831)])
theorem t22005_ok : checkTreeNode 11 72 8 [1,3,0,0,2,5,0,0,0,6] [] [] t22005 = true := by
  dsimp only [t22005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44826_ok,t44827_ok,t44828_ok,t44829_ok,t44830_ok,t44831_ok]
  decide +kernel
def t22004 : CertTree := (.branch false t44820 [(2,t44821),(3,t44822),(6,t44823),(7,t44824),(9,t44825)])
theorem t22004_ok : checkTreeNode 11 72 8 [1,3,0,0,2,5,0,0,6,0] [] [] t22004 = true := by
  dsimp only [t22004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44820_ok,t44821_ok,t44822_ok,t44823_ok,t44824_ok,t44825_ok]
  decide +kernel
def t22003 : CertTree := (.branch false t44814 [(2,t44815),(3,t44816),(6,t44817),(8,t44818),(9,t44819)])
theorem t22003_ok : checkTreeNode 11 72 8 [1,3,0,0,2,5,0,6,0,0] [] [] t22003 = true := by
  dsimp only [t22003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44814_ok,t44815_ok,t44816_ok,t44817_ok,t44818_ok,t44819_ok]
  decide +kernel
def t8371 : CertTree := (.advance 4 6 t22005)
theorem t8371_ok : checkTreeNode 11 72 7 [1,3,0,0,2,5,0,0,0,6] [] [] t8371 = true := by
  dsimp only [t8371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22005_ok]
  decide +kernel
def t8370 : CertTree := (.advance 4 6 t22004)
theorem t8370_ok : checkTreeNode 11 72 7 [1,3,0,0,2,5,0,0,6,0] [] [] t8370 = true := by
  dsimp only [t8370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22004_ok]
  decide +kernel
def t8369 : CertTree := (.advance 4 6 t22003)
theorem t8369_ok : checkTreeNode 11 72 7 [1,3,0,0,2,5,0,6,0,0] [] [] t8369 = true := by
  dsimp only [t8369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22003_ok]
  decide +kernel
def t8368 : CertTree := (.dual 10005 [(667,p 0x2aaaa520e29061482913c618830c2),(1333,p 0x154c842018c6),(2000,p 0x2a4a52)] [])
theorem t8368_ok : checkTreeNode 11 72 7 [1,3,0,0,2,5,6,0,0,0] [] [] t8368 = true := by
  decide +kernel
def t8367 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t8367_ok : checkTreeNode 11 72 7 [1,3,0,6,2,5,0,0,0,0] [] [] t8367 = true := by
  decide +kernel
def t8366 : CertTree := (.dual 10005 [(667,p 0x2aaaaa94730a39488e41862083102),(1333,p 0xaa64210),(2000,p 0x2a4a52)] [])
theorem t8366_ok : checkTreeNode 11 72 7 [1,3,6,0,2,5,0,0,0,0] [] [] t8366 = true := by
  decide +kernel
def t8365 : CertTree := (.dual 30 [(1,p 0x55555528e610728f34518828c2),(2,p 0x55555520e60e728d2c418820c2),(2,p 0x2aaaa78e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t8365_ok : checkTreeNode 11 72 7 [1,3,0,0,2,5,0,0,0,0] [6] [] t8365 = true := by
  decide +kernel
def t2472 : CertTree := (.branch false t8365 [(2,t8366),(3,t8367),(6,t8368),(7,t8369),(8,t8370),(9,t8371)])
theorem t2472_ok : checkTreeNode 11 72 6 [1,3,0,0,2,5,0,0,0,0] [] [] t2472 = true := by
  dsimp only [t2472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8365_ok,t8366_ok,t8367_ok,t8368_ok,t8369_ok,t8370_ok,t8371_ok]
  decide +kernel
end Pure11L72
