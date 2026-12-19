import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229071 : CertTree := (.conflictDup 0 4 7 10)
theorem t229071_ok : checkTreeNode 11 72 17 [1,3,9,10,11,6,8,16,5,2] [15] [] t229071 = true := by
  decide +kernel
def t229070 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229070_ok : checkTreeNode 11 72 17 [1,3,9,10,11,6,8,0,5,2] [16,15] [] t229070 = true := by
  decide +kernel
def t229069 : CertTree := (.conflictDup 1 5 6 9)
theorem t229069_ok : checkTreeNode 11 72 17 [1,3,9,11,8,6,16,10,5,2] [] [] t229069 = true := by
  decide +kernel
def t229068 : CertTree := (.dual 1 [] [])
theorem t229068_ok : checkTreeNode 11 72 17 [1,3,9,11,8,6,0,10,5,2] [16] [] t229068 = true := by
  decide +kernel
def t229067 : CertTree := (.conflictDup 0 4 7 10)
theorem t229067_ok : checkTreeNode 11 72 17 [1,3,9,10,8,6,11,16,5,2] [15] [] t229067 = true := by
  decide +kernel
def t229066 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229066_ok : checkTreeNode 11 72 17 [1,3,9,10,8,6,11,0,5,2] [16,15] [] t229066 = true := by
  decide +kernel
def t229065 : CertTree := (.conflictDup 1 4 7 9)
theorem t229065_ok : checkTreeNode 11 72 17 [1,3,10,8,11,6,9,16,5,2] [12] [] t229065 = true := by
  decide +kernel
def t229064 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229064_ok : checkTreeNode 11 72 17 [1,3,10,8,11,6,9,0,5,2] [16,12] [] t229064 = true := by
  decide +kernel
def t226859 : CertTree := (.conflictDup 1 4 7 10)
theorem t226859_ok : checkTreeNode 11 72 16 [1,3,9,10,11,6,8,15,5,2] [] [] t226859 = true := by
  decide +kernel
def t226858 : CertTree := (.branch false t229070 [(7,t229071)])
theorem t226858_ok : checkTreeNode 11 72 16 [1,3,9,10,11,6,8,0,5,2] [15] [] t226858 = true := by
  dsimp only [t226858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229070_ok,t229071_ok]
  decide +kernel
def t226857 : CertTree := (.branch false t229068 [(6,t229069)])
theorem t226857_ok : checkTreeNode 11 72 16 [1,3,9,11,8,6,0,10,5,2] [] [] t226857 = true := by
  dsimp only [t226857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229068_ok,t229069_ok]
  decide +kernel
def t226856 : CertTree := (.conflictDup 1 4 7 10)
theorem t226856_ok : checkTreeNode 11 72 16 [1,3,9,10,8,6,11,15,5,2] [] [] t226856 = true := by
  decide +kernel
def t226855 : CertTree := (.branch false t229066 [(7,t229067)])
theorem t226855_ok : checkTreeNode 11 72 16 [1,3,9,10,8,6,11,0,5,2] [15] [] t226855 = true := by
  dsimp only [t226855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229066_ok,t229067_ok]
  decide +kernel
def t226854 : CertTree := (.branch false t229064 [(7,t229065)])
theorem t226854_ok : checkTreeNode 11 72 16 [1,3,10,8,11,6,9,0,5,2] [12] [] t226854 = true := by
  dsimp only [t226854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229064_ok,t229065_ok]
  decide +kernel
def t222629 : CertTree := (.conflictDup 2 4 6 9)
theorem t222629_ok : checkTreeNode 11 72 15 [1,3,14,9,11,6,10,8,5,2] [12] [] t222629 = true := by
  decide +kernel
def t222628 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222628_ok : checkTreeNode 11 72 15 [1,3,0,9,11,6,10,8,5,2] [14,12] [] t222628 = true := by
  decide +kernel
def t222627 : CertTree := (.branch false t226858 [(7,t226859)])
theorem t222627_ok : checkTreeNode 11 72 15 [1,3,9,10,11,6,8,0,5,2] [] [] t222627 = true := by
  dsimp only [t222627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226858_ok,t226859_ok]
  decide +kernel
def t222626 : CertTree := (.advance 7 9 t226857)
theorem t222626_ok : checkTreeNode 11 72 15 [1,3,9,11,8,6,0,10,5,2] [] [] t222626 = true := by
  dsimp only [t222626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226857_ok]
  decide +kernel
def t222625 : CertTree := (.branch false t226855 [(7,t226856)])
theorem t222625_ok : checkTreeNode 11 72 15 [1,3,9,10,8,6,11,0,5,2] [] [] t222625 = true := by
  dsimp only [t222625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226855_ok,t226856_ok]
  decide +kernel
def t222624 : CertTree := (.advance 5 7 t226854)
theorem t222624_ok : checkTreeNode 11 72 15 [1,3,10,8,11,6,9,0,5,2] [12] [] t222624 = true := by
  dsimp only [t222624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226854_ok]
  decide +kernel
def t222623 : CertTree := (.conflictDup 2 4 6 8)
theorem t222623_ok : checkTreeNode 11 72 15 [1,3,8,14,10,6,9,13,5,2] [] [] t222623 = true := by
  decide +kernel
def t222622 : CertTree := (.dual 1 [] [])
theorem t222622_ok : checkTreeNode 11 72 15 [1,3,8,0,10,6,9,13,5,2] [14] [] t222622 = true := by
  decide +kernel
def t222621 : CertTree := (.conflictDup 1 4 7 10)
theorem t222621_ok : checkTreeNode 11 72 15 [1,3,8,10,13,6,9,14,5,2] [] [] t222621 = true := by
  decide +kernel
def t222620 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t222620_ok : checkTreeNode 11 72 15 [1,3,8,10,13,6,9,0,5,2] [14] [] t222620 = true := by
  decide +kernel
def t222619 : CertTree := (.conflictDup 3 5 6 8)
theorem t222619_ok : checkTreeNode 11 72 15 [1,3,8,14,9,6,10,13,5,2] [] [] t222619 = true := by
  decide +kernel
def t222618 : CertTree := (.dual 1 [] [])
theorem t222618_ok : checkTreeNode 11 72 15 [1,3,8,0,9,6,10,13,5,2] [14] [] t222618 = true := by
  decide +kernel
def t222617 : CertTree := (.conflictDup 0 4 7 10)
theorem t222617_ok : checkTreeNode 11 72 15 [1,3,8,9,13,6,10,14,5,2] [] [] t222617 = true := by
  decide +kernel
def t222616 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t222616_ok : checkTreeNode 11 72 15 [1,3,8,9,13,6,10,0,5,2] [14] [] t222616 = true := by
  decide +kernel
def t212771 : CertTree := (.branch false t222628 [(2,t222629)])
theorem t212771_ok : checkTreeNode 11 72 14 [1,3,0,9,11,6,10,8,5,2] [12] [] t212771 = true := by
  dsimp only [t212771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222628_ok,t222629_ok]
  decide +kernel
def t212770 : CertTree := (.advance 5 7 t222627)
theorem t212770_ok : checkTreeNode 11 72 14 [1,3,9,10,11,6,8,0,5,2] [] [] t212770 = true := by
  dsimp only [t212770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222627_ok]
  decide +kernel
def t212769 : CertTree := (.conflictDup 0 3 7 9)
theorem t212769_ok : checkTreeNode 11 72 14 [1,3,13,10,8,6,9,12,5,2] [11] [] t212769 = true := by
  decide +kernel
def t212768 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212768_ok : checkTreeNode 11 72 14 [1,3,0,10,8,6,9,12,5,2] [13,11] [] t212768 = true := by
  decide +kernel
def t212767 : CertTree := (.advance 4 6 t222626)
theorem t212767_ok : checkTreeNode 11 72 14 [1,3,9,11,8,6,0,10,5,2] [] [] t212767 = true := by
  dsimp only [t212767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222626_ok]
  decide +kernel
def t212766 : CertTree := (.advance 4 6 t222625)
theorem t212766_ok : checkTreeNode 11 72 14 [1,3,9,10,8,6,11,0,5,2] [] [] t212766 = true := by
  dsimp only [t212766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222625_ok]
  decide +kernel
def t212765 : CertTree := (.conflictDup 1 3 7 10)
theorem t212765_ok : checkTreeNode 11 72 14 [1,3,13,8,11,6,12,9,5,2] [10] [] t212765 = true := by
  decide +kernel
def t212764 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212764_ok : checkTreeNode 11 72 14 [1,3,0,8,11,6,12,9,5,2] [13,10] [] t212764 = true := by
  decide +kernel
def t212763 : CertTree := (.conflictDup 0 3 7 9)
theorem t212763_ok : checkTreeNode 11 72 14 [1,3,13,8,10,6,9,12,5,2] [11] [] t212763 = true := by
  decide +kernel
def t212762 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212762_ok : checkTreeNode 11 72 14 [1,3,0,8,10,6,9,12,5,2] [13,11] [] t212762 = true := by
  decide +kernel
def t212761 : CertTree := (.advance 0 3 t222624)
theorem t212761_ok : checkTreeNode 11 72 14 [1,3,10,8,11,6,9,0,5,2] [12] [] t212761 = true := by
  dsimp only [t212761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222624_ok]
  decide +kernel
def t212760 : CertTree := (.branch false t222622 [(3,t222623)])
theorem t212760_ok : checkTreeNode 11 72 14 [1,3,8,0,10,6,9,13,5,2] [] [] t212760 = true := by
  dsimp only [t212760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222622_ok,t222623_ok]
  decide +kernel
def t212759 : CertTree := (.conflictDup 0 4 4 7)
theorem t212759_ok : checkTreeNode 11 72 14 [1,3,8,13,10,6,9,0,5,2] [] [] t212759 = true := by
  decide +kernel
def t212758 : CertTree := (.dual 1 [] [])
theorem t212758_ok : checkTreeNode 11 72 14 [1,3,8,0,10,6,9,0,5,2] [13] [] t212758 = true := by
  decide +kernel
def t212757 : CertTree := (.conflictDup 2 4 7 9)
theorem t212757_ok : checkTreeNode 11 72 14 [1,3,8,10,0,6,9,13,5,2] [] [] t212757 = true := by
  decide +kernel
def t212756 : CertTree := (.branch false t222620 [(7,t222621)])
theorem t212756_ok : checkTreeNode 11 72 14 [1,3,8,10,13,6,9,0,5,2] [] [] t212756 = true := by
  dsimp only [t212756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222620_ok,t222621_ok]
  decide +kernel
def t212755 : CertTree := (.dual 1 [] [])
theorem t212755_ok : checkTreeNode 11 72 14 [1,3,8,10,0,6,9,0,5,2] [13] [] t212755 = true := by
  decide +kernel
def t212754 : CertTree := (.branch false t222618 [(3,t222619)])
theorem t212754_ok : checkTreeNode 11 72 14 [1,3,8,0,9,6,10,13,5,2] [] [] t212754 = true := by
  dsimp only [t212754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222618_ok,t222619_ok]
  decide +kernel
def t212753 : CertTree := (.conflictDup 0 4 4 7)
theorem t212753_ok : checkTreeNode 11 72 14 [1,3,8,13,9,6,10,0,5,2] [] [] t212753 = true := by
  decide +kernel
def t212752 : CertTree := (.dual 1 [] [])
theorem t212752_ok : checkTreeNode 11 72 14 [1,3,8,0,9,6,10,0,5,2] [13] [] t212752 = true := by
  decide +kernel
def t212751 : CertTree := (.conflictDup 2 4 7 9)
theorem t212751_ok : checkTreeNode 11 72 14 [1,3,8,10,9,6,0,13,5,2] [] [] t212751 = true := by
  decide +kernel
def t212750 : CertTree := (.conflictDup 3 5 5 7)
theorem t212750_ok : checkTreeNode 11 72 14 [1,3,8,10,9,6,13,0,5,2] [] [] t212750 = true := by
  decide +kernel
def t212749 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t212749_ok : checkTreeNode 11 72 14 [1,3,8,10,9,6,0,0,5,2] [13] [] t212749 = true := by
  decide +kernel
def t212748 : CertTree := (.conflictDup 1 4 7 10)
theorem t212748_ok : checkTreeNode 11 72 14 [1,3,8,9,0,6,10,13,5,2] [] [] t212748 = true := by
  decide +kernel
def t212747 : CertTree := (.branch false t222616 [(7,t222617)])
theorem t212747_ok : checkTreeNode 11 72 14 [1,3,8,9,13,6,10,0,5,2] [] [] t212747 = true := by
  dsimp only [t212747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222616_ok,t222617_ok]
  decide +kernel
def t212746 : CertTree := (.dual 1 [] [])
theorem t212746_ok : checkTreeNode 11 72 14 [1,3,8,9,0,6,10,0,5,2] [13] [] t212746 = true := by
  decide +kernel
def t212745 : CertTree := (.conflictDup 1 4 7 10)
theorem t212745_ok : checkTreeNode 11 72 14 [1,3,8,9,10,6,0,13,5,2] [] [] t212745 = true := by
  decide +kernel
def t212744 : CertTree := (.conflictDup 3 5 5 7)
theorem t212744_ok : checkTreeNode 11 72 14 [1,3,8,9,10,6,13,0,5,2] [] [] t212744 = true := by
  decide +kernel
def t212743 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t212743_ok : checkTreeNode 11 72 14 [1,3,8,9,10,6,0,0,5,2] [13] [] t212743 = true := by
  decide +kernel
def t193404 : CertTree := (.conflictDup 1 3 7 10)
theorem t193404_ok : checkTreeNode 11 72 13 [1,3,12,9,11,6,10,8,5,2] [] [] t193404 = true := by
  decide +kernel
def t193403 : CertTree := (.advance 7 9 t212771)
theorem t193403_ok : checkTreeNode 11 72 13 [1,3,0,9,11,6,10,8,5,2] [12] [] t193403 = true := by
  dsimp only [t193403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212771_ok]
  decide +kernel
def t193402 : CertTree := (.conflictDup 4 6 6 8)
theorem t193402_ok : checkTreeNode 11 72 13 [1,3,0,9,12,6,10,8,5,2] [11] [] t193402 = true := by
  decide +kernel
def t193401 : CertTree := (.conflictDup 1 3 7 10)
theorem t193401_ok : checkTreeNode 11 72 13 [1,3,12,9,0,6,10,8,5,2] [11] [] t193401 = true := by
  decide +kernel
def t193400 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193400_ok : checkTreeNode 11 72 13 [1,3,0,9,0,6,10,8,5,2] [12,11] [] t193400 = true := by
  decide +kernel
def t193399 : CertTree := (.conflictDup 3 6 6 9)
theorem t193399_ok : checkTreeNode 11 72 13 [1,3,0,9,10,6,12,8,5,2] [11] [] t193399 = true := by
  decide +kernel
def t193398 : CertTree := (.conflictDup 1 3 7 10)
theorem t193398_ok : checkTreeNode 11 72 13 [1,3,12,9,10,6,0,8,5,2] [11] [] t193398 = true := by
  decide +kernel
def t193397 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193397_ok : checkTreeNode 11 72 13 [1,3,0,9,10,6,0,8,5,2] [12,11] [] t193397 = true := by
  decide +kernel
def t193396 : CertTree := (.conflictDup 3 5 7 10)
theorem t193396_ok : checkTreeNode 11 72 13 [1,3,0,10,9,6,8,12,5,2] [11] [] t193396 = true := by
  decide +kernel
def t193395 : CertTree := (.conflictDup 1 3 4 6)
theorem t193395_ok : checkTreeNode 11 72 13 [1,3,12,10,9,6,8,0,5,2] [11] [] t193395 = true := by
  decide +kernel
def t193394 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193394_ok : checkTreeNode 11 72 13 [1,3,0,10,9,6,8,0,5,2] [12,11] [] t193394 = true := by
  decide +kernel
def t193393 : CertTree := (.conflictDup 3 5 6 8)
theorem t193393_ok : checkTreeNode 11 72 13 [1,3,0,11,9,6,8,12,5,2] [10] [] t193393 = true := by
  decide +kernel
def t193392 : CertTree := (.conflictDup 2 4 4 7)
theorem t193392_ok : checkTreeNode 11 72 13 [1,3,12,11,9,6,8,0,5,2] [10] [] t193392 = true := by
  decide +kernel
def t193391 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193391_ok : checkTreeNode 11 72 13 [1,3,0,11,9,6,8,0,5,2] [12,10] [] t193391 = true := by
  decide +kernel
def t193390 : CertTree := (.conflictDup 4 6 6 8)
theorem t193390_ok : checkTreeNode 11 72 13 [1,3,0,9,12,6,8,10,5,2] [11] [] t193390 = true := by
  decide +kernel
def t193389 : CertTree := (.conflictDup 1 3 7 9)
theorem t193389_ok : checkTreeNode 11 72 13 [1,3,12,9,0,6,8,10,5,2] [11] [] t193389 = true := by
  decide +kernel
def t193388 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193388_ok : checkTreeNode 11 72 13 [1,3,0,9,0,6,8,10,5,2] [12,11] [] t193388 = true := by
  decide +kernel
def t193387 : CertTree := (.conflictDup 3 5 7 10)
theorem t193387_ok : checkTreeNode 11 72 13 [1,3,0,9,10,6,8,12,5,2] [11] [] t193387 = true := by
  decide +kernel
def t193386 : CertTree := (.conflictDup 1 4 4 7)
theorem t193386_ok : checkTreeNode 11 72 13 [1,3,12,9,10,6,8,0,5,2] [11] [] t193386 = true := by
  decide +kernel
def t193385 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193385_ok : checkTreeNode 11 72 13 [1,3,0,9,10,6,8,0,5,2] [12,11] [] t193385 = true := by
  decide +kernel
def t193384 : CertTree := (.conflictDup 4 6 7 10)
theorem t193384_ok : checkTreeNode 11 72 13 [1,3,0,9,12,6,8,11,5,2] [10] [] t193384 = true := by
  decide +kernel
def t193383 : CertTree := (.conflictDup 0 3 7 9)
theorem t193383_ok : checkTreeNode 11 72 13 [1,3,12,9,0,6,8,11,5,2] [10] [] t193383 = true := by
  decide +kernel
def t193382 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193382_ok : checkTreeNode 11 72 13 [1,3,0,9,0,6,8,11,5,2] [12,10] [] t193382 = true := by
  decide +kernel
def t193381 : CertTree := (.conflictDup 4 6 7 9)
theorem t193381_ok : checkTreeNode 11 72 13 [1,3,0,9,11,6,8,12,5,2] [10] [] t193381 = true := by
  decide +kernel
def t193380 : CertTree := (.conflictDup 0 4 4 7)
theorem t193380_ok : checkTreeNode 11 72 13 [1,3,12,9,11,6,8,0,5,2] [10] [] t193380 = true := by
  decide +kernel
def t193379 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193379_ok : checkTreeNode 11 72 13 [1,3,0,9,11,6,8,0,5,2] [12,10] [] t193379 = true := by
  decide +kernel
def t193378 : CertTree := (.advance 0 3 t212770)
theorem t193378_ok : checkTreeNode 11 72 13 [1,3,9,10,11,6,8,0,5,2] [] [] t193378 = true := by
  dsimp only [t193378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212770_ok]
  decide +kernel
def t193377 : CertTree := (.conflictDup 3 6 6 10)
theorem t193377_ok : checkTreeNode 11 72 13 [1,3,0,11,10,6,8,12,5,2] [9] [] t193377 = true := by
  decide +kernel
def t193376 : CertTree := (.conflictDup 0 3 4 6)
theorem t193376_ok : checkTreeNode 11 72 13 [1,3,12,11,10,6,8,0,5,2] [9] [] t193376 = true := by
  decide +kernel
def t193375 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193375_ok : checkTreeNode 11 72 13 [1,3,0,11,10,6,8,0,5,2] [12,9] [] t193375 = true := by
  decide +kernel
def t193374 : CertTree := (.conflictDup 4 6 7 9)
theorem t193374_ok : checkTreeNode 11 72 13 [1,3,0,10,11,6,8,12,5,2] [9] [] t193374 = true := by
  decide +kernel
def t193373 : CertTree := (.conflictDup 1 4 4 7)
theorem t193373_ok : checkTreeNode 11 72 13 [1,3,12,10,11,6,8,0,5,2] [9] [] t193373 = true := by
  decide +kernel
def t193372 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193372_ok : checkTreeNode 11 72 13 [1,3,0,10,11,6,8,0,5,2] [12,9] [] t193372 = true := by
  decide +kernel
def t193371 : CertTree := (.branch false t212768 [(2,t212769)])
theorem t193371_ok : checkTreeNode 11 72 13 [1,3,0,10,8,6,9,12,5,2] [11] [] t193371 = true := by
  dsimp only [t193371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212768_ok,t212769_ok]
  decide +kernel
def t193370 : CertTree := (.conflictDup 1 3 5 7)
theorem t193370_ok : checkTreeNode 11 72 13 [1,3,12,10,8,6,9,0,5,2] [11] [] t193370 = true := by
  decide +kernel
def t193369 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193369_ok : checkTreeNode 11 72 13 [1,3,0,10,8,6,9,0,5,2] [12,11] [] t193369 = true := by
  decide +kernel
def t193368 : CertTree := (.conflictDup 3 5 7 10)
theorem t193368_ok : checkTreeNode 11 72 13 [1,3,0,11,8,6,9,12,5,2] [10] [] t193368 = true := by
  decide +kernel
def t193367 : CertTree := (.conflictDup 1 3 5 7)
theorem t193367_ok : checkTreeNode 11 72 13 [1,3,12,11,8,6,9,0,5,2] [10] [] t193367 = true := by
  decide +kernel
def t193366 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193366_ok : checkTreeNode 11 72 13 [1,3,0,11,8,6,9,0,5,2] [12,10] [] t193366 = true := by
  decide +kernel
def t193365 : CertTree := (.conflictDup 3 5 7 9)
theorem t193365_ok : checkTreeNode 11 72 13 [1,3,0,9,8,6,10,12,5,2] [11] [] t193365 = true := by
  decide +kernel
def t193364 : CertTree := (.conflictDup 0 3 5 7)
theorem t193364_ok : checkTreeNode 11 72 13 [1,3,12,9,8,6,10,0,5,2] [11] [] t193364 = true := by
  decide +kernel
def t193363 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193363_ok : checkTreeNode 11 72 13 [1,3,0,9,8,6,10,0,5,2] [12,11] [] t193363 = true := by
  decide +kernel
def t193362 : CertTree := (.conflictDup 5 7 7 10)
theorem t193362_ok : checkTreeNode 11 72 13 [1,3,0,9,8,6,12,11,5,2] [10] [] t193362 = true := by
  decide +kernel
def t193361 : CertTree := (.conflictDup 0 3 7 9)
theorem t193361_ok : checkTreeNode 11 72 13 [1,3,12,9,8,6,0,11,5,2] [10] [] t193361 = true := by
  decide +kernel
def t193360 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193360_ok : checkTreeNode 11 72 13 [1,3,0,9,8,6,0,11,5,2] [12,10] [] t193360 = true := by
  decide +kernel
def t193359 : CertTree := (.advance 0 3 t212767)
theorem t193359_ok : checkTreeNode 11 72 13 [1,3,9,11,8,6,0,10,5,2] [] [] t193359 = true := by
  dsimp only [t193359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212767_ok]
  decide +kernel
def t193358 : CertTree := (.advance 0 3 t212766)
theorem t193358_ok : checkTreeNode 11 72 13 [1,3,9,10,8,6,11,0,5,2] [] [] t193358 = true := by
  dsimp only [t193358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212766_ok]
  decide +kernel
def t193357 : CertTree := (.conflictDup 3 5 6 8)
theorem t193357_ok : checkTreeNode 11 72 13 [1,3,0,8,12,6,11,9,5,2] [10] [] t193357 = true := by
  decide +kernel
def t193356 : CertTree := (.conflictDup 0 3 7 10)
theorem t193356_ok : checkTreeNode 11 72 13 [1,3,12,8,0,6,11,9,5,2] [10] [] t193356 = true := by
  decide +kernel
def t193355 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193355_ok : checkTreeNode 11 72 13 [1,3,0,8,0,6,11,9,5,2] [12,10] [] t193355 = true := by
  decide +kernel
def t193354 : CertTree := (.branch false t212764 [(2,t212765)])
theorem t193354_ok : checkTreeNode 11 72 13 [1,3,0,8,11,6,12,9,5,2] [10] [] t193354 = true := by
  dsimp only [t193354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212764_ok,t212765_ok]
  decide +kernel
def t193353 : CertTree := (.conflictDup 0 3 7 10)
theorem t193353_ok : checkTreeNode 11 72 13 [1,3,12,8,11,6,0,9,5,2] [10] [] t193353 = true := by
  decide +kernel
def t193352 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193352_ok : checkTreeNode 11 72 13 [1,3,0,8,11,6,0,9,5,2] [12,10] [] t193352 = true := by
  decide +kernel
def t193351 : CertTree := (.branch false t212762 [(2,t212763)])
theorem t193351_ok : checkTreeNode 11 72 13 [1,3,0,8,10,6,9,12,5,2] [11] [] t193351 = true := by
  dsimp only [t193351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212762_ok,t212763_ok]
  decide +kernel
def t193350 : CertTree := (.conflictDup 1 3 5 7)
theorem t193350_ok : checkTreeNode 11 72 13 [1,3,12,8,10,6,9,0,5,2] [11] [] t193350 = true := by
  decide +kernel
def t193349 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193349_ok : checkTreeNode 11 72 13 [1,3,0,8,10,6,9,0,5,2] [12,11] [] t193349 = true := by
  decide +kernel
def t193348 : CertTree := (.conflictDup 3 5 7 10)
theorem t193348_ok : checkTreeNode 11 72 13 [1,3,10,8,11,6,9,12,5,2] [] [] t193348 = true := by
  decide +kernel
def t193347 : CertTree := (.advance 1 3 t212761)
theorem t193347_ok : checkTreeNode 11 72 13 [1,3,10,8,11,6,9,0,5,2] [12] [] t193347 = true := by
  dsimp only [t193347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212761_ok]
  decide +kernel
def t193346 : CertTree := (.conflictDup 4 6 7 10)
theorem t193346_ok : checkTreeNode 11 72 13 [1,3,0,8,12,6,9,11,5,2] [10] [] t193346 = true := by
  decide +kernel
def t193345 : CertTree := (.conflictDup 0 3 7 9)
theorem t193345_ok : checkTreeNode 11 72 13 [1,3,12,8,0,6,9,11,5,2] [10] [] t193345 = true := by
  decide +kernel
def t193344 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193344_ok : checkTreeNode 11 72 13 [1,3,0,8,0,6,9,11,5,2] [12,10] [] t193344 = true := by
  decide +kernel
def t193343 : CertTree := (.conflictDup 3 5 7 10)
theorem t193343_ok : checkTreeNode 11 72 13 [1,3,0,8,11,6,9,12,5,2] [10] [] t193343 = true := by
  decide +kernel
def t193342 : CertTree := (.conflictDup 1 3 5 7)
theorem t193342_ok : checkTreeNode 11 72 13 [1,3,12,8,11,6,9,0,5,2] [10] [] t193342 = true := by
  decide +kernel
def t193341 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193341_ok : checkTreeNode 11 72 13 [1,3,0,8,11,6,9,0,5,2] [12,10] [] t193341 = true := by
  decide +kernel
def t193340 : CertTree := (.conflictDup 3 5 7 9)
theorem t193340_ok : checkTreeNode 11 72 13 [1,3,0,8,9,6,10,12,5,2] [11] [] t193340 = true := by
  decide +kernel
def t193339 : CertTree := (.conflictDup 0 3 5 7)
theorem t193339_ok : checkTreeNode 11 72 13 [1,3,12,8,9,6,10,0,5,2] [11] [] t193339 = true := by
  decide +kernel
def t193338 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193338_ok : checkTreeNode 11 72 13 [1,3,0,8,9,6,10,0,5,2] [12,11] [] t193338 = true := by
  decide +kernel
def t193337 : CertTree := (.conflictDup 5 7 7 10)
theorem t193337_ok : checkTreeNode 11 72 13 [1,3,0,8,9,6,12,11,5,2] [10] [] t193337 = true := by
  decide +kernel
def t193336 : CertTree := (.conflictDup 0 3 7 9)
theorem t193336_ok : checkTreeNode 11 72 13 [1,3,12,8,9,6,0,11,5,2] [10] [] t193336 = true := by
  decide +kernel
def t193335 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193335_ok : checkTreeNode 11 72 13 [1,3,0,8,9,6,0,11,5,2] [12,10] [] t193335 = true := by
  decide +kernel
def t193334 : CertTree := (.conflictDup 3 5 7 10)
theorem t193334_ok : checkTreeNode 11 72 13 [1,3,0,8,11,6,10,12,5,2] [9] [] t193334 = true := by
  decide +kernel
def t193333 : CertTree := (.conflictDup 0 3 5 7)
theorem t193333_ok : checkTreeNode 11 72 13 [1,3,12,8,11,6,10,0,5,2] [9] [] t193333 = true := by
  decide +kernel
def t193332 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193332_ok : checkTreeNode 11 72 13 [1,3,0,8,11,6,10,0,5,2] [12,9] [] t193332 = true := by
  decide +kernel
def t193331 : CertTree := (.conflictDup 5 7 7 9)
theorem t193331_ok : checkTreeNode 11 72 13 [1,3,0,8,10,6,11,12,5,2] [9] [] t193331 = true := by
  decide +kernel
def t193330 : CertTree := (.conflictDup 0 3 4 6)
theorem t193330_ok : checkTreeNode 11 72 13 [1,3,12,8,10,6,11,0,5,2] [9] [] t193330 = true := by
  decide +kernel
def t193329 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193329_ok : checkTreeNode 11 72 13 [1,3,0,8,10,6,11,0,5,2] [12,9] [] t193329 = true := by
  decide +kernel
def t193328 : CertTree := (.branch false t212758 [(3,t212759),(7,t212760)])
theorem t193328_ok : checkTreeNode 11 72 13 [1,3,8,0,10,6,9,0,5,2] [] [] t193328 = true := by
  dsimp only [t193328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212758_ok,t212759_ok,t212760_ok]
  decide +kernel
def t193327 : CertTree := (.branch false t212755 [(4,t212756),(7,t212757)])
theorem t193327_ok : checkTreeNode 11 72 13 [1,3,8,10,0,6,9,0,5,2] [] [] t193327 = true := by
  dsimp only [t193327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212755_ok,t212756_ok,t212757_ok]
  decide +kernel
def t193326 : CertTree := (.branch false t212752 [(3,t212753),(7,t212754)])
theorem t193326_ok : checkTreeNode 11 72 13 [1,3,8,0,9,6,10,0,5,2] [] [] t193326 = true := by
  dsimp only [t193326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212752_ok,t212753_ok,t212754_ok]
  decide +kernel
def t193325 : CertTree := (.branch false t212749 [(6,t212750),(7,t212751)])
theorem t193325_ok : checkTreeNode 11 72 13 [1,3,8,10,9,6,0,0,5,2] [] [] t193325 = true := by
  dsimp only [t193325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212749_ok,t212750_ok,t212751_ok]
  decide +kernel
def t193324 : CertTree := (.branch false t212746 [(4,t212747),(7,t212748)])
theorem t193324_ok : checkTreeNode 11 72 13 [1,3,8,9,0,6,10,0,5,2] [] [] t193324 = true := by
  dsimp only [t193324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212746_ok,t212747_ok,t212748_ok]
  decide +kernel
def t193323 : CertTree := (.branch false t212743 [(6,t212744),(7,t212745)])
theorem t193323_ok : checkTreeNode 11 72 13 [1,3,8,9,10,6,0,0,5,2] [] [] t193323 = true := by
  dsimp only [t193323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212743_ok,t212744_ok,t212745_ok]
  decide +kernel
def t164387 : CertTree := (.branch false t193403 [(2,t193404)])
theorem t164387_ok : checkTreeNode 11 72 12 [1,3,0,9,11,6,10,8,5,2] [] [] t164387 = true := by
  dsimp only [t164387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193403_ok,t193404_ok]
  decide +kernel
def t164386 : CertTree := (.conflictDup 0 3 7 10)
theorem t164386_ok : checkTreeNode 11 72 12 [1,3,11,9,0,6,10,8,5,2] [] [] t164386 = true := by
  decide +kernel
def t164385 : CertTree := (.branch false t193400 [(2,t193401),(4,t193402)])
theorem t164385_ok : checkTreeNode 11 72 12 [1,3,0,9,0,6,10,8,5,2] [11] [] t164385 = true := by
  dsimp only [t164385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193400_ok,t193401_ok,t193402_ok]
  decide +kernel
def t164384 : CertTree := (.conflictDup 3 5 6 8)
theorem t164384_ok : checkTreeNode 11 72 12 [1,3,0,9,10,6,11,8,5,2] [] [] t164384 = true := by
  decide +kernel
def t164383 : CertTree := (.conflictDup 0 3 7 10)
theorem t164383_ok : checkTreeNode 11 72 12 [1,3,11,9,10,6,0,8,5,2] [] [] t164383 = true := by
  decide +kernel
def t164382 : CertTree := (.branch false t193397 [(2,t193398),(6,t193399)])
theorem t164382_ok : checkTreeNode 11 72 12 [1,3,0,9,10,6,0,8,5,2] [11] [] t164382 = true := by
  dsimp only [t164382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193397_ok,t193398_ok,t193399_ok]
  decide +kernel
def t164381 : CertTree := (.conflictDup 3 5 6 8)
theorem t164381_ok : checkTreeNode 11 72 12 [1,3,0,10,9,6,8,11,5,2] [] [] t164381 = true := by
  decide +kernel
def t164380 : CertTree := (.conflictDup 1 3 5 7)
theorem t164380_ok : checkTreeNode 11 72 12 [1,3,11,10,9,6,8,0,5,2] [] [] t164380 = true := by
  decide +kernel
def t164379 : CertTree := (.branch false t193394 [(2,t193395),(7,t193396)])
theorem t164379_ok : checkTreeNode 11 72 12 [1,3,0,10,9,6,8,0,5,2] [11] [] t164379 = true := by
  dsimp only [t164379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193394_ok,t193395_ok,t193396_ok]
  decide +kernel
def t164378 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t164378_ok : checkTreeNode 11 72 12 [1,3,0,0,9,6,8,11,5,2] [10] [] t164378 = true := by
  decide +kernel
def t164377 : CertTree := (.branch false t193391 [(2,t193392),(7,t193393)])
theorem t164377_ok : checkTreeNode 11 72 12 [1,3,0,11,9,6,8,0,5,2] [10] [] t164377 = true := by
  dsimp only [t164377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193391_ok,t193392_ok,t193393_ok]
  decide +kernel
def t164376 : CertTree := (.conflictDup 1 3 5 7)
theorem t164376_ok : checkTreeNode 11 72 12 [1,3,11,0,9,6,8,0,5,2] [10] [] t164376 = true := by
  decide +kernel
def t164375 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t164375_ok : checkTreeNode 11 72 12 [1,3,0,0,9,6,8,0,5,2] [11,10] [] t164375 = true := by
  decide +kernel
def t164374 : CertTree := (.conflictDup 4 6 7 10)
theorem t164374_ok : checkTreeNode 11 72 12 [1,3,0,9,11,6,8,10,5,2] [] [] t164374 = true := by
  decide +kernel
def t164373 : CertTree := (.conflictDup 0 3 7 9)
theorem t164373_ok : checkTreeNode 11 72 12 [1,3,11,9,0,6,8,10,5,2] [] [] t164373 = true := by
  decide +kernel
def t164372 : CertTree := (.branch false t193388 [(2,t193389),(4,t193390)])
theorem t164372_ok : checkTreeNode 11 72 12 [1,3,0,9,0,6,8,10,5,2] [11] [] t164372 = true := by
  dsimp only [t164372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193388_ok,t193389_ok,t193390_ok]
  decide +kernel
def t164371 : CertTree := (.conflictDup 4 6 7 9)
theorem t164371_ok : checkTreeNode 11 72 12 [1,3,0,9,10,6,8,11,5,2] [] [] t164371 = true := by
  decide +kernel
def t164370 : CertTree := (.conflictDup 1 3 5 7)
theorem t164370_ok : checkTreeNode 11 72 12 [1,3,11,9,10,6,8,0,5,2] [] [] t164370 = true := by
  decide +kernel
def t164369 : CertTree := (.branch false t193385 [(2,t193386),(7,t193387)])
theorem t164369_ok : checkTreeNode 11 72 12 [1,3,0,9,10,6,8,0,5,2] [11] [] t164369 = true := by
  dsimp only [t164369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193385_ok,t193386_ok,t193387_ok]
  decide +kernel
def t164368 : CertTree := (.branch false t193382 [(2,t193383),(4,t193384)])
theorem t164368_ok : checkTreeNode 11 72 12 [1,3,0,9,0,6,8,11,5,2] [10] [] t164368 = true := by
  dsimp only [t164368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193382_ok,t193383_ok,t193384_ok]
  decide +kernel
def t164367 : CertTree := (.branch false t193379 [(2,t193380),(7,t193381)])
theorem t164367_ok : checkTreeNode 11 72 12 [1,3,0,9,11,6,8,0,5,2] [10] [] t164367 = true := by
  dsimp only [t164367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193379_ok,t193380_ok,t193381_ok]
  decide +kernel
def t164366 : CertTree := (.conflictDup 1 3 5 7)
theorem t164366_ok : checkTreeNode 11 72 12 [1,3,11,9,0,6,8,0,5,2] [10] [] t164366 = true := by
  decide +kernel
def t164365 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164365_ok : checkTreeNode 11 72 12 [1,3,0,9,0,6,8,0,5,2] [11,10] [] t164365 = true := by
  decide +kernel
def t164364 : CertTree := (.conflictDup 4 6 7 10)
theorem t164364_ok : checkTreeNode 11 72 12 [1,3,9,0,11,6,8,10,5,2] [] [] t164364 = true := by
  decide +kernel
def t164363 : CertTree := (.conflictDup 1 4 6 9)
theorem t164363_ok : checkTreeNode 11 72 12 [1,3,9,11,0,6,8,10,5,2] [] [] t164363 = true := by
  decide +kernel
def t164362 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t164362_ok : checkTreeNode 11 72 12 [1,3,9,0,0,6,8,10,5,2] [11] [] t164362 = true := by
  decide +kernel
def t164361 : CertTree := (.conflictDup 4 6 7 9)
theorem t164361_ok : checkTreeNode 11 72 12 [1,3,9,0,10,6,8,11,5,2] [] [] t164361 = true := by
  decide +kernel
def t164360 : CertTree := (.conflictDup 0 4 4 7)
theorem t164360_ok : checkTreeNode 11 72 12 [1,3,9,11,10,6,8,0,5,2] [] [] t164360 = true := by
  decide +kernel
def t164359 : CertTree := (.dual 5 [(1,p 0xa4202908),(1,p 0x94202908),(1,p 0x2108)] [])
theorem t164359_ok : checkTreeNode 11 72 12 [1,3,9,0,10,6,8,0,5,2] [11] [] t164359 = true := by
  decide +kernel
def t164358 : CertTree := (.conflictDup 2 4 6 8)
theorem t164358_ok : checkTreeNode 11 72 12 [1,3,9,10,0,6,8,11,5,2] [] [] t164358 = true := by
  decide +kernel
def t164357 : CertTree := (.advance 1 3 t193378)
theorem t164357_ok : checkTreeNode 11 72 12 [1,3,9,10,11,6,8,0,5,2] [] [] t164357 = true := by
  dsimp only [t164357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193378_ok]
  decide +kernel
def t164356 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t164356_ok : checkTreeNode 11 72 12 [1,3,9,10,0,6,8,0,5,2] [11] [] t164356 = true := by
  decide +kernel
def t164355 : CertTree := (.conflictDup 4 6 7 9)
theorem t164355_ok : checkTreeNode 11 72 12 [1,3,0,0,10,6,8,11,5,2] [9] [] t164355 = true := by
  decide +kernel
def t164354 : CertTree := (.branch false t193375 [(2,t193376),(7,t193377)])
theorem t164354_ok : checkTreeNode 11 72 12 [1,3,0,11,10,6,8,0,5,2] [9] [] t164354 = true := by
  dsimp only [t164354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193375_ok,t193376_ok,t193377_ok]
  decide +kernel
def t164353 : CertTree := (.conflictDup 1 3 5 7)
theorem t164353_ok : checkTreeNode 11 72 12 [1,3,11,0,10,6,8,0,5,2] [9] [] t164353 = true := by
  decide +kernel
def t164352 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t164352_ok : checkTreeNode 11 72 12 [1,3,0,0,10,6,8,0,5,2] [11,9] [] t164352 = true := by
  decide +kernel
def t164351 : CertTree := (.dual 3 [(1,p 0x314a1c318818c2)] [])
theorem t164351_ok : checkTreeNode 11 72 12 [1,3,0,10,0,6,8,11,5,2] [9] [] t164351 = true := by
  decide +kernel
def t164350 : CertTree := (.branch false t193372 [(2,t193373),(7,t193374)])
theorem t164350_ok : checkTreeNode 11 72 12 [1,3,0,10,11,6,8,0,5,2] [9] [] t164350 = true := by
  dsimp only [t164350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193372_ok,t193373_ok,t193374_ok]
  decide +kernel
def t164349 : CertTree := (.conflictDup 1 3 5 7)
theorem t164349_ok : checkTreeNode 11 72 12 [1,3,11,10,0,6,8,0,5,2] [9] [] t164349 = true := by
  decide +kernel
def t164348 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164348_ok : checkTreeNode 11 72 12 [1,3,0,10,0,6,8,0,5,2] [11,9] [] t164348 = true := by
  decide +kernel
def t164347 : CertTree := (.conflictDup 3 5 7 10)
theorem t164347_ok : checkTreeNode 11 72 12 [1,3,0,10,8,6,9,11,5,2] [] [] t164347 = true := by
  decide +kernel
def t164346 : CertTree := (.conflictDup 0 3 5 7)
theorem t164346_ok : checkTreeNode 11 72 12 [1,3,11,10,8,6,9,0,5,2] [] [] t164346 = true := by
  decide +kernel
def t164345 : CertTree := (.branch false t193369 [(2,t193370),(7,t193371)])
theorem t164345_ok : checkTreeNode 11 72 12 [1,3,0,10,8,6,9,0,5,2] [11] [] t164345 = true := by
  dsimp only [t164345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193369_ok,t193370_ok,t193371_ok]
  decide +kernel
def t164344 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t164344_ok : checkTreeNode 11 72 12 [1,3,0,0,8,6,9,11,5,2] [10] [] t164344 = true := by
  decide +kernel
def t164343 : CertTree := (.branch false t193366 [(2,t193367),(7,t193368)])
theorem t164343_ok : checkTreeNode 11 72 12 [1,3,0,11,8,6,9,0,5,2] [10] [] t164343 = true := by
  dsimp only [t164343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193366_ok,t193367_ok,t193368_ok]
  decide +kernel
def t164342 : CertTree := (.conflictDup 0 3 5 7)
theorem t164342_ok : checkTreeNode 11 72 12 [1,3,11,0,8,6,9,0,5,2] [10] [] t164342 = true := by
  decide +kernel
def t164341 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t164341_ok : checkTreeNode 11 72 12 [1,3,0,0,8,6,9,0,5,2] [11,10] [] t164341 = true := by
  decide +kernel
def t164340 : CertTree := (.conflictDup 5 7 7 9)
theorem t164340_ok : checkTreeNode 11 72 12 [1,3,0,9,8,6,10,11,5,2] [] [] t164340 = true := by
  decide +kernel
def t164339 : CertTree := (.conflictDup 0 4 4 7)
theorem t164339_ok : checkTreeNode 11 72 12 [1,3,11,9,8,6,10,0,5,2] [] [] t164339 = true := by
  decide +kernel
def t164338 : CertTree := (.branch false t193363 [(2,t193364),(7,t193365)])
theorem t164338_ok : checkTreeNode 11 72 12 [1,3,0,9,8,6,10,0,5,2] [11] [] t164338 = true := by
  dsimp only [t164338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193363_ok,t193364_ok,t193365_ok]
  decide +kernel
def t164337 : CertTree := (.branch false t193360 [(2,t193361),(6,t193362)])
theorem t164337_ok : checkTreeNode 11 72 12 [1,3,0,9,8,6,0,11,5,2] [10] [] t164337 = true := by
  dsimp only [t164337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193360_ok,t193361_ok,t193362_ok]
  decide +kernel
def t164336 : CertTree := (.conflictDup 3 5 5 7)
theorem t164336_ok : checkTreeNode 11 72 12 [1,3,0,9,8,6,11,0,5,2] [10] [] t164336 = true := by
  decide +kernel
def t164335 : CertTree := (.conflictDup 1 3 4 6)
theorem t164335_ok : checkTreeNode 11 72 12 [1,3,11,9,8,6,0,0,5,2] [10] [] t164335 = true := by
  decide +kernel
def t164334 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t164334_ok : checkTreeNode 11 72 12 [1,3,0,9,8,6,0,0,5,2] [11,10] [] t164334 = true := by
  decide +kernel
def t164333 : CertTree := (.conflictDup 5 7 7 10)
theorem t164333_ok : checkTreeNode 11 72 12 [1,3,9,0,8,6,11,10,5,2] [] [] t164333 = true := by
  decide +kernel
def t164332 : CertTree := (.advance 1 3 t193359)
theorem t164332_ok : checkTreeNode 11 72 12 [1,3,9,11,8,6,0,10,5,2] [] [] t164332 = true := by
  dsimp only [t164332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193359_ok]
  decide +kernel
def t164331 : CertTree := (.dual 10001 [(1667,p 0x44739858841842082102),(1666,p 0x739c2108)] [])
theorem t164331_ok : checkTreeNode 11 72 12 [1,3,9,0,8,6,0,10,5,2] [11] [] t164331 = true := by
  decide +kernel
def t164330 : CertTree := (.conflictDup 5 7 7 9)
theorem t164330_ok : checkTreeNode 11 72 12 [1,3,9,0,8,6,10,11,5,2] [] [] t164330 = true := by
  decide +kernel
def t164329 : CertTree := (.conflictDup 0 4 4 7)
theorem t164329_ok : checkTreeNode 11 72 12 [1,3,9,11,8,6,10,0,5,2] [] [] t164329 = true := by
  decide +kernel
def t164328 : CertTree := (.dual 5 [(1,p 0xa4202908),(1,p 0x94202908),(1,p 0x2108)] [])
theorem t164328_ok : checkTreeNode 11 72 12 [1,3,9,0,8,6,10,0,5,2] [11] [] t164328 = true := by
  decide +kernel
def t164327 : CertTree := (.conflictDup 3 5 7 10)
theorem t164327_ok : checkTreeNode 11 72 12 [1,3,9,10,8,6,0,11,5,2] [] [] t164327 = true := by
  decide +kernel
def t164326 : CertTree := (.advance 1 3 t193358)
theorem t164326_ok : checkTreeNode 11 72 12 [1,3,9,10,8,6,11,0,5,2] [] [] t164326 = true := by
  dsimp only [t164326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193358_ok]
  decide +kernel
def t164325 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x99e39cc)] [])
theorem t164325_ok : checkTreeNode 11 72 12 [1,3,9,10,8,6,0,0,5,2] [11] [] t164325 = true := by
  decide +kernel
def t164324 : CertTree := (.branch false t193355 [(2,t193356),(4,t193357)])
theorem t164324_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,11,9,5,2] [10] [] t164324 = true := by
  dsimp only [t164324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193355_ok,t193356_ok,t193357_ok]
  decide +kernel
def t164323 : CertTree := (.branch false t193352 [(2,t193353),(6,t193354)])
theorem t164323_ok : checkTreeNode 11 72 12 [1,3,0,8,11,6,0,9,5,2] [10] [] t164323 = true := by
  dsimp only [t164323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193352_ok,t193353_ok,t193354_ok]
  decide +kernel
def t164322 : CertTree := (.conflictDup 1 3 7 9)
theorem t164322_ok : checkTreeNode 11 72 12 [1,3,11,8,0,6,0,9,5,2] [10] [] t164322 = true := by
  decide +kernel
def t164321 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t164321_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,0,9,5,2] [11,10] [] t164321 = true := by
  decide +kernel
def t164320 : CertTree := (.conflictDup 3 5 7 10)
theorem t164320_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,9,11,5,2] [] [] t164320 = true := by
  decide +kernel
def t164319 : CertTree := (.conflictDup 0 3 5 7)
theorem t164319_ok : checkTreeNode 11 72 12 [1,3,11,8,10,6,9,0,5,2] [] [] t164319 = true := by
  decide +kernel
def t164318 : CertTree := (.branch false t193349 [(2,t193350),(7,t193351)])
theorem t164318_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,9,0,5,2] [11] [] t164318 = true := by
  dsimp only [t164318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193349_ok,t193350_ok,t193351_ok]
  decide +kernel
def t164317 : CertTree := (.conflictDup 2 4 7 10)
theorem t164317_ok : checkTreeNode 11 72 12 [1,3,10,8,0,6,9,11,5,2] [] [] t164317 = true := by
  decide +kernel
def t164316 : CertTree := (.branch false t193347 [(7,t193348)])
theorem t164316_ok : checkTreeNode 11 72 12 [1,3,10,8,11,6,9,0,5,2] [] [] t164316 = true := by
  dsimp only [t164316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193347_ok,t193348_ok]
  decide +kernel
def t164315 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t164315_ok : checkTreeNode 11 72 12 [1,3,10,8,0,6,9,0,5,2] [11] [] t164315 = true := by
  decide +kernel
def t164314 : CertTree := (.branch false t193344 [(2,t193345),(4,t193346)])
theorem t164314_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,9,11,5,2] [10] [] t164314 = true := by
  dsimp only [t164314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193344_ok,t193345_ok,t193346_ok]
  decide +kernel
def t164313 : CertTree := (.branch false t193341 [(2,t193342),(7,t193343)])
theorem t164313_ok : checkTreeNode 11 72 12 [1,3,0,8,11,6,9,0,5,2] [10] [] t164313 = true := by
  dsimp only [t164313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193341_ok,t193342_ok,t193343_ok]
  decide +kernel
def t164312 : CertTree := (.conflictDup 0 3 5 7)
theorem t164312_ok : checkTreeNode 11 72 12 [1,3,11,8,0,6,9,0,5,2] [10] [] t164312 = true := by
  decide +kernel
def t164311 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164311_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,9,0,5,2] [11,10] [] t164311 = true := by
  decide +kernel
def t164310 : CertTree := (.conflictDup 5 7 7 9)
theorem t164310_ok : checkTreeNode 11 72 12 [1,3,0,8,9,6,10,11,5,2] [] [] t164310 = true := by
  decide +kernel
def t164309 : CertTree := (.conflictDup 0 3 4 6)
theorem t164309_ok : checkTreeNode 11 72 12 [1,3,11,8,9,6,10,0,5,2] [] [] t164309 = true := by
  decide +kernel
def t164308 : CertTree := (.branch false t193338 [(2,t193339),(7,t193340)])
theorem t164308_ok : checkTreeNode 11 72 12 [1,3,0,8,9,6,10,0,5,2] [11] [] t164308 = true := by
  dsimp only [t164308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193338_ok,t193339_ok,t193340_ok]
  decide +kernel
def t164307 : CertTree := (.conflictDup 2 4 7 10)
theorem t164307_ok : checkTreeNode 11 72 12 [1,3,10,8,9,6,0,11,5,2] [] [] t164307 = true := by
  decide +kernel
def t164306 : CertTree := (.conflictDup 3 5 5 7)
theorem t164306_ok : checkTreeNode 11 72 12 [1,3,10,8,9,6,11,0,5,2] [] [] t164306 = true := by
  decide +kernel
def t164305 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x99e39cc)] [])
theorem t164305_ok : checkTreeNode 11 72 12 [1,3,10,8,9,6,0,0,5,2] [11] [] t164305 = true := by
  decide +kernel
def t164304 : CertTree := (.branch false t193335 [(2,t193336),(6,t193337)])
theorem t164304_ok : checkTreeNode 11 72 12 [1,3,0,8,9,6,0,11,5,2] [10] [] t164304 = true := by
  dsimp only [t164304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193335_ok,t193336_ok,t193337_ok]
  decide +kernel
def t164303 : CertTree := (.conflictDup 3 5 5 7)
theorem t164303_ok : checkTreeNode 11 72 12 [1,3,0,8,9,6,11,0,5,2] [10] [] t164303 = true := by
  decide +kernel
def t164302 : CertTree := (.conflictDup 0 3 4 6)
theorem t164302_ok : checkTreeNode 11 72 12 [1,3,11,8,9,6,0,0,5,2] [10] [] t164302 = true := by
  decide +kernel
def t164301 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t164301_ok : checkTreeNode 11 72 12 [1,3,0,8,9,6,0,0,5,2] [11,10] [] t164301 = true := by
  decide +kernel
def t164300 : CertTree := (.conflictDup 5 7 7 9)
theorem t164300_ok : checkTreeNode 11 72 12 [1,3,9,8,0,6,10,11,5,2] [] [] t164300 = true := by
  decide +kernel
def t164299 : CertTree := (.conflictDup 2 4 4 6)
theorem t164299_ok : checkTreeNode 11 72 12 [1,3,9,8,11,6,10,0,5,2] [] [] t164299 = true := by
  decide +kernel
def t164298 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t164298_ok : checkTreeNode 11 72 12 [1,3,9,8,0,6,10,0,5,2] [11] [] t164298 = true := by
  decide +kernel
def t164297 : CertTree := (.conflictDup 3 5 7 10)
theorem t164297_ok : checkTreeNode 11 72 12 [1,3,9,8,10,6,0,11,5,2] [] [] t164297 = true := by
  decide +kernel
def t164296 : CertTree := (.conflictDup 2 4 5 7)
theorem t164296_ok : checkTreeNode 11 72 12 [1,3,9,8,10,6,11,0,5,2] [] [] t164296 = true := by
  decide +kernel
def t164295 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x99e39cc)] [])
theorem t164295_ok : checkTreeNode 11 72 12 [1,3,9,8,10,6,0,0,5,2] [11] [] t164295 = true := by
  decide +kernel
def t164294 : CertTree := (.conflictDup 5 7 7 10)
theorem t164294_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,11,10,5,2] [9] [] t164294 = true := by
  decide +kernel
def t164293 : CertTree := (.conflictDup 4 6 7 10)
theorem t164293_ok : checkTreeNode 11 72 12 [1,3,0,8,11,6,0,10,5,2] [9] [] t164293 = true := by
  decide +kernel
def t164292 : CertTree := (.conflictDup 0 3 7 9)
theorem t164292_ok : checkTreeNode 11 72 12 [1,3,11,8,0,6,0,10,5,2] [9] [] t164292 = true := by
  decide +kernel
def t164291 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t164291_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,0,10,5,2] [11,9] [] t164291 = true := by
  decide +kernel
def t164290 : CertTree := (.conflictDup 5 7 7 9)
theorem t164290_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,10,11,5,2] [9] [] t164290 = true := by
  decide +kernel
def t164289 : CertTree := (.branch false t193332 [(2,t193333),(7,t193334)])
theorem t164289_ok : checkTreeNode 11 72 12 [1,3,0,8,11,6,10,0,5,2] [9] [] t164289 = true := by
  dsimp only [t164289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193332_ok,t193333_ok,t193334_ok]
  decide +kernel
def t164288 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t164288_ok : checkTreeNode 11 72 12 [1,3,11,8,0,6,10,0,5,2] [9] [] t164288 = true := by
  decide +kernel
def t164287 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164287_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,10,0,5,2] [11,9] [] t164287 = true := by
  decide +kernel
def t164286 : CertTree := (.conflictDup 3 5 7 10)
theorem t164286_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,0,11,5,2] [9] [] t164286 = true := by
  decide +kernel
def t164285 : CertTree := (.branch false t193329 [(2,t193330),(7,t193331)])
theorem t164285_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,11,0,5,2] [9] [] t164285 = true := by
  dsimp only [t164285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193329_ok,t193330_ok,t193331_ok]
  decide +kernel
def t164284 : CertTree := (.dual 9 [(1,p 0x153c739839ca),(2,p 0xa9e39cc)] [])
theorem t164284_ok : checkTreeNode 11 72 12 [1,3,11,8,10,6,0,0,5,2] [9] [] t164284 = true := by
  decide +kernel
def t164283 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t164283_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,0,0,5,2] [11,9] [] t164283 = true := by
  decide +kernel
def t164282 : CertTree := (.advance 0 3 t193328)
theorem t164282_ok : checkTreeNode 11 72 12 [1,3,8,0,10,6,9,0,5,2] [] [] t164282 = true := by
  dsimp only [t164282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193328_ok]
  decide +kernel
def t164281 : CertTree := (.advance 0 3 t193327)
theorem t164281_ok : checkTreeNode 11 72 12 [1,3,8,10,0,6,9,0,5,2] [] [] t164281 = true := by
  dsimp only [t164281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193327_ok]
  decide +kernel
def t164280 : CertTree := (.advance 0 3 t193326)
theorem t164280_ok : checkTreeNode 11 72 12 [1,3,8,0,9,6,10,0,5,2] [] [] t164280 = true := by
  dsimp only [t164280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193326_ok]
  decide +kernel
def t164279 : CertTree := (.advance 0 3 t193325)
theorem t164279_ok : checkTreeNode 11 72 12 [1,3,8,10,9,6,0,0,5,2] [] [] t164279 = true := by
  dsimp only [t164279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193325_ok]
  decide +kernel
def t164278 : CertTree := (.advance 0 3 t193324)
theorem t164278_ok : checkTreeNode 11 72 12 [1,3,8,9,0,6,10,0,5,2] [] [] t164278 = true := by
  dsimp only [t164278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193324_ok]
  decide +kernel
def t164277 : CertTree := (.advance 0 3 t193323)
theorem t164277_ok : checkTreeNode 11 72 12 [1,3,8,9,10,6,0,0,5,2] [] [] t164277 = true := by
  dsimp only [t164277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193323_ok]
  decide +kernel
def t127841 : CertTree := (.branch false t164385 [(2,t164386),(4,t164387)])
theorem t127841_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,10,8,5,2] [] [] t127841 = true := by
  dsimp only [t127841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164385_ok,t164386_ok,t164387_ok]
  decide +kernel
def t127840 : CertTree := (.branch false t164382 [(2,t164383),(6,t164384)])
theorem t127840_ok : checkTreeNode 11 72 11 [1,3,0,9,10,6,0,8,5,2] [] [] t127840 = true := by
  dsimp only [t127840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164382_ok,t164383_ok,t164384_ok]
  decide +kernel
def t127839 : CertTree := (.conflictDup 1 3 7 9)
theorem t127839_ok : checkTreeNode 11 72 11 [1,3,10,9,0,6,0,8,5,2] [] [] t127839 = true := by
  decide +kernel
def t127838 : CertTree := (.dual 3 [(1,p 0x111ce61a29481c318818c2)] [])
theorem t127838_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,0,8,5,2] [10] [] t127838 = true := by
  decide +kernel
def t127837 : CertTree := (.conflictDup 4 6 7 9)
theorem t127837_ok : checkTreeNode 11 72 11 [1,3,0,0,9,6,8,10,5,2] [] [] t127837 = true := by
  decide +kernel
def t127836 : CertTree := (.branch false t164379 [(2,t164380),(7,t164381)])
theorem t127836_ok : checkTreeNode 11 72 11 [1,3,0,10,9,6,8,0,5,2] [] [] t127836 = true := by
  dsimp only [t127836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164379_ok,t164380_ok,t164381_ok]
  decide +kernel
def t127835 : CertTree := (.conflictDup 0 3 5 7)
theorem t127835_ok : checkTreeNode 11 72 11 [1,3,10,0,9,6,8,0,5,2] [] [] t127835 = true := by
  decide +kernel
def t127834 : CertTree := (.branch false t164375 [(2,t164376),(3,t164377),(7,t164378)])
theorem t127834_ok : checkTreeNode 11 72 11 [1,3,0,0,9,6,8,0,5,2] [10] [] t127834 = true := by
  dsimp only [t127834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164375_ok,t164376_ok,t164377_ok,t164378_ok]
  decide +kernel
def t127833 : CertTree := (.branch false t164372 [(2,t164373),(4,t164374)])
theorem t127833_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,8,10,5,2] [] [] t127833 = true := by
  dsimp only [t127833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164372_ok,t164373_ok,t164374_ok]
  decide +kernel
def t127832 : CertTree := (.branch false t164369 [(2,t164370),(7,t164371)])
theorem t127832_ok : checkTreeNode 11 72 11 [1,3,0,9,10,6,8,0,5,2] [] [] t127832 = true := by
  dsimp only [t127832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164369_ok,t164370_ok,t164371_ok]
  decide +kernel
def t127831 : CertTree := (.conflictDup 0 3 5 7)
theorem t127831_ok : checkTreeNode 11 72 11 [1,3,10,9,0,6,8,0,5,2] [] [] t127831 = true := by
  decide +kernel
def t127830 : CertTree := (.branch false t164365 [(2,t164366),(4,t164367),(7,t164368)])
theorem t127830_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,8,0,5,2] [10] [] t127830 = true := by
  dsimp only [t127830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164365_ok,t164366_ok,t164367_ok,t164368_ok]
  decide +kernel
def t127829 : CertTree := (.branch false t164362 [(3,t164363),(4,t164364)])
theorem t127829_ok : checkTreeNode 11 72 11 [1,3,9,0,0,6,8,10,5,2] [] [] t127829 = true := by
  dsimp only [t127829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164362_ok,t164363_ok,t164364_ok]
  decide +kernel
def t127828 : CertTree := (.branch false t164359 [(3,t164360),(7,t164361)])
theorem t127828_ok : checkTreeNode 11 72 11 [1,3,9,0,10,6,8,0,5,2] [] [] t127828 = true := by
  dsimp only [t127828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164359_ok,t164360_ok,t164361_ok]
  decide +kernel
def t127827 : CertTree := (.branch false t164356 [(4,t164357),(7,t164358)])
theorem t127827_ok : checkTreeNode 11 72 11 [1,3,9,10,0,6,8,0,5,2] [] [] t127827 = true := by
  dsimp only [t127827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164356_ok,t164357_ok,t164358_ok]
  decide +kernel
def t127826 : CertTree := (.dual 2 [(1,p 0x25081a2108)] [])
theorem t127826_ok : checkTreeNode 11 72 11 [1,3,9,0,0,6,8,0,5,2] [10] [] t127826 = true := by
  decide +kernel
def t127825 : CertTree := (.dual 3 [(1,p 0x34b1c318818c2)] [])
theorem t127825_ok : checkTreeNode 11 72 11 [1,3,0,0,0,6,8,10,5,2] [9] [] t127825 = true := by
  decide +kernel
def t127824 : CertTree := (.branch false t164352 [(2,t164353),(3,t164354),(7,t164355)])
theorem t127824_ok : checkTreeNode 11 72 11 [1,3,0,0,10,6,8,0,5,2] [9] [] t127824 = true := by
  dsimp only [t127824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164352_ok,t164353_ok,t164354_ok,t164355_ok]
  decide +kernel
def t127823 : CertTree := (.branch false t164348 [(2,t164349),(4,t164350),(7,t164351)])
theorem t127823_ok : checkTreeNode 11 72 11 [1,3,0,10,0,6,8,0,5,2] [9] [] t127823 = true := by
  dsimp only [t127823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164348_ok,t164349_ok,t164350_ok,t164351_ok]
  decide +kernel
def t127822 : CertTree := (.conflictDup 0 3 5 7)
theorem t127822_ok : checkTreeNode 11 72 11 [1,3,10,0,0,6,8,0,5,2] [9] [] t127822 = true := by
  decide +kernel
def t127821 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t127821_ok : checkTreeNode 11 72 11 [1,3,0,0,0,6,8,0,5,2] [10,9] [] t127821 = true := by
  decide +kernel
def t127820 : CertTree := (.conflictDup 5 7 7 9)
theorem t127820_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,9,10,5,2] [] [] t127820 = true := by
  decide +kernel
def t127819 : CertTree := (.branch false t164345 [(2,t164346),(7,t164347)])
theorem t127819_ok : checkTreeNode 11 72 11 [1,3,0,10,8,6,9,0,5,2] [] [] t127819 = true := by
  dsimp only [t127819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164345_ok,t164346_ok,t164347_ok]
  decide +kernel
def t127818 : CertTree := (.conflictDup 0 3 4 6)
theorem t127818_ok : checkTreeNode 11 72 11 [1,3,10,0,8,6,9,0,5,2] [] [] t127818 = true := by
  decide +kernel
def t127817 : CertTree := (.branch false t164341 [(2,t164342),(3,t164343),(7,t164344)])
theorem t127817_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,9,0,5,2] [10] [] t127817 = true := by
  dsimp only [t127817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164341_ok,t164342_ok,t164343_ok,t164344_ok]
  decide +kernel
def t127816 : CertTree := (.conflictDup 3 5 7 10)
theorem t127816_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,0,10,5,2] [] [] t127816 = true := by
  decide +kernel
def t127815 : CertTree := (.branch false t164338 [(2,t164339),(7,t164340)])
theorem t127815_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,10,0,5,2] [] [] t127815 = true := by
  dsimp only [t127815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164338_ok,t164339_ok,t164340_ok]
  decide +kernel
def t127814 : CertTree := (.conflictDup 0 3 4 6)
theorem t127814_ok : checkTreeNode 11 72 11 [1,3,10,9,8,6,0,0,5,2] [] [] t127814 = true := by
  decide +kernel
def t127813 : CertTree := (.branch false t164334 [(2,t164335),(6,t164336),(7,t164337)])
theorem t127813_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,0,0,5,2] [10] [] t127813 = true := by
  dsimp only [t127813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164334_ok,t164335_ok,t164336_ok,t164337_ok]
  decide +kernel
def t127812 : CertTree := (.branch false t164331 [(3,t164332),(6,t164333)])
theorem t127812_ok : checkTreeNode 11 72 11 [1,3,9,0,8,6,0,10,5,2] [] [] t127812 = true := by
  dsimp only [t127812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164331_ok,t164332_ok,t164333_ok]
  decide +kernel
def t127811 : CertTree := (.branch false t164328 [(3,t164329),(7,t164330)])
theorem t127811_ok : checkTreeNode 11 72 11 [1,3,9,0,8,6,10,0,5,2] [] [] t127811 = true := by
  dsimp only [t127811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164328_ok,t164329_ok,t164330_ok]
  decide +kernel
def t127810 : CertTree := (.branch false t164325 [(6,t164326),(7,t164327)])
theorem t127810_ok : checkTreeNode 11 72 11 [1,3,9,10,8,6,0,0,5,2] [] [] t127810 = true := by
  dsimp only [t127810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164325_ok,t164326_ok,t164327_ok]
  decide +kernel
def t127809 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t127809_ok : checkTreeNode 11 72 11 [1,3,9,0,8,6,0,0,5,2] [10] [] t127809 = true := by
  decide +kernel
def t127808 : CertTree := (.conflictDup 5 7 7 10)
theorem t127808_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,10,9,5,2] [] [] t127808 = true := by
  decide +kernel
def t127807 : CertTree := (.conflictDup 4 6 7 10)
theorem t127807_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,0,9,5,2] [] [] t127807 = true := by
  decide +kernel
def t127806 : CertTree := (.conflictDup 0 3 7 9)
theorem t127806_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,0,9,5,2] [] [] t127806 = true := by
  decide +kernel
def t127805 : CertTree := (.branch false t164321 [(2,t164322),(4,t164323),(6,t164324)])
theorem t127805_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,0,9,5,2] [10] [] t127805 = true := by
  dsimp only [t127805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164321_ok,t164322_ok,t164323_ok,t164324_ok]
  decide +kernel
def t127804 : CertTree := (.conflictDup 5 7 7 9)
theorem t127804_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,9,10,5,2] [] [] t127804 = true := by
  decide +kernel
def t127803 : CertTree := (.branch false t164318 [(2,t164319),(7,t164320)])
theorem t127803_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,9,0,5,2] [] [] t127803 = true := by
  dsimp only [t127803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164318_ok,t164319_ok,t164320_ok]
  decide +kernel
def t127802 : CertTree := (.branch false t164315 [(4,t164316),(7,t164317)])
theorem t127802_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,9,0,5,2] [] [] t127802 = true := by
  dsimp only [t127802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164315_ok,t164316_ok,t164317_ok]
  decide +kernel
def t127801 : CertTree := (.branch false t164311 [(2,t164312),(4,t164313),(7,t164314)])
theorem t127801_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,9,0,5,2] [10] [] t127801 = true := by
  dsimp only [t127801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164311_ok,t164312_ok,t164313_ok,t164314_ok]
  decide +kernel
def t127800 : CertTree := (.conflictDup 3 5 7 10)
theorem t127800_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,0,10,5,2] [] [] t127800 = true := by
  decide +kernel
def t127799 : CertTree := (.branch false t164308 [(2,t164309),(7,t164310)])
theorem t127799_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,10,0,5,2] [] [] t127799 = true := by
  dsimp only [t127799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164308_ok,t164309_ok,t164310_ok]
  decide +kernel
def t127798 : CertTree := (.branch false t164305 [(6,t164306),(7,t164307)])
theorem t127798_ok : checkTreeNode 11 72 11 [1,3,10,8,9,6,0,0,5,2] [] [] t127798 = true := by
  dsimp only [t127798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164305_ok,t164306_ok,t164307_ok]
  decide +kernel
def t127797 : CertTree := (.branch false t164301 [(2,t164302),(6,t164303),(7,t164304)])
theorem t127797_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,0,0,5,2] [10] [] t127797 = true := by
  dsimp only [t127797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164301_ok,t164302_ok,t164303_ok,t164304_ok]
  decide +kernel
def t127796 : CertTree := (.conflictDup 2 4 7 10)
theorem t127796_ok : checkTreeNode 11 72 11 [1,3,9,8,0,6,0,10,5,2] [] [] t127796 = true := by
  decide +kernel
def t127795 : CertTree := (.branch false t164298 [(4,t164299),(7,t164300)])
theorem t127795_ok : checkTreeNode 11 72 11 [1,3,9,8,0,6,10,0,5,2] [] [] t127795 = true := by
  dsimp only [t127795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164298_ok,t164299_ok,t164300_ok]
  decide +kernel
def t127794 : CertTree := (.branch false t164295 [(6,t164296),(7,t164297)])
theorem t127794_ok : checkTreeNode 11 72 11 [1,3,9,8,10,6,0,0,5,2] [] [] t127794 = true := by
  dsimp only [t127794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164295_ok,t164296_ok,t164297_ok]
  decide +kernel
def t127793 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t127793_ok : checkTreeNode 11 72 11 [1,3,9,8,0,6,0,0,5,2] [10] [] t127793 = true := by
  decide +kernel
def t127792 : CertTree := (.branch false t164291 [(2,t164292),(4,t164293),(6,t164294)])
theorem t127792_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,0,10,5,2] [9] [] t127792 = true := by
  dsimp only [t127792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164291_ok,t164292_ok,t164293_ok,t164294_ok]
  decide +kernel
def t127791 : CertTree := (.branch false t164287 [(2,t164288),(4,t164289),(7,t164290)])
theorem t127791_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,10,0,5,2] [9] [] t127791 = true := by
  dsimp only [t127791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164287_ok,t164288_ok,t164289_ok,t164290_ok]
  decide +kernel
def t127790 : CertTree := (.branch false t164283 [(2,t164284),(6,t164285),(7,t164286)])
theorem t127790_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,0,0,5,2] [9] [] t127790 = true := by
  dsimp only [t127790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164283_ok,t164284_ok,t164285_ok,t164286_ok]
  decide +kernel
def t127789 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t127789_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,0,0,5,2] [9] [] t127789 = true := by
  decide +kernel
def t127788 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t127788_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,0,0,5,2] [10,9] [] t127788 = true := by
  decide +kernel
def t127787 : CertTree := (.conflictDup 5 7 7 9)
theorem t127787_ok : checkTreeNode 11 72 11 [1,3,8,0,0,6,9,10,5,2] [] [] t127787 = true := by
  decide +kernel
def t127786 : CertTree := (.advance 1 3 t164282)
theorem t127786_ok : checkTreeNode 11 72 11 [1,3,8,0,10,6,9,0,5,2] [] [] t127786 = true := by
  dsimp only [t127786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164282_ok]
  decide +kernel
def t127785 : CertTree := (.advance 1 3 t164281)
theorem t127785_ok : checkTreeNode 11 72 11 [1,3,8,10,0,6,9,0,5,2] [] [] t127785 = true := by
  dsimp only [t127785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164281_ok]
  decide +kernel
def t127784 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t127784_ok : checkTreeNode 11 72 11 [1,3,8,0,0,6,9,0,5,2] [10] [] t127784 = true := by
  decide +kernel
def t127783 : CertTree := (.conflictDup 4 6 7 9)
theorem t127783_ok : checkTreeNode 11 72 11 [1,3,8,0,9,6,0,10,5,2] [] [] t127783 = true := by
  decide +kernel
def t127782 : CertTree := (.advance 1 3 t164280)
theorem t127782_ok : checkTreeNode 11 72 11 [1,3,8,0,9,6,10,0,5,2] [] [] t127782 = true := by
  dsimp only [t127782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164280_ok]
  decide +kernel
def t127781 : CertTree := (.advance 1 3 t164279)
theorem t127781_ok : checkTreeNode 11 72 11 [1,3,8,10,9,6,0,0,5,2] [] [] t127781 = true := by
  dsimp only [t127781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164279_ok]
  decide +kernel
def t127780 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t127780_ok : checkTreeNode 11 72 11 [1,3,8,0,9,6,0,0,5,2] [10] [] t127780 = true := by
  decide +kernel
def t127779 : CertTree := (.conflictDup 2 4 7 10)
theorem t127779_ok : checkTreeNode 11 72 11 [1,3,8,9,0,6,0,10,5,2] [] [] t127779 = true := by
  decide +kernel
def t127778 : CertTree := (.advance 1 3 t164278)
theorem t127778_ok : checkTreeNode 11 72 11 [1,3,8,9,0,6,10,0,5,2] [] [] t127778 = true := by
  dsimp only [t127778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164278_ok]
  decide +kernel
def t127777 : CertTree := (.advance 1 3 t164277)
theorem t127777_ok : checkTreeNode 11 72 11 [1,3,8,9,10,6,0,0,5,2] [] [] t127777 = true := by
  dsimp only [t127777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164277_ok]
  decide +kernel
def t127776 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t127776_ok : checkTreeNode 11 72 11 [1,3,8,9,0,6,0,0,5,2] [10] [] t127776 = true := by
  decide +kernel
def t88421 : CertTree := (.conflictDup 5 7 7 10)
theorem t88421_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,9,8,5,2] [] [] t88421 = true := by
  decide +kernel
def t88420 : CertTree := (.conflictDup 4 6 7 10)
theorem t88420_ok : checkTreeNode 11 72 10 [1,3,0,0,9,6,0,8,5,2] [] [] t88420 = true := by
  decide +kernel
def t88419 : CertTree := (.branch false t127838 [(2,t127839),(4,t127840),(6,t127841)])
theorem t88419_ok : checkTreeNode 11 72 10 [1,3,0,9,0,6,0,8,5,2] [] [] t88419 = true := by
  dsimp only [t88419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127838_ok,t127839_ok,t127840_ok,t127841_ok]
  decide +kernel
def t88418 : CertTree := (.conflictDup 0 3 7 9)
theorem t88418_ok : checkTreeNode 11 72 10 [1,3,9,0,0,6,0,8,5,2] [] [] t88418 = true := by
  decide +kernel
def t88417 : CertTree := (.dual 10000 [(1429,p 0x2239cc34b24318818c2),(1428,p 0x1e39cc3491c318818c2),(2857,p 0x1ce7162108)] [])
theorem t88417_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,0,8,5,2] [9] [] t88417 = true := by
  decide +kernel
def t88416 : CertTree := (.conflictDup 5 7 7 9)
theorem t88416_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,8,9,5,2] [] [] t88416 = true := by
  decide +kernel
def t88415 : CertTree := (.branch false t127834 [(2,t127835),(3,t127836),(7,t127837)])
theorem t88415_ok : checkTreeNode 11 72 10 [1,3,0,0,9,6,8,0,5,2] [] [] t88415 = true := by
  dsimp only [t88415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127834_ok,t127835_ok,t127836_ok,t127837_ok]
  decide +kernel
def t88414 : CertTree := (.branch false t127830 [(2,t127831),(4,t127832),(7,t127833)])
theorem t88414_ok : checkTreeNode 11 72 10 [1,3,0,9,0,6,8,0,5,2] [] [] t88414 = true := by
  dsimp only [t88414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127830_ok,t127831_ok,t127832_ok,t127833_ok]
  decide +kernel
def t88413 : CertTree := (.branch false t127826 [(3,t127827),(4,t127828),(7,t127829)])
theorem t88413_ok : checkTreeNode 11 72 10 [1,3,9,0,0,6,8,0,5,2] [] [] t88413 = true := by
  dsimp only [t88413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127826_ok,t127827_ok,t127828_ok,t127829_ok]
  decide +kernel
def t88412 : CertTree := (.branch false t127821 [(2,t127822),(3,t127823),(4,t127824),(7,t127825)])
theorem t88412_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,8,0,5,2] [9] [] t88412 = true := by
  dsimp only [t88412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127821_ok,t127822_ok,t127823_ok,t127824_ok,t127825_ok]
  decide +kernel
def t88411 : CertTree := (.conflictDup 4 6 7 9)
theorem t88411_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,0,9,5,2] [] [] t88411 = true := by
  decide +kernel
def t88410 : CertTree := (.branch false t127817 [(2,t127818),(3,t127819),(7,t127820)])
theorem t88410_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,9,0,5,2] [] [] t88410 = true := by
  dsimp only [t88410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127817_ok,t127818_ok,t127819_ok,t127820_ok]
  decide +kernel
def t88409 : CertTree := (.branch false t127813 [(2,t127814),(6,t127815),(7,t127816)])
theorem t88409_ok : checkTreeNode 11 72 10 [1,3,0,9,8,6,0,0,5,2] [] [] t88409 = true := by
  dsimp only [t88409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127813_ok,t127814_ok,t127815_ok,t127816_ok]
  decide +kernel
def t88408 : CertTree := (.branch false t127809 [(3,t127810),(6,t127811),(7,t127812)])
theorem t88408_ok : checkTreeNode 11 72 10 [1,3,9,0,8,6,0,0,5,2] [] [] t88408 = true := by
  dsimp only [t88408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127809_ok,t127810_ok,t127811_ok,t127812_ok]
  decide +kernel
def t88407 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t88407_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,0,0,5,2] [9] [] t88407 = true := by
  decide +kernel
def t88406 : CertTree := (.branch false t127805 [(2,t127806),(4,t127807),(6,t127808)])
theorem t88406_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,0,9,5,2] [] [] t88406 = true := by
  dsimp only [t88406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127805_ok,t127806_ok,t127807_ok,t127808_ok]
  decide +kernel
def t88405 : CertTree := (.branch false t127801 [(2,t127802),(4,t127803),(7,t127804)])
theorem t88405_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,9,0,5,2] [] [] t88405 = true := by
  dsimp only [t88405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127801_ok,t127802_ok,t127803_ok,t127804_ok]
  decide +kernel
def t88404 : CertTree := (.branch false t127797 [(2,t127798),(6,t127799),(7,t127800)])
theorem t88404_ok : checkTreeNode 11 72 10 [1,3,0,8,9,6,0,0,5,2] [] [] t88404 = true := by
  dsimp only [t88404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127797_ok,t127798_ok,t127799_ok,t127800_ok]
  decide +kernel
def t88403 : CertTree := (.branch false t127793 [(4,t127794),(6,t127795),(7,t127796)])
theorem t88403_ok : checkTreeNode 11 72 10 [1,3,9,8,0,6,0,0,5,2] [] [] t88403 = true := by
  dsimp only [t88403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127793_ok,t127794_ok,t127795_ok,t127796_ok]
  decide +kernel
def t88402 : CertTree := (.branch false t127788 [(2,t127789),(4,t127790),(6,t127791),(7,t127792)])
theorem t88402_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,0,0,5,2] [9] [] t88402 = true := by
  dsimp only [t88402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127788_ok,t127789_ok,t127790_ok,t127791_ok,t127792_ok]
  decide +kernel
def t88401 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t88401_ok : checkTreeNode 11 72 10 [1,3,8,0,0,6,0,9,5,2] [] [] t88401 = true := by
  decide +kernel
def t88400 : CertTree := (.branch false t127784 [(3,t127785),(4,t127786),(7,t127787)])
theorem t88400_ok : checkTreeNode 11 72 10 [1,3,8,0,0,6,9,0,5,2] [] [] t88400 = true := by
  dsimp only [t88400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127784_ok,t127785_ok,t127786_ok,t127787_ok]
  decide +kernel
def t88399 : CertTree := (.branch false t127780 [(3,t127781),(6,t127782),(7,t127783)])
theorem t88399_ok : checkTreeNode 11 72 10 [1,3,8,0,9,6,0,0,5,2] [] [] t88399 = true := by
  dsimp only [t88399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127780_ok,t127781_ok,t127782_ok,t127783_ok]
  decide +kernel
def t88398 : CertTree := (.branch false t127776 [(4,t127777),(6,t127778),(7,t127779)])
theorem t88398_ok : checkTreeNode 11 72 10 [1,3,8,9,0,6,0,0,5,2] [] [] t88398 = true := by
  dsimp only [t88398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127776_ok,t127777_ok,t127778_ok,t127779_ok]
  decide +kernel
def t88397 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t88397_ok : checkTreeNode 11 72 10 [1,3,8,0,0,6,0,0,5,2] [9] [] t88397 = true := by
  decide +kernel
def t53002 : CertTree := (.branch false t88417 [(2,t88418),(3,t88419),(4,t88420),(6,t88421)])
theorem t53002_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,0,8,5,2] [] [] t53002 = true := by
  dsimp only [t53002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88417_ok,t88418_ok,t88419_ok,t88420_ok,t88421_ok]
  decide +kernel
def t53001 : CertTree := (.branch false t88412 [(2,t88413),(3,t88414),(4,t88415),(7,t88416)])
theorem t53001_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,8,0,5,2] [] [] t53001 = true := by
  dsimp only [t53001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88412_ok,t88413_ok,t88414_ok,t88415_ok,t88416_ok]
  decide +kernel
def t53000 : CertTree := (.branch false t88407 [(2,t88408),(3,t88409),(6,t88410),(7,t88411)])
theorem t53000_ok : checkTreeNode 11 72 9 [1,3,0,0,8,6,0,0,5,2] [] [] t53000 = true := by
  dsimp only [t53000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88407_ok,t88408_ok,t88409_ok,t88410_ok,t88411_ok]
  decide +kernel
def t52999 : CertTree := (.branch false t88402 [(2,t88403),(4,t88404),(6,t88405),(7,t88406)])
theorem t52999_ok : checkTreeNode 11 72 9 [1,3,0,8,0,6,0,0,5,2] [] [] t52999 = true := by
  dsimp only [t52999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88402_ok,t88403_ok,t88404_ok,t88405_ok,t88406_ok]
  decide +kernel
def t52998 : CertTree := (.branch false t88397 [(3,t88398),(4,t88399),(6,t88400),(7,t88401)])
theorem t52998_ok : checkTreeNode 11 72 9 [1,3,8,0,0,6,0,0,5,2] [] [] t52998 = true := by
  dsimp only [t52998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88397_ok,t88398_ok,t88399_ok,t88400_ok,t88401_ok]
  decide +kernel
def t52997 : CertTree := (.dual 1 [(1,p 0x44739c59218c6)] [])
theorem t52997_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,0,0,5,2] [8] [] t52997 = true := by
  decide +kernel
def t27063 : CertTree := (.branch false t52997 [(2,t52998),(3,t52999),(4,t53000),(6,t53001),(7,t53002)])
theorem t27063_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,0,0,5,2] [] [] t27063 = true := by
  dsimp only [t27063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52997_ok,t52998_ok,t52999_ok,t53000_ok,t53001_ok,t53002_ok]
  decide +kernel
def t11105 : CertTree := (.advance 8 10 t27063)
theorem t11105_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,0,0,5,2] [] [] t11105 = true := by
  dsimp only [t11105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27063_ok]
  decide +kernel
end Pure11L72
