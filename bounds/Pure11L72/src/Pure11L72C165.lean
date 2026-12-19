import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229974 : CertTree := (.conflictDup 2 6 6 10)
theorem t229974_ok : checkTreeNode 11 72 18 [1,9,12,4,11,3,17,6,2,5] [] [] t229974 = true := by
  decide +kernel
def t229973 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t229973_ok : checkTreeNode 11 72 18 [1,9,12,4,11,3,0,6,2,5] [17] [] t229973 = true := by
  decide +kernel
def t229972 : CertTree := (.conflictDup 2 6 6 10)
theorem t229972_ok : checkTreeNode 11 72 18 [1,9,12,4,11,3,17,5,2,6] [] [] t229972 = true := by
  decide +kernel
def t229971 : CertTree := (.dual 5 [(1,p 0x2641cc)] [])
theorem t229971_ok : checkTreeNode 11 72 18 [1,9,12,4,11,3,0,5,2,6] [17] [] t229971 = true := by
  decide +kernel
def t229970 : CertTree := (.conflictDup 0 3 7 10)
theorem t229970_ok : checkTreeNode 11 72 18 [1,5,17,4,8,3,10,14,2,7] [] [] t229970 = true := by
  decide +kernel
def t229969 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229969_ok : checkTreeNode 11 72 18 [1,5,0,4,8,3,10,14,2,7] [17] [] t229969 = true := by
  decide +kernel
def t228913 : CertTree := (.branch false t229973 [(6,t229974)])
theorem t228913_ok : checkTreeNode 11 72 17 [1,9,12,4,11,3,0,6,2,5] [] [] t228913 = true := by
  dsimp only [t228913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229973_ok,t229974_ok]
  decide +kernel
def t228912 : CertTree := (.branch false t229971 [(6,t229972)])
theorem t228912_ok : checkTreeNode 11 72 17 [1,9,12,4,11,3,0,5,2,6] [] [] t228912 = true := by
  dsimp only [t228912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229971_ok,t229972_ok]
  decide +kernel
def t228911 : CertTree := (.branch false t229969 [(2,t229970)])
theorem t228911_ok : checkTreeNode 11 72 17 [1,5,0,4,8,3,10,14,2,7] [] [] t228911 = true := by
  dsimp only [t228911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229969_ok,t229970_ok]
  decide +kernel
def t228910 : CertTree := (.conflictDup 3 7 7 10)
theorem t228910_ok : checkTreeNode 11 72 17 [1,5,14,4,8,3,10,16,2,7] [] [] t228910 = true := by
  decide +kernel
def t228909 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228909_ok : checkTreeNode 11 72 17 [1,5,14,4,8,3,10,0,2,7] [16] [] t228909 = true := by
  decide +kernel
def t226594 : CertTree := (.advance 2 4 t228913)
theorem t226594_ok : checkTreeNode 11 72 16 [1,9,12,4,11,3,0,6,2,5] [] [] t226594 = true := by
  dsimp only [t226594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228913_ok]
  decide +kernel
def t226593 : CertTree := (.advance 2 4 t228912)
theorem t226593_ok : checkTreeNode 11 72 16 [1,9,12,4,11,3,0,5,2,6] [] [] t226593 = true := by
  dsimp only [t226593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228912_ok]
  decide +kernel
def t226592 : CertTree := (.advance 7 9 t228911)
theorem t226592_ok : checkTreeNode 11 72 16 [1,5,0,4,8,3,10,14,2,7] [] [] t226592 = true := by
  dsimp only [t226592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228911_ok]
  decide +kernel
def t226591 : CertTree := (.branch false t228909 [(7,t228910)])
theorem t226591_ok : checkTreeNode 11 72 16 [1,5,14,4,8,3,10,0,2,7] [] [] t226591 = true := by
  dsimp only [t226591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228909_ok,t228910_ok]
  decide +kernel
def t222080 : CertTree := (.advance 3 5 t226594)
theorem t222080_ok : checkTreeNode 11 72 15 [1,9,12,4,11,3,0,6,2,5] [] [] t222080 = true := by
  dsimp only [t222080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226594_ok]
  decide +kernel
def t222079 : CertTree := (.advance 3 5 t226593)
theorem t222079_ok : checkTreeNode 11 72 15 [1,9,12,4,11,3,0,5,2,6] [] [] t222079 = true := by
  dsimp only [t222079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226593_ok]
  decide +kernel
def t222078 : CertTree := (.advance 3 6 t226592)
theorem t222078_ok : checkTreeNode 11 72 15 [1,5,0,4,8,3,10,14,2,7] [] [] t222078 = true := by
  dsimp only [t222078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226592_ok]
  decide +kernel
def t222077 : CertTree := (.advance 3 6 t226591)
theorem t222077_ok : checkTreeNode 11 72 15 [1,5,14,4,8,3,10,0,2,7] [] [] t222077 = true := by
  dsimp only [t222077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226591_ok]
  decide +kernel
def t222076 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222076_ok : checkTreeNode 11 72 15 [1,5,0,4,8,3,10,0,2,7] [14] [] t222076 = true := by
  decide +kernel
def t211521 : CertTree := (.advance 4 6 t222080)
theorem t211521_ok : checkTreeNode 11 72 14 [1,9,12,4,11,3,0,6,2,5] [] [] t211521 = true := by
  dsimp only [t211521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222080_ok]
  decide +kernel
def t211520 : CertTree := (.conflictDup 0 3 6 8)
theorem t211520_ok : checkTreeNode 11 72 14 [1,10,8,4,0,3,6,13,2,5] [] [] t211520 = true := by
  decide +kernel
def t211519 : CertTree := (.conflictDup 1 4 4 7)
theorem t211519_ok : checkTreeNode 11 72 14 [1,10,8,4,13,3,6,0,2,5] [] [] t211519 = true := by
  decide +kernel
def t211518 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t211518_ok : checkTreeNode 11 72 14 [1,10,8,4,0,3,6,0,2,5] [13] [] t211518 = true := by
  decide +kernel
def t211517 : CertTree := (.advance 4 6 t222079)
theorem t211517_ok : checkTreeNode 11 72 14 [1,9,12,4,11,3,0,5,2,6] [] [] t211517 = true := by
  dsimp only [t211517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222079_ok]
  decide +kernel
def t211516 : CertTree := (.conflictDup 0 4 7 10)
theorem t211516_ok : checkTreeNode 11 72 14 [1,11,5,4,0,3,7,13,2,6] [] [] t211516 = true := by
  decide +kernel
def t211515 : CertTree := (.conflictDup 1 3 4 6)
theorem t211515_ok : checkTreeNode 11 72 14 [1,11,5,4,13,3,7,0,2,6] [] [] t211515 = true := by
  decide +kernel
def t211514 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t211514_ok : checkTreeNode 11 72 14 [1,11,5,4,0,3,7,0,2,6] [13] [] t211514 = true := by
  decide +kernel
def t211513 : CertTree := (.conflictDup 3 6 6 9)
theorem t211513_ok : checkTreeNode 11 72 14 [1,5,0,4,13,3,8,10,2,7] [] [] t211513 = true := by
  decide +kernel
def t211512 : CertTree := (.conflictDup 0 3 7 10)
theorem t211512_ok : checkTreeNode 11 72 14 [1,5,13,4,0,3,8,10,2,7] [] [] t211512 = true := by
  decide +kernel
def t211511 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t211511_ok : checkTreeNode 11 72 14 [1,5,0,4,0,3,8,10,2,7] [13] [] t211511 = true := by
  decide +kernel
def t211510 : CertTree := (.branch false t222076 [(2,t222077),(7,t222078)])
theorem t211510_ok : checkTreeNode 11 72 14 [1,5,0,4,8,3,10,0,2,7] [] [] t211510 = true := by
  dsimp only [t211510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222076_ok,t222077_ok,t222078_ok]
  decide +kernel
def t211509 : CertTree := (.conflictDup 2 4 7 10)
theorem t211509_ok : checkTreeNode 11 72 14 [1,5,13,4,12,3,11,7,2,8] [] [] t211509 = true := by
  decide +kernel
def t211508 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211508_ok : checkTreeNode 11 72 14 [1,5,0,4,12,3,11,7,2,8] [13] [] t211508 = true := by
  decide +kernel
def t190780 : CertTree := (.conflictDup 3 6 6 9)
theorem t190780_ok : checkTreeNode 11 72 13 [1,9,0,4,12,3,11,6,2,5] [] [] t190780 = true := by
  decide +kernel
def t190779 : CertTree := (.conflictDup 0 3 5 9)
theorem t190779_ok : checkTreeNode 11 72 13 [1,9,12,4,0,3,11,6,2,5] [] [] t190779 = true := by
  decide +kernel
def t190778 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190778_ok : checkTreeNode 11 72 13 [1,9,0,4,0,3,11,6,2,5] [12] [] t190778 = true := by
  decide +kernel
def t190777 : CertTree := (.conflictDup 3 6 6 8)
theorem t190777_ok : checkTreeNode 11 72 13 [1,9,0,4,11,3,12,6,2,5] [] [] t190777 = true := by
  decide +kernel
def t190776 : CertTree := (.advance 7 10 t211521)
theorem t190776_ok : checkTreeNode 11 72 13 [1,9,12,4,11,3,0,6,2,5] [] [] t190776 = true := by
  dsimp only [t190776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211521_ok]
  decide +kernel
def t190775 : CertTree := (.dual 10004 [(78,p 0xa94730939449c834618828c2),(310,p 0x54939839ca2c418820c2),(620,p 0x2a49cc2c418820c2),(310,p 0x2a41cc2c418820c2),(232,p 0x739c20c6)] [])
theorem t190775_ok : checkTreeNode 11 72 13 [1,9,0,4,11,3,0,6,2,5] [12] [] t190775 = true := by
  decide +kernel
def t190774 : CertTree := (.conflictDup 0 4 6 10)
theorem t190774_ok : checkTreeNode 11 72 13 [1,9,11,4,0,3,12,6,2,5] [] [] t190774 = true := by
  decide +kernel
def t190773 : CertTree := (.conflictDup 2 4 4 6)
theorem t190773_ok : checkTreeNode 11 72 13 [1,9,11,4,12,3,0,6,2,5] [] [] t190773 = true := by
  decide +kernel
def t190772 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t190772_ok : checkTreeNode 11 72 13 [1,9,11,4,0,3,0,6,2,5] [12] [] t190772 = true := by
  decide +kernel
def t190771 : CertTree := (.branch false t211518 [(4,t211519),(7,t211520)])
theorem t190771_ok : checkTreeNode 11 72 13 [1,10,8,4,0,3,6,0,2,5] [] [] t190771 = true := by
  dsimp only [t190771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211518_ok,t211519_ok,t211520_ok]
  decide +kernel
def t190770 : CertTree := (.conflictDup 3 5 5 7)
theorem t190770_ok : checkTreeNode 11 72 13 [1,9,0,4,11,3,12,5,2,6] [] [] t190770 = true := by
  decide +kernel
def t190769 : CertTree := (.advance 7 10 t211517)
theorem t190769_ok : checkTreeNode 11 72 13 [1,9,12,4,11,3,0,5,2,6] [] [] t190769 = true := by
  dsimp only [t190769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211517_ok]
  decide +kernel
def t190768 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t190768_ok : checkTreeNode 11 72 13 [1,9,0,4,11,3,0,5,2,6] [12] [] t190768 = true := by
  decide +kernel
def t190767 : CertTree := (.conflictDup 0 4 6 10)
theorem t190767_ok : checkTreeNode 11 72 13 [1,9,11,4,0,3,12,5,2,6] [] [] t190767 = true := by
  decide +kernel
def t190766 : CertTree := (.conflictDup 2 4 4 6)
theorem t190766_ok : checkTreeNode 11 72 13 [1,9,11,4,12,3,0,5,2,6] [] [] t190766 = true := by
  decide +kernel
def t190765 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t190765_ok : checkTreeNode 11 72 13 [1,9,11,4,0,3,0,5,2,6] [12] [] t190765 = true := by
  decide +kernel
def t190764 : CertTree := (.branch false t211514 [(4,t211515),(7,t211516)])
theorem t190764_ok : checkTreeNode 11 72 13 [1,11,5,4,0,3,7,0,2,6] [] [] t190764 = true := by
  dsimp only [t190764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211514_ok,t211515_ok,t211516_ok]
  decide +kernel
def t190763 : CertTree := (.conflictDup 3 6 6 8)
theorem t190763_ok : checkTreeNode 11 72 13 [1,5,0,4,12,3,11,8,2,7] [] [] t190763 = true := by
  decide +kernel
def t190762 : CertTree := (.conflictDup 1 3 7 10)
theorem t190762_ok : checkTreeNode 11 72 13 [1,5,12,4,0,3,11,8,2,7] [] [] t190762 = true := by
  decide +kernel
def t190761 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190761_ok : checkTreeNode 11 72 13 [1,5,0,4,0,3,11,8,2,7] [12] [] t190761 = true := by
  decide +kernel
def t190760 : CertTree := (.conflictDup 3 5 5 7)
theorem t190760_ok : checkTreeNode 11 72 13 [1,5,0,4,11,3,12,8,2,7] [] [] t190760 = true := by
  decide +kernel
def t190759 : CertTree := (.conflictDup 1 3 7 10)
theorem t190759_ok : checkTreeNode 11 72 13 [1,5,12,4,11,3,0,8,2,7] [] [] t190759 = true := by
  decide +kernel
def t190758 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t190758_ok : checkTreeNode 11 72 13 [1,5,0,4,11,3,0,8,2,7] [12] [] t190758 = true := by
  decide +kernel
def t190757 : CertTree := (.branch false t211511 [(2,t211512),(4,t211513)])
theorem t190757_ok : checkTreeNode 11 72 13 [1,5,0,4,0,3,8,10,2,7] [] [] t190757 = true := by
  dsimp only [t190757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211511_ok,t211512_ok,t211513_ok]
  decide +kernel
def t190756 : CertTree := (.conflictDup 4 7 7 10)
theorem t190756_ok : checkTreeNode 11 72 13 [1,5,0,4,10,3,8,12,2,7] [] [] t190756 = true := by
  decide +kernel
def t190755 : CertTree := (.conflictDup 1 4 4 7)
theorem t190755_ok : checkTreeNode 11 72 13 [1,5,12,4,10,3,8,0,2,7] [] [] t190755 = true := by
  decide +kernel
def t190754 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190754_ok : checkTreeNode 11 72 13 [1,5,0,4,10,3,8,0,2,7] [12] [] t190754 = true := by
  decide +kernel
def t190753 : CertTree := (.conflictDup 2 4 7 9)
theorem t190753_ok : checkTreeNode 11 72 13 [1,5,10,4,0,3,8,12,2,7] [] [] t190753 = true := by
  decide +kernel
def t190752 : CertTree := (.conflictDup 1 3 4 6)
theorem t190752_ok : checkTreeNode 11 72 13 [1,5,10,4,12,3,8,0,2,7] [] [] t190752 = true := by
  decide +kernel
def t190751 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190751_ok : checkTreeNode 11 72 13 [1,5,10,4,0,3,8,0,2,7] [12] [] t190751 = true := by
  decide +kernel
def t190750 : CertTree := (.advance 5 7 t211510)
theorem t190750_ok : checkTreeNode 11 72 13 [1,5,0,4,8,3,10,0,2,7] [] [] t190750 = true := by
  dsimp only [t190750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211510_ok]
  decide +kernel
def t190749 : CertTree := (.branch false t211508 [(2,t211509)])
theorem t190749_ok : checkTreeNode 11 72 13 [1,5,0,4,12,3,11,7,2,8] [] [] t190749 = true := by
  dsimp only [t190749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211508_ok,t211509_ok]
  decide +kernel
def t190748 : CertTree := (.conflictDup 1 3 7 10)
theorem t190748_ok : checkTreeNode 11 72 13 [1,5,12,4,0,3,11,7,2,8] [] [] t190748 = true := by
  decide +kernel
def t190747 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190747_ok : checkTreeNode 11 72 13 [1,5,0,4,0,3,11,7,2,8] [12] [] t190747 = true := by
  decide +kernel
def t190746 : CertTree := (.conflictDup 3 5 5 7)
theorem t190746_ok : checkTreeNode 11 72 13 [1,5,0,4,11,3,12,7,2,8] [] [] t190746 = true := by
  decide +kernel
def t190745 : CertTree := (.conflictDup 1 3 7 10)
theorem t190745_ok : checkTreeNode 11 72 13 [1,5,12,4,11,3,0,7,2,8] [] [] t190745 = true := by
  decide +kernel
def t190744 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t190744_ok : checkTreeNode 11 72 13 [1,5,0,4,11,3,0,7,2,8] [12] [] t190744 = true := by
  decide +kernel
def t161107 : CertTree := (.branch false t190778 [(2,t190779),(4,t190780)])
theorem t161107_ok : checkTreeNode 11 72 12 [1,9,0,4,0,3,11,6,2,5] [] [] t161107 = true := by
  dsimp only [t161107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190778_ok,t190779_ok,t190780_ok]
  decide +kernel
def t161106 : CertTree := (.branch false t190775 [(2,t190776),(6,t190777)])
theorem t161106_ok : checkTreeNode 11 72 12 [1,9,0,4,11,3,0,6,2,5] [] [] t161106 = true := by
  dsimp only [t161106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190775_ok,t190776_ok,t190777_ok]
  decide +kernel
def t161105 : CertTree := (.branch false t190772 [(4,t190773),(6,t190774)])
theorem t161105_ok : checkTreeNode 11 72 12 [1,9,11,4,0,3,0,6,2,5] [] [] t161105 = true := by
  dsimp only [t161105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190772_ok,t190773_ok,t190774_ok]
  decide +kernel
def t161104 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t161104_ok : checkTreeNode 11 72 12 [1,9,0,4,0,3,0,6,2,5] [11] [] t161104 = true := by
  decide +kernel
def t161103 : CertTree := (.conflictDup 4 6 7 9)
theorem t161103_ok : checkTreeNode 11 72 12 [1,0,8,4,10,3,6,11,2,5] [] [] t161103 = true := by
  decide +kernel
def t161102 : CertTree := (.conflictDup 1 3 4 7)
theorem t161102_ok : checkTreeNode 11 72 12 [1,11,8,4,10,3,6,0,2,5] [] [] t161102 = true := by
  decide +kernel
def t161101 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161101_ok : checkTreeNode 11 72 12 [1,0,8,4,10,3,6,0,2,5] [11] [] t161101 = true := by
  decide +kernel
def t161100 : CertTree := (.advance 2 4 t190771)
theorem t161100_ok : checkTreeNode 11 72 12 [1,10,8,4,0,3,6,0,2,5] [] [] t161100 = true := by
  dsimp only [t161100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190771_ok]
  decide +kernel
def t161099 : CertTree := (.conflictDup 1 4 7 10)
theorem t161099_ok : checkTreeNode 11 72 12 [1,8,6,4,0,3,0,11,2,5] [] [] t161099 = true := by
  decide +kernel
def t161098 : CertTree := (.conflictDup 1 3 5 7)
theorem t161098_ok : checkTreeNode 11 72 12 [1,8,6,4,0,3,11,0,2,5] [] [] t161098 = true := by
  decide +kernel
def t161097 : CertTree := (.conflictDup 1 3 4 6)
theorem t161097_ok : checkTreeNode 11 72 12 [1,8,6,4,11,3,0,0,2,5] [] [] t161097 = true := by
  decide +kernel
def t161096 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t161096_ok : checkTreeNode 11 72 12 [1,8,6,4,0,3,0,0,2,5] [11] [] t161096 = true := by
  decide +kernel
def t161095 : CertTree := (.dual 8 [(2,p 0x1a314824318818c2)] [])
theorem t161095_ok : checkTreeNode 11 72 12 [1,9,0,4,0,3,11,5,2,6] [] [] t161095 = true := by
  decide +kernel
def t161094 : CertTree := (.branch false t190768 [(2,t190769),(6,t190770)])
theorem t161094_ok : checkTreeNode 11 72 12 [1,9,0,4,11,3,0,5,2,6] [] [] t161094 = true := by
  dsimp only [t161094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190768_ok,t190769_ok,t190770_ok]
  decide +kernel
def t161093 : CertTree := (.branch false t190765 [(4,t190766),(6,t190767)])
theorem t161093_ok : checkTreeNode 11 72 12 [1,9,11,4,0,3,0,5,2,6] [] [] t161093 = true := by
  dsimp only [t161093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190765_ok,t190766_ok,t190767_ok]
  decide +kernel
def t161092 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t161092_ok : checkTreeNode 11 72 12 [1,9,0,4,0,3,0,5,2,6] [11] [] t161092 = true := by
  decide +kernel
def t161091 : CertTree := (.dual 9218 [(196,p 0x26314814a3122082),(1177,p 0x1e314814a3122082),(196,p 0x1ca50e1882)] [])
theorem t161091_ok : checkTreeNode 11 72 12 [1,0,5,4,0,3,7,11,2,6] [] [] t161091 = true := by
  decide +kernel
def t161090 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t161090_ok : checkTreeNode 11 72 12 [1,0,5,4,11,3,7,0,2,6] [] [] t161090 = true := by
  decide +kernel
def t161089 : CertTree := (.advance 0 2 t190764)
theorem t161089_ok : checkTreeNode 11 72 12 [1,11,5,4,0,3,7,0,2,6] [] [] t161089 = true := by
  dsimp only [t161089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190764_ok]
  decide +kernel
def t161088 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t161088_ok : checkTreeNode 11 72 12 [1,0,5,4,0,3,7,0,2,6] [11] [] t161088 = true := by
  decide +kernel
def t161087 : CertTree := (.branch false t190761 [(2,t190762),(4,t190763)])
theorem t161087_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,11,8,2,7] [] [] t161087 = true := by
  dsimp only [t161087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190761_ok,t190762_ok,t190763_ok]
  decide +kernel
def t161086 : CertTree := (.branch false t190758 [(2,t190759),(6,t190760)])
theorem t161086_ok : checkTreeNode 11 72 12 [1,5,0,4,11,3,0,8,2,7] [] [] t161086 = true := by
  dsimp only [t161086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190758_ok,t190759_ok,t190760_ok]
  decide +kernel
def t161085 : CertTree := (.conflictDup 0 3 7 10)
theorem t161085_ok : checkTreeNode 11 72 12 [1,5,11,4,0,3,0,8,2,7] [] [] t161085 = true := by
  decide +kernel
def t161084 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t161084_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,0,8,2,7] [11] [] t161084 = true := by
  decide +kernel
def t161083 : CertTree := (.advance 7 9 t190757)
theorem t161083_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,8,10,2,7] [] [] t161083 = true := by
  dsimp only [t161083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190757_ok]
  decide +kernel
def t161082 : CertTree := (.branch false t190754 [(2,t190755),(7,t190756)])
theorem t161082_ok : checkTreeNode 11 72 12 [1,5,0,4,10,3,8,0,2,7] [] [] t161082 = true := by
  dsimp only [t161082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190754_ok,t190755_ok,t190756_ok]
  decide +kernel
def t161081 : CertTree := (.branch false t190751 [(4,t190752),(7,t190753)])
theorem t161081_ok : checkTreeNode 11 72 12 [1,5,10,4,0,3,8,0,2,7] [] [] t161081 = true := by
  dsimp only [t161081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190751_ok,t190752_ok,t190753_ok]
  decide +kernel
def t161080 : CertTree := (.advance 3 5 t190750)
theorem t161080_ok : checkTreeNode 11 72 12 [1,5,0,4,8,3,10,0,2,7] [] [] t161080 = true := by
  dsimp only [t161080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190750_ok]
  decide +kernel
def t161079 : CertTree := (.branch false t190747 [(2,t190748),(4,t190749)])
theorem t161079_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,11,7,2,8] [] [] t161079 = true := by
  dsimp only [t161079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190747_ok,t190748_ok,t190749_ok]
  decide +kernel
def t161078 : CertTree := (.branch false t190744 [(2,t190745),(6,t190746)])
theorem t161078_ok : checkTreeNode 11 72 12 [1,5,0,4,11,3,0,7,2,8] [] [] t161078 = true := by
  dsimp only [t161078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190744_ok,t190745_ok,t190746_ok]
  decide +kernel
def t161077 : CertTree := (.conflictDup 0 3 7 10)
theorem t161077_ok : checkTreeNode 11 72 12 [1,5,11,4,0,3,0,7,2,8] [] [] t161077 = true := by
  decide +kernel
def t161076 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t161076_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,0,7,2,8] [11] [] t161076 = true := by
  decide +kernel
def t124749 : CertTree := (.branch false t161104 [(2,t161105),(4,t161106),(6,t161107)])
theorem t124749_ok : checkTreeNode 11 72 11 [1,9,0,4,0,3,0,6,2,5] [] [] t124749 = true := by
  dsimp only [t124749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161104_ok,t161105_ok,t161106_ok,t161107_ok]
  decide +kernel
def t124748 : CertTree := (.conflictDup 4 7 7 10)
theorem t124748_ok : checkTreeNode 11 72 11 [1,0,0,4,8,3,6,10,2,5] [] [] t124748 = true := by
  decide +kernel
def t124747 : CertTree := (.dual 9998 [(833,p 0x54a41c520c25051a3082),(417,p 0x25080e1882)] [])
theorem t124747_ok : checkTreeNode 11 72 11 [1,0,10,4,8,3,6,0,2,5] [] [] t124747 = true := by
  decide +kernel
def t124746 : CertTree := (.conflictDup 0 2 4 6)
theorem t124746_ok : checkTreeNode 11 72 11 [1,10,0,4,8,3,6,0,2,5] [] [] t124746 = true := by
  decide +kernel
def t124745 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t124745_ok : checkTreeNode 11 72 11 [1,0,0,4,8,3,6,0,2,5] [10] [] t124745 = true := by
  decide +kernel
def t124744 : CertTree := (.conflictDup 2 4 7 9)
theorem t124744_ok : checkTreeNode 11 72 11 [1,0,8,4,0,3,6,10,2,5] [] [] t124744 = true := by
  decide +kernel
def t124743 : CertTree := (.branch false t161101 [(1,t161102),(7,t161103)])
theorem t124743_ok : checkTreeNode 11 72 11 [1,0,8,4,10,3,6,0,2,5] [] [] t124743 = true := by
  dsimp only [t124743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161101_ok,t161102_ok,t161103_ok]
  decide +kernel
def t124742 : CertTree := (.advance 0 2 t161100)
theorem t124742_ok : checkTreeNode 11 72 11 [1,10,8,4,0,3,6,0,2,5] [] [] t124742 = true := by
  dsimp only [t124742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161100_ok]
  decide +kernel
def t124741 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124741_ok : checkTreeNode 11 72 11 [1,0,8,4,0,3,6,0,2,5] [10] [] t124741 = true := by
  decide +kernel
def t124740 : CertTree := (.branch false t161096 [(4,t161097),(6,t161098),(7,t161099)])
theorem t124740_ok : checkTreeNode 11 72 11 [1,8,6,4,0,3,0,0,2,5] [] [] t124740 = true := by
  dsimp only [t124740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161096_ok,t161097_ok,t161098_ok,t161099_ok]
  decide +kernel
def t124739 : CertTree := (.branch false t161092 [(2,t161093),(4,t161094),(6,t161095)])
theorem t124739_ok : checkTreeNode 11 72 11 [1,9,0,4,0,3,0,5,2,6] [] [] t124739 = true := by
  dsimp only [t124739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161092_ok,t161093_ok,t161094_ok,t161095_ok]
  decide +kernel
def t124738 : CertTree := (.branch false t161088 [(1,t161089),(4,t161090),(7,t161091)])
theorem t124738_ok : checkTreeNode 11 72 11 [1,0,5,4,0,3,7,0,2,6] [] [] t124738 = true := by
  dsimp only [t124738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161088_ok,t161089_ok,t161090_ok,t161091_ok]
  decide +kernel
def t124737 : CertTree := (.branch false t161084 [(2,t161085),(4,t161086),(6,t161087)])
theorem t124737_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,0,8,2,7] [] [] t124737 = true := by
  dsimp only [t124737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161084_ok,t161085_ok,t161086_ok,t161087_ok]
  decide +kernel
def t124736 : CertTree := (.advance 5 7 t161083)
theorem t124736_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,8,10,2,7] [] [] t124736 = true := by
  dsimp only [t124736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161083_ok]
  decide +kernel
def t124735 : CertTree := (.advance 5 7 t161082)
theorem t124735_ok : checkTreeNode 11 72 11 [1,5,0,4,10,3,8,0,2,7] [] [] t124735 = true := by
  dsimp only [t124735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161082_ok]
  decide +kernel
def t124734 : CertTree := (.advance 5 7 t161081)
theorem t124734_ok : checkTreeNode 11 72 11 [1,5,10,4,0,3,8,0,2,7] [] [] t124734 = true := by
  dsimp only [t124734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161081_ok]
  decide +kernel
def t124733 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t124733_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,8,0,2,7] [10] [] t124733 = true := by
  decide +kernel
def t124732 : CertTree := (.conflictDup 3 5 7 9)
theorem t124732_ok : checkTreeNode 11 72 11 [1,5,0,4,8,3,0,10,2,7] [] [] t124732 = true := by
  decide +kernel
def t124731 : CertTree := (.advance 4 6 t161080)
theorem t124731_ok : checkTreeNode 11 72 11 [1,5,0,4,8,3,10,0,2,7] [] [] t124731 = true := by
  dsimp only [t124731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161080_ok]
  decide +kernel
def t124730 : CertTree := (.conflictDup 1 3 3 6)
theorem t124730_ok : checkTreeNode 11 72 11 [1,5,10,4,8,3,0,0,2,7] [] [] t124730 = true := by
  decide +kernel
def t124729 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t124729_ok : checkTreeNode 11 72 11 [1,5,0,4,8,3,0,0,2,7] [10] [] t124729 = true := by
  decide +kernel
def t124728 : CertTree := (.branch false t161076 [(2,t161077),(4,t161078),(6,t161079)])
theorem t124728_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,0,7,2,8] [] [] t124728 = true := by
  dsimp only [t124728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161076_ok,t161077_ok,t161078_ok,t161079_ok]
  decide +kernel
def t85836 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082)] [])
theorem t85836_ok : checkTreeNode 11 72 10 [1,0,0,4,0,3,9,6,2,5] [] [] t85836 = true := by
  decide +kernel
def t85835 : CertTree := (.conflictDup 3 5 7 10)
theorem t85835_ok : checkTreeNode 11 72 10 [1,0,0,4,9,3,0,6,2,5] [] [] t85835 = true := by
  decide +kernel
def t85834 : CertTree := (.conflictDup 2 4 7 10)
theorem t85834_ok : checkTreeNode 11 72 10 [1,0,9,4,0,3,0,6,2,5] [] [] t85834 = true := by
  decide +kernel
def t85833 : CertTree := (.advance 0 2 t124749)
theorem t85833_ok : checkTreeNode 11 72 10 [1,9,0,4,0,3,0,6,2,5] [] [] t85833 = true := by
  dsimp only [t85833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124749_ok]
  decide +kernel
def t85832 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t85832_ok : checkTreeNode 11 72 10 [1,0,0,4,0,3,0,6,2,5] [9] [] t85832 = true := by
  decide +kernel
def t85831 : CertTree := (.branch false t124745 [(1,t124746),(2,t124747),(7,t124748)])
theorem t85831_ok : checkTreeNode 11 72 10 [1,0,0,4,8,3,6,0,2,5] [] [] t85831 = true := by
  dsimp only [t85831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124745_ok,t124746_ok,t124747_ok,t124748_ok]
  decide +kernel
def t85830 : CertTree := (.branch false t124741 [(1,t124742),(4,t124743),(7,t124744)])
theorem t85830_ok : checkTreeNode 11 72 10 [1,0,8,4,0,3,6,0,2,5] [] [] t85830 = true := by
  dsimp only [t85830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124741_ok,t124742_ok,t124743_ok,t124744_ok]
  decide +kernel
def t85829 : CertTree := (.conflictDup 5 7 7 9)
theorem t85829_ok : checkTreeNode 11 72 10 [1,0,6,4,0,3,8,9,2,5] [] [] t85829 = true := by
  decide +kernel
def t85828 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t85828_ok : checkTreeNode 11 72 10 [1,0,6,4,9,3,8,0,2,5] [] [] t85828 = true := by
  decide +kernel
def t85827 : CertTree := (.conflictDup 0 2 2 4)
theorem t85827_ok : checkTreeNode 11 72 10 [1,9,6,4,0,3,8,0,2,5] [] [] t85827 = true := by
  decide +kernel
def t85826 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85826_ok : checkTreeNode 11 72 10 [1,0,6,4,0,3,8,0,2,5] [9] [] t85826 = true := by
  decide +kernel
def t85825 : CertTree := (.conflictDup 4 6 7 9)
theorem t85825_ok : checkTreeNode 11 72 10 [1,0,6,4,8,3,0,9,2,5] [] [] t85825 = true := by
  decide +kernel
def t85824 : CertTree := (.conflictDup 3 5 5 7)
theorem t85824_ok : checkTreeNode 11 72 10 [1,0,6,4,8,3,9,0,2,5] [] [] t85824 = true := by
  decide +kernel
def t85823 : CertTree := (.conflictDup 1 3 3 6)
theorem t85823_ok : checkTreeNode 11 72 10 [1,9,6,4,8,3,0,0,2,5] [] [] t85823 = true := by
  decide +kernel
def t85822 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85822_ok : checkTreeNode 11 72 10 [1,0,6,4,8,3,0,0,2,5] [9] [] t85822 = true := by
  decide +kernel
def t85821 : CertTree := (.advance 2 4 t124740)
theorem t85821_ok : checkTreeNode 11 72 10 [1,8,6,4,0,3,0,0,2,5] [] [] t85821 = true := by
  dsimp only [t85821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124740_ok]
  decide +kernel
def t85820 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082)] [])
theorem t85820_ok : checkTreeNode 11 72 10 [1,0,0,4,0,3,9,5,2,6] [] [] t85820 = true := by
  decide +kernel
def t85819 : CertTree := (.conflictDup 3 5 7 10)
theorem t85819_ok : checkTreeNode 11 72 10 [1,0,0,4,9,3,0,5,2,6] [] [] t85819 = true := by
  decide +kernel
def t85818 : CertTree := (.conflictDup 2 4 7 10)
theorem t85818_ok : checkTreeNode 11 72 10 [1,0,9,4,0,3,0,5,2,6] [] [] t85818 = true := by
  decide +kernel
def t85817 : CertTree := (.advance 0 2 t124739)
theorem t85817_ok : checkTreeNode 11 72 10 [1,9,0,4,0,3,0,5,2,6] [] [] t85817 = true := by
  dsimp only [t85817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124739_ok]
  decide +kernel
def t85816 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t85816_ok : checkTreeNode 11 72 10 [1,0,0,4,0,3,0,5,2,6] [9] [] t85816 = true := by
  decide +kernel
def t85815 : CertTree := (.advance 5 7 t124738)
theorem t85815_ok : checkTreeNode 11 72 10 [1,0,5,4,0,3,7,0,2,6] [] [] t85815 = true := by
  dsimp only [t85815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124738_ok]
  decide +kernel
def t85814 : CertTree := (.advance 7 9 t124737)
theorem t85814_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,0,8,2,7] [] [] t85814 = true := by
  dsimp only [t85814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124737_ok]
  decide +kernel
def t85813 : CertTree := (.branch false t124733 [(2,t124734),(4,t124735),(7,t124736)])
theorem t85813_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,8,0,2,7] [] [] t85813 = true := by
  dsimp only [t85813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124733_ok,t124734_ok,t124735_ok,t124736_ok]
  decide +kernel
def t85812 : CertTree := (.branch false t124729 [(2,t124730),(6,t124731),(7,t124732)])
theorem t85812_ok : checkTreeNode 11 72 10 [1,5,0,4,8,3,0,0,2,7] [] [] t85812 = true := by
  dsimp only [t85812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124729_ok,t124730_ok,t124731_ok,t124732_ok]
  decide +kernel
def t85811 : CertTree := (.advance 8 10 t124728)
theorem t85811_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,0,7,2,8] [] [] t85811 = true := by
  dsimp only [t85811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124728_ok]
  decide +kernel
def t51498 : CertTree := (.branch false t85832 [(1,t85833),(2,t85834),(4,t85835),(6,t85836)])
theorem t51498_ok : checkTreeNode 11 72 9 [1,0,0,4,0,3,0,6,2,5] [] [] t51498 = true := by
  dsimp only [t51498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85832_ok,t85833_ok,t85834_ok,t85835_ok,t85836_ok]
  decide +kernel
def t51497 : CertTree := (.dual 2 [(1,p 0x2c529048a1082)] [])
theorem t51497_ok : checkTreeNode 11 72 9 [1,0,0,4,0,3,6,8,2,5] [] [] t51497 = true := by
  decide +kernel
def t51496 : CertTree := (.advance 5 7 t85831)
theorem t51496_ok : checkTreeNode 11 72 9 [1,0,0,4,8,3,6,0,2,5] [] [] t51496 = true := by
  dsimp only [t51496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85831_ok]
  decide +kernel
def t51495 : CertTree := (.advance 5 7 t85830)
theorem t51495_ok : checkTreeNode 11 72 9 [1,0,8,4,0,3,6,0,2,5] [] [] t51495 = true := by
  dsimp only [t51495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85830_ok]
  decide +kernel
def t51494 : CertTree := (.conflictDup 0 2 5 7)
theorem t51494_ok : checkTreeNode 11 72 9 [1,8,0,4,0,3,6,0,2,5] [] [] t51494 = true := by
  decide +kernel
def t51493 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t51493_ok : checkTreeNode 11 72 9 [1,0,0,4,0,3,6,0,2,5] [8] [] t51493 = true := by
  decide +kernel
def t51492 : CertTree := (.conflictDup 2 4 7 9)
theorem t51492_ok : checkTreeNode 11 72 9 [1,0,6,4,0,3,0,8,2,5] [] [] t51492 = true := by
  decide +kernel
def t51491 : CertTree := (.branch false t85826 [(1,t85827),(4,t85828),(7,t85829)])
theorem t51491_ok : checkTreeNode 11 72 9 [1,0,6,4,0,3,8,0,2,5] [] [] t51491 = true := by
  dsimp only [t51491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85826_ok,t85827_ok,t85828_ok,t85829_ok]
  decide +kernel
def t51490 : CertTree := (.branch false t85822 [(1,t85823),(6,t85824),(7,t85825)])
theorem t51490_ok : checkTreeNode 11 72 9 [1,0,6,4,8,3,0,0,2,5] [] [] t51490 = true := by
  dsimp only [t51490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85822_ok,t85823_ok,t85824_ok,t85825_ok]
  decide +kernel
def t51489 : CertTree := (.advance 0 2 t85821)
theorem t51489_ok : checkTreeNode 11 72 9 [1,8,6,4,0,3,0,0,2,5] [] [] t51489 = true := by
  dsimp only [t51489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85821_ok]
  decide +kernel
def t51488 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51488_ok : checkTreeNode 11 72 9 [1,0,6,4,0,3,0,0,2,5] [8] [] t51488 = true := by
  decide +kernel
def t51487 : CertTree := (.branch false t85816 [(1,t85817),(2,t85818),(4,t85819),(6,t85820)])
theorem t51487_ok : checkTreeNode 11 72 9 [1,0,0,4,0,3,0,5,2,6] [] [] t51487 = true := by
  dsimp only [t51487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85816_ok,t85817_ok,t85818_ok,t85819_ok,t85820_ok]
  decide +kernel
def t51486 : CertTree := (.advance 2 4 t85815)
theorem t51486_ok : checkTreeNode 11 72 9 [1,0,5,4,0,3,7,0,2,6] [] [] t51486 = true := by
  dsimp only [t51486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85815_ok]
  decide +kernel
def t51485 : CertTree := (.advance 8 10 t85814)
theorem t51485_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,0,8,2,7] [] [] t51485 = true := by
  dsimp only [t51485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85814_ok]
  decide +kernel
def t51484 : CertTree := (.advance 8 10 t85813)
theorem t51484_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,8,0,2,7] [] [] t51484 = true := by
  dsimp only [t51484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85813_ok]
  decide +kernel
def t51483 : CertTree := (.advance 8 10 t85812)
theorem t51483_ok : checkTreeNode 11 72 9 [1,5,0,4,8,3,0,0,2,7] [] [] t51483 = true := by
  dsimp only [t51483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85812_ok]
  decide +kernel
def t51482 : CertTree := (.dual 4 [(1,p 0x4cf1ce61a2948),(1,p 0x133c7398294a)] [])
theorem t51482_ok : checkTreeNode 11 72 9 [1,5,8,4,0,3,0,0,2,7] [] [] t51482 = true := by
  decide +kernel
def t51481 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t51481_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,0,0,2,7] [8] [] t51481 = true := by
  decide +kernel
def t51480 : CertTree := (.advance 7 9 t85811)
theorem t51480_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,0,7,2,8] [] [] t51480 = true := by
  dsimp only [t51480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85811_ok]
  decide +kernel
def t51479 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51479_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,8,7,2,0] [] [] t51479 = true := by
  decide +kernel
def t51478 : CertTree := (.dual 10001 [(556,p 0xa94a48a520a94730939449c834618830c2),(277,p 0xa94a48a520992730739439c834618830c2),(3195,p 0x2a5292)] [])
theorem t51478_ok : checkTreeNode 11 72 9 [1,5,0,4,8,3,0,7,2,0] [] [] t51478 = true := by
  decide +kernel
def t51477 : CertTree := (.dual 10000 [(385,p 0xa94a48a520a92730f1ca40e51852882942),(1153,p 0x2a529229482641cc3462902946),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t51477_ok : checkTreeNode 11 72 9 [1,5,8,4,0,3,0,7,2,0] [] [] t51477 = true := by
  decide +kernel
def t51476 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t51476_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,0,7,2,0] [8] [] t51476 = true := by
  decide +kernel
def t51475 : CertTree := (.conflictDup 5 7 8 10)
theorem t51475_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,7,0,2,8] [] [] t51475 = true := by
  decide +kernel
def t51474 : CertTree := (.conflictDup 5 7 7 9)
theorem t51474_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,7,8,2,0] [] [] t51474 = true := by
  decide +kernel
def t51473 : CertTree := (.dual 9999 [(769,p 0xa94a49529071483094144a083c618830c2),(3077,p 0x2a5292)] [])
theorem t51473_ok : checkTreeNode 11 72 9 [1,5,0,4,8,3,7,0,2,0] [] [] t51473 = true := by
  decide +kernel
def t51472 : CertTree := (.dual 2 [(1,p 0xa94a489420314a)] [])
theorem t51472_ok : checkTreeNode 11 72 9 [1,5,8,4,0,3,7,0,2,0] [] [] t51472 = true := by
  decide +kernel
def t51471 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51471_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,7,0,2,0] [8] [] t51471 = true := by
  decide +kernel
def t51470 : CertTree := (.conflictDup 4 6 8 10)
theorem t51470_ok : checkTreeNode 11 72 9 [1,5,0,4,7,3,0,0,2,8] [] [] t51470 = true := by
  decide +kernel
def t51469 : CertTree := (.conflictDup 4 6 7 9)
theorem t51469_ok : checkTreeNode 11 72 9 [1,5,0,4,7,3,0,8,2,0] [] [] t51469 = true := by
  decide +kernel
def t51468 : CertTree := (.conflictDup 3 5 5 7)
theorem t51468_ok : checkTreeNode 11 72 9 [1,5,0,4,7,3,8,0,2,0] [] [] t51468 = true := by
  decide +kernel
def t51467 : CertTree := (.conflictDup 0 3 3 6)
theorem t51467_ok : checkTreeNode 11 72 9 [1,5,8,4,7,3,0,0,2,0] [] [] t51467 = true := by
  decide +kernel
def t51466 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t51466_ok : checkTreeNode 11 72 9 [1,5,0,4,7,3,0,0,2,0] [8] [] t51466 = true := by
  decide +kernel
def t26408 : CertTree := (.advance 7 9 t51498)
theorem t26408_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,0,6,2,5] [] [] t26408 = true := by
  dsimp only [t26408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51498_ok]
  decide +kernel
def t26407 : CertTree := (.branch false t51493 [(1,t51494),(2,t51495),(4,t51496),(7,t51497)])
theorem t26407_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,6,0,2,5] [] [] t26407 = true := by
  dsimp only [t26407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51493_ok,t51494_ok,t51495_ok,t51496_ok,t51497_ok]
  decide +kernel
def t26406 : CertTree := (.branch false t51488 [(1,t51489),(4,t51490),(6,t51491),(7,t51492)])
theorem t26406_ok : checkTreeNode 11 72 8 [1,0,6,4,0,3,0,0,2,5] [] [] t26406 = true := by
  dsimp only [t26406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51488_ok,t51489_ok,t51490_ok,t51491_ok,t51492_ok]
  decide +kernel
def t26405 : CertTree := (.advance 8 10 t51487)
theorem t26405_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,0,5,2,6] [] [] t26405 = true := by
  dsimp only [t26405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51487_ok]
  decide +kernel
def t26404 : CertTree := (.conflictDup 2 4 7 9)
theorem t26404_ok : checkTreeNode 11 72 8 [1,0,5,4,0,3,0,7,2,6] [] [] t26404 = true := by
  decide +kernel
def t26403 : CertTree := (.advance 8 10 t51486)
theorem t26403_ok : checkTreeNode 11 72 8 [1,0,5,4,0,3,7,0,2,6] [] [] t26403 = true := by
  dsimp only [t26403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51486_ok]
  decide +kernel
def t26402 : CertTree := (.dual 10002 [(217,p 0x1554a39841ca1ce4162882),(653,p 0xaaa41cc1ce5122082),(434,p 0xa9e39cc1ce50e1882),(653,p 0x54f1ce60e1882)] [])
theorem t26402_ok : checkTreeNode 11 72 8 [1,0,5,4,7,3,0,0,2,6] [] [] t26402 = true := by
  decide +kernel
def t26401 : CertTree := (.conflictDup 0 2 8 10)
theorem t26401_ok : checkTreeNode 11 72 8 [1,7,5,4,0,3,0,0,2,6] [] [] t26401 = true := by
  decide +kernel
def t26400 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t26400_ok : checkTreeNode 11 72 8 [1,0,5,4,0,3,0,0,2,6] [7] [] t26400 = true := by
  decide +kernel
def t26399 : CertTree := (.branch false t51481 [(2,t51482),(4,t51483),(6,t51484),(7,t51485)])
theorem t26399_ok : checkTreeNode 11 72 8 [1,5,0,4,0,3,0,0,2,7] [] [] t26399 = true := by
  dsimp only [t26399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51481_ok,t51482_ok,t51483_ok,t51484_ok,t51485_ok]
  decide +kernel
def t26398 : CertTree := (.branch false t51476 [(2,t51477),(4,t51478),(6,t51479),(9,t51480)])
theorem t26398_ok : checkTreeNode 11 72 8 [1,5,0,4,0,3,0,7,2,0] [] [] t26398 = true := by
  dsimp only [t26398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51476_ok,t51477_ok,t51478_ok,t51479_ok,t51480_ok]
  decide +kernel
def t26397 : CertTree := (.branch false t51471 [(2,t51472),(4,t51473),(7,t51474),(9,t51475)])
theorem t26397_ok : checkTreeNode 11 72 8 [1,5,0,4,0,3,7,0,2,0] [] [] t26397 = true := by
  dsimp only [t26397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51471_ok,t51472_ok,t51473_ok,t51474_ok,t51475_ok]
  decide +kernel
def t26396 : CertTree := (.branch false t51466 [(2,t51467),(6,t51468),(7,t51469),(9,t51470)])
theorem t26396_ok : checkTreeNode 11 72 8 [1,5,0,4,7,3,0,0,2,0] [] [] t26396 = true := by
  dsimp only [t26396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51466_ok,t51467_ok,t51468_ok,t51469_ok,t51470_ok]
  decide +kernel
def t26395 : CertTree := (.dual 2 [(1,p 0xa94a4933c7398314a)] [])
theorem t26395_ok : checkTreeNode 11 72 8 [1,5,7,4,0,3,0,0,2,0] [] [] t26395 = true := by
  decide +kernel
def t26394 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t26394_ok : checkTreeNode 11 72 8 [1,5,0,4,0,3,0,0,2,0] [7] [] t26394 = true := by
  decide +kernel
def t10863 : CertTree := (.advance 8 10 t26408)
theorem t10863_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,0,6,2,5] [] [] t10863 = true := by
  dsimp only [t10863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26408_ok]
  decide +kernel
def t10862 : CertTree := (.advance 8 10 t26407)
theorem t10862_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,6,0,2,5] [] [] t10862 = true := by
  dsimp only [t10862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26407_ok]
  decide +kernel
def t10861 : CertTree := (.dual 2 [(1,p 0x133c739848a1082)] [])
theorem t10861_ok : checkTreeNode 11 72 7 [1,0,0,4,6,3,0,0,2,5] [] [] t10861 = true := by
  decide +kernel
def t10860 : CertTree := (.advance 8 10 t26406)
theorem t10860_ok : checkTreeNode 11 72 7 [1,0,6,4,0,3,0,0,2,5] [] [] t10860 = true := by
  dsimp only [t10860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26406_ok]
  decide +kernel
def t10859 : CertTree := (.conflictDup 0 2 8 10)
theorem t10859_ok : checkTreeNode 11 72 7 [1,6,0,4,0,3,0,0,2,5] [] [] t10859 = true := by
  decide +kernel
def t10858 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t10858_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,0,0,2,5] [6] [] t10858 = true := by
  decide +kernel
def t10857 : CertTree := (.advance 7 9 t26405)
theorem t10857_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,0,5,2,6] [] [] t10857 = true := by
  dsimp only [t10857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26405_ok]
  decide +kernel
def t10856 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10856_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,6,5,2,0] [] [] t10856 = true := by
  decide +kernel
def t10855 : CertTree := (.dual 9996 [(789,p 0x15294914a41524e612728839069a3082),(527,p 0xa94a48739c38a1082),(526,p 0x1529490a1082)] [])
theorem t10855_ok : checkTreeNode 11 72 7 [1,0,0,4,6,3,0,5,2,0] [] [] t10855 = true := by
  decide +kernel
def t10854 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t10854_ok : checkTreeNode 11 72 7 [1,0,6,4,0,3,0,5,2,0] [] [] t10854 = true := by
  decide +kernel
def t10853 : CertTree := (.conflictDup 0 2 7 9)
theorem t10853_ok : checkTreeNode 11 72 7 [1,6,0,4,0,3,0,5,2,0] [] [] t10853 = true := by
  decide +kernel
def t10852 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t10852_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,0,5,2,0] [6] [] t10852 = true := by
  decide +kernel
def t10851 : CertTree := (.conflictDup 5 7 8 10)
theorem t10851_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,5,0,2,6] [] [] t10851 = true := by
  decide +kernel
def t10850 : CertTree := (.conflictDup 5 7 7 9)
theorem t10850_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,5,6,2,0] [] [] t10850 = true := by
  decide +kernel
def t10849 : CertTree := (.dual 10006 [(152,p 0x1529492a520e290612828841079e3882),(909,p 0x54a524a94838a4186922082),(454,p 0xa52838a1082),(909,p 0x294a0a1082)] [])
theorem t10849_ok : checkTreeNode 11 72 7 [1,0,0,4,6,3,5,0,2,0] [] [] t10849 = true := by
  decide +kernel
def t10848 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10848_ok : checkTreeNode 11 72 7 [1,0,6,4,0,3,5,0,2,0] [] [] t10848 = true := by
  decide +kernel
def t10847 : CertTree := (.dual 10003 [(1429,p 0x1529492a4a0e25061e39482c418820c2),(5714,p 0x5294)] [])
theorem t10847_ok : checkTreeNode 11 72 7 [1,6,0,4,0,3,5,0,2,0] [] [] t10847 = true := by
  decide +kernel
def t10846 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10846_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,5,0,2,0] [6] [] t10846 = true := by
  decide +kernel
def t10845 : CertTree := (.branch false t26400 [(1,t26401),(4,t26402),(6,t26403),(7,t26404)])
theorem t10845_ok : checkTreeNode 11 72 7 [1,0,5,4,0,3,0,0,2,6] [] [] t10845 = true := by
  dsimp only [t10845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26400_ok,t26401_ok,t26402_ok,t26403_ok,t26404_ok]
  decide +kernel
def t10844 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t10844_ok : checkTreeNode 11 72 7 [1,0,5,4,0,3,0,6,2,0] [] [] t10844 = true := by
  decide +kernel
def t10843 : CertTree := (.conflictDup 2 4 5 7)
theorem t10843_ok : checkTreeNode 11 72 7 [1,0,5,4,0,3,6,0,2,0] [] [] t10843 = true := by
  decide +kernel
def t10842 : CertTree := (.conflictDup 2 4 4 6)
theorem t10842_ok : checkTreeNode 11 72 7 [1,0,5,4,6,3,0,0,2,0] [] [] t10842 = true := by
  decide +kernel
def t10841 : CertTree := (.dual 4 [(1,p 0x2a52924cf1ce61a2948),(1,p 0xa94a4933c7398294a)] [])
theorem t10841_ok : checkTreeNode 11 72 7 [1,6,5,4,0,3,0,0,2,0] [] [] t10841 = true := by
  decide +kernel
def t10840 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t10840_ok : checkTreeNode 11 72 7 [1,0,5,4,0,3,0,0,2,0] [6] [] t10840 = true := by
  decide +kernel
def t10839 : CertTree := (.branch false t26394 [(2,t26395),(4,t26396),(6,t26397),(7,t26398),(9,t26399)])
theorem t10839_ok : checkTreeNode 11 72 7 [1,5,0,4,0,3,0,0,2,0] [] [] t10839 = true := by
  dsimp only [t10839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26394_ok,t26395_ok,t26396_ok,t26397_ok,t26398_ok,t26399_ok]
  decide +kernel
def t3454 : CertTree := (.branch false t10858 [(1,t10859),(2,t10860),(4,t10861),(6,t10862),(7,t10863)])
theorem t3454_ok : checkTreeNode 11 72 6 [1,0,0,4,0,3,0,0,2,5] [] [] t3454 = true := by
  dsimp only [t3454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10858_ok,t10859_ok,t10860_ok,t10861_ok,t10862_ok,t10863_ok]
  decide +kernel
def t3453 : CertTree := (.branch false t10852 [(1,t10853),(2,t10854),(4,t10855),(6,t10856),(9,t10857)])
theorem t3453_ok : checkTreeNode 11 72 6 [1,0,0,4,0,3,0,5,2,0] [] [] t3453 = true := by
  dsimp only [t3453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10852_ok,t10853_ok,t10854_ok,t10855_ok,t10856_ok,t10857_ok]
  decide +kernel
def t3452 : CertTree := (.branch false t10846 [(1,t10847),(2,t10848),(4,t10849),(7,t10850),(9,t10851)])
theorem t3452_ok : checkTreeNode 11 72 6 [1,0,0,4,0,3,5,0,2,0] [] [] t3452 = true := by
  dsimp only [t3452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10846_ok,t10847_ok,t10848_ok,t10849_ok,t10850_ok,t10851_ok]
  decide +kernel
def t3451 : CertTree := (.dual 16 [(1,p 0x2a529255528e612728839079a3082),(1,p 0x2a52924c739c48a1082),(1,p 0x2a52924c739c38a1082),(1,p 0x1529490a1082)] [])
theorem t3451_ok : checkTreeNode 11 72 6 [1,0,0,4,5,3,0,0,2,0] [] [] t3451 = true := by
  decide +kernel
def t3450 : CertTree := (.branch false t10840 [(1,t10841),(4,t10842),(6,t10843),(7,t10844),(9,t10845)])
theorem t3450_ok : checkTreeNode 11 72 6 [1,0,5,4,0,3,0,0,2,0] [] [] t3450 = true := by
  dsimp only [t3450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10840_ok,t10841_ok,t10842_ok,t10843_ok,t10844_ok,t10845_ok]
  decide +kernel
def t3449 : CertTree := (.advance 0 2 t10839)
theorem t3449_ok : checkTreeNode 11 72 6 [1,5,0,4,0,3,0,0,2,0] [] [] t3449 = true := by
  dsimp only [t3449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10839_ok]
  decide +kernel
def t3448 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc4472906962882),(2,p 0x54a524aaa41cc3c62905922082),(2,p 0x54a524a9e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t3448_ok : checkTreeNode 11 72 6 [1,0,0,4,0,3,0,0,2,0] [5] [] t3448 = true := by
  decide +kernel
def t761 : CertTree := (.branch false t3448 [(1,t3449),(2,t3450),(4,t3451),(6,t3452),(7,t3453),(9,t3454)])
theorem t761_ok : checkTreeNode 11 72 5 [1,0,0,4,0,3,0,0,2,0] [] [] t761 = true := by
  dsimp only [t761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3448_ok,t3449_ok,t3450_ok,t3451_ok,t3452_ok,t3453_ok,t3454_ok]
  decide +kernel
end Pure11L72
