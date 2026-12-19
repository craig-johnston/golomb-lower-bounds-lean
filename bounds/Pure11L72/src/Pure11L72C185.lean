import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227565 : CertTree := (.conflictDup 1 3 7 10)
theorem t227565_ok : checkTreeNode 11 72 16 [6,1,15,2,10,14,4,5,8,3] [] [] t227565 = true := by
  decide +kernel
def t227564 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227564_ok : checkTreeNode 11 72 16 [6,1,0,2,10,14,4,5,8,3] [15] [] t227564 = true := by
  decide +kernel
def t224058 : CertTree := (.branch false t227564 [(2,t227565)])
theorem t224058_ok : checkTreeNode 11 72 15 [6,1,0,2,10,14,4,5,8,3] [] [] t224058 = true := by
  dsimp only [t224058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227564_ok,t227565_ok]
  decide +kernel
def t224057 : CertTree := (.conflictDup 2 4 7 10)
theorem t224057_ok : checkTreeNode 11 72 15 [6,1,14,2,10,0,4,5,8,3] [] [] t224057 = true := by
  decide +kernel
def t224056 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224056_ok : checkTreeNode 11 72 15 [6,1,0,2,10,0,4,5,8,3] [14] [] t224056 = true := by
  decide +kernel
def t215755 : CertTree := (.conflictDup 2 4 7 9)
theorem t215755_ok : checkTreeNode 11 72 14 [6,1,13,2,9,12,4,10,5,3] [] [] t215755 = true := by
  decide +kernel
def t215754 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215754_ok : checkTreeNode 11 72 14 [6,1,0,2,9,12,4,10,5,3] [13] [] t215754 = true := by
  decide +kernel
def t215753 : CertTree := (.branch false t224056 [(2,t224057),(5,t224058)])
theorem t215753_ok : checkTreeNode 11 72 14 [6,1,0,2,10,0,4,5,8,3] [] [] t215753 = true := by
  dsimp only [t215753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224056_ok,t224057_ok,t224058_ok]
  decide +kernel
def t215752 : CertTree := (.conflictDup 4 6 6 10)
theorem t215752_ok : checkTreeNode 11 72 14 [5,1,0,2,9,13,4,8,7,3] [] [] t215752 = true := by
  decide +kernel
def t215751 : CertTree := (.conflictDup 2 4 7 9)
theorem t215751_ok : checkTreeNode 11 72 14 [5,1,13,2,9,0,4,8,7,3] [] [] t215751 = true := by
  decide +kernel
def t215750 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215750_ok : checkTreeNode 11 72 14 [5,1,0,2,9,0,4,8,7,3] [13] [] t215750 = true := by
  decide +kernel
def t215749 : CertTree := (.conflictDup 3 7 7 10)
theorem t215749_ok : checkTreeNode 11 72 14 [5,1,0,2,9,8,4,13,7,3] [] [] t215749 = true := by
  decide +kernel
def t215748 : CertTree := (.conflictDup 0 4 4 7)
theorem t215748_ok : checkTreeNode 11 72 14 [5,1,13,2,9,8,4,0,7,3] [] [] t215748 = true := by
  decide +kernel
def t215747 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215747_ok : checkTreeNode 11 72 14 [5,1,0,2,9,8,4,0,7,3] [13] [] t215747 = true := by
  decide +kernel
def t215746 : CertTree := (.conflictDup 3 6 6 10)
theorem t215746_ok : checkTreeNode 11 72 14 [5,1,0,2,8,13,4,7,9,3] [] [] t215746 = true := by
  decide +kernel
def t215745 : CertTree := (.conflictDup 0 3 7 10)
theorem t215745_ok : checkTreeNode 11 72 14 [5,1,13,2,8,0,4,7,9,3] [] [] t215745 = true := by
  decide +kernel
def t215744 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215744_ok : checkTreeNode 11 72 14 [5,1,0,2,8,0,4,7,9,3] [13] [] t215744 = true := by
  decide +kernel
def t215743 : CertTree := (.conflictDup 3 6 6 8)
theorem t215743_ok : checkTreeNode 11 72 14 [5,1,0,2,8,7,4,13,9,3] [] [] t215743 = true := by
  decide +kernel
def t215742 : CertTree := (.conflictDup 0 3 4 7)
theorem t215742_ok : checkTreeNode 11 72 14 [5,1,13,2,8,7,4,0,9,3] [] [] t215742 = true := by
  decide +kernel
def t215741 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215741_ok : checkTreeNode 11 72 14 [5,1,0,2,8,7,4,0,9,3] [13] [] t215741 = true := by
  decide +kernel
def t199061 : CertTree := (.branch false t215754 [(2,t215755)])
theorem t199061_ok : checkTreeNode 11 72 13 [6,1,0,2,9,12,4,10,5,3] [] [] t199061 = true := by
  dsimp only [t199061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215754_ok,t215755_ok]
  decide +kernel
def t199060 : CertTree := (.conflictDup 1 4 7 9)
theorem t199060_ok : checkTreeNode 11 72 13 [6,1,12,2,9,0,4,10,5,3] [] [] t199060 = true := by
  decide +kernel
def t199059 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199059_ok : checkTreeNode 11 72 13 [6,1,0,2,9,0,4,10,5,3] [12] [] t199059 = true := by
  decide +kernel
def t199058 : CertTree := (.conflictDup 3 6 6 9)
theorem t199058_ok : checkTreeNode 11 72 13 [6,1,0,2,9,10,4,12,5,3] [] [] t199058 = true := by
  decide +kernel
def t199057 : CertTree := (.conflictDup 2 4 5 7)
theorem t199057_ok : checkTreeNode 11 72 13 [6,1,12,2,9,10,4,0,5,3] [] [] t199057 = true := by
  decide +kernel
def t199056 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199056_ok : checkTreeNode 11 72 13 [6,1,0,2,9,10,4,0,5,3] [12] [] t199056 = true := by
  decide +kernel
def t199055 : CertTree := (.advance 7 9 t215753)
theorem t199055_ok : checkTreeNode 11 72 13 [6,1,0,2,10,0,4,5,8,3] [] [] t199055 = true := by
  dsimp only [t199055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215753_ok]
  decide +kernel
def t199054 : CertTree := (.branch false t215750 [(2,t215751),(5,t215752)])
theorem t199054_ok : checkTreeNode 11 72 13 [5,1,0,2,9,0,4,8,7,3] [] [] t199054 = true := by
  dsimp only [t199054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215750_ok,t215751_ok,t215752_ok]
  decide +kernel
def t199053 : CertTree := (.branch false t215747 [(2,t215748),(7,t215749)])
theorem t199053_ok : checkTreeNode 11 72 13 [5,1,0,2,9,8,4,0,7,3] [] [] t199053 = true := by
  dsimp only [t199053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215747_ok,t215748_ok,t215749_ok]
  decide +kernel
def t199052 : CertTree := (.branch false t215744 [(2,t215745),(5,t215746)])
theorem t199052_ok : checkTreeNode 11 72 13 [5,1,0,2,8,0,4,7,9,3] [] [] t199052 = true := by
  dsimp only [t199052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215744_ok,t215745_ok,t215746_ok]
  decide +kernel
def t199051 : CertTree := (.branch false t215741 [(2,t215742),(7,t215743)])
theorem t199051_ok : checkTreeNode 11 72 13 [5,1,0,2,8,7,4,0,9,3] [] [] t199051 = true := by
  dsimp only [t199051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215741_ok,t215742_ok,t215743_ok]
  decide +kernel
def t199050 : CertTree := (.conflictDup 3 6 7 10)
theorem t199050_ok : checkTreeNode 11 72 13 [5,1,0,2,7,12,4,10,8,3] [] [] t199050 = true := by
  decide +kernel
def t199049 : CertTree := (.conflictDup 2 5 7 10)
theorem t199049_ok : checkTreeNode 11 72 13 [5,1,12,2,7,0,4,10,8,3] [] [] t199049 = true := by
  decide +kernel
def t199048 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199048_ok : checkTreeNode 11 72 13 [5,1,0,2,7,0,4,10,8,3] [12] [] t199048 = true := by
  decide +kernel
def t199047 : CertTree := (.conflictDup 3 7 7 10)
theorem t199047_ok : checkTreeNode 11 72 13 [5,1,0,2,7,10,4,12,8,3] [] [] t199047 = true := by
  decide +kernel
def t199046 : CertTree := (.conflictDup 2 4 5 7)
theorem t199046_ok : checkTreeNode 11 72 13 [5,1,12,2,7,10,4,0,8,3] [] [] t199046 = true := by
  decide +kernel
def t199045 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199045_ok : checkTreeNode 11 72 13 [5,1,0,2,7,10,4,0,8,3] [12] [] t199045 = true := by
  decide +kernel
def t171721 : CertTree := (.conflictDup 4 6 6 10)
theorem t171721_ok : checkTreeNode 11 72 12 [6,1,0,2,10,11,4,9,5,3] [] [] t171721 = true := by
  decide +kernel
def t171720 : CertTree := (.conflictDup 1 4 7 9)
theorem t171720_ok : checkTreeNode 11 72 12 [6,1,11,2,10,0,4,9,5,3] [] [] t171720 = true := by
  decide +kernel
def t171719 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171719_ok : checkTreeNode 11 72 12 [6,1,0,2,10,0,4,9,5,3] [11] [] t171719 = true := by
  decide +kernel
def t171718 : CertTree := (.conflictDup 3 6 6 10)
theorem t171718_ok : checkTreeNode 11 72 12 [6,1,0,2,11,9,4,10,5,3] [] [] t171718 = true := by
  decide +kernel
def t171717 : CertTree := (.conflictDup 0 3 7 10)
theorem t171717_ok : checkTreeNode 11 72 12 [6,1,11,2,0,9,4,10,5,3] [] [] t171717 = true := by
  decide +kernel
def t171716 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171716_ok : checkTreeNode 11 72 12 [6,1,0,2,0,9,4,10,5,3] [11] [] t171716 = true := by
  decide +kernel
def t171715 : CertTree := (.conflictDup 4 6 7 10)
theorem t171715_ok : checkTreeNode 11 72 12 [6,1,0,2,10,9,4,11,5,3] [] [] t171715 = true := by
  decide +kernel
def t171714 : CertTree := (.conflictDup 2 4 5 7)
theorem t171714_ok : checkTreeNode 11 72 12 [6,1,11,2,10,9,4,0,5,3] [] [] t171714 = true := by
  decide +kernel
def t171713 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171713_ok : checkTreeNode 11 72 12 [6,1,0,2,10,9,4,0,5,3] [11] [] t171713 = true := by
  decide +kernel
def t171712 : CertTree := (.branch false t199059 [(2,t199060),(5,t199061)])
theorem t171712_ok : checkTreeNode 11 72 12 [6,1,0,2,9,0,4,10,5,3] [] [] t171712 = true := by
  dsimp only [t171712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199059_ok,t199060_ok,t199061_ok]
  decide +kernel
def t171711 : CertTree := (.branch false t199056 [(2,t199057),(7,t199058)])
theorem t171711_ok : checkTreeNode 11 72 12 [6,1,0,2,9,10,4,0,5,3] [] [] t171711 = true := by
  dsimp only [t171711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199056_ok,t199057_ok,t199058_ok]
  decide +kernel
def t171710 : CertTree := (.advance 3 5 t199055)
theorem t171710_ok : checkTreeNode 11 72 12 [6,1,0,2,10,0,4,5,8,3] [] [] t171710 = true := by
  dsimp only [t171710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199055_ok]
  decide +kernel
def t171709 : CertTree := (.conflictDup 3 6 6 10)
theorem t171709_ok : checkTreeNode 11 72 12 [5,1,0,2,11,9,4,8,7,3] [] [] t171709 = true := by
  decide +kernel
def t171708 : CertTree := (.conflictDup 0 4 6 9)
theorem t171708_ok : checkTreeNode 11 72 12 [5,1,11,2,0,9,4,8,7,3] [] [] t171708 = true := by
  decide +kernel
def t171707 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171707_ok : checkTreeNode 11 72 12 [5,1,0,2,0,9,4,8,7,3] [11] [] t171707 = true := by
  decide +kernel
def t171706 : CertTree := (.advance 6 8 t199054)
theorem t171706_ok : checkTreeNode 11 72 12 [5,1,0,2,9,0,4,8,7,3] [] [] t171706 = true := by
  dsimp only [t171706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199054_ok]
  decide +kernel
def t171705 : CertTree := (.conflictDup 4 6 7 10)
theorem t171705_ok : checkTreeNode 11 72 12 [5,1,0,2,11,8,4,9,7,3] [] [] t171705 = true := by
  decide +kernel
def t171704 : CertTree := (.conflictDup 0 4 7 10)
theorem t171704_ok : checkTreeNode 11 72 12 [5,1,11,2,0,8,4,9,7,3] [] [] t171704 = true := by
  decide +kernel
def t171703 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171703_ok : checkTreeNode 11 72 12 [5,1,0,2,0,8,4,9,7,3] [11] [] t171703 = true := by
  decide +kernel
def t171702 : CertTree := (.advance 5 7 t199053)
theorem t171702_ok : checkTreeNode 11 72 12 [5,1,0,2,9,8,4,0,7,3] [] [] t171702 = true := by
  dsimp only [t171702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199053_ok]
  decide +kernel
def t171701 : CertTree := (.advance 8 10 t199052)
theorem t171701_ok : checkTreeNode 11 72 12 [5,1,0,2,8,0,4,7,9,3] [] [] t171701 = true := by
  dsimp only [t171701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199052_ok]
  decide +kernel
def t171700 : CertTree := (.advance 8 10 t199051)
theorem t171700_ok : checkTreeNode 11 72 12 [5,1,0,2,8,7,4,0,9,3] [] [] t171700 = true := by
  dsimp only [t171700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199051_ok]
  decide +kernel
def t171699 : CertTree := (.branch false t199048 [(2,t199049),(5,t199050)])
theorem t171699_ok : checkTreeNode 11 72 12 [5,1,0,2,7,0,4,10,8,3] [] [] t171699 = true := by
  dsimp only [t171699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199048_ok,t199049_ok,t199050_ok]
  decide +kernel
def t171698 : CertTree := (.branch false t199045 [(2,t199046),(7,t199047)])
theorem t171698_ok : checkTreeNode 11 72 12 [5,1,0,2,7,10,4,0,8,3] [] [] t171698 = true := by
  dsimp only [t171698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199045_ok,t199046_ok,t199047_ok]
  decide +kernel
def t171697 : CertTree := (.conflictDup 4 6 7 9)
theorem t171697_ok : checkTreeNode 11 72 12 [5,1,0,2,7,11,4,8,10,3] [] [] t171697 = true := by
  decide +kernel
def t171696 : CertTree := (.conflictDup 2 4 8 10)
theorem t171696_ok : checkTreeNode 11 72 12 [5,1,11,2,7,0,4,8,10,3] [] [] t171696 = true := by
  decide +kernel
def t171695 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171695_ok : checkTreeNode 11 72 12 [5,1,0,2,7,0,4,8,10,3] [11] [] t171695 = true := by
  decide +kernel
def t136290 : CertTree := (.conflictDup 5 7 7 9)
theorem t136290_ok : checkTreeNode 11 72 11 [6,1,0,2,0,10,4,9,5,3] [] [] t136290 = true := by
  decide +kernel
def t136289 : CertTree := (.branch false t171719 [(2,t171720),(5,t171721)])
theorem t136289_ok : checkTreeNode 11 72 11 [6,1,0,2,10,0,4,9,5,3] [] [] t136289 = true := by
  dsimp only [t136289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171719_ok,t171720_ok,t171721_ok]
  decide +kernel
def t136288 : CertTree := (.conflictDup 0 3 7 10)
theorem t136288_ok : checkTreeNode 11 72 11 [6,1,10,2,0,0,4,9,5,3] [] [] t136288 = true := by
  decide +kernel
def t136287 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t136287_ok : checkTreeNode 11 72 11 [6,1,0,2,0,0,4,9,5,3] [10] [] t136287 = true := by
  decide +kernel
def t136286 : CertTree := (.branch false t171716 [(2,t171717),(4,t171718)])
theorem t136286_ok : checkTreeNode 11 72 11 [6,1,0,2,0,9,4,10,5,3] [] [] t136286 = true := by
  dsimp only [t136286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171716_ok,t171717_ok,t171718_ok]
  decide +kernel
def t136285 : CertTree := (.branch false t171713 [(2,t171714),(7,t171715)])
theorem t136285_ok : checkTreeNode 11 72 11 [6,1,0,2,10,9,4,0,5,3] [] [] t136285 = true := by
  dsimp only [t136285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171713_ok,t171714_ok,t171715_ok]
  decide +kernel
def t136284 : CertTree := (.conflictDup 1 4 5 7)
theorem t136284_ok : checkTreeNode 11 72 11 [6,1,10,2,0,9,4,0,5,3] [] [] t136284 = true := by
  decide +kernel
def t136283 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t136283_ok : checkTreeNode 11 72 11 [6,1,0,2,0,9,4,0,5,3] [10] [] t136283 = true := by
  decide +kernel
def t136282 : CertTree := (.advance 3 5 t171712)
theorem t136282_ok : checkTreeNode 11 72 11 [6,1,0,2,9,0,4,10,5,3] [] [] t136282 = true := by
  dsimp only [t136282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171712_ok]
  decide +kernel
def t136281 : CertTree := (.advance 3 5 t171711)
theorem t136281_ok : checkTreeNode 11 72 11 [6,1,0,2,9,10,4,0,5,3] [] [] t136281 = true := by
  dsimp only [t136281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171711_ok]
  decide +kernel
def t136280 : CertTree := (.conflictDup 1 3 3 5)
theorem t136280_ok : checkTreeNode 11 72 11 [6,1,10,2,9,0,4,0,5,3] [] [] t136280 = true := by
  decide +kernel
def t136279 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136279_ok : checkTreeNode 11 72 11 [6,1,0,2,9,0,4,0,5,3] [10] [] t136279 = true := by
  decide +kernel
def t136278 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t136278_ok : checkTreeNode 11 72 11 [6,1,0,2,0,10,4,5,8,3] [] [] t136278 = true := by
  decide +kernel
def t136277 : CertTree := (.advance 8 10 t171710)
theorem t136277_ok : checkTreeNode 11 72 11 [6,1,0,2,10,0,4,5,8,3] [] [] t136277 = true := by
  dsimp only [t136277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171710_ok]
  decide +kernel
def t136276 : CertTree := (.conflictDup 1 3 8 10)
theorem t136276_ok : checkTreeNode 11 72 11 [6,1,10,2,0,0,4,5,8,3] [] [] t136276 = true := by
  decide +kernel
def t136275 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t136275_ok : checkTreeNode 11 72 11 [6,1,0,2,0,0,4,5,8,3] [10] [] t136275 = true := by
  decide +kernel
def t136274 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t136274_ok : checkTreeNode 11 72 11 [6,1,0,2,0,5,4,10,8,3] [] [] t136274 = true := by
  decide +kernel
def t136273 : CertTree := (.dual 4999 [(268,p 0x15290714830a41452083c718830c2),(89,p 0x15290714830841442083c718830c2)] [])
theorem t136273_ok : checkTreeNode 11 72 11 [6,1,0,2,10,5,4,0,8,3] [] [] t136273 = true := by
  decide +kernel
def t136272 : CertTree := (.conflictDup 1 3 8 10)
theorem t136272_ok : checkTreeNode 11 72 11 [6,1,10,2,0,5,4,0,8,3] [] [] t136272 = true := by
  decide +kernel
def t136271 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t136271_ok : checkTreeNode 11 72 11 [6,1,0,2,0,5,4,0,8,3] [10] [] t136271 = true := by
  decide +kernel
def t136270 : CertTree := (.branch false t171707 [(2,t171708),(4,t171709)])
theorem t136270_ok : checkTreeNode 11 72 11 [5,1,0,2,0,9,4,8,7,3] [] [] t136270 = true := by
  dsimp only [t136270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171707_ok,t171708_ok,t171709_ok]
  decide +kernel
def t136269 : CertTree := (.advance 3 5 t171706)
theorem t136269_ok : checkTreeNode 11 72 11 [5,1,0,2,9,0,4,8,7,3] [] [] t136269 = true := by
  dsimp only [t136269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171706_ok]
  decide +kernel
def t136268 : CertTree := (.branch false t171703 [(2,t171704),(4,t171705)])
theorem t136268_ok : checkTreeNode 11 72 11 [5,1,0,2,0,8,4,9,7,3] [] [] t136268 = true := by
  dsimp only [t136268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171703_ok,t171704_ok,t171705_ok]
  decide +kernel
def t136267 : CertTree := (.advance 3 5 t171702)
theorem t136267_ok : checkTreeNode 11 72 11 [5,1,0,2,9,8,4,0,7,3] [] [] t136267 = true := by
  dsimp only [t136267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171702_ok]
  decide +kernel
def t136266 : CertTree := (.advance 6 8 t171701)
theorem t136266_ok : checkTreeNode 11 72 11 [5,1,0,2,8,0,4,7,9,3] [] [] t136266 = true := by
  dsimp only [t136266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171701_ok]
  decide +kernel
def t136265 : CertTree := (.advance 5 7 t171700)
theorem t136265_ok : checkTreeNode 11 72 11 [5,1,0,2,8,7,4,0,9,3] [] [] t136265 = true := by
  dsimp only [t136265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171700_ok]
  decide +kernel
def t136264 : CertTree := (.advance 8 10 t171699)
theorem t136264_ok : checkTreeNode 11 72 11 [5,1,0,2,7,0,4,10,8,3] [] [] t136264 = true := by
  dsimp only [t136264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171699_ok]
  decide +kernel
def t136263 : CertTree := (.advance 8 10 t171698)
theorem t136263_ok : checkTreeNode 11 72 11 [5,1,0,2,7,10,4,0,8,3] [] [] t136263 = true := by
  dsimp only [t136263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171698_ok]
  decide +kernel
def t136262 : CertTree := (.conflictDup 1 3 8 10)
theorem t136262_ok : checkTreeNode 11 72 11 [5,1,10,2,7,0,4,0,8,3] [] [] t136262 = true := by
  decide +kernel
def t136261 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136261_ok : checkTreeNode 11 72 11 [5,1,0,2,7,0,4,0,8,3] [10] [] t136261 = true := by
  decide +kernel
def t136260 : CertTree := (.branch false t171695 [(2,t171696),(5,t171697)])
theorem t136260_ok : checkTreeNode 11 72 11 [5,1,0,2,7,0,4,8,10,3] [] [] t136260 = true := by
  dsimp only [t136260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171695_ok,t171696_ok,t171697_ok]
  decide +kernel
def t136259 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t136259_ok : checkTreeNode 11 72 11 [5,1,0,2,7,10,4,8,0,3] [] [] t136259 = true := by
  decide +kernel
def t136258 : CertTree := (.conflictDup 2 4 6 8)
theorem t136258_ok : checkTreeNode 11 72 11 [5,1,10,2,7,0,4,8,0,3] [] [] t136258 = true := by
  decide +kernel
def t136257 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136257_ok : checkTreeNode 11 72 11 [5,1,0,2,7,0,4,8,0,3] [10] [] t136257 = true := by
  decide +kernel
def t97440 : CertTree := (.branch false t136287 [(2,t136288),(4,t136289),(5,t136290)])
theorem t97440_ok : checkTreeNode 11 72 10 [6,1,0,2,0,0,4,9,5,3] [] [] t97440 = true := by
  dsimp only [t97440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136287_ok,t136288_ok,t136289_ok,t136290_ok]
  decide +kernel
def t97439 : CertTree := (.branch false t136283 [(2,t136284),(4,t136285),(7,t136286)])
theorem t97439_ok : checkTreeNode 11 72 10 [6,1,0,2,0,9,4,0,5,3] [] [] t97439 = true := by
  dsimp only [t97439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136283_ok,t136284_ok,t136285_ok,t136286_ok]
  decide +kernel
def t97438 : CertTree := (.branch false t136279 [(2,t136280),(5,t136281),(7,t136282)])
theorem t97438_ok : checkTreeNode 11 72 10 [6,1,0,2,9,0,4,0,5,3] [] [] t97438 = true := by
  dsimp only [t97438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136279_ok,t136280_ok,t136281_ok,t136282_ok]
  decide +kernel
def t97437 : CertTree := (.dual 2 [(2,p 0x21081a294a)] [])
theorem t97437_ok : checkTreeNode 11 72 10 [6,1,9,2,0,0,4,0,5,3] [] [] t97437 = true := by
  decide +kernel
def t97436 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97436_ok : checkTreeNode 11 72 10 [6,1,0,2,0,0,4,0,5,3] [9] [] t97436 = true := by
  decide +kernel
def t97435 : CertTree := (.branch false t136275 [(2,t136276),(4,t136277),(5,t136278)])
theorem t97435_ok : checkTreeNode 11 72 10 [6,1,0,2,0,0,4,5,8,3] [] [] t97435 = true := by
  dsimp only [t97435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136275_ok,t136276_ok,t136277_ok,t136278_ok]
  decide +kernel
def t97434 : CertTree := (.branch false t136271 [(2,t136272),(4,t136273),(7,t136274)])
theorem t97434_ok : checkTreeNode 11 72 10 [6,1,0,2,0,5,4,0,8,3] [] [] t97434 = true := by
  dsimp only [t97434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136271_ok,t136272_ok,t136273_ok,t136274_ok]
  decide +kernel
def t97433 : CertTree := (.advance 8 10 t136270)
theorem t97433_ok : checkTreeNode 11 72 10 [5,1,0,2,0,9,4,8,7,3] [] [] t97433 = true := by
  dsimp only [t97433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136270_ok]
  decide +kernel
def t97432 : CertTree := (.advance 8 10 t136269)
theorem t97432_ok : checkTreeNode 11 72 10 [5,1,0,2,9,0,4,8,7,3] [] [] t97432 = true := by
  dsimp only [t97432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136269_ok]
  decide +kernel
def t97431 : CertTree := (.conflictDup 1 3 8 10)
theorem t97431_ok : checkTreeNode 11 72 10 [5,1,9,2,0,0,4,8,7,3] [] [] t97431 = true := by
  decide +kernel
def t97430 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97430_ok : checkTreeNode 11 72 10 [5,1,0,2,0,0,4,8,7,3] [9] [] t97430 = true := by
  decide +kernel
def t97429 : CertTree := (.advance 8 10 t136268)
theorem t97429_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,4,9,7,3] [] [] t97429 = true := by
  dsimp only [t97429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136268_ok]
  decide +kernel
def t97428 : CertTree := (.advance 8 10 t136267)
theorem t97428_ok : checkTreeNode 11 72 10 [5,1,0,2,9,8,4,0,7,3] [] [] t97428 = true := by
  dsimp only [t97428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136267_ok]
  decide +kernel
def t97427 : CertTree := (.conflictDup 1 3 8 10)
theorem t97427_ok : checkTreeNode 11 72 10 [5,1,9,2,0,8,4,0,7,3] [] [] t97427 = true := by
  decide +kernel
def t97426 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t97426_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,4,0,7,3] [9] [] t97426 = true := by
  decide +kernel
def t97425 : CertTree := (.conflictDup 5 7 8 10)
theorem t97425_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,4,7,9,3] [] [] t97425 = true := by
  decide +kernel
def t97424 : CertTree := (.conflictDup 3 5 6 8)
theorem t97424_ok : checkTreeNode 11 72 10 [5,1,0,2,9,8,4,7,0,3] [] [] t97424 = true := by
  decide +kernel
def t97423 : CertTree := (.conflictDup 2 4 6 8)
theorem t97423_ok : checkTreeNode 11 72 10 [5,1,9,2,0,8,4,7,0,3] [] [] t97423 = true := by
  decide +kernel
def t97422 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97422_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,4,7,0,3] [9] [] t97422 = true := by
  decide +kernel
def t97421 : CertTree := (.advance 3 5 t136266)
theorem t97421_ok : checkTreeNode 11 72 10 [5,1,0,2,8,0,4,7,9,3] [] [] t97421 = true := by
  dsimp only [t97421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136266_ok]
  decide +kernel
def t97420 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t97420_ok : checkTreeNode 11 72 10 [5,1,0,2,8,9,4,7,0,3] [] [] t97420 = true := by
  decide +kernel
def t97419 : CertTree := (.conflictDup 2 4 6 8)
theorem t97419_ok : checkTreeNode 11 72 10 [5,1,9,2,8,0,4,7,0,3] [] [] t97419 = true := by
  decide +kernel
def t97418 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97418_ok : checkTreeNode 11 72 10 [5,1,0,2,8,0,4,7,0,3] [9] [] t97418 = true := by
  decide +kernel
def t97417 : CertTree := (.conflictDup 6 8 8 10)
theorem t97417_ok : checkTreeNode 11 72 10 [5,1,0,2,0,7,4,8,9,3] [] [] t97417 = true := by
  decide +kernel
def t97416 : CertTree := (.conflictDup 3 5 5 7)
theorem t97416_ok : checkTreeNode 11 72 10 [5,1,0,2,9,7,4,8,0,3] [] [] t97416 = true := by
  decide +kernel
def t97415 : CertTree := (.conflictDup 1 4 6 8)
theorem t97415_ok : checkTreeNode 11 72 10 [5,1,9,2,0,7,4,8,0,3] [] [] t97415 = true := by
  decide +kernel
def t97414 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97414_ok : checkTreeNode 11 72 10 [5,1,0,2,0,7,4,8,0,3] [9] [] t97414 = true := by
  decide +kernel
def t97413 : CertTree := (.advance 3 5 t136265)
theorem t97413_ok : checkTreeNode 11 72 10 [5,1,0,2,8,7,4,0,9,3] [] [] t97413 = true := by
  dsimp only [t97413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136265_ok]
  decide +kernel
def t97412 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t97412_ok : checkTreeNode 11 72 10 [5,1,0,2,8,7,4,9,0,3] [] [] t97412 = true := by
  decide +kernel
def t97411 : CertTree := (.conflictDup 2 4 5 7)
theorem t97411_ok : checkTreeNode 11 72 10 [5,1,9,2,8,7,4,0,0,3] [] [] t97411 = true := by
  decide +kernel
def t97410 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t97410_ok : checkTreeNode 11 72 10 [5,1,0,2,8,7,4,0,0,3] [9] [] t97410 = true := by
  decide +kernel
def t97409 : CertTree := (.branch false t136261 [(2,t136262),(5,t136263),(7,t136264)])
theorem t97409_ok : checkTreeNode 11 72 10 [5,1,0,2,7,0,4,0,8,3] [] [] t97409 = true := by
  dsimp only [t97409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136261_ok,t136262_ok,t136263_ok,t136264_ok]
  decide +kernel
def t97408 : CertTree := (.branch false t136257 [(2,t136258),(5,t136259),(8,t136260)])
theorem t97408_ok : checkTreeNode 11 72 10 [5,1,0,2,7,0,4,8,0,3] [] [] t97408 = true := by
  dsimp only [t97408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136257_ok,t136258_ok,t136259_ok,t136260_ok]
  decide +kernel
def t59683 : CertTree := (.branch false t97436 [(2,t97437),(4,t97438),(5,t97439),(7,t97440)])
theorem t59683_ok : checkTreeNode 11 72 9 [6,1,0,2,0,0,4,0,5,3] [] [] t59683 = true := by
  dsimp only [t59683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97436_ok,t97437_ok,t97438_ok,t97439_ok,t97440_ok]
  decide +kernel
def t59682 : CertTree := (.advance 6 8 t97435)
theorem t59682_ok : checkTreeNode 11 72 9 [6,1,0,2,0,0,4,5,8,3] [] [] t59682 = true := by
  dsimp only [t59682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97435_ok]
  decide +kernel
def t59681 : CertTree := (.dual 50 [(3,p 0x54a4a0524e29262241482c518820c2),(2,p 0x54a4a0524e25261e31482c418820c2),(2,p 0x2a525029271a314824418820c2)] [])
theorem t59681_ok : checkTreeNode 11 72 9 [6,1,0,2,0,8,4,5,0,3] [] [] t59681 = true := by
  decide +kernel
def t59680 : CertTree := (.dual 10000 [(889,p 0x54a4a0524e4c831441882c518828c2),(222,p 0x54a4a0524e44631431882c518828c2),(2445,p 0x4a52)] [])
theorem t59680_ok : checkTreeNode 11 72 9 [6,1,0,2,8,0,4,5,0,3] [] [] t59680 = true := by
  decide +kernel
def t59679 : CertTree := (.conflictDup 1 3 6 8)
theorem t59679_ok : checkTreeNode 11 72 9 [6,1,8,2,0,0,4,5,0,3] [] [] t59679 = true := by
  decide +kernel
def t59678 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59678_ok : checkTreeNode 11 72 9 [6,1,0,2,0,0,4,5,0,3] [8] [] t59678 = true := by
  decide +kernel
def t59677 : CertTree := (.advance 5 7 t97434)
theorem t59677_ok : checkTreeNode 11 72 9 [6,1,0,2,0,5,4,0,8,3] [] [] t59677 = true := by
  dsimp only [t59677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97434_ok]
  decide +kernel
def t59676 : CertTree := (.dual 50 [(3,p 0x54a4a0524e29262241482c518820c2),(2,p 0x54a4a0524e25261e31482c418820c2),(2,p 0x2a525029271a314824418820c2)] [])
theorem t59676_ok : checkTreeNode 11 72 9 [6,1,0,2,0,5,4,8,0,3] [] [] t59676 = true := by
  decide +kernel
def t59675 : CertTree := (.dual 11 [(1,p 0x5552907148308414420834618828c2),(3,p 0x4a52)] [])
theorem t59675_ok : checkTreeNode 11 72 9 [6,1,0,2,8,5,4,0,0,3] [] [] t59675 = true := by
  decide +kernel
def t59674 : CertTree := (.conflictDup 1 3 5 7)
theorem t59674_ok : checkTreeNode 11 72 9 [6,1,8,2,0,5,4,0,0,3] [] [] t59674 = true := by
  decide +kernel
def t59673 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t59673_ok : checkTreeNode 11 72 9 [6,1,0,2,0,5,4,0,0,3] [8] [] t59673 = true := by
  decide +kernel
def t59672 : CertTree := (.branch false t97430 [(2,t97431),(4,t97432),(5,t97433)])
theorem t59672_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,4,8,7,3] [] [] t59672 = true := by
  dsimp only [t59672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97430_ok,t97431_ok,t97432_ok,t97433_ok]
  decide +kernel
def t59671 : CertTree := (.branch false t97426 [(2,t97427),(4,t97428),(7,t97429)])
theorem t59671_ok : checkTreeNode 11 72 9 [5,1,0,2,0,8,4,0,7,3] [] [] t59671 = true := by
  dsimp only [t59671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97426_ok,t97427_ok,t97428_ok,t97429_ok]
  decide +kernel
def t59670 : CertTree := (.conflictDup 3 5 8 10)
theorem t59670_ok : checkTreeNode 11 72 9 [5,1,0,2,8,0,4,0,7,3] [] [] t59670 = true := by
  decide +kernel
def t59669 : CertTree := (.conflictDup 2 4 8 10)
theorem t59669_ok : checkTreeNode 11 72 9 [5,1,8,2,0,0,4,0,7,3] [] [] t59669 = true := by
  decide +kernel
def t59668 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59668_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,4,0,7,3] [8] [] t59668 = true := by
  decide +kernel
def t59667 : CertTree := (.conflictDup 6 8 8 10)
theorem t59667_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,4,7,8,3] [] [] t59667 = true := by
  decide +kernel
def t59666 : CertTree := (.branch false t97422 [(2,t97423),(4,t97424),(8,t97425)])
theorem t59666_ok : checkTreeNode 11 72 9 [5,1,0,2,0,8,4,7,0,3] [] [] t59666 = true := by
  dsimp only [t59666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97422_ok,t97423_ok,t97424_ok,t97425_ok]
  decide +kernel
def t59665 : CertTree := (.branch false t97418 [(2,t97419),(5,t97420),(8,t97421)])
theorem t59665_ok : checkTreeNode 11 72 9 [5,1,0,2,8,0,4,7,0,3] [] [] t59665 = true := by
  dsimp only [t59665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97418_ok,t97419_ok,t97420_ok,t97421_ok]
  decide +kernel
def t59664 : CertTree := (.conflictDup 1 4 6 8)
theorem t59664_ok : checkTreeNode 11 72 9 [5,1,8,2,0,0,4,7,0,3] [] [] t59664 = true := by
  decide +kernel
def t59663 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59663_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,4,7,0,3] [8] [] t59663 = true := by
  decide +kernel
def t59662 : CertTree := (.conflictDup 5 7 8 10)
theorem t59662_ok : checkTreeNode 11 72 9 [5,1,0,2,0,7,4,0,8,3] [] [] t59662 = true := by
  decide +kernel
def t59661 : CertTree := (.branch false t97414 [(2,t97415),(4,t97416),(8,t97417)])
theorem t59661_ok : checkTreeNode 11 72 9 [5,1,0,2,0,7,4,8,0,3] [] [] t59661 = true := by
  dsimp only [t59661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97414_ok,t97415_ok,t97416_ok,t97417_ok]
  decide +kernel
def t59660 : CertTree := (.branch false t97410 [(2,t97411),(7,t97412),(8,t97413)])
theorem t59660_ok : checkTreeNode 11 72 9 [5,1,0,2,8,7,4,0,0,3] [] [] t59660 = true := by
  dsimp only [t59660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97410_ok,t97411_ok,t97412_ok,t97413_ok]
  decide +kernel
def t59659 : CertTree := (.conflictDup 1 4 5 7)
theorem t59659_ok : checkTreeNode 11 72 9 [5,1,8,2,0,7,4,0,0,3] [] [] t59659 = true := by
  decide +kernel
def t59658 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t59658_ok : checkTreeNode 11 72 9 [5,1,0,2,0,7,4,0,0,3] [8] [] t59658 = true := by
  decide +kernel
def t59657 : CertTree := (.advance 3 5 t97409)
theorem t59657_ok : checkTreeNode 11 72 9 [5,1,0,2,7,0,4,0,8,3] [] [] t59657 = true := by
  dsimp only [t59657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97409_ok]
  decide +kernel
def t59656 : CertTree := (.advance 3 5 t97408)
theorem t59656_ok : checkTreeNode 11 72 9 [5,1,0,2,7,0,4,8,0,3] [] [] t59656 = true := by
  dsimp only [t59656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97408_ok]
  decide +kernel
def t59655 : CertTree := (.dual 11 [(1,p 0x5552907148308414420834618828c2),(3,p 0x4a52)] [])
theorem t59655_ok : checkTreeNode 11 72 9 [5,1,0,2,7,8,4,0,0,3] [] [] t59655 = true := by
  decide +kernel
def t59654 : CertTree := (.conflictDup 1 3 3 5)
theorem t59654_ok : checkTreeNode 11 72 9 [5,1,8,2,7,0,4,0,0,3] [] [] t59654 = true := by
  decide +kernel
def t59653 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t59653_ok : checkTreeNode 11 72 9 [5,1,0,2,7,0,4,0,0,3] [8] [] t59653 = true := by
  decide +kernel
def t30365 : CertTree := (.advance 8 10 t59683)
theorem t30365_ok : checkTreeNode 11 72 8 [6,1,0,2,0,0,4,0,5,3] [] [] t30365 = true := by
  dsimp only [t30365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59683_ok]
  decide +kernel
def t30364 : CertTree := (.branch false t59678 [(2,t59679),(4,t59680),(5,t59681),(8,t59682)])
theorem t30364_ok : checkTreeNode 11 72 8 [6,1,0,2,0,0,4,5,0,3] [] [] t30364 = true := by
  dsimp only [t30364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59678_ok,t59679_ok,t59680_ok,t59681_ok,t59682_ok]
  decide +kernel
def t30363 : CertTree := (.branch false t59673 [(2,t59674),(4,t59675),(7,t59676),(8,t59677)])
theorem t30363_ok : checkTreeNode 11 72 8 [6,1,0,2,0,5,4,0,0,3] [] [] t30363 = true := by
  dsimp only [t30363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59673_ok,t59674_ok,t59675_ok,t59676_ok,t59677_ok]
  decide +kernel
def t30362 : CertTree := (.branch false t59668 [(2,t59669),(4,t59670),(5,t59671),(7,t59672)])
theorem t30362_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,4,0,7,3] [] [] t30362 = true := by
  dsimp only [t30362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59668_ok,t59669_ok,t59670_ok,t59671_ok,t59672_ok]
  decide +kernel
def t30361 : CertTree := (.branch false t59663 [(2,t59664),(4,t59665),(5,t59666),(8,t59667)])
theorem t30361_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,4,7,0,3] [] [] t30361 = true := by
  dsimp only [t30361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59663_ok,t59664_ok,t59665_ok,t59666_ok,t59667_ok]
  decide +kernel
def t30360 : CertTree := (.branch false t59658 [(2,t59659),(4,t59660),(7,t59661),(8,t59662)])
theorem t30360_ok : checkTreeNode 11 72 8 [5,1,0,2,0,7,4,0,0,3] [] [] t30360 = true := by
  dsimp only [t30360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59658_ok,t59659_ok,t59660_ok,t59661_ok,t59662_ok]
  decide +kernel
def t30359 : CertTree := (.branch false t59653 [(2,t59654),(5,t59655),(7,t59656),(8,t59657)])
theorem t30359_ok : checkTreeNode 11 72 8 [5,1,0,2,7,0,4,0,0,3] [] [] t30359 = true := by
  dsimp only [t30359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59653_ok,t59654_ok,t59655_ok,t59656_ok,t59657_ok]
  decide +kernel
def t30358 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t30358_ok : checkTreeNode 11 72 8 [5,1,7,2,0,0,4,0,0,3] [] [] t30358 = true := by
  decide +kernel
def t30357 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t30357_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,4,0,0,3] [7] [] t30357 = true := by
  decide +kernel
def t12530 : CertTree := (.dual 8 [(1,p 0x132c52904883105),(1,p 0xf2c52904883105),(2,p 0x1a58a5205)] [])
theorem t12530_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,4,6,5,3] [] [] t12530 = true := by
  decide +kernel
def t12529 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t12529_ok : checkTreeNode 11 72 7 [0,1,0,2,0,6,4,0,5,3] [] [] t12529 = true := by
  decide +kernel
def t12528 : CertTree := (.conflictDup 3 5 8 10)
theorem t12528_ok : checkTreeNode 11 72 7 [0,1,0,2,6,0,4,0,5,3] [] [] t12528 = true := by
  decide +kernel
def t12527 : CertTree := (.conflictDup 2 4 8 10)
theorem t12527_ok : checkTreeNode 11 72 7 [0,1,6,2,0,0,4,0,5,3] [] [] t12527 = true := by
  decide +kernel
def t12526 : CertTree := (.advance 0 2 t30365)
theorem t12526_ok : checkTreeNode 11 72 7 [6,1,0,2,0,0,4,0,5,3] [] [] t12526 = true := by
  dsimp only [t12526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30365_ok]
  decide +kernel
def t12525 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t12525_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,4,0,5,3] [6] [] t12525 = true := by
  decide +kernel
def t12524 : CertTree := (.conflictDup 6 8 8 10)
theorem t12524_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,4,5,6,3] [] [] t12524 = true := by
  decide +kernel
def t12523 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t12523_ok : checkTreeNode 11 72 7 [0,1,0,2,0,6,4,5,0,3] [] [] t12523 = true := by
  decide +kernel
def t12522 : CertTree := (.dual 10001 [(263,p 0xa94940a49ca90628731068a310b),(1053,p 0xa94940a49c88e62863105883109),(789,p 0x29290c6305),(2895,p 0x3)] [])
theorem t12522_ok : checkTreeNode 11 72 7 [0,1,0,2,6,0,4,5,0,3] [] [] t12522 = true := by
  decide +kernel
def t12521 : CertTree := (.conflictDup 1 4 6 8)
theorem t12521_ok : checkTreeNode 11 72 7 [0,1,6,2,0,0,4,5,0,3] [] [] t12521 = true := by
  decide +kernel
def t12520 : CertTree := (.advance 0 2 t30364)
theorem t12520_ok : checkTreeNode 11 72 7 [6,1,0,2,0,0,4,5,0,3] [] [] t12520 = true := by
  dsimp only [t12520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30364_ok]
  decide +kernel
def t12519 : CertTree := (.dual 30 [(1,p 0x15292814939544729068a310b),(2,p 0x1529281493913c62905883109),(2,p 0xa94940f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t12519_ok : checkTreeNode 11 72 7 [0,1,0,2,0,0,4,5,0,3] [6] [] t12519 = true := by
  decide +kernel
def t12518 : CertTree := (.conflictDup 5 7 8 10)
theorem t12518_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,4,0,6,3] [] [] t12518 = true := by
  decide +kernel
def t12517 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t12517_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,4,6,0,3] [] [] t12517 = true := by
  decide +kernel
def t12516 : CertTree := (.dual 30 [(1,p 0x555290714830841468a310b),(2,p 0x2aa9483884185883109),(2,p 0x54a4203863107),(1,p 0x149485),(9,p 0x3)] [])
theorem t12516_ok : checkTreeNode 11 72 7 [0,1,0,2,6,5,4,0,0,3] [] [] t12516 = true := by
  decide +kernel
def t12515 : CertTree := (.conflictDup 1 4 5 7)
theorem t12515_ok : checkTreeNode 11 72 7 [0,1,6,2,0,5,4,0,0,3] [] [] t12515 = true := by
  decide +kernel
def t12514 : CertTree := (.advance 0 2 t30363)
theorem t12514_ok : checkTreeNode 11 72 7 [6,1,0,2,0,5,4,0,0,3] [] [] t12514 = true := by
  dsimp only [t12514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30363_ok]
  decide +kernel
def t12513 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t12513_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,4,0,0,3] [6] [] t12513 = true := by
  decide +kernel
def t12512 : CertTree := (.branch false t30357 [(2,t30358),(4,t30359),(5,t30360),(7,t30361),(8,t30362)])
theorem t12512_ok : checkTreeNode 11 72 7 [5,1,0,2,0,0,4,0,0,3] [] [] t12512 = true := by
  dsimp only [t12512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30357_ok,t30358_ok,t30359_ok,t30360_ok,t30361_ok,t30362_ok]
  decide +kernel
def t3932 : CertTree := (.branch false t12525 [(0,t12526),(2,t12527),(4,t12528),(5,t12529),(7,t12530)])
theorem t3932_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,4,0,5,3] [] [] t3932 = true := by
  dsimp only [t3932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12525_ok,t12526_ok,t12527_ok,t12528_ok,t12529_ok,t12530_ok]
  decide +kernel
def t3931 : CertTree := (.branch false t12519 [(0,t12520),(2,t12521),(4,t12522),(5,t12523),(8,t12524)])
theorem t3931_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,4,5,0,3] [] [] t3931 = true := by
  dsimp only [t3931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12519_ok,t12520_ok,t12521_ok,t12522_ok,t12523_ok,t12524_ok]
  decide +kernel
def t3930 : CertTree := (.branch false t12513 [(0,t12514),(2,t12515),(4,t12516),(7,t12517),(8,t12518)])
theorem t3930_ok : checkTreeNode 11 72 6 [0,1,0,2,0,5,4,0,0,3] [] [] t3930 = true := by
  dsimp only [t3930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12513_ok,t12514_ok,t12515_ok,t12516_ok,t12517_ok,t12518_ok]
  decide +kernel
def t3929 : CertTree := (.dual 20 [(1,p 0x1554a41c890628831068c310b),(1,p 0x1554a41c88e628731058a310b),(2,p 0x1521080c6305),(2,p 0xa908405),(2,p 0x3)] [])
theorem t3929_ok : checkTreeNode 11 72 6 [0,1,0,2,5,0,4,0,0,3] [] [] t3929 = true := by
  decide +kernel
def t3928 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a30a510b),(2,p 0xaaa520e44f18a40a5189),(2,p 0x1529081e68a5207),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t3928_ok : checkTreeNode 11 72 6 [0,1,5,2,0,0,4,0,0,3] [] [] t3928 = true := by
  decide +kernel
def t3927 : CertTree := (.advance 0 2 t12512)
theorem t3927_ok : checkTreeNode 11 72 6 [5,1,0,2,0,0,4,0,0,3] [] [] t3927 = true := by
  dsimp only [t3927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12512_ok]
  decide +kernel
def t3926 : CertTree := (.dual 30 [(1,p 0x2aa94839544729068a310b),(2,p 0x2aa9483913c62905883109),(2,p 0xa94840f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t3926_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,4,0,0,3] [5] [] t3926 = true := by
  decide +kernel
def t894 : CertTree := (.branch false t3926 [(0,t3927),(2,t3928),(4,t3929),(5,t3930),(7,t3931),(8,t3932)])
theorem t894_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,4,0,0,3] [] [] t894 = true := by
  dsimp only [t894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3926_ok,t3927_ok,t3928_ok,t3929_ok,t3930_ok,t3931_ok,t3932_ok]
  decide +kernel
end Pure11L72
