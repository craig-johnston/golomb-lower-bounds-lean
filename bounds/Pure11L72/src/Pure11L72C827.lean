import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224070 : CertTree := (.conflictDup 1 3 7 9)
theorem t224070_ok : checkTreeNode 11 72 15 [3,1,14,9,2,6,13,10,5,7] [] [] t224070 = true := by
  decide +kernel
def t224069 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224069_ok : checkTreeNode 11 72 15 [3,1,0,9,2,6,13,10,5,7] [14] [] t224069 = true := by
  decide +kernel
def t224051 : CertTree := (.conflictDup 2 4 7 10)
theorem t224051_ok : checkTreeNode 11 72 15 [4,1,14,2,8,12,11,7,6,3] [] [] t224051 = true := by
  decide +kernel
def t224050 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t224050_ok : checkTreeNode 11 72 15 [4,1,0,2,8,12,11,7,6,3] [14] [] t224050 = true := by
  decide +kernel
def t224049 : CertTree := (.conflictDup 2 4 7 10)
theorem t224049_ok : checkTreeNode 11 72 15 [4,1,14,2,9,8,12,6,7,3] [] [] t224049 = true := by
  decide +kernel
def t224048 : CertTree := (.dual 9998 [(667,p 0x2c518820c2),(666,p 0x2c418820c2)] [])
theorem t224048_ok : checkTreeNode 11 72 15 [4,1,0,2,9,8,12,6,7,3] [14] [] t224048 = true := by
  decide +kernel
def t215781 : CertTree := (.branch false t224069 [(2,t224070)])
theorem t215781_ok : checkTreeNode 11 72 14 [3,1,0,9,2,6,13,10,5,7] [] [] t215781 = true := by
  dsimp only [t215781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224069_ok,t224070_ok]
  decide +kernel
def t215780 : CertTree := (.conflictDup 2 4 7 10)
theorem t215780_ok : checkTreeNode 11 72 14 [3,1,13,9,2,6,0,10,5,7] [] [] t215780 = true := by
  decide +kernel
def t215779 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t215779_ok : checkTreeNode 11 72 14 [3,1,0,9,2,6,0,10,5,7] [13] [] t215779 = true := by
  decide +kernel
def t215738 : CertTree := (.branch false t224050 [(2,t224051)])
theorem t215738_ok : checkTreeNode 11 72 14 [4,1,0,2,8,12,11,7,6,3] [] [] t215738 = true := by
  dsimp only [t215738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224050_ok,t224051_ok]
  decide +kernel
def t215737 : CertTree := (.branch false t224048 [(2,t224049)])
theorem t215737_ok : checkTreeNode 11 72 14 [4,1,0,2,9,8,12,6,7,3] [] [] t215737 = true := by
  dsimp only [t215737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224048_ok,t224049_ok]
  decide +kernel
def t215736 : CertTree := (.conflictDup 1 3 7 9)
theorem t215736_ok : checkTreeNode 11 72 14 [4,1,13,2,7,12,10,6,8,3] [] [] t215736 = true := by
  decide +kernel
def t215735 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t215735_ok : checkTreeNode 11 72 14 [4,1,0,2,7,12,10,6,8,3] [13] [] t215735 = true := by
  decide +kernel
def t199116 : CertTree := (.branch false t215779 [(2,t215780),(6,t215781)])
theorem t199116_ok : checkTreeNode 11 72 13 [3,1,0,9,2,6,0,10,5,7] [] [] t199116 = true := by
  dsimp only [t199116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215779_ok,t215780_ok,t215781_ok]
  decide +kernel
def t199040 : CertTree := (.advance 7 9 t215738)
theorem t199040_ok : checkTreeNode 11 72 13 [4,1,0,2,8,12,11,7,6,3] [] [] t199040 = true := by
  dsimp only [t199040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215738_ok]
  decide +kernel
def t199039 : CertTree := (.conflictDup 1 3 7 9)
theorem t199039_ok : checkTreeNode 11 72 13 [4,1,12,2,8,0,11,7,6,3] [] [] t199039 = true := by
  decide +kernel
def t199038 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t199038_ok : checkTreeNode 11 72 13 [4,1,0,2,8,0,11,7,6,3] [12] [] t199038 = true := by
  decide +kernel
def t199037 : CertTree := (.conflictDup 4 6 6 8)
theorem t199037_ok : checkTreeNode 11 72 13 [4,1,0,2,8,11,12,7,6,3] [] [] t199037 = true := by
  decide +kernel
def t199036 : CertTree := (.conflictDup 1 3 7 9)
theorem t199036_ok : checkTreeNode 11 72 13 [4,1,12,2,8,11,0,7,6,3] [] [] t199036 = true := by
  decide +kernel
def t199035 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t199035_ok : checkTreeNode 11 72 13 [4,1,0,2,8,11,0,7,6,3] [12] [] t199035 = true := by
  decide +kernel
def t199034 : CertTree := (.conflictDup 4 6 7 10)
theorem t199034_ok : checkTreeNode 11 72 13 [4,1,0,2,8,12,7,11,6,3] [] [] t199034 = true := by
  decide +kernel
def t199033 : CertTree := (.conflictDup 0 3 7 9)
theorem t199033_ok : checkTreeNode 11 72 13 [4,1,12,2,8,0,7,11,6,3] [] [] t199033 = true := by
  decide +kernel
def t199032 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t199032_ok : checkTreeNode 11 72 13 [4,1,0,2,8,0,7,11,6,3] [12] [] t199032 = true := by
  decide +kernel
def t199031 : CertTree := (.conflictDup 3 6 7 10)
theorem t199031_ok : checkTreeNode 11 72 13 [4,1,0,2,8,11,7,12,6,3] [] [] t199031 = true := by
  decide +kernel
def t199030 : CertTree := (.conflictDup 0 4 4 6)
theorem t199030_ok : checkTreeNode 11 72 13 [4,1,12,2,8,11,7,0,6,3] [] [] t199030 = true := by
  decide +kernel
def t199029 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t199029_ok : checkTreeNode 11 72 13 [4,1,0,2,8,11,7,0,6,3] [12] [] t199029 = true := by
  decide +kernel
def t199028 : CertTree := (.conflictDup 5 7 7 9)
theorem t199028_ok : checkTreeNode 11 72 13 [4,1,0,2,8,7,11,12,6,3] [] [] t199028 = true := by
  decide +kernel
def t199027 : CertTree := (.conflictDup 1 4 4 6)
theorem t199027_ok : checkTreeNode 11 72 13 [4,1,12,2,8,7,11,0,6,3] [] [] t199027 = true := by
  decide +kernel
def t199026 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t199026_ok : checkTreeNode 11 72 13 [4,1,0,2,8,7,11,0,6,3] [12] [] t199026 = true := by
  decide +kernel
def t199025 : CertTree := (.conflictDup 4 6 6 9)
theorem t199025_ok : checkTreeNode 11 72 13 [4,1,0,2,9,12,8,6,7,3] [] [] t199025 = true := by
  decide +kernel
def t199024 : CertTree := (.conflictDup 1 3 7 9)
theorem t199024_ok : checkTreeNode 11 72 13 [4,1,12,2,9,0,8,6,7,3] [] [] t199024 = true := by
  decide +kernel
def t199023 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199023_ok : checkTreeNode 11 72 13 [4,1,0,2,9,0,8,6,7,3] [12] [] t199023 = true := by
  decide +kernel
def t199022 : CertTree := (.advance 7 9 t215737)
theorem t199022_ok : checkTreeNode 11 72 13 [4,1,0,2,9,8,12,6,7,3] [] [] t199022 = true := by
  dsimp only [t199022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215737_ok]
  decide +kernel
def t199021 : CertTree := (.conflictDup 1 3 7 9)
theorem t199021_ok : checkTreeNode 11 72 13 [4,1,12,2,9,8,0,6,7,3] [] [] t199021 = true := by
  decide +kernel
def t199020 : CertTree := (.dual 10002 [(370,p 0xa92730839441c834618830c2),(618,p 0xa90730739439c82c518828c2),(987,p 0x39ce)] [])
theorem t199020_ok : checkTreeNode 11 72 13 [4,1,0,2,9,8,0,6,7,3] [12] [] t199020 = true := by
  decide +kernel
def t199019 : CertTree := (.branch false t215735 [(2,t215736)])
theorem t199019_ok : checkTreeNode 11 72 13 [4,1,0,2,7,12,10,6,8,3] [] [] t199019 = true := by
  dsimp only [t199019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215735_ok,t215736_ok]
  decide +kernel
def t199018 : CertTree := (.conflictDup 0 3 7 10)
theorem t199018_ok : checkTreeNode 11 72 13 [4,1,12,2,7,0,10,6,8,3] [] [] t199018 = true := by
  decide +kernel
def t199017 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t199017_ok : checkTreeNode 11 72 13 [4,1,0,2,7,0,10,6,8,3] [12] [] t199017 = true := by
  decide +kernel
def t171826 : CertTree := (.conflictDup 3 6 6 8)
theorem t171826_ok : checkTreeNode 11 72 12 [3,1,0,11,2,6,10,9,5,7] [] [] t171826 = true := by
  decide +kernel
def t171825 : CertTree := (.conflictDup 1 3 8 10)
theorem t171825_ok : checkTreeNode 11 72 12 [3,1,11,0,2,6,10,9,5,7] [] [] t171825 = true := by
  decide +kernel
def t171824 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t171824_ok : checkTreeNode 11 72 12 [3,1,0,0,2,6,10,9,5,7] [11] [] t171824 = true := by
  decide +kernel
def t171823 : CertTree := (.advance 8 10 t199116)
theorem t171823_ok : checkTreeNode 11 72 12 [3,1,0,9,2,6,0,10,5,7] [] [] t171823 = true := by
  dsimp only [t171823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199116_ok]
  decide +kernel
def t171822 : CertTree := (.conflictDup 5 7 7 10)
theorem t171822_ok : checkTreeNode 11 72 12 [3,1,0,6,2,11,10,9,5,7] [] [] t171822 = true := by
  decide +kernel
def t171821 : CertTree := (.conflictDup 1 3 8 10)
theorem t171821_ok : checkTreeNode 11 72 12 [3,1,11,6,2,0,10,9,5,7] [] [] t171821 = true := by
  decide +kernel
def t171820 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171820_ok : checkTreeNode 11 72 12 [3,1,0,6,2,0,10,9,5,7] [11] [] t171820 = true := by
  decide +kernel
def t171819 : CertTree := (.conflictDup 4 7 7 10)
theorem t171819_ok : checkTreeNode 11 72 12 [3,1,0,6,2,11,9,10,5,7] [] [] t171819 = true := by
  decide +kernel
def t171818 : CertTree := (.conflictDup 1 3 8 10)
theorem t171818_ok : checkTreeNode 11 72 12 [3,1,11,6,2,0,9,10,5,7] [] [] t171818 = true := by
  decide +kernel
def t171817 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171817_ok : checkTreeNode 11 72 12 [3,1,0,6,2,0,9,10,5,7] [11] [] t171817 = true := by
  decide +kernel
def t171680 : CertTree := (.conflictDup 3 5 7 9)
theorem t171680_ok : checkTreeNode 11 72 12 [4,1,0,2,11,10,8,7,6,3] [] [] t171680 = true := by
  decide +kernel
def t171679 : CertTree := (.conflictDup 0 3 7 10)
theorem t171679_ok : checkTreeNode 11 72 12 [4,1,11,2,0,10,8,7,6,3] [] [] t171679 = true := by
  decide +kernel
def t171678 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171678_ok : checkTreeNode 11 72 12 [4,1,0,2,0,10,8,7,6,3] [11] [] t171678 = true := by
  decide +kernel
def t171677 : CertTree := (.conflictDup 4 6 6 9)
theorem t171677_ok : checkTreeNode 11 72 12 [4,1,0,2,10,11,8,7,6,3] [] [] t171677 = true := by
  decide +kernel
def t171676 : CertTree := (.conflictDup 0 3 7 10)
theorem t171676_ok : checkTreeNode 11 72 12 [4,1,11,2,10,0,8,7,6,3] [] [] t171676 = true := by
  decide +kernel
def t171675 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171675_ok : checkTreeNode 11 72 12 [4,1,0,2,10,0,8,7,6,3] [11] [] t171675 = true := by
  decide +kernel
def t171674 : CertTree := (.conflictDup 3 5 7 9)
theorem t171674_ok : checkTreeNode 11 72 12 [4,1,0,2,11,8,10,7,6,3] [] [] t171674 = true := by
  decide +kernel
def t171673 : CertTree := (.conflictDup 0 3 7 10)
theorem t171673_ok : checkTreeNode 11 72 12 [4,1,11,2,0,8,10,7,6,3] [] [] t171673 = true := by
  decide +kernel
def t171672 : CertTree := (.dual 6 [(1,p 0x1a294824418820c2)] [])
theorem t171672_ok : checkTreeNode 11 72 12 [4,1,0,2,0,8,10,7,6,3] [11] [] t171672 = true := by
  decide +kernel
def t171671 : CertTree := (.conflictDup 4 6 6 8)
theorem t171671_ok : checkTreeNode 11 72 12 [4,1,0,2,10,8,11,7,6,3] [] [] t171671 = true := by
  decide +kernel
def t171670 : CertTree := (.conflictDup 0 3 7 10)
theorem t171670_ok : checkTreeNode 11 72 12 [4,1,11,2,10,8,0,7,6,3] [] [] t171670 = true := by
  decide +kernel
def t171669 : CertTree := (.dual 6 [(1,p 0x2239cc24418820c2)] [])
theorem t171669_ok : checkTreeNode 11 72 12 [4,1,0,2,10,8,0,7,6,3] [11] [] t171669 = true := by
  decide +kernel
def t171668 : CertTree := (.branch false t199038 [(2,t199039),(5,t199040)])
theorem t171668_ok : checkTreeNode 11 72 12 [4,1,0,2,8,0,11,7,6,3] [] [] t171668 = true := by
  dsimp only [t171668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199038_ok,t199039_ok,t199040_ok]
  decide +kernel
def t171667 : CertTree := (.branch false t199035 [(2,t199036),(6,t199037)])
theorem t171667_ok : checkTreeNode 11 72 12 [4,1,0,2,8,11,0,7,6,3] [] [] t171667 = true := by
  dsimp only [t171667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199035_ok,t199036_ok,t199037_ok]
  decide +kernel
def t171666 : CertTree := (.conflictDup 0 3 7 10)
theorem t171666_ok : checkTreeNode 11 72 12 [4,1,11,2,8,0,0,7,6,3] [] [] t171666 = true := by
  decide +kernel
def t171665 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t171665_ok : checkTreeNode 11 72 12 [4,1,0,2,8,0,0,7,6,3] [11] [] t171665 = true := by
  decide +kernel
def t171664 : CertTree := (.conflictDup 4 6 6 9)
theorem t171664_ok : checkTreeNode 11 72 12 [4,1,0,2,10,11,7,8,6,3] [] [] t171664 = true := by
  decide +kernel
def t171663 : CertTree := (.conflictDup 1 4 7 9)
theorem t171663_ok : checkTreeNode 11 72 12 [4,1,11,2,10,0,7,8,6,3] [] [] t171663 = true := by
  decide +kernel
def t171662 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171662_ok : checkTreeNode 11 72 12 [4,1,0,2,10,0,7,8,6,3] [11] [] t171662 = true := by
  decide +kernel
def t171661 : CertTree := (.conflictDup 4 6 7 10)
theorem t171661_ok : checkTreeNode 11 72 12 [4,1,0,2,11,8,7,10,6,3] [] [] t171661 = true := by
  decide +kernel
def t171660 : CertTree := (.conflictDup 0 3 7 9)
theorem t171660_ok : checkTreeNode 11 72 12 [4,1,11,2,0,8,7,10,6,3] [] [] t171660 = true := by
  decide +kernel
def t171659 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t171659_ok : checkTreeNode 11 72 12 [4,1,0,2,0,8,7,10,6,3] [11] [] t171659 = true := by
  decide +kernel
def t171658 : CertTree := (.conflictDup 3 6 7 10)
theorem t171658_ok : checkTreeNode 11 72 12 [4,1,0,2,10,8,7,11,6,3] [] [] t171658 = true := by
  decide +kernel
def t171657 : CertTree := (.conflictDup 0 4 4 6)
theorem t171657_ok : checkTreeNode 11 72 12 [4,1,11,2,10,8,7,0,6,3] [] [] t171657 = true := by
  decide +kernel
def t171656 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t171656_ok : checkTreeNode 11 72 12 [4,1,0,2,10,8,7,0,6,3] [11] [] t171656 = true := by
  decide +kernel
def t171655 : CertTree := (.branch false t199032 [(2,t199033),(5,t199034)])
theorem t171655_ok : checkTreeNode 11 72 12 [4,1,0,2,8,0,7,11,6,3] [] [] t171655 = true := by
  dsimp only [t171655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199032_ok,t199033_ok,t199034_ok]
  decide +kernel
def t171654 : CertTree := (.branch false t199029 [(2,t199030),(7,t199031)])
theorem t171654_ok : checkTreeNode 11 72 12 [4,1,0,2,8,11,7,0,6,3] [] [] t171654 = true := by
  dsimp only [t171654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199029_ok,t199030_ok,t199031_ok]
  decide +kernel
def t171653 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t171653_ok : checkTreeNode 11 72 12 [4,1,11,2,8,0,7,0,6,3] [] [] t171653 = true := by
  decide +kernel
def t171652 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t171652_ok : checkTreeNode 11 72 12 [4,1,0,2,8,0,7,0,6,3] [11] [] t171652 = true := by
  decide +kernel
def t171651 : CertTree := (.conflictDup 4 6 6 8)
theorem t171651_ok : checkTreeNode 11 72 12 [4,1,0,2,11,7,8,10,6,3] [] [] t171651 = true := by
  decide +kernel
def t171650 : CertTree := (.conflictDup 0 3 7 9)
theorem t171650_ok : checkTreeNode 11 72 12 [4,1,11,2,0,7,8,10,6,3] [] [] t171650 = true := by
  decide +kernel
def t171649 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t171649_ok : checkTreeNode 11 72 12 [4,1,0,2,0,7,8,10,6,3] [11] [] t171649 = true := by
  decide +kernel
def t171648 : CertTree := (.conflictDup 4 6 7 9)
theorem t171648_ok : checkTreeNode 11 72 12 [4,1,0,2,10,7,8,11,6,3] [] [] t171648 = true := by
  decide +kernel
def t171647 : CertTree := (.conflictDup 1 3 3 5)
theorem t171647_ok : checkTreeNode 11 72 12 [4,1,11,2,10,7,8,0,6,3] [] [] t171647 = true := by
  decide +kernel
def t171646 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t171646_ok : checkTreeNode 11 72 12 [4,1,0,2,10,7,8,0,6,3] [11] [] t171646 = true := by
  decide +kernel
def t171645 : CertTree := (.conflictDup 3 6 7 9)
theorem t171645_ok : checkTreeNode 11 72 12 [4,1,0,2,8,7,0,11,6,3] [] [] t171645 = true := by
  decide +kernel
def t171644 : CertTree := (.branch false t199026 [(2,t199027),(7,t199028)])
theorem t171644_ok : checkTreeNode 11 72 12 [4,1,0,2,8,7,11,0,6,3] [] [] t171644 = true := by
  dsimp only [t171644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199026_ok,t199027_ok,t199028_ok]
  decide +kernel
def t171643 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t171643_ok : checkTreeNode 11 72 12 [4,1,11,2,8,7,0,0,6,3] [] [] t171643 = true := by
  decide +kernel
def t171642 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t171642_ok : checkTreeNode 11 72 12 [4,1,0,2,8,7,0,0,6,3] [11] [] t171642 = true := by
  decide +kernel
def t171641 : CertTree := (.conflictDup 3 5 7 9)
theorem t171641_ok : checkTreeNode 11 72 12 [4,1,0,2,11,9,8,6,7,3] [] [] t171641 = true := by
  decide +kernel
def t171640 : CertTree := (.conflictDup 0 3 7 10)
theorem t171640_ok : checkTreeNode 11 72 12 [4,1,11,2,0,9,8,6,7,3] [] [] t171640 = true := by
  decide +kernel
def t171639 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171639_ok : checkTreeNode 11 72 12 [4,1,0,2,0,9,8,6,7,3] [11] [] t171639 = true := by
  decide +kernel
def t171638 : CertTree := (.branch false t199023 [(2,t199024),(5,t199025)])
theorem t171638_ok : checkTreeNode 11 72 12 [4,1,0,2,9,0,8,6,7,3] [] [] t171638 = true := by
  dsimp only [t171638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199023_ok,t199024_ok,t199025_ok]
  decide +kernel
def t171637 : CertTree := (.conflictDup 3 5 7 9)
theorem t171637_ok : checkTreeNode 11 72 12 [4,1,0,2,11,8,9,6,7,3] [] [] t171637 = true := by
  decide +kernel
def t171636 : CertTree := (.conflictDup 0 3 7 10)
theorem t171636_ok : checkTreeNode 11 72 12 [4,1,11,2,0,8,9,6,7,3] [] [] t171636 = true := by
  decide +kernel
def t171635 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171635_ok : checkTreeNode 11 72 12 [4,1,0,2,0,8,9,6,7,3] [11] [] t171635 = true := by
  decide +kernel
def t171634 : CertTree := (.branch false t199020 [(2,t199021),(6,t199022)])
theorem t171634_ok : checkTreeNode 11 72 12 [4,1,0,2,9,8,0,6,7,3] [] [] t171634 = true := by
  dsimp only [t171634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199020_ok,t199021_ok,t199022_ok]
  decide +kernel
def t171633 : CertTree := (.conflictDup 5 7 7 10)
theorem t171633_ok : checkTreeNode 11 72 12 [4,1,0,2,8,11,7,6,9,3] [] [] t171633 = true := by
  decide +kernel
def t171632 : CertTree := (.conflictDup 1 3 8 10)
theorem t171632_ok : checkTreeNode 11 72 12 [4,1,11,2,8,0,7,6,9,3] [] [] t171632 = true := by
  decide +kernel
def t171631 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171631_ok : checkTreeNode 11 72 12 [4,1,0,2,8,0,7,6,9,3] [11] [] t171631 = true := by
  decide +kernel
def t171630 : CertTree := (.conflictDup 4 6 7 9)
theorem t171630_ok : checkTreeNode 11 72 12 [4,1,0,2,8,9,7,6,11,3] [] [] t171630 = true := by
  decide +kernel
def t171629 : CertTree := (.conflictDup 2 4 6 8)
theorem t171629_ok : checkTreeNode 11 72 12 [4,1,11,2,8,9,7,6,0,3] [] [] t171629 = true := by
  decide +kernel
def t171628 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t171628_ok : checkTreeNode 11 72 12 [4,1,0,2,8,9,7,6,0,3] [11] [] t171628 = true := by
  decide +kernel
def t171627 : CertTree := (.branch false t199017 [(2,t199018),(5,t199019)])
theorem t171627_ok : checkTreeNode 11 72 12 [4,1,0,2,7,0,10,6,8,3] [] [] t171627 = true := by
  dsimp only [t171627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199017_ok,t199018_ok,t199019_ok]
  decide +kernel
def t171626 : CertTree := (.conflictDup 5 7 7 10)
theorem t171626_ok : checkTreeNode 11 72 12 [4,1,0,2,7,11,8,6,10,3] [] [] t171626 = true := by
  decide +kernel
def t171625 : CertTree := (.conflictDup 2 4 8 10)
theorem t171625_ok : checkTreeNode 11 72 12 [4,1,11,2,7,0,8,6,10,3] [] [] t171625 = true := by
  decide +kernel
def t171624 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171624_ok : checkTreeNode 11 72 12 [4,1,0,2,7,0,8,6,10,3] [11] [] t171624 = true := by
  decide +kernel
def t171623 : CertTree := (.conflictDup 6 8 8 10)
theorem t171623_ok : checkTreeNode 11 72 12 [4,1,0,2,7,10,8,6,11,3] [] [] t171623 = true := by
  decide +kernel
def t171622 : CertTree := (.conflictDup 1 4 6 8)
theorem t171622_ok : checkTreeNode 11 72 12 [4,1,11,2,7,10,8,6,0,3] [] [] t171622 = true := by
  decide +kernel
def t171621 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t171621_ok : checkTreeNode 11 72 12 [4,1,0,2,7,10,8,6,0,3] [11] [] t171621 = true := by
  decide +kernel
def t171620 : CertTree := (.conflictDup 5 7 7 10)
theorem t171620_ok : checkTreeNode 11 72 12 [4,1,0,2,7,8,11,6,10,3] [] [] t171620 = true := by
  decide +kernel
def t171619 : CertTree := (.conflictDup 2 4 8 10)
theorem t171619_ok : checkTreeNode 11 72 12 [4,1,11,2,7,8,0,6,10,3] [] [] t171619 = true := by
  decide +kernel
def t171618 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171618_ok : checkTreeNode 11 72 12 [4,1,0,2,7,8,0,6,10,3] [11] [] t171618 = true := by
  decide +kernel
def t171617 : CertTree := (.conflictDup 3 6 7 9)
theorem t171617_ok : checkTreeNode 11 72 12 [4,1,0,2,7,8,10,6,11,3] [] [] t171617 = true := by
  decide +kernel
def t171616 : CertTree := (.conflictDup 0 3 6 8)
theorem t171616_ok : checkTreeNode 11 72 12 [4,1,11,2,7,8,10,6,0,3] [] [] t171616 = true := by
  decide +kernel
def t171615 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t171615_ok : checkTreeNode 11 72 12 [4,1,0,2,7,8,10,6,0,3] [11] [] t171615 = true := by
  decide +kernel
def t136440 : CertTree := (.branch false t171824 [(2,t171825),(3,t171826)])
theorem t136440_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,10,9,5,7] [] [] t136440 = true := by
  dsimp only [t136440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171824_ok,t171825_ok,t171826_ok]
  decide +kernel
def t136439 : CertTree := (.conflictDup 3 5 8 10)
theorem t136439_ok : checkTreeNode 11 72 11 [3,1,0,10,2,6,0,9,5,7] [] [] t136439 = true := by
  decide +kernel
def t136438 : CertTree := (.conflictDup 0 3 7 9)
theorem t136438_ok : checkTreeNode 11 72 11 [3,1,10,0,2,6,0,9,5,7] [] [] t136438 = true := by
  decide +kernel
def t136437 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136437_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,0,9,5,7] [10] [] t136437 = true := by
  decide +kernel
def t136436 : CertTree := (.conflictDup 5 7 7 9)
theorem t136436_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,9,10,5,7] [] [] t136436 = true := by
  decide +kernel
def t136435 : CertTree := (.conflictDup 3 5 8 10)
theorem t136435_ok : checkTreeNode 11 72 11 [3,1,0,10,2,6,9,0,5,7] [] [] t136435 = true := by
  decide +kernel
def t136434 : CertTree := (.dual 10001 [(1667,p 0x54841c2908),(3333,p 0x84202908)] [])
theorem t136434_ok : checkTreeNode 11 72 11 [3,1,10,0,2,6,9,0,5,7] [] [] t136434 = true := by
  decide +kernel
def t136433 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t136433_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,9,0,5,7] [10] [] t136433 = true := by
  decide +kernel
def t136432 : CertTree := (.advance 3 5 t171823)
theorem t136432_ok : checkTreeNode 11 72 11 [3,1,0,9,2,6,0,10,5,7] [] [] t136432 = true := by
  dsimp only [t136432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171823_ok]
  decide +kernel
def t136431 : CertTree := (.dual 9997 [(833,p 0xa9483894184a0a34618830c2),(1667,p 0x4210)] [])
theorem t136431_ok : checkTreeNode 11 72 11 [3,1,0,9,2,6,10,0,5,7] [] [] t136431 = true := by
  decide +kernel
def t136430 : CertTree := (.conflictDup 1 3 3 5)
theorem t136430_ok : checkTreeNode 11 72 11 [3,1,10,9,2,6,0,0,5,7] [] [] t136430 = true := by
  decide +kernel
def t136429 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t136429_ok : checkTreeNode 11 72 11 [3,1,0,9,2,6,0,0,5,7] [10] [] t136429 = true := by
  decide +kernel
def t136428 : CertTree := (.branch false t171820 [(2,t171821),(5,t171822)])
theorem t136428_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,10,9,5,7] [] [] t136428 = true := by
  dsimp only [t136428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171820_ok,t171821_ok,t171822_ok]
  decide +kernel
def t136427 : CertTree := (.conflictDup 4 6 8 10)
theorem t136427_ok : checkTreeNode 11 72 11 [3,1,0,6,2,10,0,9,5,7] [] [] t136427 = true := by
  decide +kernel
def t136426 : CertTree := (.conflictDup 0 3 7 9)
theorem t136426_ok : checkTreeNode 11 72 11 [3,1,10,6,2,0,0,9,5,7] [] [] t136426 = true := by
  decide +kernel
def t136425 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136425_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,0,9,5,7] [10] [] t136425 = true := by
  decide +kernel
def t136424 : CertTree := (.branch false t171817 [(2,t171818),(5,t171819)])
theorem t136424_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,9,10,5,7] [] [] t136424 = true := by
  dsimp only [t136424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171817_ok,t171818_ok,t171819_ok]
  decide +kernel
def t136423 : CertTree := (.conflictDup 4 6 8 10)
theorem t136423_ok : checkTreeNode 11 72 11 [3,1,0,6,2,10,9,0,5,7] [] [] t136423 = true := by
  decide +kernel
def t136422 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t136422_ok : checkTreeNode 11 72 11 [3,1,10,6,2,0,9,0,5,7] [] [] t136422 = true := by
  decide +kernel
def t136421 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136421_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,9,0,5,7] [10] [] t136421 = true := by
  decide +kernel
def t136227 : CertTree := (.branch false t171678 [(2,t171679),(4,t171680)])
theorem t136227_ok : checkTreeNode 11 72 11 [4,1,0,2,0,10,8,7,6,3] [] [] t136227 = true := by
  dsimp only [t136227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171678_ok,t171679_ok,t171680_ok]
  decide +kernel
def t136226 : CertTree := (.branch false t171675 [(2,t171676),(5,t171677)])
theorem t136226_ok : checkTreeNode 11 72 11 [4,1,0,2,10,0,8,7,6,3] [] [] t136226 = true := by
  dsimp only [t136226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171675_ok,t171676_ok,t171677_ok]
  decide +kernel
def t136225 : CertTree := (.conflictDup 1 4 7 9)
theorem t136225_ok : checkTreeNode 11 72 11 [4,1,10,2,0,0,8,7,6,3] [] [] t136225 = true := by
  decide +kernel
def t136224 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t136224_ok : checkTreeNode 11 72 11 [4,1,0,2,0,0,8,7,6,3] [10] [] t136224 = true := by
  decide +kernel
def t136223 : CertTree := (.branch false t171672 [(2,t171673),(4,t171674)])
theorem t136223_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,10,7,6,3] [] [] t136223 = true := by
  dsimp only [t136223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171672_ok,t171673_ok,t171674_ok]
  decide +kernel
def t136222 : CertTree := (.branch false t171669 [(2,t171670),(6,t171671)])
theorem t136222_ok : checkTreeNode 11 72 11 [4,1,0,2,10,8,0,7,6,3] [] [] t136222 = true := by
  dsimp only [t136222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171669_ok,t171670_ok,t171671_ok]
  decide +kernel
def t136221 : CertTree := (.conflictDup 1 4 7 9)
theorem t136221_ok : checkTreeNode 11 72 11 [4,1,10,2,0,8,0,7,6,3] [] [] t136221 = true := by
  decide +kernel
def t136220 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t136220_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,0,7,6,3] [10] [] t136220 = true := by
  decide +kernel
def t136219 : CertTree := (.branch false t171665 [(2,t171666),(5,t171667),(6,t171668)])
theorem t136219_ok : checkTreeNode 11 72 11 [4,1,0,2,8,0,0,7,6,3] [] [] t136219 = true := by
  dsimp only [t136219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171665_ok,t171666_ok,t171667_ok,t171668_ok]
  decide +kernel
def t136218 : CertTree := (.conflictDup 5 7 7 10)
theorem t136218_ok : checkTreeNode 11 72 11 [4,1,0,2,0,10,7,8,6,3] [] [] t136218 = true := by
  decide +kernel
def t136217 : CertTree := (.branch false t171662 [(2,t171663),(5,t171664)])
theorem t136217_ok : checkTreeNode 11 72 11 [4,1,0,2,10,0,7,8,6,3] [] [] t136217 = true := by
  dsimp only [t136217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171662_ok,t171663_ok,t171664_ok]
  decide +kernel
def t136216 : CertTree := (.conflictDup 0 4 7 10)
theorem t136216_ok : checkTreeNode 11 72 11 [4,1,10,2,0,0,7,8,6,3] [] [] t136216 = true := by
  decide +kernel
def t136215 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t136215_ok : checkTreeNode 11 72 11 [4,1,0,2,0,0,7,8,6,3] [10] [] t136215 = true := by
  decide +kernel
def t136214 : CertTree := (.branch false t171659 [(2,t171660),(4,t171661)])
theorem t136214_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,7,10,6,3] [] [] t136214 = true := by
  dsimp only [t136214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171659_ok,t171660_ok,t171661_ok]
  decide +kernel
def t136213 : CertTree := (.branch false t171656 [(2,t171657),(7,t171658)])
theorem t136213_ok : checkTreeNode 11 72 11 [4,1,0,2,10,8,7,0,6,3] [] [] t136213 = true := by
  dsimp only [t136213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171656_ok,t171657_ok,t171658_ok]
  decide +kernel
def t136212 : CertTree := (.conflictDup 0 3 5 7)
theorem t136212_ok : checkTreeNode 11 72 11 [4,1,10,2,0,8,7,0,6,3] [] [] t136212 = true := by
  decide +kernel
def t136211 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t136211_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,7,0,6,3] [10] [] t136211 = true := by
  decide +kernel
def t136210 : CertTree := (.branch false t171652 [(2,t171653),(5,t171654),(7,t171655)])
theorem t136210_ok : checkTreeNode 11 72 11 [4,1,0,2,8,0,7,0,6,3] [] [] t136210 = true := by
  dsimp only [t136210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171652_ok,t171653_ok,t171654_ok,t171655_ok]
  decide +kernel
def t136209 : CertTree := (.conflictDup 5 7 7 10)
theorem t136209_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,10,8,6,3] [] [] t136209 = true := by
  decide +kernel
def t136208 : CertTree := (.conflictDup 4 6 7 10)
theorem t136208_ok : checkTreeNode 11 72 11 [4,1,0,2,10,7,0,8,6,3] [] [] t136208 = true := by
  decide +kernel
def t136207 : CertTree := (.conflictDup 0 4 7 10)
theorem t136207_ok : checkTreeNode 11 72 11 [4,1,10,2,0,7,0,8,6,3] [] [] t136207 = true := by
  decide +kernel
def t136206 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t136206_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,0,8,6,3] [10] [] t136206 = true := by
  decide +kernel
def t136205 : CertTree := (.branch false t171649 [(2,t171650),(4,t171651)])
theorem t136205_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,8,10,6,3] [] [] t136205 = true := by
  dsimp only [t136205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171649_ok,t171650_ok,t171651_ok]
  decide +kernel
def t136204 : CertTree := (.branch false t171646 [(2,t171647),(7,t171648)])
theorem t136204_ok : checkTreeNode 11 72 11 [4,1,0,2,10,7,8,0,6,3] [] [] t136204 = true := by
  dsimp only [t136204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171646_ok,t171647_ok,t171648_ok]
  decide +kernel
def t136203 : CertTree := (.conflictDup 0 3 5 7)
theorem t136203_ok : checkTreeNode 11 72 11 [4,1,10,2,0,7,8,0,6,3] [] [] t136203 = true := by
  decide +kernel
def t136202 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t136202_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,8,0,6,3] [10] [] t136202 = true := by
  decide +kernel
def t136201 : CertTree := (.branch false t171642 [(2,t171643),(6,t171644),(7,t171645)])
theorem t136201_ok : checkTreeNode 11 72 11 [4,1,0,2,8,7,0,0,6,3] [] [] t136201 = true := by
  dsimp only [t136201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171642_ok,t171643_ok,t171644_ok,t171645_ok]
  decide +kernel
def t136200 : CertTree := (.branch false t171639 [(2,t171640),(4,t171641)])
theorem t136200_ok : checkTreeNode 11 72 11 [4,1,0,2,0,9,8,6,7,3] [] [] t136200 = true := by
  dsimp only [t136200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171639_ok,t171640_ok,t171641_ok]
  decide +kernel
def t136199 : CertTree := (.advance 3 5 t171638)
theorem t136199_ok : checkTreeNode 11 72 11 [4,1,0,2,9,0,8,6,7,3] [] [] t136199 = true := by
  dsimp only [t136199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171638_ok]
  decide +kernel
def t136198 : CertTree := (.branch false t171635 [(2,t171636),(4,t171637)])
theorem t136198_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,9,6,7,3] [] [] t136198 = true := by
  dsimp only [t136198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171635_ok,t171636_ok,t171637_ok]
  decide +kernel
def t136197 : CertTree := (.advance 3 5 t171634)
theorem t136197_ok : checkTreeNode 11 72 11 [4,1,0,2,9,8,0,6,7,3] [] [] t136197 = true := by
  dsimp only [t136197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171634_ok]
  decide +kernel
def t136196 : CertTree := (.conflictDup 3 6 6 9)
theorem t136196_ok : checkTreeNode 11 72 11 [4,1,0,2,10,9,7,6,8,3] [] [] t136196 = true := by
  decide +kernel
def t136195 : CertTree := (.conflictDup 1 3 8 10)
theorem t136195_ok : checkTreeNode 11 72 11 [4,1,10,2,0,9,7,6,8,3] [] [] t136195 = true := by
  decide +kernel
def t136194 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136194_ok : checkTreeNode 11 72 11 [4,1,0,2,0,9,7,6,8,3] [10] [] t136194 = true := by
  decide +kernel
def t136193 : CertTree := (.conflictDup 6 8 8 10)
theorem t136193_ok : checkTreeNode 11 72 11 [4,1,0,2,9,8,7,6,10,3] [] [] t136193 = true := by
  decide +kernel
def t136192 : CertTree := (.conflictDup 1 4 6 8)
theorem t136192_ok : checkTreeNode 11 72 11 [4,1,10,2,9,8,7,6,0,3] [] [] t136192 = true := by
  decide +kernel
def t136191 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t136191_ok : checkTreeNode 11 72 11 [4,1,0,2,9,8,7,6,0,3] [10] [] t136191 = true := by
  decide +kernel
def t136190 : CertTree := (.branch false t171631 [(2,t171632),(5,t171633)])
theorem t136190_ok : checkTreeNode 11 72 11 [4,1,0,2,8,0,7,6,9,3] [] [] t136190 = true := by
  dsimp only [t136190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171631_ok,t171632_ok,t171633_ok]
  decide +kernel
def t136189 : CertTree := (.branch false t171628 [(2,t171629),(8,t171630)])
theorem t136189_ok : checkTreeNode 11 72 11 [4,1,0,2,8,9,7,6,0,3] [] [] t136189 = true := by
  dsimp only [t136189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171628_ok,t171629_ok,t171630_ok]
  decide +kernel
def t136188 : CertTree := (.conflictDup 4 6 7 10)
theorem t136188_ok : checkTreeNode 11 72 11 [4,1,0,2,10,7,9,6,8,3] [] [] t136188 = true := by
  decide +kernel
def t136187 : CertTree := (.conflictDup 1 3 8 10)
theorem t136187_ok : checkTreeNode 11 72 11 [4,1,10,2,0,7,9,6,8,3] [] [] t136187 = true := by
  decide +kernel
def t136186 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t136186_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,9,6,8,3] [10] [] t136186 = true := by
  decide +kernel
def t136185 : CertTree := (.conflictDup 4 6 7 9)
theorem t136185_ok : checkTreeNode 11 72 11 [4,1,0,2,9,7,8,6,10,3] [] [] t136185 = true := by
  decide +kernel
def t136184 : CertTree := (.conflictDup 2 5 5 8)
theorem t136184_ok : checkTreeNode 11 72 11 [4,1,10,2,9,7,8,6,0,3] [] [] t136184 = true := by
  decide +kernel
def t136183 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t136183_ok : checkTreeNode 11 72 11 [4,1,0,2,9,7,8,6,0,3] [10] [] t136183 = true := by
  decide +kernel
def t136182 : CertTree := (.advance 8 10 t171627)
theorem t136182_ok : checkTreeNode 11 72 11 [4,1,0,2,7,0,10,6,8,3] [] [] t136182 = true := by
  dsimp only [t136182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171627_ok]
  decide +kernel
def t136181 : CertTree := (.conflictDup 4 6 7 10)
theorem t136181_ok : checkTreeNode 11 72 11 [4,1,0,2,7,10,0,6,8,3] [] [] t136181 = true := by
  decide +kernel
def t136180 : CertTree := (.conflictDup 1 3 8 10)
theorem t136180_ok : checkTreeNode 11 72 11 [4,1,10,2,7,0,0,6,8,3] [] [] t136180 = true := by
  decide +kernel
def t136179 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136179_ok : checkTreeNode 11 72 11 [4,1,0,2,7,0,0,6,8,3] [10] [] t136179 = true := by
  decide +kernel
def t136178 : CertTree := (.branch false t171624 [(2,t171625),(5,t171626)])
theorem t136178_ok : checkTreeNode 11 72 11 [4,1,0,2,7,0,8,6,10,3] [] [] t136178 = true := by
  dsimp only [t136178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171624_ok,t171625_ok,t171626_ok]
  decide +kernel
def t136177 : CertTree := (.branch false t171621 [(2,t171622),(8,t171623)])
theorem t136177_ok : checkTreeNode 11 72 11 [4,1,0,2,7,10,8,6,0,3] [] [] t136177 = true := by
  dsimp only [t136177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171621_ok,t171622_ok,t171623_ok]
  decide +kernel
def t136176 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136176_ok : checkTreeNode 11 72 11 [4,1,10,2,7,0,8,6,0,3] [] [] t136176 = true := by
  decide +kernel
def t136175 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136175_ok : checkTreeNode 11 72 11 [4,1,0,2,7,0,8,6,0,3] [10] [] t136175 = true := by
  decide +kernel
def t136174 : CertTree := (.branch false t171618 [(2,t171619),(6,t171620)])
theorem t136174_ok : checkTreeNode 11 72 11 [4,1,0,2,7,8,0,6,10,3] [] [] t136174 = true := by
  dsimp only [t136174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171618_ok,t171619_ok,t171620_ok]
  decide +kernel
def t136173 : CertTree := (.branch false t171615 [(2,t171616),(8,t171617)])
theorem t136173_ok : checkTreeNode 11 72 11 [4,1,0,2,7,8,10,6,0,3] [] [] t136173 = true := by
  dsimp only [t136173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171615_ok,t171616_ok,t171617_ok]
  decide +kernel
def t136172 : CertTree := (.conflictDup 0 3 4 6)
theorem t136172_ok : checkTreeNode 11 72 11 [4,1,10,2,7,8,0,6,0,3] [] [] t136172 = true := by
  decide +kernel
def t136171 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t136171_ok : checkTreeNode 11 72 11 [4,1,0,2,7,8,0,6,0,3] [10] [] t136171 = true := by
  decide +kernel
def t97583 : CertTree := (.branch false t136437 [(2,t136438),(3,t136439),(6,t136440)])
theorem t97583_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,0,9,5,7] [] [] t97583 = true := by
  dsimp only [t97583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136437_ok,t136438_ok,t136439_ok,t136440_ok]
  decide +kernel
def t97582 : CertTree := (.branch false t136433 [(2,t136434),(3,t136435),(7,t136436)])
theorem t97582_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,9,0,5,7] [] [] t97582 = true := by
  dsimp only [t97582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136433_ok,t136434_ok,t136435_ok,t136436_ok]
  decide +kernel
def t97581 : CertTree := (.branch false t136429 [(2,t136430),(6,t136431),(7,t136432)])
theorem t97581_ok : checkTreeNode 11 72 10 [3,1,0,9,2,6,0,0,5,7] [] [] t97581 = true := by
  dsimp only [t97581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136429_ok,t136430_ok,t136431_ok,t136432_ok]
  decide +kernel
def t97580 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t97580_ok : checkTreeNode 11 72 10 [3,1,9,0,2,6,0,0,5,7] [] [] t97580 = true := by
  decide +kernel
def t97579 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97579_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,0,0,5,7] [9] [] t97579 = true := by
  decide +kernel
def t97578 : CertTree := (.branch false t136425 [(2,t136426),(5,t136427),(6,t136428)])
theorem t97578_ok : checkTreeNode 11 72 10 [3,1,0,6,2,0,0,9,5,7] [] [] t97578 = true := by
  dsimp only [t97578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136425_ok,t136426_ok,t136427_ok,t136428_ok]
  decide +kernel
def t97577 : CertTree := (.branch false t136421 [(2,t136422),(5,t136423),(7,t136424)])
theorem t97577_ok : checkTreeNode 11 72 10 [3,1,0,6,2,0,9,0,5,7] [] [] t97577 = true := by
  dsimp only [t97577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136421_ok,t136422_ok,t136423_ok,t136424_ok]
  decide +kernel
def t97576 : CertTree := (.dual 9 [(1,p 0x2a98e730739439c82c518828c2),(3,p 0x2239ce)] [])
theorem t97576_ok : checkTreeNode 11 72 10 [3,1,0,6,2,9,0,0,5,7] [] [] t97576 = true := by
  decide +kernel
def t97575 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t97575_ok : checkTreeNode 11 72 10 [3,1,9,6,2,0,0,0,5,7] [] [] t97575 = true := by
  decide +kernel
def t97574 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97574_ok : checkTreeNode 11 72 10 [3,1,0,6,2,0,0,0,5,7] [9] [] t97574 = true := by
  decide +kernel
def t97368 : CertTree := (.branch false t136224 [(2,t136225),(4,t136226),(5,t136227)])
theorem t97368_ok : checkTreeNode 11 72 10 [4,1,0,2,0,0,8,7,6,3] [] [] t97368 = true := by
  dsimp only [t97368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136224_ok,t136225_ok,t136226_ok,t136227_ok]
  decide +kernel
def t97367 : CertTree := (.branch false t136220 [(2,t136221),(4,t136222),(6,t136223)])
theorem t97367_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,0,7,6,3] [] [] t97367 = true := by
  dsimp only [t97367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136220_ok,t136221_ok,t136222_ok,t136223_ok]
  decide +kernel
def t97366 : CertTree := (.advance 3 5 t136219)
theorem t97366_ok : checkTreeNode 11 72 10 [4,1,0,2,8,0,0,7,6,3] [] [] t97366 = true := by
  dsimp only [t97366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136219_ok]
  decide +kernel
def t97365 : CertTree := (.branch false t136215 [(2,t136216),(4,t136217),(5,t136218)])
theorem t97365_ok : checkTreeNode 11 72 10 [4,1,0,2,0,0,7,8,6,3] [] [] t97365 = true := by
  dsimp only [t97365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136215_ok,t136216_ok,t136217_ok,t136218_ok]
  decide +kernel
def t97364 : CertTree := (.branch false t136211 [(2,t136212),(4,t136213),(7,t136214)])
theorem t97364_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,7,0,6,3] [] [] t97364 = true := by
  dsimp only [t97364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136211_ok,t136212_ok,t136213_ok,t136214_ok]
  decide +kernel
def t97363 : CertTree := (.advance 3 5 t136210)
theorem t97363_ok : checkTreeNode 11 72 10 [4,1,0,2,8,0,7,0,6,3] [] [] t97363 = true := by
  dsimp only [t97363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136210_ok]
  decide +kernel
def t97362 : CertTree := (.branch false t136206 [(2,t136207),(4,t136208),(6,t136209)])
theorem t97362_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,0,8,6,3] [] [] t97362 = true := by
  dsimp only [t97362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136206_ok,t136207_ok,t136208_ok,t136209_ok]
  decide +kernel
def t97361 : CertTree := (.branch false t136202 [(2,t136203),(4,t136204),(7,t136205)])
theorem t97361_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,8,0,6,3] [] [] t97361 = true := by
  dsimp only [t97361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136202_ok,t136203_ok,t136204_ok,t136205_ok]
  decide +kernel
def t97360 : CertTree := (.advance 3 5 t136201)
theorem t97360_ok : checkTreeNode 11 72 10 [4,1,0,2,8,7,0,0,6,3] [] [] t97360 = true := by
  dsimp only [t97360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136201_ok]
  decide +kernel
def t97359 : CertTree := (.advance 8 10 t136200)
theorem t97359_ok : checkTreeNode 11 72 10 [4,1,0,2,0,9,8,6,7,3] [] [] t97359 = true := by
  dsimp only [t97359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136200_ok]
  decide +kernel
def t97358 : CertTree := (.advance 8 10 t136199)
theorem t97358_ok : checkTreeNode 11 72 10 [4,1,0,2,9,0,8,6,7,3] [] [] t97358 = true := by
  dsimp only [t97358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136199_ok]
  decide +kernel
def t97357 : CertTree := (.conflictDup 1 3 8 10)
theorem t97357_ok : checkTreeNode 11 72 10 [4,1,9,2,0,0,8,6,7,3] [] [] t97357 = true := by
  decide +kernel
def t97356 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97356_ok : checkTreeNode 11 72 10 [4,1,0,2,0,0,8,6,7,3] [9] [] t97356 = true := by
  decide +kernel
def t97355 : CertTree := (.advance 8 10 t136198)
theorem t97355_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,9,6,7,3] [] [] t97355 = true := by
  dsimp only [t97355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136198_ok]
  decide +kernel
def t97354 : CertTree := (.advance 8 10 t136197)
theorem t97354_ok : checkTreeNode 11 72 10 [4,1,0,2,9,8,0,6,7,3] [] [] t97354 = true := by
  dsimp only [t97354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136197_ok]
  decide +kernel
def t97353 : CertTree := (.conflictDup 1 3 8 10)
theorem t97353_ok : checkTreeNode 11 72 10 [4,1,9,2,0,8,0,6,7,3] [] [] t97353 = true := by
  decide +kernel
def t97352 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97352_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,0,6,7,3] [9] [] t97352 = true := by
  decide +kernel
def t97351 : CertTree := (.branch false t136194 [(2,t136195),(4,t136196)])
theorem t97351_ok : checkTreeNode 11 72 10 [4,1,0,2,0,9,7,6,8,3] [] [] t97351 = true := by
  dsimp only [t97351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136194_ok,t136195_ok,t136196_ok]
  decide +kernel
def t97350 : CertTree := (.conflictDup 3 5 8 10)
theorem t97350_ok : checkTreeNode 11 72 10 [4,1,0,2,9,0,7,6,8,3] [] [] t97350 = true := by
  decide +kernel
def t97349 : CertTree := (.conflictDup 2 4 8 10)
theorem t97349_ok : checkTreeNode 11 72 10 [4,1,9,2,0,0,7,6,8,3] [] [] t97349 = true := by
  decide +kernel
def t97348 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97348_ok : checkTreeNode 11 72 10 [4,1,0,2,0,0,7,6,8,3] [9] [] t97348 = true := by
  decide +kernel
def t97347 : CertTree := (.conflictDup 5 7 7 9)
theorem t97347_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,7,6,9,3] [] [] t97347 = true := by
  decide +kernel
def t97346 : CertTree := (.branch false t136191 [(2,t136192),(8,t136193)])
theorem t97346_ok : checkTreeNode 11 72 10 [4,1,0,2,9,8,7,6,0,3] [] [] t97346 = true := by
  dsimp only [t97346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136191_ok,t136192_ok,t136193_ok]
  decide +kernel
def t97345 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t97345_ok : checkTreeNode 11 72 10 [4,1,9,2,0,8,7,6,0,3] [] [] t97345 = true := by
  decide +kernel
def t97344 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97344_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,7,6,0,3] [9] [] t97344 = true := by
  decide +kernel
def t97343 : CertTree := (.advance 3 5 t136190)
theorem t97343_ok : checkTreeNode 11 72 10 [4,1,0,2,8,0,7,6,9,3] [] [] t97343 = true := by
  dsimp only [t97343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136190_ok]
  decide +kernel
def t97342 : CertTree := (.advance 3 5 t136189)
theorem t97342_ok : checkTreeNode 11 72 10 [4,1,0,2,8,9,7,6,0,3] [] [] t97342 = true := by
  dsimp only [t97342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136189_ok]
  decide +kernel
def t97341 : CertTree := (.conflictDup 1 3 3 5)
theorem t97341_ok : checkTreeNode 11 72 10 [4,1,9,2,8,0,7,6,0,3] [] [] t97341 = true := by
  decide +kernel
def t97340 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97340_ok : checkTreeNode 11 72 10 [4,1,0,2,8,0,7,6,0,3] [9] [] t97340 = true := by
  decide +kernel
def t97339 : CertTree := (.branch false t136186 [(2,t136187),(4,t136188)])
theorem t97339_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,9,6,8,3] [] [] t97339 = true := by
  dsimp only [t97339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136186_ok,t136187_ok,t136188_ok]
  decide +kernel
def t97338 : CertTree := (.conflictDup 3 5 8 10)
theorem t97338_ok : checkTreeNode 11 72 10 [4,1,0,2,9,7,0,6,8,3] [] [] t97338 = true := by
  decide +kernel
def t97337 : CertTree := (.conflictDup 2 4 8 10)
theorem t97337_ok : checkTreeNode 11 72 10 [4,1,9,2,0,7,0,6,8,3] [] [] t97337 = true := by
  decide +kernel
def t97336 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97336_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,0,6,8,3] [9] [] t97336 = true := by
  decide +kernel
def t97335 : CertTree := (.conflictDup 5 7 7 9)
theorem t97335_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,8,6,9,3] [] [] t97335 = true := by
  decide +kernel
def t97334 : CertTree := (.branch false t136183 [(2,t136184),(8,t136185)])
theorem t97334_ok : checkTreeNode 11 72 10 [4,1,0,2,9,7,8,6,0,3] [] [] t97334 = true := by
  dsimp only [t97334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136183_ok,t136184_ok,t136185_ok]
  decide +kernel
def t97333 : CertTree := (.conflictDup 0 3 6 8)
theorem t97333_ok : checkTreeNode 11 72 10 [4,1,9,2,0,7,8,6,0,3] [] [] t97333 = true := by
  decide +kernel
def t97332 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97332_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,8,6,0,3] [9] [] t97332 = true := by
  decide +kernel
def t97331 : CertTree := (.conflictDup 4 6 7 9)
theorem t97331_ok : checkTreeNode 11 72 10 [4,1,0,2,8,7,0,6,9,3] [] [] t97331 = true := by
  decide +kernel
def t97330 : CertTree := (.conflictDup 4 6 6 8)
theorem t97330_ok : checkTreeNode 11 72 10 [4,1,0,2,8,7,9,6,0,3] [] [] t97330 = true := by
  decide +kernel
def t97329 : CertTree := (.conflictDup 1 3 3 5)
theorem t97329_ok : checkTreeNode 11 72 10 [4,1,9,2,8,7,0,6,0,3] [] [] t97329 = true := by
  decide +kernel
def t97328 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t97328_ok : checkTreeNode 11 72 10 [4,1,0,2,8,7,0,6,0,3] [9] [] t97328 = true := by
  decide +kernel
def t97327 : CertTree := (.branch false t136179 [(2,t136180),(5,t136181),(6,t136182)])
theorem t97327_ok : checkTreeNode 11 72 10 [4,1,0,2,7,0,0,6,8,3] [] [] t97327 = true := by
  dsimp only [t97327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136179_ok,t136180_ok,t136181_ok,t136182_ok]
  decide +kernel
def t97326 : CertTree := (.branch false t136175 [(2,t136176),(5,t136177),(8,t136178)])
theorem t97326_ok : checkTreeNode 11 72 10 [4,1,0,2,7,0,8,6,0,3] [] [] t97326 = true := by
  dsimp only [t97326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136175_ok,t136176_ok,t136177_ok,t136178_ok]
  decide +kernel
def t97325 : CertTree := (.branch false t136171 [(2,t136172),(6,t136173),(8,t136174)])
theorem t97325_ok : checkTreeNode 11 72 10 [4,1,0,2,7,8,0,6,0,3] [] [] t97325 = true := by
  dsimp only [t97325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136171_ok,t136172_ok,t136173_ok,t136174_ok]
  decide +kernel
def t59802 : CertTree := (.branch false t97579 [(2,t97580),(3,t97581),(6,t97582),(7,t97583)])
theorem t59802_ok : checkTreeNode 11 72 9 [3,1,0,0,2,6,0,0,5,7] [] [] t59802 = true := by
  dsimp only [t59802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97579_ok,t97580_ok,t97581_ok,t97582_ok,t97583_ok]
  decide +kernel
def t59801 : CertTree := (.branch false t97574 [(2,t97575),(5,t97576),(6,t97577),(7,t97578)])
theorem t59801_ok : checkTreeNode 11 72 9 [3,1,0,6,2,0,0,0,5,7] [] [] t59801 = true := by
  dsimp only [t59801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97574_ok,t97575_ok,t97576_ok,t97577_ok,t97578_ok]
  decide +kernel
def t59620 : CertTree := (.advance 8 10 t97368)
theorem t59620_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,8,7,6,3] [] [] t59620 = true := by
  dsimp only [t59620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97368_ok]
  decide +kernel
def t59619 : CertTree := (.advance 8 10 t97367)
theorem t59619_ok : checkTreeNode 11 72 9 [4,1,0,2,0,8,0,7,6,3] [] [] t59619 = true := by
  dsimp only [t59619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97367_ok]
  decide +kernel
def t59618 : CertTree := (.advance 8 10 t97366)
theorem t59618_ok : checkTreeNode 11 72 9 [4,1,0,2,8,0,0,7,6,3] [] [] t59618 = true := by
  dsimp only [t59618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97366_ok]
  decide +kernel
def t59617 : CertTree := (.conflictDup 1 3 8 10)
theorem t59617_ok : checkTreeNode 11 72 9 [4,1,8,2,0,0,0,7,6,3] [] [] t59617 = true := by
  decide +kernel
def t59616 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59616_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,0,7,6,3] [8] [] t59616 = true := by
  decide +kernel
def t59615 : CertTree := (.advance 8 10 t97365)
theorem t59615_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,7,8,6,3] [] [] t59615 = true := by
  dsimp only [t59615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97365_ok]
  decide +kernel
def t59614 : CertTree := (.advance 8 10 t97364)
theorem t59614_ok : checkTreeNode 11 72 9 [4,1,0,2,0,8,7,0,6,3] [] [] t59614 = true := by
  dsimp only [t59614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97364_ok]
  decide +kernel
def t59613 : CertTree := (.advance 8 10 t97363)
theorem t59613_ok : checkTreeNode 11 72 9 [4,1,0,2,8,0,7,0,6,3] [] [] t59613 = true := by
  dsimp only [t59613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97363_ok]
  decide +kernel
def t59612 : CertTree := (.conflictDup 1 3 8 10)
theorem t59612_ok : checkTreeNode 11 72 9 [4,1,8,2,0,0,7,0,6,3] [] [] t59612 = true := by
  decide +kernel
def t59611 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59611_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,7,0,6,3] [8] [] t59611 = true := by
  decide +kernel
def t59610 : CertTree := (.advance 8 10 t97362)
theorem t59610_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,0,8,6,3] [] [] t59610 = true := by
  dsimp only [t59610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97362_ok]
  decide +kernel
def t59609 : CertTree := (.advance 8 10 t97361)
theorem t59609_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,8,0,6,3] [] [] t59609 = true := by
  dsimp only [t59609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97361_ok]
  decide +kernel
def t59608 : CertTree := (.advance 8 10 t97360)
theorem t59608_ok : checkTreeNode 11 72 9 [4,1,0,2,8,7,0,0,6,3] [] [] t59608 = true := by
  dsimp only [t59608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97360_ok]
  decide +kernel
def t59607 : CertTree := (.conflictDup 1 3 8 10)
theorem t59607_ok : checkTreeNode 11 72 9 [4,1,8,2,0,7,0,0,6,3] [] [] t59607 = true := by
  decide +kernel
def t59606 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59606_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,0,0,6,3] [8] [] t59606 = true := by
  decide +kernel
def t59605 : CertTree := (.branch false t97356 [(2,t97357),(4,t97358),(5,t97359)])
theorem t59605_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,8,6,7,3] [] [] t59605 = true := by
  dsimp only [t59605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97356_ok,t97357_ok,t97358_ok,t97359_ok]
  decide +kernel
def t59604 : CertTree := (.branch false t97352 [(2,t97353),(4,t97354),(6,t97355)])
theorem t59604_ok : checkTreeNode 11 72 9 [4,1,0,2,0,8,0,6,7,3] [] [] t59604 = true := by
  dsimp only [t59604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97352_ok,t97353_ok,t97354_ok,t97355_ok]
  decide +kernel
def t59603 : CertTree := (.conflictDup 3 5 8 10)
theorem t59603_ok : checkTreeNode 11 72 9 [4,1,0,2,8,0,0,6,7,3] [] [] t59603 = true := by
  decide +kernel
def t59602 : CertTree := (.conflictDup 2 4 8 10)
theorem t59602_ok : checkTreeNode 11 72 9 [4,1,8,2,0,0,0,6,7,3] [] [] t59602 = true := by
  decide +kernel
def t59601 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59601_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,0,6,7,3] [8] [] t59601 = true := by
  decide +kernel
def t59600 : CertTree := (.branch false t97348 [(2,t97349),(4,t97350),(5,t97351)])
theorem t59600_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,7,6,8,3] [] [] t59600 = true := by
  dsimp only [t59600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97348_ok,t97349_ok,t97350_ok,t97351_ok]
  decide +kernel
def t59599 : CertTree := (.branch false t97344 [(2,t97345),(4,t97346),(8,t97347)])
theorem t59599_ok : checkTreeNode 11 72 9 [4,1,0,2,0,8,7,6,0,3] [] [] t59599 = true := by
  dsimp only [t59599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97344_ok,t97345_ok,t97346_ok,t97347_ok]
  decide +kernel
def t59598 : CertTree := (.branch false t97340 [(2,t97341),(5,t97342),(8,t97343)])
theorem t59598_ok : checkTreeNode 11 72 9 [4,1,0,2,8,0,7,6,0,3] [] [] t59598 = true := by
  dsimp only [t59598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97340_ok,t97341_ok,t97342_ok,t97343_ok]
  decide +kernel
def t59597 : CertTree := (.conflictDup 0 3 6 8)
theorem t59597_ok : checkTreeNode 11 72 9 [4,1,8,2,0,0,7,6,0,3] [] [] t59597 = true := by
  decide +kernel
def t59596 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59596_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,7,6,0,3] [8] [] t59596 = true := by
  decide +kernel
def t59595 : CertTree := (.branch false t97336 [(2,t97337),(4,t97338),(6,t97339)])
theorem t59595_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,0,6,8,3] [] [] t59595 = true := by
  dsimp only [t59595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97336_ok,t97337_ok,t97338_ok,t97339_ok]
  decide +kernel
def t59594 : CertTree := (.branch false t97332 [(2,t97333),(4,t97334),(8,t97335)])
theorem t59594_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,8,6,0,3] [] [] t59594 = true := by
  dsimp only [t59594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97332_ok,t97333_ok,t97334_ok,t97335_ok]
  decide +kernel
def t59593 : CertTree := (.branch false t97328 [(2,t97329),(6,t97330),(8,t97331)])
theorem t59593_ok : checkTreeNode 11 72 9 [4,1,0,2,8,7,0,6,0,3] [] [] t59593 = true := by
  dsimp only [t59593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97328_ok,t97329_ok,t97330_ok,t97331_ok]
  decide +kernel
def t59592 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t59592_ok : checkTreeNode 11 72 9 [4,1,8,2,0,7,0,6,0,3] [] [] t59592 = true := by
  decide +kernel
def t59591 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59591_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,0,6,0,3] [8] [] t59591 = true := by
  decide +kernel
def t59590 : CertTree := (.advance 3 5 t97327)
theorem t59590_ok : checkTreeNode 11 72 9 [4,1,0,2,7,0,0,6,8,3] [] [] t59590 = true := by
  dsimp only [t59590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97327_ok]
  decide +kernel
def t59589 : CertTree := (.advance 3 5 t97326)
theorem t59589_ok : checkTreeNode 11 72 9 [4,1,0,2,7,0,8,6,0,3] [] [] t59589 = true := by
  dsimp only [t59589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97326_ok]
  decide +kernel
def t59588 : CertTree := (.advance 3 5 t97325)
theorem t59588_ok : checkTreeNode 11 72 9 [4,1,0,2,7,8,0,6,0,3] [] [] t59588 = true := by
  dsimp only [t59588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97325_ok]
  decide +kernel
def t59587 : CertTree := (.conflictDup 1 3 3 5)
theorem t59587_ok : checkTreeNode 11 72 9 [4,1,8,2,7,0,0,6,0,3] [] [] t59587 = true := by
  decide +kernel
def t59586 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t59586_ok : checkTreeNode 11 72 9 [4,1,0,2,7,0,0,6,0,3] [8] [] t59586 = true := by
  decide +kernel
def t30441 : CertTree := (.advance 4 6 t59802)
theorem t30441_ok : checkTreeNode 11 72 8 [3,1,0,0,2,6,0,0,5,7] [] [] t30441 = true := by
  dsimp only [t30441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59802_ok]
  decide +kernel
def t30440 : CertTree := (.dual 10000 [(714,p 0x15294914a41524e612728f34618828c2),(476,p 0x15294914a4111ce60e728b1c318818c2),(239,p 0x1529490e738b1c318818c2),(5238,p 0x5294)] [])
theorem t30440_ok : checkTreeNode 11 72 8 [3,1,0,0,2,6,0,7,5,0] [] [] t30440 = true := by
  decide +kernel
def t30439 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t30439_ok : checkTreeNode 11 72 8 [3,1,0,0,2,6,7,0,5,0] [] [] t30439 = true := by
  decide +kernel
def t30438 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30438_ok : checkTreeNode 11 72 8 [3,1,0,7,2,6,0,0,5,0] [] [] t30438 = true := by
  decide +kernel
def t30437 : CertTree := (.conflictDup 1 3 4 6)
theorem t30437_ok : checkTreeNode 11 72 8 [3,1,7,0,2,6,0,0,5,0] [] [] t30437 = true := by
  decide +kernel
def t30436 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t30436_ok : checkTreeNode 11 72 8 [3,1,0,0,2,6,0,0,5,0] [7] [] t30436 = true := by
  decide +kernel
def t30435 : CertTree := (.advance 3 5 t59801)
theorem t30435_ok : checkTreeNode 11 72 8 [3,1,0,6,2,0,0,0,5,7] [] [] t30435 = true := by
  dsimp only [t30435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59801_ok]
  decide +kernel
def t30434 : CertTree := (.dual 10000 [(449,p 0x15294914a4154c9314418834618828c2),(450,p 0x15294914a41544831439882c518828c2),(112,p 0x15294914a4133c731431882c518828c2),(6068,p 0x5294)] [])
theorem t30434_ok : checkTreeNode 11 72 8 [3,1,0,6,2,0,0,7,5,0] [] [] t30434 = true := by
  decide +kernel
def t30433 : CertTree := (.dual 10003 [(526,p 0x1529492a520e548314398834518828c2),(527,p 0x1529492a520e44831439882c518828c2),(526,p 0xa5284210)] [])
theorem t30433_ok : checkTreeNode 11 72 8 [3,1,0,6,2,0,7,0,5,0] [] [] t30433 = true := by
  decide +kernel
def t30432 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30432_ok : checkTreeNode 11 72 8 [3,1,0,6,2,7,0,0,5,0] [] [] t30432 = true := by
  decide +kernel
def t30431 : CertTree := (.conflictDup 1 3 3 5)
theorem t30431_ok : checkTreeNode 11 72 8 [3,1,7,6,2,0,0,0,5,0] [] [] t30431 = true := by
  decide +kernel
def t30430 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t30430_ok : checkTreeNode 11 72 8 [3,1,0,6,2,0,0,0,5,0] [7] [] t30430 = true := by
  decide +kernel
def t30337 : CertTree := (.branch false t59616 [(2,t59617),(4,t59618),(5,t59619),(6,t59620)])
theorem t30337_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,0,7,6,3] [] [] t30337 = true := by
  dsimp only [t30337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59616_ok,t59617_ok,t59618_ok,t59619_ok,t59620_ok]
  decide +kernel
def t30336 : CertTree := (.branch false t59611 [(2,t59612),(4,t59613),(5,t59614),(7,t59615)])
theorem t30336_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,7,0,6,3] [] [] t30336 = true := by
  dsimp only [t30336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59611_ok,t59612_ok,t59613_ok,t59614_ok,t59615_ok]
  decide +kernel
def t30335 : CertTree := (.branch false t59606 [(2,t59607),(4,t59608),(6,t59609),(7,t59610)])
theorem t30335_ok : checkTreeNode 11 72 8 [4,1,0,2,0,7,0,0,6,3] [] [] t30335 = true := by
  dsimp only [t30335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59606_ok,t59607_ok,t59608_ok,t59609_ok,t59610_ok]
  decide +kernel
def t30334 : CertTree := (.conflictDup 3 5 8 10)
theorem t30334_ok : checkTreeNode 11 72 8 [4,1,0,2,7,0,0,0,6,3] [] [] t30334 = true := by
  decide +kernel
def t30333 : CertTree := (.conflictDup 2 4 8 10)
theorem t30333_ok : checkTreeNode 11 72 8 [4,1,7,2,0,0,0,0,6,3] [] [] t30333 = true := by
  decide +kernel
def t30332 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t30332_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,0,0,6,3] [7] [] t30332 = true := by
  decide +kernel
def t30331 : CertTree := (.branch false t59601 [(2,t59602),(4,t59603),(5,t59604),(6,t59605)])
theorem t30331_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,0,6,7,3] [] [] t30331 = true := by
  dsimp only [t30331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59601_ok,t59602_ok,t59603_ok,t59604_ok,t59605_ok]
  decide +kernel
def t30330 : CertTree := (.branch false t59596 [(2,t59597),(4,t59598),(5,t59599),(8,t59600)])
theorem t30330_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,7,6,0,3] [] [] t30330 = true := by
  dsimp only [t30330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59596_ok,t59597_ok,t59598_ok,t59599_ok,t59600_ok]
  decide +kernel
def t30329 : CertTree := (.branch false t59591 [(2,t59592),(4,t59593),(6,t59594),(8,t59595)])
theorem t30329_ok : checkTreeNode 11 72 8 [4,1,0,2,0,7,0,6,0,3] [] [] t30329 = true := by
  dsimp only [t30329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59591_ok,t59592_ok,t59593_ok,t59594_ok,t59595_ok]
  decide +kernel
def t30328 : CertTree := (.branch false t59586 [(2,t59587),(5,t59588),(6,t59589),(8,t59590)])
theorem t30328_ok : checkTreeNode 11 72 8 [4,1,0,2,7,0,0,6,0,3] [] [] t30328 = true := by
  dsimp only [t30328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59586_ok,t59587_ok,t59588_ok,t59589_ok,t59590_ok]
  decide +kernel
def t30327 : CertTree := (.dual 10001 [(1667,p 0x2a52504513462902946),(833,p 0x152928227962948)] [])
theorem t30327_ok : checkTreeNode 11 72 8 [4,1,7,2,0,0,0,6,0,3] [] [] t30327 = true := by
  decide +kernel
def t30326 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t30326_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,0,6,0,3] [7] [] t30326 = true := by
  decide +kernel
def t12599 : CertTree := (.branch false t30436 [(2,t30437),(3,t30438),(6,t30439),(7,t30440),(9,t30441)])
theorem t12599_ok : checkTreeNode 11 72 7 [3,1,0,0,2,6,0,0,5,0] [] [] t12599 = true := by
  dsimp only [t12599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30436_ok,t30437_ok,t30438_ok,t30439_ok,t30440_ok,t30441_ok]
  decide +kernel
def t12598 : CertTree := (.branch false t30430 [(2,t30431),(5,t30432),(6,t30433),(7,t30434),(9,t30435)])
theorem t12598_ok : checkTreeNode 11 72 7 [3,1,0,6,2,0,0,0,5,0] [] [] t12598 = true := by
  dsimp only [t12598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30430_ok,t30431_ok,t30432_ok,t30433_ok,t30434_ok,t30435_ok]
  decide +kernel
def t12597 : CertTree := (.dual 10000 [(1111,p 0x2a529255344731468a41852082902),(3333,p 0xa52889e318c),(3334,p 0x5294)] [])
theorem t12597_ok : checkTreeNode 11 72 7 [3,1,6,0,2,0,0,0,5,0] [] [] t12597 = true := by
  decide +kernel
def t12596 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t12596_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,0,0,5,0] [6] [] t12596 = true := by
  decide +kernel
def t12492 : CertTree := (.branch false t30332 [(2,t30333),(4,t30334),(5,t30335),(6,t30336),(7,t30337)])
theorem t12492_ok : checkTreeNode 11 72 7 [4,1,0,2,0,0,0,0,6,3] [] [] t12492 = true := by
  dsimp only [t12492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30332_ok,t30333_ok,t30334_ok,t30335_ok,t30336_ok,t30337_ok]
  decide +kernel
def t12491 : CertTree := (.branch false t30326 [(2,t30327),(4,t30328),(5,t30329),(6,t30330),(8,t30331)])
theorem t12491_ok : checkTreeNode 11 72 7 [4,1,0,2,0,0,0,6,0,3] [] [] t12491 = true := by
  dsimp only [t12491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30326_ok,t30327_ok,t30328_ok,t30329_ok,t30330_ok,t30331_ok]
  decide +kernel
end Pure11L72
