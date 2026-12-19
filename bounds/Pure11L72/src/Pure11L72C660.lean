import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228605 : CertTree := (.conflictDup 2 5 6 9)
theorem t228605_ok : checkTreeNode 11 72 17 [1,3,16,9,2,8,14,6,7,5] [15] [] t228605 = true := by
  decide +kernel
def t228604 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228604_ok : checkTreeNode 11 72 17 [1,3,0,9,2,8,14,6,7,5] [16,15] [] t228604 = true := by
  decide +kernel
def t228603 : CertTree := (.conflictDup 1 4 6 9)
theorem t228603_ok : checkTreeNode 11 72 17 [1,3,16,8,2,9,14,6,7,5] [15] [] t228603 = true := by
  decide +kernel
def t228602 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228602_ok : checkTreeNode 11 72 17 [1,3,0,8,2,9,14,6,7,5] [16,15] [] t228602 = true := by
  decide +kernel
def t228601 : CertTree := (.conflictDup 1 5 6 10)
theorem t228601_ok : checkTreeNode 11 72 17 [1,3,7,16,2,12,6,9,8,5] [] [] t228601 = true := by
  decide +kernel
def t228600 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t228600_ok : checkTreeNode 11 72 17 [1,3,7,0,2,12,6,9,8,5] [16] [] t228600 = true := by
  decide +kernel
def t226063 : CertTree := (.conflictDup 1 3 7 10)
theorem t226063_ok : checkTreeNode 11 72 16 [1,3,15,9,2,8,14,6,7,5] [] [] t226063 = true := by
  decide +kernel
def t226062 : CertTree := (.branch false t228604 [(2,t228605)])
theorem t226062_ok : checkTreeNode 11 72 16 [1,3,0,9,2,8,14,6,7,5] [15] [] t226062 = true := by
  dsimp only [t226062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228604_ok,t228605_ok]
  decide +kernel
def t226061 : CertTree := (.conflictDup 1 3 7 10)
theorem t226061_ok : checkTreeNode 11 72 16 [1,3,15,8,2,9,14,6,7,5] [] [] t226061 = true := by
  decide +kernel
def t226060 : CertTree := (.branch false t228602 [(2,t228603)])
theorem t226060_ok : checkTreeNode 11 72 16 [1,3,0,8,2,9,14,6,7,5] [15] [] t226060 = true := by
  dsimp only [t226060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228602_ok,t228603_ok]
  decide +kernel
def t226059 : CertTree := (.branch false t228600 [(3,t228601)])
theorem t226059_ok : checkTreeNode 11 72 16 [1,3,7,0,2,12,6,9,8,5] [] [] t226059 = true := by
  dsimp only [t226059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228600_ok,t228601_ok]
  decide +kernel
def t220810 : CertTree := (.branch false t226062 [(2,t226063)])
theorem t220810_ok : checkTreeNode 11 72 15 [1,3,0,9,2,8,14,6,7,5] [] [] t220810 = true := by
  dsimp only [t220810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226062_ok,t226063_ok]
  decide +kernel
def t220809 : CertTree := (.conflictDup 0 3 7 10)
theorem t220809_ok : checkTreeNode 11 72 15 [1,3,14,9,2,8,0,6,7,5] [] [] t220809 = true := by
  decide +kernel
def t220808 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t220808_ok : checkTreeNode 11 72 15 [1,3,0,9,2,8,0,6,7,5] [14] [] t220808 = true := by
  decide +kernel
def t220807 : CertTree := (.branch false t226060 [(2,t226061)])
theorem t220807_ok : checkTreeNode 11 72 15 [1,3,0,8,2,9,14,6,7,5] [] [] t220807 = true := by
  dsimp only [t220807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226060_ok,t226061_ok]
  decide +kernel
def t220806 : CertTree := (.conflictDup 0 3 7 10)
theorem t220806_ok : checkTreeNode 11 72 15 [1,3,14,8,2,9,0,6,7,5] [] [] t220806 = true := by
  decide +kernel
def t220805 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t220805_ok : checkTreeNode 11 72 15 [1,3,0,8,2,9,0,6,7,5] [14] [] t220805 = true := by
  decide +kernel
def t220804 : CertTree := (.conflictDup 3 5 7 9)
theorem t220804_ok : checkTreeNode 11 72 15 [1,3,8,14,2,7,13,6,10,5] [] [] t220804 = true := by
  decide +kernel
def t220803 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220803_ok : checkTreeNode 11 72 15 [1,3,8,0,2,7,13,6,10,5] [14] [] t220803 = true := by
  decide +kernel
def t220802 : CertTree := (.advance 6 8 t226059)
theorem t220802_ok : checkTreeNode 11 72 15 [1,3,7,0,2,12,6,9,8,5] [] [] t220802 = true := by
  dsimp only [t220802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226059_ok]
  decide +kernel
def t208841 : CertTree := (.branch false t220808 [(2,t220809),(6,t220810)])
theorem t208841_ok : checkTreeNode 11 72 14 [1,3,0,9,2,8,0,6,7,5] [] [] t208841 = true := by
  dsimp only [t208841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220808_ok,t220809_ok,t220810_ok]
  decide +kernel
def t208840 : CertTree := (.branch false t220805 [(2,t220806),(6,t220807)])
theorem t208840_ok : checkTreeNode 11 72 14 [1,3,0,8,2,9,0,6,7,5] [] [] t208840 = true := by
  dsimp only [t208840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220805_ok,t220806_ok,t220807_ok]
  decide +kernel
def t208839 : CertTree := (.branch false t220803 [(3,t220804)])
theorem t208839_ok : checkTreeNode 11 72 14 [1,3,8,0,2,7,13,6,10,5] [] [] t208839 = true := by
  dsimp only [t208839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220803_ok,t220804_ok]
  decide +kernel
def t208838 : CertTree := (.conflictDup 3 5 8 10)
theorem t208838_ok : checkTreeNode 11 72 14 [1,3,8,13,2,7,0,6,10,5] [] [] t208838 = true := by
  decide +kernel
def t208837 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t208837_ok : checkTreeNode 11 72 14 [1,3,8,0,2,7,0,6,10,5] [13] [] t208837 = true := by
  decide +kernel
def t208836 : CertTree := (.conflictDup 4 7 7 9)
theorem t208836_ok : checkTreeNode 11 72 14 [1,3,8,0,2,7,10,6,13,5] [] [] t208836 = true := by
  decide +kernel
def t208835 : CertTree := (.conflictDup 2 5 5 8)
theorem t208835_ok : checkTreeNode 11 72 14 [1,3,8,13,2,7,10,6,0,5] [] [] t208835 = true := by
  decide +kernel
def t208834 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t208834_ok : checkTreeNode 11 72 14 [1,3,8,0,2,7,10,6,0,5] [13] [] t208834 = true := by
  decide +kernel
def t208833 : CertTree := (.conflictDup 1 3 8 10)
theorem t208833_ok : checkTreeNode 11 72 14 [1,3,13,7,2,10,8,6,11,5] [] [] t208833 = true := by
  decide +kernel
def t208832 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208832_ok : checkTreeNode 11 72 14 [1,3,0,7,2,10,8,6,11,5] [13] [] t208832 = true := by
  decide +kernel
def t208831 : CertTree := (.conflictDup 3 7 7 10)
theorem t208831_ok : checkTreeNode 11 72 14 [1,3,0,9,2,8,6,13,7,5] [] [] t208831 = true := by
  decide +kernel
def t208830 : CertTree := (.conflictDup 1 3 4 7)
theorem t208830_ok : checkTreeNode 11 72 14 [1,3,13,9,2,8,6,0,7,5] [] [] t208830 = true := by
  decide +kernel
def t208829 : CertTree := (.dual 2 [(1,p 0x1121070e18c4)] [])
theorem t208829_ok : checkTreeNode 11 72 14 [1,3,0,9,2,8,6,0,7,5] [13] [] t208829 = true := by
  decide +kernel
def t208828 : CertTree := (.conflictDup 3 7 7 10)
theorem t208828_ok : checkTreeNode 11 72 14 [1,3,0,8,2,9,6,13,7,5] [] [] t208828 = true := by
  decide +kernel
def t208827 : CertTree := (.conflictDup 0 3 4 7)
theorem t208827_ok : checkTreeNode 11 72 14 [1,3,13,8,2,9,6,0,7,5] [] [] t208827 = true := by
  decide +kernel
def t208826 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208826_ok : checkTreeNode 11 72 14 [1,3,0,8,2,9,6,0,7,5] [13] [] t208826 = true := by
  decide +kernel
def t208825 : CertTree := (.advance 4 6 t220802)
theorem t208825_ok : checkTreeNode 11 72 14 [1,3,7,0,2,12,6,9,8,5] [] [] t208825 = true := by
  dsimp only [t208825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220802_ok]
  decide +kernel
def t186068 : CertTree := (.advance 7 9 t208841)
theorem t186068_ok : checkTreeNode 11 72 13 [1,3,0,9,2,8,0,6,7,5] [] [] t186068 = true := by
  dsimp only [t186068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208841_ok]
  decide +kernel
def t186067 : CertTree := (.advance 7 9 t208840)
theorem t186067_ok : checkTreeNode 11 72 13 [1,3,0,8,2,9,0,6,7,5] [] [] t186067 = true := by
  dsimp only [t186067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208840_ok]
  decide +kernel
def t186066 : CertTree := (.conflictDup 4 7 8 10)
theorem t186066_ok : checkTreeNode 11 72 13 [1,3,0,9,2,8,7,6,12,5] [] [] t186066 = true := by
  decide +kernel
def t186065 : CertTree := (.conflictDup 2 4 5 8)
theorem t186065_ok : checkTreeNode 11 72 13 [1,3,12,9,2,8,7,6,0,5] [] [] t186065 = true := by
  decide +kernel
def t186064 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186064_ok : checkTreeNode 11 72 13 [1,3,0,9,2,8,7,6,0,5] [12] [] t186064 = true := by
  decide +kernel
def t186063 : CertTree := (.conflictDup 4 7 7 9)
theorem t186063_ok : checkTreeNode 11 72 13 [1,3,0,8,2,9,7,6,12,5] [] [] t186063 = true := by
  decide +kernel
def t186062 : CertTree := (.conflictDup 2 5 5 8)
theorem t186062_ok : checkTreeNode 11 72 13 [1,3,12,8,2,9,7,6,0,5] [] [] t186062 = true := by
  decide +kernel
def t186061 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186061_ok : checkTreeNode 11 72 13 [1,3,0,8,2,9,7,6,0,5] [12] [] t186061 = true := by
  decide +kernel
def t186060 : CertTree := (.branch false t208837 [(3,t208838),(6,t208839)])
theorem t186060_ok : checkTreeNode 11 72 13 [1,3,8,0,2,7,0,6,10,5] [] [] t186060 = true := by
  dsimp only [t186060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208837_ok,t208838_ok,t208839_ok]
  decide +kernel
def t186059 : CertTree := (.branch false t208834 [(3,t208835),(8,t208836)])
theorem t186059_ok : checkTreeNode 11 72 13 [1,3,8,0,2,7,10,6,0,5] [] [] t186059 = true := by
  dsimp only [t186059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208834_ok,t208835_ok,t208836_ok]
  decide +kernel
def t186058 : CertTree := (.branch false t208832 [(2,t208833)])
theorem t186058_ok : checkTreeNode 11 72 13 [1,3,0,7,2,10,8,6,11,5] [] [] t186058 = true := by
  dsimp only [t186058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208832_ok,t208833_ok]
  decide +kernel
def t186057 : CertTree := (.conflictDup 4 6 7 9)
theorem t186057_ok : checkTreeNode 11 72 13 [1,3,7,0,2,12,9,6,8,5] [] [] t186057 = true := by
  decide +kernel
def t186056 : CertTree := (.conflictDup 2 4 7 10)
theorem t186056_ok : checkTreeNode 11 72 13 [1,3,7,12,2,0,9,6,8,5] [] [] t186056 = true := by
  decide +kernel
def t186055 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186055_ok : checkTreeNode 11 72 13 [1,3,7,0,2,0,9,6,8,5] [12] [] t186055 = true := by
  decide +kernel
def t186054 : CertTree := (.branch false t208829 [(2,t208830),(7,t208831)])
theorem t186054_ok : checkTreeNode 11 72 13 [1,3,0,9,2,8,6,0,7,5] [] [] t186054 = true := by
  dsimp only [t186054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208829_ok,t208830_ok,t208831_ok]
  decide +kernel
def t186053 : CertTree := (.branch false t208826 [(2,t208827),(7,t208828)])
theorem t186053_ok : checkTreeNode 11 72 13 [1,3,0,8,2,9,6,0,7,5] [] [] t186053 = true := by
  dsimp only [t186053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208826_ok,t208827_ok,t208828_ok]
  decide +kernel
def t186052 : CertTree := (.conflictDup 3 6 7 9)
theorem t186052_ok : checkTreeNode 11 72 13 [1,3,0,9,2,8,6,7,12,5] [] [] t186052 = true := by
  decide +kernel
def t186051 : CertTree := (.conflictDup 2 4 5 8)
theorem t186051_ok : checkTreeNode 11 72 13 [1,3,12,9,2,8,6,7,0,5] [] [] t186051 = true := by
  decide +kernel
def t186050 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186050_ok : checkTreeNode 11 72 13 [1,3,0,9,2,8,6,7,0,5] [12] [] t186050 = true := by
  decide +kernel
def t186049 : CertTree := (.conflictDup 4 7 8 10)
theorem t186049_ok : checkTreeNode 11 72 13 [1,3,0,8,2,9,6,7,12,5] [] [] t186049 = true := by
  decide +kernel
def t186048 : CertTree := (.conflictDup 2 5 5 8)
theorem t186048_ok : checkTreeNode 11 72 13 [1,3,12,8,2,9,6,7,0,5] [] [] t186048 = true := by
  decide +kernel
def t186047 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186047_ok : checkTreeNode 11 72 13 [1,3,0,8,2,9,6,7,0,5] [12] [] t186047 = true := by
  decide +kernel
def t186046 : CertTree := (.conflictDup 1 3 8 10)
theorem t186046_ok : checkTreeNode 11 72 13 [1,3,12,7,2,11,6,8,10,5] [] [] t186046 = true := by
  decide +kernel
def t186045 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t186045_ok : checkTreeNode 11 72 13 [1,3,0,7,2,11,6,8,10,5] [12] [] t186045 = true := by
  decide +kernel
def t186044 : CertTree := (.advance 8 10 t208825)
theorem t186044_ok : checkTreeNode 11 72 13 [1,3,7,0,2,12,6,9,8,5] [] [] t186044 = true := by
  dsimp only [t186044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208825_ok]
  decide +kernel
def t186043 : CertTree := (.conflictDup 1 4 7 10)
theorem t186043_ok : checkTreeNode 11 72 13 [1,3,7,12,2,0,6,9,8,5] [] [] t186043 = true := by
  decide +kernel
def t186042 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186042_ok : checkTreeNode 11 72 13 [1,3,7,0,2,0,6,9,8,5] [12] [] t186042 = true := by
  decide +kernel
def t154697 : CertTree := (.conflictDup 3 5 7 9)
theorem t154697_ok : checkTreeNode 11 72 12 [1,3,0,11,2,8,9,6,7,5] [] [] t154697 = true := by
  decide +kernel
def t154696 : CertTree := (.conflictDup 0 3 6 8)
theorem t154696_ok : checkTreeNode 11 72 12 [1,3,11,0,2,8,9,6,7,5] [] [] t154696 = true := by
  decide +kernel
def t154695 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t154695_ok : checkTreeNode 11 72 12 [1,3,0,0,2,8,9,6,7,5] [11] [] t154695 = true := by
  decide +kernel
def t154694 : CertTree := (.advance 8 10 t186068)
theorem t154694_ok : checkTreeNode 11 72 12 [1,3,0,9,2,8,0,6,7,5] [] [] t154694 = true := by
  dsimp only [t154694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186068_ok]
  decide +kernel
def t154693 : CertTree := (.conflictDup 4 6 7 9)
theorem t154693_ok : checkTreeNode 11 72 12 [1,3,0,8,2,11,9,6,7,5] [] [] t154693 = true := by
  decide +kernel
def t154692 : CertTree := (.conflictDup 1 4 6 9)
theorem t154692_ok : checkTreeNode 11 72 12 [1,3,11,8,2,0,9,6,7,5] [] [] t154692 = true := by
  decide +kernel
def t154691 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t154691_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,9,6,7,5] [11] [] t154691 = true := by
  decide +kernel
def t154690 : CertTree := (.advance 8 10 t186067)
theorem t154690_ok : checkTreeNode 11 72 12 [1,3,0,8,2,9,0,6,7,5] [] [] t154690 = true := by
  dsimp only [t154690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186067_ok]
  decide +kernel
def t154689 : CertTree := (.branch false t186064 [(2,t186065),(8,t186066)])
theorem t154689_ok : checkTreeNode 11 72 12 [1,3,0,9,2,8,7,6,0,5] [] [] t154689 = true := by
  dsimp only [t154689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186064_ok,t186065_ok,t186066_ok]
  decide +kernel
def t154688 : CertTree := (.conflictDup 4 7 7 10)
theorem t154688_ok : checkTreeNode 11 72 12 [1,3,0,8,2,11,7,6,9,5] [] [] t154688 = true := by
  decide +kernel
def t154687 : CertTree := (.conflictDup 1 3 8 10)
theorem t154687_ok : checkTreeNode 11 72 12 [1,3,11,8,2,0,7,6,9,5] [] [] t154687 = true := by
  decide +kernel
def t154686 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154686_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,7,6,9,5] [11] [] t154686 = true := by
  decide +kernel
def t154685 : CertTree := (.branch false t186061 [(2,t186062),(8,t186063)])
theorem t154685_ok : checkTreeNode 11 72 12 [1,3,0,8,2,9,7,6,0,5] [] [] t154685 = true := by
  dsimp only [t154685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186061_ok,t186062_ok,t186063_ok]
  decide +kernel
def t154684 : CertTree := (.conflictDup 4 7 7 9)
theorem t154684_ok : checkTreeNode 11 72 12 [1,3,0,10,2,7,8,6,11,5] [] [] t154684 = true := by
  decide +kernel
def t154683 : CertTree := (.conflictDup 1 3 6 8)
theorem t154683_ok : checkTreeNode 11 72 12 [1,3,11,10,2,7,8,6,0,5] [] [] t154683 = true := by
  decide +kernel
def t154682 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154682_ok : checkTreeNode 11 72 12 [1,3,0,10,2,7,8,6,0,5] [11] [] t154682 = true := by
  decide +kernel
def t154681 : CertTree := (.conflictDup 3 6 7 9)
theorem t154681_ok : checkTreeNode 11 72 12 [1,3,0,8,2,7,0,6,11,5] [] [] t154681 = true := by
  decide +kernel
def t154680 : CertTree := (.conflictDup 3 6 6 8)
theorem t154680_ok : checkTreeNode 11 72 12 [1,3,0,8,2,7,11,6,0,5] [] [] t154680 = true := by
  decide +kernel
def t154679 : CertTree := (.dual 10003 [(1429,p 0x2a52504c839841ca),(2857,p 0x4a52)] [])
theorem t154679_ok : checkTreeNode 11 72 12 [1,3,11,8,2,7,0,6,0,5] [] [] t154679 = true := by
  decide +kernel
def t154678 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t154678_ok : checkTreeNode 11 72 12 [1,3,0,8,2,7,0,6,0,5] [11] [] t154678 = true := by
  decide +kernel
def t154677 : CertTree := (.advance 0 3 t186060)
theorem t154677_ok : checkTreeNode 11 72 12 [1,3,8,0,2,7,0,6,10,5] [] [] t154677 = true := by
  dsimp only [t154677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186060_ok]
  decide +kernel
def t154676 : CertTree := (.advance 0 3 t186059)
theorem t154676_ok : checkTreeNode 11 72 12 [1,3,8,0,2,7,10,6,0,5] [] [] t154676 = true := by
  dsimp only [t154676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186059_ok]
  decide +kernel
def t154675 : CertTree := (.conflictDup 4 6 8 10)
theorem t154675_ok : checkTreeNode 11 72 12 [1,3,0,7,2,11,10,6,8,5] [] [] t154675 = true := by
  decide +kernel
def t154674 : CertTree := (.conflictDup 1 3 7 9)
theorem t154674_ok : checkTreeNode 11 72 12 [1,3,11,7,2,0,10,6,8,5] [] [] t154674 = true := by
  decide +kernel
def t154673 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t154673_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,10,6,8,5] [11] [] t154673 = true := by
  decide +kernel
def t154672 : CertTree := (.conflictDup 4 7 7 10)
theorem t154672_ok : checkTreeNode 11 72 12 [1,3,0,7,2,11,8,6,10,5] [] [] t154672 = true := by
  decide +kernel
def t154671 : CertTree := (.conflictDup 0 3 8 10)
theorem t154671_ok : checkTreeNode 11 72 12 [1,3,11,7,2,0,8,6,10,5] [] [] t154671 = true := by
  decide +kernel
def t154670 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154670_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,8,6,10,5] [11] [] t154670 = true := by
  decide +kernel
def t154669 : CertTree := (.advance 4 6 t186058)
theorem t154669_ok : checkTreeNode 11 72 12 [1,3,0,7,2,10,8,6,11,5] [] [] t154669 = true := by
  dsimp only [t154669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186058_ok]
  decide +kernel
def t154668 : CertTree := (.conflictDup 1 3 6 8)
theorem t154668_ok : checkTreeNode 11 72 12 [1,3,11,7,2,10,8,6,0,5] [] [] t154668 = true := by
  decide +kernel
def t154667 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154667_ok : checkTreeNode 11 72 12 [1,3,0,7,2,10,8,6,0,5] [11] [] t154667 = true := by
  decide +kernel
def t154666 : CertTree := (.conflictDup 3 6 7 9)
theorem t154666_ok : checkTreeNode 11 72 12 [1,3,0,7,2,8,0,6,11,5] [] [] t154666 = true := by
  decide +kernel
def t154665 : CertTree := (.conflictDup 3 6 6 8)
theorem t154665_ok : checkTreeNode 11 72 12 [1,3,0,7,2,8,11,6,0,5] [] [] t154665 = true := by
  decide +kernel
def t154664 : CertTree := (.dual 10003 [(1429,p 0x2a52504c839841ca),(2857,p 0x4a52)] [])
theorem t154664_ok : checkTreeNode 11 72 12 [1,3,11,7,2,8,0,6,0,5] [] [] t154664 = true := by
  decide +kernel
def t154663 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t154663_ok : checkTreeNode 11 72 12 [1,3,0,7,2,8,0,6,0,5] [11] [] t154663 = true := by
  decide +kernel
def t154662 : CertTree := (.branch false t186055 [(3,t186056),(5,t186057)])
theorem t154662_ok : checkTreeNode 11 72 12 [1,3,7,0,2,0,9,6,8,5] [] [] t154662 = true := by
  dsimp only [t154662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186055_ok,t186056_ok,t186057_ok]
  decide +kernel
def t154661 : CertTree := (.advance 8 10 t186054)
theorem t154661_ok : checkTreeNode 11 72 12 [1,3,0,9,2,8,6,0,7,5] [] [] t154661 = true := by
  dsimp only [t154661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186054_ok]
  decide +kernel
def t154660 : CertTree := (.conflictDup 3 6 7 10)
theorem t154660_ok : checkTreeNode 11 72 12 [1,3,0,8,2,11,6,9,7,5] [] [] t154660 = true := by
  decide +kernel
def t154659 : CertTree := (.conflictDup 2 5 7 10)
theorem t154659_ok : checkTreeNode 11 72 12 [1,3,11,8,2,0,6,9,7,5] [] [] t154659 = true := by
  decide +kernel
def t154658 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t154658_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,6,9,7,5] [11] [] t154658 = true := by
  decide +kernel
def t154657 : CertTree := (.advance 8 10 t186053)
theorem t154657_ok : checkTreeNode 11 72 12 [1,3,0,8,2,9,6,0,7,5] [] [] t154657 = true := by
  dsimp only [t154657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186053_ok]
  decide +kernel
def t154656 : CertTree := (.branch false t186050 [(2,t186051),(8,t186052)])
theorem t154656_ok : checkTreeNode 11 72 12 [1,3,0,9,2,8,6,7,0,5] [] [] t154656 = true := by
  dsimp only [t154656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186050_ok,t186051_ok,t186052_ok]
  decide +kernel
def t154655 : CertTree := (.conflictDup 3 6 7 10)
theorem t154655_ok : checkTreeNode 11 72 12 [1,3,0,8,2,11,6,7,9,5] [] [] t154655 = true := by
  decide +kernel
def t154654 : CertTree := (.conflictDup 1 3 8 10)
theorem t154654_ok : checkTreeNode 11 72 12 [1,3,11,8,2,0,6,7,9,5] [] [] t154654 = true := by
  decide +kernel
def t154653 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154653_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,6,7,9,5] [11] [] t154653 = true := by
  decide +kernel
def t154652 : CertTree := (.branch false t186047 [(2,t186048),(8,t186049)])
theorem t154652_ok : checkTreeNode 11 72 12 [1,3,0,8,2,9,6,7,0,5] [] [] t154652 = true := by
  dsimp only [t154652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186047_ok,t186048_ok,t186049_ok]
  decide +kernel
def t154651 : CertTree := (.conflictDup 3 6 7 9)
theorem t154651_ok : checkTreeNode 11 72 12 [1,3,0,10,2,7,6,8,11,5] [] [] t154651 = true := by
  decide +kernel
def t154650 : CertTree := (.conflictDup 1 3 6 8)
theorem t154650_ok : checkTreeNode 11 72 12 [1,3,11,10,2,7,6,8,0,5] [] [] t154650 = true := by
  decide +kernel
def t154649 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154649_ok : checkTreeNode 11 72 12 [1,3,0,10,2,7,6,8,0,5] [11] [] t154649 = true := by
  decide +kernel
def t154648 : CertTree := (.conflictDup 4 6 8 10)
theorem t154648_ok : checkTreeNode 11 72 12 [1,3,0,7,2,11,6,10,8,5] [] [] t154648 = true := by
  decide +kernel
def t154647 : CertTree := (.conflictDup 1 5 7 10)
theorem t154647_ok : checkTreeNode 11 72 12 [1,3,11,7,2,0,6,10,8,5] [] [] t154647 = true := by
  decide +kernel
def t154646 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t154646_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,6,10,8,5] [11] [] t154646 = true := by
  decide +kernel
def t154645 : CertTree := (.conflictDup 3 6 7 9)
theorem t154645_ok : checkTreeNode 11 72 12 [1,3,0,7,2,10,6,11,8,5] [] [] t154645 = true := by
  decide +kernel
def t154644 : CertTree := (.conflictDup 2 4 4 7)
theorem t154644_ok : checkTreeNode 11 72 12 [1,3,11,7,2,10,6,0,8,5] [] [] t154644 = true := by
  decide +kernel
def t154643 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t154643_ok : checkTreeNode 11 72 12 [1,3,0,7,2,10,6,0,8,5] [11] [] t154643 = true := by
  decide +kernel
def t154642 : CertTree := (.branch false t186045 [(2,t186046)])
theorem t154642_ok : checkTreeNode 11 72 12 [1,3,0,7,2,11,6,8,10,5] [] [] t154642 = true := by
  dsimp only [t154642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186045_ok,t186046_ok]
  decide +kernel
def t154641 : CertTree := (.conflictDup 0 3 8 10)
theorem t154641_ok : checkTreeNode 11 72 12 [1,3,11,7,2,0,6,8,10,5] [] [] t154641 = true := by
  decide +kernel
def t154640 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154640_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,6,8,10,5] [11] [] t154640 = true := by
  decide +kernel
def t154639 : CertTree := (.conflictDup 5 7 8 10)
theorem t154639_ok : checkTreeNode 11 72 12 [1,3,0,7,2,10,6,8,11,5] [] [] t154639 = true := by
  decide +kernel
def t154638 : CertTree := (.conflictDup 1 3 6 8)
theorem t154638_ok : checkTreeNode 11 72 12 [1,3,11,7,2,10,6,8,0,5] [] [] t154638 = true := by
  decide +kernel
def t154637 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154637_ok : checkTreeNode 11 72 12 [1,3,0,7,2,10,6,8,0,5] [11] [] t154637 = true := by
  decide +kernel
def t154636 : CertTree := (.branch false t186042 [(3,t186043),(5,t186044)])
theorem t154636_ok : checkTreeNode 11 72 12 [1,3,7,0,2,0,6,9,8,5] [] [] t154636 = true := by
  dsimp only [t154636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186042_ok,t186043_ok,t186044_ok]
  decide +kernel
def t117073 : CertTree := (.conflictDup 3 5 8 10)
theorem t117073_ok : checkTreeNode 11 72 11 [1,3,0,10,2,9,8,6,7,5] [] [] t117073 = true := by
  decide +kernel
def t117072 : CertTree := (.conflictDup 1 3 7 9)
theorem t117072_ok : checkTreeNode 11 72 11 [1,3,10,0,2,9,8,6,7,5] [] [] t117072 = true := by
  decide +kernel
def t117071 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t117071_ok : checkTreeNode 11 72 11 [1,3,0,0,2,9,8,6,7,5] [10] [] t117071 = true := by
  decide +kernel
def t117070 : CertTree := (.conflictDup 4 6 8 10)
theorem t117070_ok : checkTreeNode 11 72 11 [1,3,0,9,2,10,8,6,7,5] [] [] t117070 = true := by
  decide +kernel
def t117069 : CertTree := (.conflictDup 1 3 7 9)
theorem t117069_ok : checkTreeNode 11 72 11 [1,3,10,9,2,0,8,6,7,5] [] [] t117069 = true := by
  decide +kernel
def t117068 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t117068_ok : checkTreeNode 11 72 11 [1,3,0,9,2,0,8,6,7,5] [10] [] t117068 = true := by
  decide +kernel
def t117067 : CertTree := (.branch false t154695 [(2,t154696),(3,t154697)])
theorem t117067_ok : checkTreeNode 11 72 11 [1,3,0,0,2,8,9,6,7,5] [] [] t117067 = true := by
  dsimp only [t117067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154695_ok,t154696_ok,t154697_ok]
  decide +kernel
def t117066 : CertTree := (.advance 3 5 t154694)
theorem t117066_ok : checkTreeNode 11 72 11 [1,3,0,9,2,8,0,6,7,5] [] [] t117066 = true := by
  dsimp only [t117066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154694_ok]
  decide +kernel
def t117065 : CertTree := (.branch false t154691 [(2,t154692),(5,t154693)])
theorem t117065_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,9,6,7,5] [] [] t117065 = true := by
  dsimp only [t117065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154691_ok,t154692_ok,t154693_ok]
  decide +kernel
def t117064 : CertTree := (.advance 4 6 t154690)
theorem t117064_ok : checkTreeNode 11 72 11 [1,3,0,8,2,9,0,6,7,5] [] [] t117064 = true := by
  dsimp only [t117064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154690_ok]
  decide +kernel
def t117063 : CertTree := (.advance 3 5 t154689)
theorem t117063_ok : checkTreeNode 11 72 11 [1,3,0,9,2,8,7,6,0,5] [] [] t117063 = true := by
  dsimp only [t117063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154689_ok]
  decide +kernel
def t117062 : CertTree := (.branch false t154686 [(2,t154687),(5,t154688)])
theorem t117062_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,7,6,9,5] [] [] t117062 = true := by
  dsimp only [t117062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154686_ok,t154687_ok,t154688_ok]
  decide +kernel
def t117061 : CertTree := (.advance 4 6 t154685)
theorem t117061_ok : checkTreeNode 11 72 11 [1,3,0,8,2,9,7,6,0,5] [] [] t117061 = true := by
  dsimp only [t117061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154685_ok]
  decide +kernel
def t117060 : CertTree := (.conflictDup 0 3 4 6)
theorem t117060_ok : checkTreeNode 11 72 11 [1,3,8,0,2,10,7,6,9,5] [] [] t117060 = true := by
  decide +kernel
def t117059 : CertTree := (.conflictDup 2 5 7 10)
theorem t117059_ok : checkTreeNode 11 72 11 [1,3,8,10,2,0,7,6,9,5] [] [] t117059 = true := by
  decide +kernel
def t117058 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t117058_ok : checkTreeNode 11 72 11 [1,3,8,0,2,0,7,6,9,5] [10] [] t117058 = true := by
  decide +kernel
def t117057 : CertTree := (.conflictDup 4 7 7 10)
theorem t117057_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,10,6,8,5] [] [] t117057 = true := by
  decide +kernel
def t117056 : CertTree := (.conflictDup 3 6 7 10)
theorem t117056_ok : checkTreeNode 11 72 11 [1,3,0,10,2,7,0,6,8,5] [] [] t117056 = true := by
  decide +kernel
def t117055 : CertTree := (.conflictDup 1 3 8 10)
theorem t117055_ok : checkTreeNode 11 72 11 [1,3,10,0,2,7,0,6,8,5] [] [] t117055 = true := by
  decide +kernel
def t117054 : CertTree := (.dual 13 [(1,p 0x1528e614728f34618830c2),(1,p 0x18c6)] [])
theorem t117054_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,0,6,8,5] [10] [] t117054 = true := by
  decide +kernel
def t117053 : CertTree := (.conflictDup 5 7 8 10)
theorem t117053_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,8,6,10,5] [] [] t117053 = true := by
  decide +kernel
def t117052 : CertTree := (.branch false t154682 [(2,t154683),(8,t154684)])
theorem t117052_ok : checkTreeNode 11 72 11 [1,3,0,10,2,7,8,6,0,5] [] [] t117052 = true := by
  dsimp only [t117052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154682_ok,t154683_ok,t154684_ok]
  decide +kernel
def t117051 : CertTree := (.conflictDup 0 3 6 8)
theorem t117051_ok : checkTreeNode 11 72 11 [1,3,10,0,2,7,8,6,0,5] [] [] t117051 = true := by
  decide +kernel
def t117050 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t117050_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,8,6,0,5] [10] [] t117050 = true := by
  decide +kernel
def t117049 : CertTree := (.branch false t154678 [(2,t154679),(6,t154680),(8,t154681)])
theorem t117049_ok : checkTreeNode 11 72 11 [1,3,0,8,2,7,0,6,0,5] [] [] t117049 = true := by
  dsimp only [t117049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154678_ok,t154679_ok,t154680_ok,t154681_ok]
  decide +kernel
def t117048 : CertTree := (.advance 1 3 t154677)
theorem t117048_ok : checkTreeNode 11 72 11 [1,3,8,0,2,7,0,6,10,5] [] [] t117048 = true := by
  dsimp only [t117048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154677_ok]
  decide +kernel
def t117047 : CertTree := (.advance 1 3 t154676)
theorem t117047_ok : checkTreeNode 11 72 11 [1,3,8,0,2,7,10,6,0,5] [] [] t117047 = true := by
  dsimp only [t117047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154676_ok]
  decide +kernel
def t117046 : CertTree := (.conflictDup 0 3 3 5)
theorem t117046_ok : checkTreeNode 11 72 11 [1,3,8,10,2,7,0,6,0,5] [] [] t117046 = true := by
  decide +kernel
def t117045 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t117045_ok : checkTreeNode 11 72 11 [1,3,8,0,2,7,0,6,0,5] [10] [] t117045 = true := by
  decide +kernel
def t117044 : CertTree := (.branch false t154673 [(2,t154674),(5,t154675)])
theorem t117044_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,10,6,8,5] [] [] t117044 = true := by
  dsimp only [t117044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154673_ok,t154674_ok,t154675_ok]
  decide +kernel
def t117043 : CertTree := (.conflictDup 3 6 7 10)
theorem t117043_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,0,6,8,5] [] [] t117043 = true := by
  decide +kernel
def t117042 : CertTree := (.conflictDup 1 3 8 10)
theorem t117042_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,0,6,8,5] [] [] t117042 = true := by
  decide +kernel
def t117041 : CertTree := (.dual 9 [(1,p 0x153c731431882c518818c2),(2,p 0xf34631418c6)] [])
theorem t117041_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,0,6,8,5] [10] [] t117041 = true := by
  decide +kernel
def t117040 : CertTree := (.branch false t154670 [(2,t154671),(5,t154672)])
theorem t117040_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,8,6,10,5] [] [] t117040 = true := by
  dsimp only [t117040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154670_ok,t154671_ok,t154672_ok]
  decide +kernel
def t117039 : CertTree := (.branch false t154667 [(2,t154668),(8,t154669)])
theorem t117039_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,8,6,0,5] [] [] t117039 = true := by
  dsimp only [t117039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154667_ok,t154668_ok,t154669_ok]
  decide +kernel
def t117038 : CertTree := (.conflictDup 0 3 6 8)
theorem t117038_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,8,6,0,5] [] [] t117038 = true := by
  decide +kernel
def t117037 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t117037_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,8,6,0,5] [10] [] t117037 = true := by
  decide +kernel
def t117036 : CertTree := (.branch false t154663 [(2,t154664),(6,t154665),(8,t154666)])
theorem t117036_ok : checkTreeNode 11 72 11 [1,3,0,7,2,8,0,6,0,5] [] [] t117036 = true := by
  dsimp only [t117036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154663_ok,t154664_ok,t154665_ok,t154666_ok]
  decide +kernel
def t117035 : CertTree := (.advance 0 3 t154662)
theorem t117035_ok : checkTreeNode 11 72 11 [1,3,7,0,2,0,9,6,8,5] [] [] t117035 = true := by
  dsimp only [t117035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154662_ok]
  decide +kernel
def t117034 : CertTree := (.conflictDup 4 6 8 10)
theorem t117034_ok : checkTreeNode 11 72 11 [1,3,0,9,2,10,6,8,7,5] [] [] t117034 = true := by
  decide +kernel
def t117033 : CertTree := (.conflictDup 2 5 6 9)
theorem t117033_ok : checkTreeNode 11 72 11 [1,3,10,9,2,0,6,8,7,5] [] [] t117033 = true := by
  decide +kernel
def t117032 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t117032_ok : checkTreeNode 11 72 11 [1,3,0,9,2,0,6,8,7,5] [10] [] t117032 = true := by
  decide +kernel
def t117031 : CertTree := (.advance 3 5 t154661)
theorem t117031_ok : checkTreeNode 11 72 11 [1,3,0,9,2,8,6,0,7,5] [] [] t117031 = true := by
  dsimp only [t117031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154661_ok]
  decide +kernel
def t117030 : CertTree := (.branch false t154658 [(2,t154659),(5,t154660)])
theorem t117030_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,6,9,7,5] [] [] t117030 = true := by
  dsimp only [t117030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154658_ok,t154659_ok,t154660_ok]
  decide +kernel
def t117029 : CertTree := (.advance 4 6 t154657)
theorem t117029_ok : checkTreeNode 11 72 11 [1,3,0,8,2,9,6,0,7,5] [] [] t117029 = true := by
  dsimp only [t117029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154657_ok]
  decide +kernel
def t117028 : CertTree := (.advance 3 5 t154656)
theorem t117028_ok : checkTreeNode 11 72 11 [1,3,0,9,2,8,6,7,0,5] [] [] t117028 = true := by
  dsimp only [t117028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154656_ok]
  decide +kernel
def t117027 : CertTree := (.branch false t154653 [(2,t154654),(5,t154655)])
theorem t117027_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,6,7,9,5] [] [] t117027 = true := by
  dsimp only [t117027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154653_ok,t154654_ok,t154655_ok]
  decide +kernel
def t117026 : CertTree := (.advance 4 6 t154652)
theorem t117026_ok : checkTreeNode 11 72 11 [1,3,0,8,2,9,6,7,0,5] [] [] t117026 = true := by
  dsimp only [t117026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154652_ok]
  decide +kernel
def t117025 : CertTree := (.conflictDup 5 7 7 9)
theorem t117025_ok : checkTreeNode 11 72 11 [1,3,8,0,2,10,6,7,9,5] [] [] t117025 = true := by
  decide +kernel
def t117024 : CertTree := (.conflictDup 1 4 7 10)
theorem t117024_ok : checkTreeNode 11 72 11 [1,3,8,10,2,0,6,7,9,5] [] [] t117024 = true := by
  decide +kernel
def t117023 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t117023_ok : checkTreeNode 11 72 11 [1,3,8,0,2,0,6,7,9,5] [10] [] t117023 = true := by
  decide +kernel
def t117022 : CertTree := (.conflictDup 4 7 8 10)
theorem t117022_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,6,8,10,5] [] [] t117022 = true := by
  decide +kernel
def t117021 : CertTree := (.branch false t154649 [(2,t154650),(8,t154651)])
theorem t117021_ok : checkTreeNode 11 72 11 [1,3,0,10,2,7,6,8,0,5] [] [] t117021 = true := by
  dsimp only [t117021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154649_ok,t154650_ok,t154651_ok]
  decide +kernel
def t117020 : CertTree := (.conflictDup 0 3 6 8)
theorem t117020_ok : checkTreeNode 11 72 11 [1,3,10,0,2,7,6,8,0,5] [] [] t117020 = true := by
  decide +kernel
def t117019 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t117019_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,6,8,0,5] [10] [] t117019 = true := by
  decide +kernel
def t117018 : CertTree := (.branch false t154646 [(2,t154647),(5,t154648)])
theorem t117018_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,6,10,8,5] [] [] t117018 = true := by
  dsimp only [t117018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154646_ok,t154647_ok,t154648_ok]
  decide +kernel
def t117017 : CertTree := (.branch false t154643 [(2,t154644),(7,t154645)])
theorem t117017_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,6,0,8,5] [] [] t117017 = true := by
  dsimp only [t117017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154643_ok,t154644_ok,t154645_ok]
  decide +kernel
def t117016 : CertTree := (.conflictDup 1 3 8 10)
theorem t117016_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,6,0,8,5] [] [] t117016 = true := by
  decide +kernel
def t117015 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t117015_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,6,0,8,5] [10] [] t117015 = true := by
  decide +kernel
def t117014 : CertTree := (.branch false t154640 [(2,t154641),(5,t154642)])
theorem t117014_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,6,8,10,5] [] [] t117014 = true := by
  dsimp only [t117014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154640_ok,t154641_ok,t154642_ok]
  decide +kernel
def t117013 : CertTree := (.branch false t154637 [(2,t154638),(8,t154639)])
theorem t117013_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,6,8,0,5] [] [] t117013 = true := by
  dsimp only [t117013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154637_ok,t154638_ok,t154639_ok]
  decide +kernel
def t117012 : CertTree := (.conflictDup 0 3 6 8)
theorem t117012_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,6,8,0,5] [] [] t117012 = true := by
  decide +kernel
def t117011 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t117011_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,6,8,0,5] [10] [] t117011 = true := by
  decide +kernel
def t117010 : CertTree := (.advance 0 3 t154636)
theorem t117010_ok : checkTreeNode 11 72 11 [1,3,7,0,2,0,6,9,8,5] [] [] t117010 = true := by
  dsimp only [t117010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154636_ok]
  decide +kernel
def t78539 : CertTree := (.branch false t117071 [(2,t117072),(3,t117073)])
theorem t78539_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,8,6,7,5] [] [] t78539 = true := by
  dsimp only [t78539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117071_ok,t117072_ok,t117073_ok]
  decide +kernel
def t78538 : CertTree := (.branch false t117068 [(2,t117069),(5,t117070)])
theorem t78538_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,8,6,7,5] [] [] t78538 = true := by
  dsimp only [t78538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117068_ok,t117069_ok,t117070_ok]
  decide +kernel
def t78537 : CertTree := (.conflictDup 1 3 8 10)
theorem t78537_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,8,6,7,5] [] [] t78537 = true := by
  decide +kernel
def t78536 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78536_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,8,6,7,5] [9] [] t78536 = true := by
  decide +kernel
def t78535 : CertTree := (.advance 4 6 t117067)
theorem t78535_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,9,6,7,5] [] [] t78535 = true := by
  dsimp only [t78535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117067_ok]
  decide +kernel
def t78534 : CertTree := (.advance 4 6 t117066)
theorem t78534_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,0,6,7,5] [] [] t78534 = true := by
  dsimp only [t78534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117066_ok]
  decide +kernel
def t78533 : CertTree := (.conflictDup 1 3 8 10)
theorem t78533_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,0,6,7,5] [] [] t78533 = true := by
  decide +kernel
def t78532 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t78532_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,0,6,7,5] [9] [] t78532 = true := by
  decide +kernel
def t78531 : CertTree := (.advance 3 5 t117065)
theorem t78531_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,9,6,7,5] [] [] t78531 = true := by
  dsimp only [t78531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117065_ok]
  decide +kernel
def t78530 : CertTree := (.advance 3 5 t117064)
theorem t78530_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,0,6,7,5] [] [] t78530 = true := by
  dsimp only [t78530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117064_ok]
  decide +kernel
def t78529 : CertTree := (.conflictDup 1 3 8 10)
theorem t78529_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,0,6,7,5] [] [] t78529 = true := by
  decide +kernel
def t78528 : CertTree := (.dual 10003 [(714,p 0x1544731431882c418820c2),(715,p 0x133c631431882c418820c2),(2142,p 0x1e318c)] [])
theorem t78528_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,0,6,7,5] [9] [] t78528 = true := by
  decide +kernel
def t78527 : CertTree := (.conflictDup 5 7 7 9)
theorem t78527_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,7,6,9,5] [] [] t78527 = true := by
  decide +kernel
def t78526 : CertTree := (.advance 4 6 t117063)
theorem t78526_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,7,6,0,5] [] [] t78526 = true := by
  dsimp only [t78526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117063_ok]
  decide +kernel
def t78525 : CertTree := (.conflictDup 0 3 6 8)
theorem t78525_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,7,6,0,5] [] [] t78525 = true := by
  decide +kernel
def t78524 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t78524_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,7,6,0,5] [9] [] t78524 = true := by
  decide +kernel
def t78523 : CertTree := (.advance 3 5 t117062)
theorem t78523_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,7,6,9,5] [] [] t78523 = true := by
  dsimp only [t78523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117062_ok]
  decide +kernel
def t78522 : CertTree := (.advance 3 5 t117061)
theorem t78522_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,7,6,0,5] [] [] t78522 = true := by
  dsimp only [t78522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117061_ok]
  decide +kernel
def t78521 : CertTree := (.conflictDup 0 3 6 8)
theorem t78521_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,7,6,0,5] [] [] t78521 = true := by
  decide +kernel
def t78520 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t78520_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,7,6,0,5] [9] [] t78520 = true := by
  decide +kernel
def t78519 : CertTree := (.branch false t117058 [(3,t117059),(5,t117060)])
theorem t78519_ok : checkTreeNode 11 72 10 [1,3,8,0,2,0,7,6,9,5] [] [] t78519 = true := by
  dsimp only [t78519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117058_ok,t117059_ok,t117060_ok]
  decide +kernel
def t78518 : CertTree := (.conflictDup 1 3 4 6)
theorem t78518_ok : checkTreeNode 11 72 10 [1,3,8,0,2,9,7,6,0,5] [] [] t78518 = true := by
  decide +kernel
def t78517 : CertTree := (.conflictDup 1 3 3 5)
theorem t78517_ok : checkTreeNode 11 72 10 [1,3,8,9,2,0,7,6,0,5] [] [] t78517 = true := by
  decide +kernel
def t78516 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t78516_ok : checkTreeNode 11 72 10 [1,3,8,0,2,0,7,6,0,5] [9] [] t78516 = true := by
  decide +kernel
def t78515 : CertTree := (.branch false t117054 [(2,t117055),(3,t117056),(6,t117057)])
theorem t78515_ok : checkTreeNode 11 72 10 [1,3,0,0,2,7,0,6,8,5] [] [] t78515 = true := by
  dsimp only [t78515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117054_ok,t117055_ok,t117056_ok,t117057_ok]
  decide +kernel
def t78514 : CertTree := (.branch false t117050 [(2,t117051),(3,t117052),(8,t117053)])
theorem t78514_ok : checkTreeNode 11 72 10 [1,3,0,0,2,7,8,6,0,5] [] [] t78514 = true := by
  dsimp only [t78514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117050_ok,t117051_ok,t117052_ok,t117053_ok]
  decide +kernel
def t78513 : CertTree := (.advance 3 5 t117049)
theorem t78513_ok : checkTreeNode 11 72 10 [1,3,0,8,2,7,0,6,0,5] [] [] t78513 = true := by
  dsimp only [t78513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117049_ok]
  decide +kernel
def t78512 : CertTree := (.branch false t117045 [(3,t117046),(6,t117047),(8,t117048)])
theorem t78512_ok : checkTreeNode 11 72 10 [1,3,8,0,2,7,0,6,0,5] [] [] t78512 = true := by
  dsimp only [t78512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117045_ok,t117046_ok,t117047_ok,t117048_ok]
  decide +kernel
def t78511 : CertTree := (.branch false t117041 [(2,t117042),(5,t117043),(6,t117044)])
theorem t78511_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,0,6,8,5] [] [] t78511 = true := by
  dsimp only [t78511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117041_ok,t117042_ok,t117043_ok,t117044_ok]
  decide +kernel
def t78510 : CertTree := (.branch false t117037 [(2,t117038),(5,t117039),(8,t117040)])
theorem t78510_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,8,6,0,5] [] [] t78510 = true := by
  dsimp only [t78510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117037_ok,t117038_ok,t117039_ok,t117040_ok]
  decide +kernel
def t78509 : CertTree := (.advance 4 6 t117036)
theorem t78509_ok : checkTreeNode 11 72 10 [1,3,0,7,2,8,0,6,0,5] [] [] t78509 = true := by
  dsimp only [t78509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117036_ok]
  decide +kernel
def t78508 : CertTree := (.advance 1 3 t117035)
theorem t78508_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,9,6,8,5] [] [] t78508 = true := by
  dsimp only [t78508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117035_ok]
  decide +kernel
def t78507 : CertTree := (.conflictDup 0 3 4 6)
theorem t78507_ok : checkTreeNode 11 72 10 [1,3,7,0,2,9,0,6,8,5] [] [] t78507 = true := by
  decide +kernel
def t78506 : CertTree := (.conflictDup 1 4 7 10)
theorem t78506_ok : checkTreeNode 11 72 10 [1,3,7,9,2,0,0,6,8,5] [] [] t78506 = true := by
  decide +kernel
def t78505 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t78505_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,0,6,8,5] [9] [] t78505 = true := by
  decide +kernel
def t78504 : CertTree := (.conflictDup 6 8 8 10)
theorem t78504_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,8,6,9,5] [] [] t78504 = true := by
  decide +kernel
def t78503 : CertTree := (.conflictDup 0 3 4 6)
theorem t78503_ok : checkTreeNode 11 72 10 [1,3,7,0,2,9,8,6,0,5] [] [] t78503 = true := by
  decide +kernel
def t78502 : CertTree := (.conflictDup 0 3 3 5)
theorem t78502_ok : checkTreeNode 11 72 10 [1,3,7,9,2,0,8,6,0,5] [] [] t78502 = true := by
  decide +kernel
def t78501 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t78501_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,8,6,0,5] [9] [] t78501 = true := by
  decide +kernel
def t78500 : CertTree := (.conflictDup 5 7 7 9)
theorem t78500_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,6,8,7,5] [] [] t78500 = true := by
  decide +kernel
def t78499 : CertTree := (.branch false t117032 [(2,t117033),(5,t117034)])
theorem t78499_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,6,8,7,5] [] [] t78499 = true := by
  dsimp only [t78499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117032_ok,t117033_ok,t117034_ok]
  decide +kernel
def t78498 : CertTree := (.conflictDup 1 3 8 10)
theorem t78498_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,6,8,7,5] [] [] t78498 = true := by
  decide +kernel
def t78497 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78497_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,6,8,7,5] [9] [] t78497 = true := by
  decide +kernel
def t78496 : CertTree := (.conflictDup 4 7 7 9)
theorem t78496_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,6,9,7,5] [] [] t78496 = true := by
  decide +kernel
def t78495 : CertTree := (.advance 4 6 t117031)
theorem t78495_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,6,0,7,5] [] [] t78495 = true := by
  dsimp only [t78495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117031_ok]
  decide +kernel
def t78494 : CertTree := (.conflictDup 1 3 8 10)
theorem t78494_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,6,0,7,5] [] [] t78494 = true := by
  decide +kernel
def t78493 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t78493_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,6,0,7,5] [9] [] t78493 = true := by
  decide +kernel
def t78492 : CertTree := (.advance 3 5 t117030)
theorem t78492_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,6,9,7,5] [] [] t78492 = true := by
  dsimp only [t78492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117030_ok]
  decide +kernel
def t78491 : CertTree := (.advance 3 5 t117029)
theorem t78491_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,6,0,7,5] [] [] t78491 = true := by
  dsimp only [t78491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117029_ok]
  decide +kernel
def t78490 : CertTree := (.conflictDup 1 3 8 10)
theorem t78490_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,6,0,7,5] [] [] t78490 = true := by
  decide +kernel
def t78489 : CertTree := (.dual 9 [(1,p 0x2a4a0e44831439882c518828c2),(1,p 0x8420318c)] [])
theorem t78489_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,6,0,7,5] [9] [] t78489 = true := by
  decide +kernel
def t78488 : CertTree := (.conflictDup 5 7 8 10)
theorem t78488_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,6,7,9,5] [] [] t78488 = true := by
  decide +kernel
def t78487 : CertTree := (.advance 4 6 t117028)
theorem t78487_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,6,7,0,5] [] [] t78487 = true := by
  dsimp only [t78487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117028_ok]
  decide +kernel
def t78486 : CertTree := (.conflictDup 0 3 6 8)
theorem t78486_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,6,7,0,5] [] [] t78486 = true := by
  decide +kernel
def t78485 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t78485_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,6,7,0,5] [9] [] t78485 = true := by
  decide +kernel
def t78484 : CertTree := (.advance 3 5 t117027)
theorem t78484_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,6,7,9,5] [] [] t78484 = true := by
  dsimp only [t78484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117027_ok]
  decide +kernel
def t78483 : CertTree := (.advance 3 5 t117026)
theorem t78483_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,6,7,0,5] [] [] t78483 = true := by
  dsimp only [t78483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117026_ok]
  decide +kernel
def t78482 : CertTree := (.conflictDup 0 3 6 8)
theorem t78482_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,6,7,0,5] [] [] t78482 = true := by
  decide +kernel
def t78481 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t78481_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,6,7,0,5] [9] [] t78481 = true := by
  decide +kernel
def t78480 : CertTree := (.branch false t117023 [(3,t117024),(5,t117025)])
theorem t78480_ok : checkTreeNode 11 72 10 [1,3,8,0,2,0,6,7,9,5] [] [] t78480 = true := by
  dsimp only [t78480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117023_ok,t117024_ok,t117025_ok]
  decide +kernel
def t78479 : CertTree := (.conflictDup 1 3 4 6)
theorem t78479_ok : checkTreeNode 11 72 10 [1,3,8,0,2,9,6,7,0,5] [] [] t78479 = true := by
  decide +kernel
def t78478 : CertTree := (.conflictDup 1 3 3 5)
theorem t78478_ok : checkTreeNode 11 72 10 [1,3,8,9,2,0,6,7,0,5] [] [] t78478 = true := by
  decide +kernel
def t78477 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t78477_ok : checkTreeNode 11 72 10 [1,3,8,0,2,0,6,7,0,5] [9] [] t78477 = true := by
  decide +kernel
def t78476 : CertTree := (.branch false t117019 [(2,t117020),(3,t117021),(8,t117022)])
theorem t78476_ok : checkTreeNode 11 72 10 [1,3,0,0,2,7,6,8,0,5] [] [] t78476 = true := by
  dsimp only [t78476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117019_ok,t117020_ok,t117021_ok,t117022_ok]
  decide +kernel
def t78475 : CertTree := (.branch false t117015 [(2,t117016),(5,t117017),(7,t117018)])
theorem t78475_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,6,0,8,5] [] [] t78475 = true := by
  dsimp only [t78475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117015_ok,t117016_ok,t117017_ok,t117018_ok]
  decide +kernel
def t78474 : CertTree := (.branch false t117011 [(2,t117012),(5,t117013),(8,t117014)])
theorem t78474_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,6,8,0,5] [] [] t78474 = true := by
  dsimp only [t78474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117011_ok,t117012_ok,t117013_ok,t117014_ok]
  decide +kernel
def t78473 : CertTree := (.advance 1 3 t117010)
theorem t78473_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,6,9,8,5] [] [] t78473 = true := by
  dsimp only [t78473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117010_ok]
  decide +kernel
def t78472 : CertTree := (.conflictDup 0 3 4 6)
theorem t78472_ok : checkTreeNode 11 72 10 [1,3,7,0,2,9,6,0,8,5] [] [] t78472 = true := by
  decide +kernel
def t78471 : CertTree := (.conflictDup 0 3 3 5)
theorem t78471_ok : checkTreeNode 11 72 10 [1,3,7,9,2,0,6,0,8,5] [] [] t78471 = true := by
  decide +kernel
def t78470 : CertTree := (.dual 8 [(1,p 0x2a420e3c731458a41852082902),(4,p 0x8420318c)] [])
theorem t78470_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,6,0,8,5] [9] [] t78470 = true := by
  decide +kernel
def t78469 : CertTree := (.conflictDup 6 8 8 10)
theorem t78469_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,6,8,9,5] [] [] t78469 = true := by
  decide +kernel
def t78468 : CertTree := (.conflictDup 0 3 4 6)
theorem t78468_ok : checkTreeNode 11 72 10 [1,3,7,0,2,9,6,8,0,5] [] [] t78468 = true := by
  decide +kernel
def t78467 : CertTree := (.conflictDup 0 3 3 5)
theorem t78467_ok : checkTreeNode 11 72 10 [1,3,7,9,2,0,6,8,0,5] [] [] t78467 = true := by
  decide +kernel
def t78466 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t78466_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,6,8,0,5] [9] [] t78466 = true := by
  decide +kernel
def t45109 : CertTree := (.branch false t78536 [(2,t78537),(3,t78538),(5,t78539)])
theorem t45109_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,8,6,7,5] [] [] t45109 = true := by
  dsimp only [t45109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78536_ok,t78537_ok,t78538_ok,t78539_ok]
  decide +kernel
def t45108 : CertTree := (.branch false t78532 [(2,t78533),(3,t78534),(6,t78535)])
theorem t45108_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,0,6,7,5] [] [] t45108 = true := by
  dsimp only [t45108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78532_ok,t78533_ok,t78534_ok,t78535_ok]
  decide +kernel
def t45107 : CertTree := (.branch false t78528 [(2,t78529),(5,t78530),(6,t78531)])
theorem t45107_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,0,6,7,5] [] [] t45107 = true := by
  dsimp only [t45107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78528_ok,t78529_ok,t78530_ok,t78531_ok]
  decide +kernel
def t45106 : CertTree := (.conflictDup 0 3 8 10)
theorem t45106_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,0,6,7,5] [] [] t45106 = true := by
  decide +kernel
def t45105 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t45105_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,0,6,7,5] [8] [] t45105 = true := by
  decide +kernel
def t45104 : CertTree := (.conflictDup 6 8 8 10)
theorem t45104_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,7,6,8,5] [] [] t45104 = true := by
  decide +kernel
def t45103 : CertTree := (.branch false t78524 [(2,t78525),(3,t78526),(8,t78527)])
theorem t45103_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,7,6,0,5] [] [] t45103 = true := by
  dsimp only [t45103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78524_ok,t78525_ok,t78526_ok,t78527_ok]
  decide +kernel
def t45102 : CertTree := (.branch false t78520 [(2,t78521),(5,t78522),(8,t78523)])
theorem t45102_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,7,6,0,5] [] [] t45102 = true := by
  dsimp only [t45102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78520_ok,t78521_ok,t78522_ok,t78523_ok]
  decide +kernel
def t45101 : CertTree := (.branch false t78516 [(3,t78517),(5,t78518),(8,t78519)])
theorem t45101_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,7,6,0,5] [] [] t45101 = true := by
  dsimp only [t45101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78516_ok,t78517_ok,t78518_ok,t78519_ok]
  decide +kernel
def t45100 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t45100_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,7,6,0,5] [8] [] t45100 = true := by
  decide +kernel
def t45099 : CertTree := (.advance 4 6 t78515)
theorem t45099_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,0,6,8,5] [] [] t45099 = true := by
  dsimp only [t45099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78515_ok]
  decide +kernel
def t45098 : CertTree := (.advance 4 6 t78514)
theorem t45098_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,8,6,0,5] [] [] t45098 = true := by
  dsimp only [t45098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78514_ok]
  decide +kernel
def t45097 : CertTree := (.advance 4 6 t78513)
theorem t45097_ok : checkTreeNode 11 72 9 [1,3,0,8,2,7,0,6,0,5] [] [] t45097 = true := by
  dsimp only [t45097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78513_ok]
  decide +kernel
def t45096 : CertTree := (.advance 4 6 t78512)
theorem t45096_ok : checkTreeNode 11 72 9 [1,3,8,0,2,7,0,6,0,5] [] [] t45096 = true := by
  dsimp only [t45096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78512_ok]
  decide +kernel
def t45095 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t45095_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,0,6,0,5] [8] [] t45095 = true := by
  decide +kernel
def t45094 : CertTree := (.advance 3 5 t78511)
theorem t45094_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,0,6,8,5] [] [] t45094 = true := by
  dsimp only [t45094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78511_ok]
  decide +kernel
def t45093 : CertTree := (.advance 3 5 t78510)
theorem t45093_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,8,6,0,5] [] [] t45093 = true := by
  dsimp only [t45093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78510_ok]
  decide +kernel
def t45092 : CertTree := (.advance 3 5 t78509)
theorem t45092_ok : checkTreeNode 11 72 9 [1,3,0,7,2,8,0,6,0,5] [] [] t45092 = true := by
  dsimp only [t45092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78509_ok]
  decide +kernel
def t45091 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t45091_ok : checkTreeNode 11 72 9 [1,3,8,7,2,0,0,6,0,5] [] [] t45091 = true := by
  decide +kernel
def t45090 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t45090_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,0,6,0,5] [8] [] t45090 = true := by
  decide +kernel
def t45089 : CertTree := (.branch false t78505 [(3,t78506),(5,t78507),(6,t78508)])
theorem t45089_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,0,6,8,5] [] [] t45089 = true := by
  dsimp only [t45089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78505_ok,t78506_ok,t78507_ok,t78508_ok]
  decide +kernel
def t45088 : CertTree := (.branch false t78501 [(3,t78502),(5,t78503),(8,t78504)])
theorem t45088_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,8,6,0,5] [] [] t45088 = true := by
  dsimp only [t45088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78501_ok,t78502_ok,t78503_ok,t78504_ok]
  decide +kernel
def t45087 : CertTree := (.conflictDup 1 3 4 6)
theorem t45087_ok : checkTreeNode 11 72 9 [1,3,7,0,2,8,0,6,0,5] [] [] t45087 = true := by
  decide +kernel
def t45086 : CertTree := (.conflictDup 1 3 3 5)
theorem t45086_ok : checkTreeNode 11 72 9 [1,3,7,8,2,0,0,6,0,5] [] [] t45086 = true := by
  decide +kernel
def t45085 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t45085_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,0,6,0,5] [8] [] t45085 = true := by
  decide +kernel
def t45084 : CertTree := (.branch false t78497 [(2,t78498),(3,t78499),(5,t78500)])
theorem t45084_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,6,8,7,5] [] [] t45084 = true := by
  dsimp only [t45084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78497_ok,t78498_ok,t78499_ok,t78500_ok]
  decide +kernel
def t45083 : CertTree := (.branch false t78493 [(2,t78494),(3,t78495),(7,t78496)])
theorem t45083_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,6,0,7,5] [] [] t45083 = true := by
  dsimp only [t45083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78493_ok,t78494_ok,t78495_ok,t78496_ok]
  decide +kernel
def t45082 : CertTree := (.branch false t78489 [(2,t78490),(5,t78491),(7,t78492)])
theorem t45082_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,6,0,7,5] [] [] t45082 = true := by
  dsimp only [t45082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78489_ok,t78490_ok,t78491_ok,t78492_ok]
  decide +kernel
def t45081 : CertTree := (.conflictDup 0 3 8 10)
theorem t45081_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,6,0,7,5] [] [] t45081 = true := by
  decide +kernel
def t45080 : CertTree := (.dual 10003 [(556,p 0x54a41c88e628f2c518828c2),(1666,p 0x4c841c78c628b1c318818c2),(1111,p 0x1084063182108)] [])
theorem t45080_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,6,0,7,5] [8] [] t45080 = true := by
  decide +kernel
def t45079 : CertTree := (.conflictDup 6 8 8 10)
theorem t45079_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,6,7,8,5] [] [] t45079 = true := by
  decide +kernel
def t45078 : CertTree := (.branch false t78485 [(2,t78486),(3,t78487),(8,t78488)])
theorem t45078_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,6,7,0,5] [] [] t45078 = true := by
  dsimp only [t45078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78485_ok,t78486_ok,t78487_ok,t78488_ok]
  decide +kernel
def t45077 : CertTree := (.branch false t78481 [(2,t78482),(5,t78483),(8,t78484)])
theorem t45077_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,6,7,0,5] [] [] t45077 = true := by
  dsimp only [t45077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78481_ok,t78482_ok,t78483_ok,t78484_ok]
  decide +kernel
def t45076 : CertTree := (.branch false t78477 [(3,t78478),(5,t78479),(8,t78480)])
theorem t45076_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,6,7,0,5] [] [] t45076 = true := by
  dsimp only [t45076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78477_ok,t78478_ok,t78479_ok,t78480_ok]
  decide +kernel
def t45075 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t45075_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,6,7,0,5] [8] [] t45075 = true := by
  decide +kernel
def t45074 : CertTree := (.conflictDup 5 7 8 10)
theorem t45074_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,6,0,8,5] [] [] t45074 = true := by
  decide +kernel
def t45073 : CertTree := (.advance 4 6 t78476)
theorem t45073_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,6,8,0,5] [] [] t45073 = true := by
  dsimp only [t45073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78476_ok]
  decide +kernel
def t45072 : CertTree := (.dual 9998 [(769,p 0x555290712830941442083c618830c2),(1539,p 0x264210),(2307,p 0x4a52)] [])
theorem t45072_ok : checkTreeNode 11 72 9 [1,3,0,8,2,7,6,0,0,5] [] [] t45072 = true := by
  decide +kernel
def t45071 : CertTree := (.dual 10005 [(385,p 0x555290710830841478e41862083102),(769,p 0x1544841c2908),(2308,p 0x1544841c2108),(769,p 0x5484202108)] [])
theorem t45071_ok : checkTreeNode 11 72 9 [1,3,8,0,2,7,6,0,0,5] [] [] t45071 = true := by
  decide +kernel
def t45070 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t45070_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,6,0,0,5] [8] [] t45070 = true := by
  decide +kernel
def t45069 : CertTree := (.advance 3 5 t78475)
theorem t45069_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,6,0,8,5] [] [] t45069 = true := by
  dsimp only [t45069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78475_ok]
  decide +kernel
def t45068 : CertTree := (.advance 3 5 t78474)
theorem t45068_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,6,8,0,5] [] [] t45068 = true := by
  dsimp only [t45068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78474_ok]
  decide +kernel
def t45067 : CertTree := (.dual 9998 [(769,p 0x555290712830941442083c618830c2),(1539,p 0x264210),(2307,p 0x4a52)] [])
theorem t45067_ok : checkTreeNode 11 72 9 [1,3,0,7,2,8,6,0,0,5] [] [] t45067 = true := by
  decide +kernel
def t45066 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t45066_ok : checkTreeNode 11 72 9 [1,3,8,7,2,0,6,0,0,5] [] [] t45066 = true := by
  decide +kernel
def t45065 : CertTree := (.dual 9 [(1,p 0xaaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t45065_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,6,0,0,5] [8] [] t45065 = true := by
  decide +kernel
def t45064 : CertTree := (.branch false t78470 [(3,t78471),(5,t78472),(7,t78473)])
theorem t45064_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,6,0,8,5] [] [] t45064 = true := by
  dsimp only [t45064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78470_ok,t78471_ok,t78472_ok,t78473_ok]
  decide +kernel
def t45063 : CertTree := (.branch false t78466 [(3,t78467),(5,t78468),(8,t78469)])
theorem t45063_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,6,8,0,5] [] [] t45063 = true := by
  dsimp only [t45063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78466_ok,t78467_ok,t78468_ok,t78469_ok]
  decide +kernel
def t45062 : CertTree := (.conflictDup 1 3 4 6)
theorem t45062_ok : checkTreeNode 11 72 9 [1,3,7,0,2,8,6,0,0,5] [] [] t45062 = true := by
  decide +kernel
def t45061 : CertTree := (.conflictDup 1 3 3 5)
theorem t45061_ok : checkTreeNode 11 72 9 [1,3,7,8,2,0,6,0,0,5] [] [] t45061 = true := by
  decide +kernel
def t45060 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t45060_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,6,0,0,5] [8] [] t45060 = true := by
  decide +kernel
def t22131 : CertTree := (.branch false t45105 [(2,t45106),(3,t45107),(5,t45108),(6,t45109)])
theorem t22131_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,0,6,7,5] [] [] t22131 = true := by
  dsimp only [t22131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45105_ok,t45106_ok,t45107_ok,t45108_ok,t45109_ok]
  decide +kernel
def t22130 : CertTree := (.branch false t45100 [(2,t45101),(3,t45102),(5,t45103),(8,t45104)])
theorem t22130_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,7,6,0,5] [] [] t22130 = true := by
  dsimp only [t22130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45100_ok,t45101_ok,t45102_ok,t45103_ok,t45104_ok]
  decide +kernel
def t22129 : CertTree := (.branch false t45095 [(2,t45096),(3,t45097),(6,t45098),(8,t45099)])
theorem t22129_ok : checkTreeNode 11 72 8 [1,3,0,0,2,7,0,6,0,5] [] [] t22129 = true := by
  dsimp only [t22129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45095_ok,t45096_ok,t45097_ok,t45098_ok,t45099_ok]
  decide +kernel
def t22128 : CertTree := (.branch false t45090 [(2,t45091),(5,t45092),(6,t45093),(8,t45094)])
theorem t22128_ok : checkTreeNode 11 72 8 [1,3,0,7,2,0,0,6,0,5] [] [] t22128 = true := by
  dsimp only [t22128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45090_ok,t45091_ok,t45092_ok,t45093_ok,t45094_ok]
  decide +kernel
def t22127 : CertTree := (.branch false t45085 [(3,t45086),(5,t45087),(6,t45088),(8,t45089)])
theorem t22127_ok : checkTreeNode 11 72 8 [1,3,7,0,2,0,0,6,0,5] [] [] t22127 = true := by
  dsimp only [t22127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45085_ok,t45086_ok,t45087_ok,t45088_ok,t45089_ok]
  decide +kernel
def t22126 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t22126_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,0,6,0,5] [7] [] t22126 = true := by
  decide +kernel
def t22125 : CertTree := (.branch false t45080 [(2,t45081),(3,t45082),(5,t45083),(7,t45084)])
theorem t22125_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,6,0,7,5] [] [] t22125 = true := by
  dsimp only [t22125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45080_ok,t45081_ok,t45082_ok,t45083_ok,t45084_ok]
  decide +kernel
def t22124 : CertTree := (.branch false t45075 [(2,t45076),(3,t45077),(5,t45078),(8,t45079)])
theorem t22124_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,6,7,0,5] [] [] t22124 = true := by
  dsimp only [t22124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45075_ok,t45076_ok,t45077_ok,t45078_ok,t45079_ok]
  decide +kernel
def t22123 : CertTree := (.branch false t45070 [(2,t45071),(3,t45072),(7,t45073),(8,t45074)])
theorem t22123_ok : checkTreeNode 11 72 8 [1,3,0,0,2,7,6,0,0,5] [] [] t22123 = true := by
  dsimp only [t22123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45070_ok,t45071_ok,t45072_ok,t45073_ok,t45074_ok]
  decide +kernel
def t22122 : CertTree := (.branch false t45065 [(2,t45066),(5,t45067),(7,t45068),(8,t45069)])
theorem t22122_ok : checkTreeNode 11 72 8 [1,3,0,7,2,0,6,0,0,5] [] [] t22122 = true := by
  dsimp only [t22122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45065_ok,t45066_ok,t45067_ok,t45068_ok,t45069_ok]
  decide +kernel
def t22121 : CertTree := (.branch false t45060 [(3,t45061),(5,t45062),(7,t45063),(8,t45064)])
theorem t22121_ok : checkTreeNode 11 72 8 [1,3,7,0,2,0,6,0,0,5] [] [] t22121 = true := by
  dsimp only [t22121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45060_ok,t45061_ok,t45062_ok,t45063_ok,t45064_ok]
  decide +kernel
def t22120 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t22120_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,6,0,0,5] [7] [] t22120 = true := by
  decide +kernel
def t8398 : CertTree := (.branch false t22126 [(2,t22127),(3,t22128),(5,t22129),(6,t22130),(8,t22131)])
theorem t8398_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,0,6,0,5] [] [] t8398 = true := by
  dsimp only [t8398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22126_ok,t22127_ok,t22128_ok,t22129_ok,t22130_ok,t22131_ok]
  decide +kernel
def t8397 : CertTree := (.branch false t22120 [(2,t22121),(3,t22122),(5,t22123),(7,t22124),(8,t22125)])
theorem t8397_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,6,0,0,5] [] [] t8397 = true := by
  dsimp only [t8397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22120_ok,t22121_ok,t22122_ok,t22123_ok,t22124_ok,t22125_ok]
  decide +kernel
end Pure11L72
