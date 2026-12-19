import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t216575 : CertTree := (.conflictDup 3 6 7 9)
theorem t216575_ok : checkTreeNode 11 72 14 [8,1,0,3,7,5,11,13,2,4] [] [] t216575 = true := by
  decide +kernel
def t216574 : CertTree := (.conflictDup 2 4 5 7)
theorem t216574_ok : checkTreeNode 11 72 14 [8,1,13,3,7,5,11,0,2,4] [] [] t216574 = true := by
  decide +kernel
def t216573 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216573_ok : checkTreeNode 11 72 14 [8,1,0,3,7,5,11,0,2,4] [13] [] t216573 = true := by
  decide +kernel
def t216572 : CertTree := (.conflictDup 1 4 7 10)
theorem t216572_ok : checkTreeNode 11 72 14 [5,1,13,3,11,4,12,8,2,7] [] [] t216572 = true := by
  decide +kernel
def t216571 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216571_ok : checkTreeNode 11 72 14 [5,1,0,3,11,4,12,8,2,7] [13] [] t216571 = true := by
  decide +kernel
def t200573 : CertTree := (.branch false t216573 [(2,t216574),(7,t216575)])
theorem t200573_ok : checkTreeNode 11 72 13 [8,1,0,3,7,5,11,0,2,4] [] [] t200573 = true := by
  dsimp only [t200573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216573_ok,t216574_ok,t216575_ok]
  decide +kernel
def t200572 : CertTree := (.branch false t216571 [(2,t216572)])
theorem t200572_ok : checkTreeNode 11 72 13 [5,1,0,3,11,4,12,8,2,7] [] [] t200572 = true := by
  dsimp only [t200572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216571_ok,t216572_ok]
  decide +kernel
def t200571 : CertTree := (.conflictDup 2 4 4 6)
theorem t200571_ok : checkTreeNode 11 72 13 [5,1,12,3,11,4,0,8,2,7] [] [] t200571 = true := by
  decide +kernel
def t200570 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200570_ok : checkTreeNode 11 72 13 [5,1,0,3,11,4,0,8,2,7] [12] [] t200570 = true := by
  decide +kernel
def t173778 : CertTree := (.conflictDup 3 5 7 9)
theorem t173778_ok : checkTreeNode 11 72 12 [7,1,0,3,10,9,5,11,2,4] [] [] t173778 = true := by
  decide +kernel
def t173777 : CertTree := (.conflictDup 2 4 5 7)
theorem t173777_ok : checkTreeNode 11 72 12 [7,1,11,3,10,9,5,0,2,4] [] [] t173777 = true := by
  decide +kernel
def t173776 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173776_ok : checkTreeNode 11 72 12 [7,1,0,3,10,9,5,0,2,4] [11] [] t173776 = true := by
  decide +kernel
def t173775 : CertTree := (.conflictDup 3 6 6 10)
theorem t173775_ok : checkTreeNode 11 72 12 [7,1,0,3,9,10,5,11,2,4] [] [] t173775 = true := by
  decide +kernel
def t173774 : CertTree := (.conflictDup 1 4 5 7)
theorem t173774_ok : checkTreeNode 11 72 12 [7,1,11,3,9,10,5,0,2,4] [] [] t173774 = true := by
  decide +kernel
def t173773 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173773_ok : checkTreeNode 11 72 12 [7,1,0,3,9,10,5,0,2,4] [11] [] t173773 = true := by
  decide +kernel
def t173772 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4),(2,p 0x39ce)] [])
theorem t173772_ok : checkTreeNode 11 72 12 [8,1,0,3,7,5,0,11,2,4] [] [] t173772 = true := by
  decide +kernel
def t173771 : CertTree := (.advance 4 6 t200573)
theorem t173771_ok : checkTreeNode 11 72 12 [8,1,0,3,7,5,11,0,2,4] [] [] t173771 = true := by
  dsimp only [t173771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200573_ok]
  decide +kernel
def t173770 : CertTree := (.conflictDup 1 3 4 6)
theorem t173770_ok : checkTreeNode 11 72 12 [8,1,11,3,7,5,0,0,2,4] [] [] t173770 = true := by
  decide +kernel
def t173769 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173769_ok : checkTreeNode 11 72 12 [8,1,0,3,7,5,0,0,2,4] [11] [] t173769 = true := by
  decide +kernel
def t173768 : CertTree := (.conflictDup 4 6 7 10)
theorem t173768_ok : checkTreeNode 11 72 12 [7,1,0,3,11,5,9,10,2,4] [] [] t173768 = true := by
  decide +kernel
def t173767 : CertTree := (.conflictDup 1 3 7 9)
theorem t173767_ok : checkTreeNode 11 72 12 [7,1,11,3,0,5,9,10,2,4] [] [] t173767 = true := by
  decide +kernel
def t173766 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173766_ok : checkTreeNode 11 72 12 [7,1,0,3,0,5,9,10,2,4] [11] [] t173766 = true := by
  decide +kernel
def t173765 : CertTree := (.conflictDup 3 5 7 9)
theorem t173765_ok : checkTreeNode 11 72 12 [7,1,0,3,10,5,9,11,2,4] [] [] t173765 = true := by
  decide +kernel
def t173764 : CertTree := (.conflictDup 2 4 5 7)
theorem t173764_ok : checkTreeNode 11 72 12 [7,1,11,3,10,5,9,0,2,4] [] [] t173764 = true := by
  decide +kernel
def t173763 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173763_ok : checkTreeNode 11 72 12 [7,1,0,3,10,5,9,0,2,4] [11] [] t173763 = true := by
  decide +kernel
def t173762 : CertTree := (.conflictDup 3 6 7 10)
theorem t173762_ok : checkTreeNode 11 72 12 [7,1,0,3,9,5,10,11,2,4] [] [] t173762 = true := by
  decide +kernel
def t173761 : CertTree := (.conflictDup 1 4 5 7)
theorem t173761_ok : checkTreeNode 11 72 12 [7,1,11,3,9,5,10,0,2,4] [] [] t173761 = true := by
  decide +kernel
def t173760 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173760_ok : checkTreeNode 11 72 12 [7,1,0,3,9,5,10,0,2,4] [11] [] t173760 = true := by
  decide +kernel
def t173759 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t173759_ok : checkTreeNode 11 72 12 [5,1,0,3,0,4,11,8,2,7] [] [] t173759 = true := by
  decide +kernel
def t173758 : CertTree := (.branch false t200570 [(2,t200571),(6,t200572)])
theorem t173758_ok : checkTreeNode 11 72 12 [5,1,0,3,11,4,0,8,2,7] [] [] t173758 = true := by
  dsimp only [t173758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200570_ok,t200571_ok,t200572_ok]
  decide +kernel
def t173757 : CertTree := (.conflictDup 0 3 7 10)
theorem t173757_ok : checkTreeNode 11 72 12 [5,1,11,3,0,4,0,8,2,7] [] [] t173757 = true := by
  decide +kernel
def t173756 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173756_ok : checkTreeNode 11 72 12 [5,1,0,3,0,4,0,8,2,7] [11] [] t173756 = true := by
  decide +kernel
def t173755 : CertTree := (.conflictDup 3 5 7 9)
theorem t173755_ok : checkTreeNode 11 72 12 [5,1,0,3,10,4,8,11,2,7] [] [] t173755 = true := by
  decide +kernel
def t173754 : CertTree := (.conflictDup 1 3 5 7)
theorem t173754_ok : checkTreeNode 11 72 12 [5,1,11,3,10,4,8,0,2,7] [] [] t173754 = true := by
  decide +kernel
def t173753 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173753_ok : checkTreeNode 11 72 12 [5,1,0,3,10,4,8,0,2,7] [11] [] t173753 = true := by
  decide +kernel
def t139084 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t139084_ok : checkTreeNode 11 72 11 [7,1,0,3,0,9,5,10,2,4] [] [] t139084 = true := by
  decide +kernel
def t139083 : CertTree := (.branch false t173776 [(2,t173777),(7,t173778)])
theorem t139083_ok : checkTreeNode 11 72 11 [7,1,0,3,10,9,5,0,2,4] [] [] t139083 = true := by
  dsimp only [t139083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173776_ok,t173777_ok,t173778_ok]
  decide +kernel
def t139082 : CertTree := (.conflictDup 1 4 5 7)
theorem t139082_ok : checkTreeNode 11 72 11 [7,1,10,3,0,9,5,0,2,4] [] [] t139082 = true := by
  decide +kernel
def t139081 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139081_ok : checkTreeNode 11 72 11 [7,1,0,3,0,9,5,0,2,4] [10] [] t139081 = true := by
  decide +kernel
def t139080 : CertTree := (.conflictDup 3 5 7 9)
theorem t139080_ok : checkTreeNode 11 72 11 [7,1,0,3,9,0,5,10,2,4] [] [] t139080 = true := by
  decide +kernel
def t139079 : CertTree := (.branch false t173773 [(2,t173774),(7,t173775)])
theorem t139079_ok : checkTreeNode 11 72 11 [7,1,0,3,9,10,5,0,2,4] [] [] t139079 = true := by
  dsimp only [t139079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173773_ok,t173774_ok,t173775_ok]
  decide +kernel
def t139078 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t139078_ok : checkTreeNode 11 72 11 [7,1,10,3,9,0,5,0,2,4] [] [] t139078 = true := by
  decide +kernel
def t139077 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139077_ok : checkTreeNode 11 72 11 [7,1,0,3,9,0,5,0,2,4] [10] [] t139077 = true := by
  decide +kernel
def t139076 : CertTree := (.branch false t173769 [(2,t173770),(6,t173771),(7,t173772)])
theorem t139076_ok : checkTreeNode 11 72 11 [8,1,0,3,7,5,0,0,2,4] [] [] t139076 = true := by
  dsimp only [t139076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173769_ok,t173770_ok,t173771_ok,t173772_ok]
  decide +kernel
def t139075 : CertTree := (.conflictDup 5 7 7 10)
theorem t139075_ok : checkTreeNode 11 72 11 [7,1,0,3,0,5,10,9,2,4] [] [] t139075 = true := by
  decide +kernel
def t139074 : CertTree := (.conflictDup 4 6 7 10)
theorem t139074_ok : checkTreeNode 11 72 11 [7,1,0,3,10,5,0,9,2,4] [] [] t139074 = true := by
  decide +kernel
def t139073 : CertTree := (.conflictDup 1 3 7 9)
theorem t139073_ok : checkTreeNode 11 72 11 [7,1,10,3,0,5,0,9,2,4] [] [] t139073 = true := by
  decide +kernel
def t139072 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139072_ok : checkTreeNode 11 72 11 [7,1,0,3,0,5,0,9,2,4] [10] [] t139072 = true := by
  decide +kernel
def t139071 : CertTree := (.branch false t173766 [(2,t173767),(4,t173768)])
theorem t139071_ok : checkTreeNode 11 72 11 [7,1,0,3,0,5,9,10,2,4] [] [] t139071 = true := by
  dsimp only [t139071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173766_ok,t173767_ok,t173768_ok]
  decide +kernel
def t139070 : CertTree := (.branch false t173763 [(2,t173764),(7,t173765)])
theorem t139070_ok : checkTreeNode 11 72 11 [7,1,0,3,10,5,9,0,2,4] [] [] t139070 = true := by
  dsimp only [t139070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173763_ok,t173764_ok,t173765_ok]
  decide +kernel
def t139069 : CertTree := (.conflictDup 1 4 5 7)
theorem t139069_ok : checkTreeNode 11 72 11 [7,1,10,3,0,5,9,0,2,4] [] [] t139069 = true := by
  decide +kernel
def t139068 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139068_ok : checkTreeNode 11 72 11 [7,1,0,3,0,5,9,0,2,4] [10] [] t139068 = true := by
  decide +kernel
def t139067 : CertTree := (.conflictDup 3 5 7 9)
theorem t139067_ok : checkTreeNode 11 72 11 [7,1,0,3,9,5,0,10,2,4] [] [] t139067 = true := by
  decide +kernel
def t139066 : CertTree := (.branch false t173760 [(2,t173761),(7,t173762)])
theorem t139066_ok : checkTreeNode 11 72 11 [7,1,0,3,9,5,10,0,2,4] [] [] t139066 = true := by
  dsimp only [t139066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173760_ok,t173761_ok,t173762_ok]
  decide +kernel
def t139065 : CertTree := (.conflictDup 1 4 4 6)
theorem t139065_ok : checkTreeNode 11 72 11 [7,1,10,3,9,5,0,0,2,4] [] [] t139065 = true := by
  decide +kernel
def t139064 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139064_ok : checkTreeNode 11 72 11 [7,1,0,3,9,5,0,0,2,4] [10] [] t139064 = true := by
  decide +kernel
def t139063 : CertTree := (.branch false t173756 [(2,t173757),(4,t173758),(6,t173759)])
theorem t139063_ok : checkTreeNode 11 72 11 [5,1,0,3,0,4,0,8,2,7] [] [] t139063 = true := by
  dsimp only [t139063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173756_ok,t173757_ok,t173758_ok,t173759_ok]
  decide +kernel
def t139062 : CertTree := (.conflictDup 5 7 7 9)
theorem t139062_ok : checkTreeNode 11 72 11 [5,1,0,3,0,4,8,10,2,7] [] [] t139062 = true := by
  decide +kernel
def t139061 : CertTree := (.branch false t173753 [(2,t173754),(7,t173755)])
theorem t139061_ok : checkTreeNode 11 72 11 [5,1,0,3,10,4,8,0,2,7] [] [] t139061 = true := by
  dsimp only [t139061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173753_ok,t173754_ok,t173755_ok]
  decide +kernel
def t139060 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t139060_ok : checkTreeNode 11 72 11 [5,1,10,3,0,4,8,0,2,7] [] [] t139060 = true := by
  decide +kernel
def t139059 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139059_ok : checkTreeNode 11 72 11 [5,1,0,3,0,4,8,0,2,7] [10] [] t139059 = true := by
  decide +kernel
def t139058 : CertTree := (.conflictDup 4 6 7 9)
theorem t139058_ok : checkTreeNode 11 72 11 [5,1,0,3,8,4,0,10,2,7] [] [] t139058 = true := by
  decide +kernel
def t139057 : CertTree := (.dual 84 [(6,p 0x1529071483094144a0834618830c2),(1,p 0x54941c420c34618830c2)] [])
theorem t139057_ok : checkTreeNode 11 72 11 [5,1,0,3,8,4,10,0,2,7] [] [] t139057 = true := by
  decide +kernel
def t139056 : CertTree := (.conflictDup 1 3 3 5)
theorem t139056_ok : checkTreeNode 11 72 11 [5,1,10,3,8,4,0,0,2,7] [] [] t139056 = true := by
  decide +kernel
def t139055 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139055_ok : checkTreeNode 11 72 11 [5,1,0,3,8,4,0,0,2,7] [10] [] t139055 = true := by
  decide +kernel
def t100141 : CertTree := (.dual 4 [(1,p 0x3cd14a41220c4),(1,p 0x1a294a)] [])
theorem t100141_ok : checkTreeNode 11 72 10 [7,1,0,3,0,0,5,9,2,4] [] [] t100141 = true := by
  decide +kernel
def t100140 : CertTree := (.branch false t139081 [(2,t139082),(4,t139083),(7,t139084)])
theorem t100140_ok : checkTreeNode 11 72 10 [7,1,0,3,0,9,5,0,2,4] [] [] t100140 = true := by
  dsimp only [t100140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139081_ok,t139082_ok,t139083_ok,t139084_ok]
  decide +kernel
def t100139 : CertTree := (.branch false t139077 [(2,t139078),(5,t139079),(7,t139080)])
theorem t100139_ok : checkTreeNode 11 72 10 [7,1,0,3,9,0,5,0,2,4] [] [] t100139 = true := by
  dsimp only [t100139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139077_ok,t139078_ok,t139079_ok,t139080_ok]
  decide +kernel
def t100138 : CertTree := (.dual 5 [(1,p 0x54941c79a2948),(2,p 0x1a294a)] [])
theorem t100138_ok : checkTreeNode 11 72 10 [7,1,9,3,0,0,5,0,2,4] [] [] t100138 = true := by
  decide +kernel
def t100137 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t100137_ok : checkTreeNode 11 72 10 [7,1,0,3,0,0,5,0,2,4] [9] [] t100137 = true := by
  decide +kernel
def t100136 : CertTree := (.advance 3 5 t139076)
theorem t100136_ok : checkTreeNode 11 72 10 [8,1,0,3,7,5,0,0,2,4] [] [] t100136 = true := by
  dsimp only [t100136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139076_ok]
  decide +kernel
def t100135 : CertTree := (.branch false t139072 [(2,t139073),(4,t139074),(6,t139075)])
theorem t100135_ok : checkTreeNode 11 72 10 [7,1,0,3,0,5,0,9,2,4] [] [] t100135 = true := by
  dsimp only [t100135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139072_ok,t139073_ok,t139074_ok,t139075_ok]
  decide +kernel
def t100134 : CertTree := (.branch false t139068 [(2,t139069),(4,t139070),(7,t139071)])
theorem t100134_ok : checkTreeNode 11 72 10 [7,1,0,3,0,5,9,0,2,4] [] [] t100134 = true := by
  dsimp only [t100134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139068_ok,t139069_ok,t139070_ok,t139071_ok]
  decide +kernel
def t100133 : CertTree := (.branch false t139064 [(2,t139065),(6,t139066),(7,t139067)])
theorem t100133_ok : checkTreeNode 11 72 10 [7,1,0,3,9,5,0,0,2,4] [] [] t100133 = true := by
  dsimp only [t100133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139064_ok,t139065_ok,t139066_ok,t139067_ok]
  decide +kernel
def t100132 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t100132_ok : checkTreeNode 11 72 10 [7,1,9,3,0,5,0,0,2,4] [] [] t100132 = true := by
  decide +kernel
def t100131 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100131_ok : checkTreeNode 11 72 10 [7,1,0,3,0,5,0,0,2,4] [9] [] t100131 = true := by
  decide +kernel
def t100130 : CertTree := (.advance 7 9 t139063)
theorem t100130_ok : checkTreeNode 11 72 10 [5,1,0,3,0,4,0,8,2,7] [] [] t100130 = true := by
  dsimp only [t100130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139063_ok]
  decide +kernel
def t100129 : CertTree := (.branch false t139059 [(2,t139060),(4,t139061),(7,t139062)])
theorem t100129_ok : checkTreeNode 11 72 10 [5,1,0,3,0,4,8,0,2,7] [] [] t100129 = true := by
  dsimp only [t100129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139059_ok,t139060_ok,t139061_ok,t139062_ok]
  decide +kernel
def t100128 : CertTree := (.branch false t139055 [(2,t139056),(6,t139057),(7,t139058)])
theorem t100128_ok : checkTreeNode 11 72 10 [5,1,0,3,8,4,0,0,2,7] [] [] t100128 = true := by
  dsimp only [t100128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139055_ok,t139056_ok,t139057_ok,t139058_ok]
  decide +kernel
def t61771 : CertTree := (.branch false t100137 [(2,t100138),(4,t100139),(5,t100140),(7,t100141)])
theorem t61771_ok : checkTreeNode 11 72 9 [7,1,0,3,0,0,5,0,2,4] [] [] t61771 = true := by
  dsimp only [t61771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100137_ok,t100138_ok,t100139_ok,t100140_ok,t100141_ok]
  decide +kernel
def t61770 : CertTree := (.conflictDup 3 5 7 9)
theorem t61770_ok : checkTreeNode 11 72 9 [0,1,0,3,7,5,0,8,2,4] [] [] t61770 = true := by
  decide +kernel
def t61769 : CertTree := (.dual 9999 [(667,p 0xa94838941858a3109),(666,p 0xa9483884185883109),(4667,p 0x3)] [])
theorem t61769_ok : checkTreeNode 11 72 9 [0,1,0,3,7,5,8,0,2,4] [] [] t61769 = true := by
  decide +kernel
def t61768 : CertTree := (.conflictDup 1 4 4 6)
theorem t61768_ok : checkTreeNode 11 72 9 [0,1,8,3,7,5,0,0,2,4] [] [] t61768 = true := by
  decide +kernel
def t61767 : CertTree := (.advance 0 2 t100136)
theorem t61767_ok : checkTreeNode 11 72 9 [8,1,0,3,7,5,0,0,2,4] [] [] t61767 = true := by
  dsimp only [t61767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100136_ok]
  decide +kernel
def t61766 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t61766_ok : checkTreeNode 11 72 9 [0,1,0,3,7,5,0,0,2,4] [8] [] t61766 = true := by
  decide +kernel
def t61765 : CertTree := (.branch false t100131 [(2,t100132),(4,t100133),(6,t100134),(7,t100135)])
theorem t61765_ok : checkTreeNode 11 72 9 [7,1,0,3,0,5,0,0,2,4] [] [] t61765 = true := by
  dsimp only [t61765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100131_ok,t100132_ok,t100133_ok,t100134_ok,t100135_ok]
  decide +kernel
def t61764 : CertTree := (.advance 8 10 t100130)
theorem t61764_ok : checkTreeNode 11 72 9 [5,1,0,3,0,4,0,8,2,7] [] [] t61764 = true := by
  dsimp only [t61764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100130_ok]
  decide +kernel
def t61763 : CertTree := (.advance 8 10 t100129)
theorem t61763_ok : checkTreeNode 11 72 9 [5,1,0,3,0,4,8,0,2,7] [] [] t61763 = true := by
  dsimp only [t61763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100129_ok]
  decide +kernel
def t61762 : CertTree := (.advance 8 10 t100128)
theorem t61762_ok : checkTreeNode 11 72 9 [5,1,0,3,8,4,0,0,2,7] [] [] t61762 = true := by
  dsimp only [t61762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100128_ok]
  decide +kernel
def t61761 : CertTree := (.conflictDup 1 3 8 10)
theorem t61761_ok : checkTreeNode 11 72 9 [5,1,8,3,0,4,0,0,2,7] [] [] t61761 = true := by
  decide +kernel
def t61760 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t61760_ok : checkTreeNode 11 72 9 [5,1,0,3,0,4,0,0,2,7] [8] [] t61760 = true := by
  decide +kernel
def t31518 : CertTree := (.dual 10004 [(78,p 0x154c929068c310b),(310,p 0x133c62905883109),(620,p 0x133462905883109),(310,p 0x113462905883109),(232,p 0x34d18a4083185),(698,p 0x1a58a5205),(1861,p 0x3)] [])
theorem t31518_ok : checkTreeNode 11 72 8 [0,1,0,3,0,0,5,7,2,4] [] [] t31518 = true := by
  decide +kernel
def t31517 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t31517_ok : checkTreeNode 11 72 8 [0,1,0,3,0,7,5,0,2,4] [] [] t31517 = true := by
  decide +kernel
def t31516 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t31516_ok : checkTreeNode 11 72 8 [0,1,0,3,7,0,5,0,2,4] [] [] t31516 = true := by
  decide +kernel
def t31515 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a30a510b),(2,p 0x2a520e44f18a40a5189),(2,p 0x29081e68a5207),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t31515_ok : checkTreeNode 11 72 8 [0,1,7,3,0,0,5,0,2,4] [] [] t31515 = true := by
  decide +kernel
def t31514 : CertTree := (.advance 0 2 t61771)
theorem t31514_ok : checkTreeNode 11 72 8 [7,1,0,3,0,0,5,0,2,4] [] [] t31514 = true := by
  dsimp only [t31514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61771_ok]
  decide +kernel
def t31513 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t31513_ok : checkTreeNode 11 72 8 [0,1,0,3,0,0,5,0,2,4] [7] [] t31513 = true := by
  decide +kernel
def t31512 : CertTree := (.dual 4 [(1,p 0x2639cc3462904883105),(1,p 0x5)] [])
theorem t31512_ok : checkTreeNode 11 72 8 [0,1,0,3,0,5,0,7,2,4] [] [] t31512 = true := by
  decide +kernel
def t31511 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109)] [])
theorem t31511_ok : checkTreeNode 11 72 8 [0,1,0,3,0,5,7,0,2,4] [] [] t31511 = true := by
  decide +kernel
def t31510 : CertTree := (.branch false t61766 [(0,t61767),(2,t61768),(6,t61769),(7,t61770)])
theorem t31510_ok : checkTreeNode 11 72 8 [0,1,0,3,7,5,0,0,2,4] [] [] t31510 = true := by
  dsimp only [t31510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61766_ok,t61767_ok,t61768_ok,t61769_ok,t61770_ok]
  decide +kernel
def t31509 : CertTree := (.dual 30 [(1,p 0x55528e622394818a30a510b),(2,p 0x2aa90730f18a40a5189),(2,p 0x153c739868a5207),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t31509_ok : checkTreeNode 11 72 8 [0,1,7,3,0,5,0,0,2,4] [] [] t31509 = true := by
  decide +kernel
def t31508 : CertTree := (.advance 0 2 t61765)
theorem t31508_ok : checkTreeNode 11 72 8 [7,1,0,3,0,5,0,0,2,4] [] [] t31508 = true := by
  dsimp only [t31508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61765_ok]
  decide +kernel
def t31507 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t31507_ok : checkTreeNode 11 72 8 [0,1,0,3,0,5,0,0,2,4] [7] [] t31507 = true := by
  decide +kernel
def t31506 : CertTree := (.dual 50 [(2,p 0x2aa92628931068c310b),(1,p 0x2a88e628731068a310b),(2,p 0x2a78e628731058a310b),(25,p 0x3)] [])
theorem t31506_ok : checkTreeNode 11 72 8 [0,1,0,3,5,0,0,7,2,4] [] [] t31506 = true := by
  decide +kernel
def t31505 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t31505_ok : checkTreeNode 11 72 8 [0,1,0,3,5,0,7,0,2,4] [] [] t31505 = true := by
  decide +kernel
def t31504 : CertTree := (.dual 10000 [(227,p 0x55528e614728939068c310b),(682,p 0x55524e60e728739068c310b),(455,p 0xa8e7385),(4545,p 0x3)] [])
theorem t31504_ok : checkTreeNode 11 72 8 [0,1,0,3,5,7,0,0,2,4] [] [] t31504 = true := by
  decide +kernel
def t31503 : CertTree := (.conflictDup 1 3 3 5)
theorem t31503_ok : checkTreeNode 11 72 8 [0,1,7,3,5,0,0,0,2,4] [] [] t31503 = true := by
  decide +kernel
def t31502 : CertTree := (.conflictDup 0 2 3 5)
theorem t31502_ok : checkTreeNode 11 72 8 [7,1,0,3,5,0,0,0,2,4] [] [] t31502 = true := by
  decide +kernel
def t31501 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t31501_ok : checkTreeNode 11 72 8 [0,1,0,3,5,0,0,0,2,4] [7] [] t31501 = true := by
  decide +kernel
def t31500 : CertTree := (.branch false t61760 [(2,t61761),(4,t61762),(6,t61763),(7,t61764)])
theorem t31500_ok : checkTreeNode 11 72 8 [5,1,0,3,0,4,0,0,2,7] [] [] t31500 = true := by
  dsimp only [t31500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61760_ok,t61761_ok,t61762_ok,t61763_ok,t61764_ok]
  decide +kernel
def t31499 : CertTree := (.dual 10002 [(98,p 0x15294914a41528e626494834618830c2),(1275,p 0x15294914a41324e61a314824418820c2),(196,p 0x15294914a41320e61a314824418820c2),(2549,p 0x54a524294a)] [])
theorem t31499_ok : checkTreeNode 11 72 8 [5,1,0,3,0,4,0,7,2,0] [] [] t31499 = true := by
  decide +kernel
def t31498 : CertTree := (.dual 10003 [(213,p 0x1529492a520e29062239483c718830c2),(1064,p 0x1529492a4a0e25061e394824418820c2),(106,p 0x15294926420e21061a314824418820c2)] [])
theorem t31498_ok : checkTreeNode 11 72 8 [5,1,0,3,0,4,7,0,2,0] [] [] t31498 = true := by
  decide +kernel
def t31497 : CertTree := (.dual 10000 [(909,p 0x1529492aa92730739439c834618828c2),(1364,p 0x1529492639ce),(454,p 0x54a52439ce)] [])
theorem t31497_ok : checkTreeNode 11 72 8 [5,1,0,3,7,4,0,0,2,0] [] [] t31497 = true := by
  decide +kernel
def t31496 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t31496_ok : checkTreeNode 11 72 8 [5,1,7,3,0,4,0,0,2,0] [] [] t31496 = true := by
  decide +kernel
def t31495 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t31495_ok : checkTreeNode 11 72 8 [5,1,0,3,0,4,0,0,2,0] [7] [] t31495 = true := by
  decide +kernel
def t13237 : CertTree := (.branch false t31513 [(0,t31514),(2,t31515),(4,t31516),(5,t31517),(7,t31518)])
theorem t13237_ok : checkTreeNode 11 72 7 [0,1,0,3,0,0,5,0,2,4] [] [] t13237 = true := by
  dsimp only [t13237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31513_ok,t31514_ok,t31515_ok,t31516_ok,t31517_ok,t31518_ok]
  decide +kernel
def t13236 : CertTree := (.branch false t31507 [(0,t31508),(2,t31509),(4,t31510),(6,t31511),(7,t31512)])
theorem t13236_ok : checkTreeNode 11 72 7 [0,1,0,3,0,5,0,0,2,4] [] [] t13236 = true := by
  dsimp only [t13236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31507_ok,t31508_ok,t31509_ok,t31510_ok,t31511_ok,t31512_ok]
  decide +kernel
def t13235 : CertTree := (.branch false t31501 [(0,t31502),(2,t31503),(5,t31504),(6,t31505),(7,t31506)])
theorem t13235_ok : checkTreeNode 11 72 7 [0,1,0,3,5,0,0,0,2,4] [] [] t13235 = true := by
  dsimp only [t13235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31501_ok,t31502_ok,t31503_ok,t31504_ok,t31505_ok,t31506_ok]
  decide +kernel
def t13234 : CertTree := (.dual 5 [(1,p 0x2641cc3462904883107),(1,p 0xa5285)] [])
theorem t13234_ok : checkTreeNode 11 72 7 [0,1,0,3,0,4,0,6,2,5] [] [] t13234 = true := by
  decide +kernel
def t13233 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t13233_ok : checkTreeNode 11 72 7 [0,1,0,3,0,4,6,0,2,5] [] [] t13233 = true := by
  decide +kernel
def t13232 : CertTree := (.dual 10002 [(370,p 0x55524e610728839068c310d),(618,p 0x55520e60e728739058a310b),(308,p 0x98e7385),(679,p 0x88e7385),(679,p 0x108405),(679,p 0x5)] [])
theorem t13232_ok : checkTreeNode 11 72 7 [0,1,0,3,6,4,0,0,2,5] [] [] t13232 = true := by
  decide +kernel
def t13231 : CertTree := (.conflictDup 1 3 8 10)
theorem t13231_ok : checkTreeNode 11 72 7 [0,1,6,3,0,4,0,0,2,5] [] [] t13231 = true := by
  decide +kernel
def t13230 : CertTree := (.conflictDup 0 2 8 10)
theorem t13230_ok : checkTreeNode 11 72 7 [6,1,0,3,0,4,0,0,2,5] [] [] t13230 = true := by
  decide +kernel
def t13229 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t13229_ok : checkTreeNode 11 72 7 [0,1,0,3,0,4,0,0,2,5] [6] [] t13229 = true := by
  decide +kernel
def t13228 : CertTree := (.branch false t31495 [(2,t31496),(4,t31497),(6,t31498),(7,t31499),(9,t31500)])
theorem t13228_ok : checkTreeNode 11 72 7 [5,1,0,3,0,4,0,0,2,0] [] [] t13228 = true := by
  dsimp only [t13228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31495_ok,t31496_ok,t31497_ok,t31498_ok,t31499_ok,t31500_ok]
  decide +kernel
def t4266 : CertTree := (.dual 10002 [(1667,p 0x5513462904883109),(1666,p 0x1a58a5205)] [])
theorem t4266_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,0,5,2,4] [] [] t4266 = true := by
  decide +kernel
def t4265 : CertTree := (.advance 8 10 t13237)
theorem t4265_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,5,0,2,4] [] [] t4265 = true := by
  dsimp only [t4265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13237_ok]
  decide +kernel
def t4264 : CertTree := (.advance 8 10 t13236)
theorem t4264_ok : checkTreeNode 11 72 6 [0,1,0,3,0,5,0,0,2,4] [] [] t4264 = true := by
  dsimp only [t4264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13236_ok]
  decide +kernel
def t4263 : CertTree := (.advance 8 10 t13235)
theorem t4263_ok : checkTreeNode 11 72 6 [0,1,0,3,5,0,0,0,2,4] [] [] t4263 = true := by
  dsimp only [t4263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13235_ok]
  decide +kernel
def t4262 : CertTree := (.conflictDup 1 3 8 10)
theorem t4262_ok : checkTreeNode 11 72 6 [0,1,5,3,0,0,0,0,2,4] [] [] t4262 = true := by
  decide +kernel
def t4261 : CertTree := (.conflictDup 0 2 8 10)
theorem t4261_ok : checkTreeNode 11 72 6 [5,1,0,3,0,0,0,0,2,4] [] [] t4261 = true := by
  decide +kernel
def t4260 : CertTree := (.dual 30 [(1,p 0x1555544729068a310b),(2,p 0x155513c62905883109),(2,p 0x153cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t4260_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,0,0,2,4] [5] [] t4260 = true := by
  decide +kernel
def t4259 : CertTree := (.branch false t13229 [(0,t13230),(2,t13231),(4,t13232),(6,t13233),(7,t13234)])
theorem t4259_ok : checkTreeNode 11 72 6 [0,1,0,3,0,4,0,0,2,5] [] [] t4259 = true := by
  dsimp only [t4259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13229_ok,t13230_ok,t13231_ok,t13232_ok,t13233_ok,t13234_ok]
  decide +kernel
def t4258 : CertTree := (.dual 10002 [(541,p 0x2a529229482a51cc44729068c310b),(270,p 0x2a529229482a51cc3c729068a3109),(270,p 0x2a529229482641cc3462904883109),(2568,p 0xa94a485)] [])
theorem t4258_ok : checkTreeNode 11 72 6 [0,1,0,3,0,4,0,5,2,0] [] [] t4258 = true := by
  decide +kernel
def t4257 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c3c729058a3109),(666,p 0x2a529254a41c420c3c72905883109),(4667,p 0x14a503)] [])
theorem t4257_ok : checkTreeNode 11 72 6 [0,1,0,3,0,4,5,0,2,0] [] [] t4257 = true := by
  decide +kernel
def t4256 : CertTree := (.dual 9999 [(571,p 0x2a529255528e614728739068c310d),(858,p 0x1529492a78e73073943863107),(285,p 0xa94a4884203863105),(286,p 0x294a108405),(2857,p 0x14a503)] [])
theorem t4256_ok : checkTreeNode 11 72 6 [0,1,0,3,5,4,0,0,2,0] [] [] t4256 = true := by
  decide +kernel
def t4255 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a30a510b),(2,p 0x1529492aa90730f18a40a5189),(2,p 0xa94a4953c739868a5207),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t4255_ok : checkTreeNode 11 72 6 [0,1,5,3,0,4,0,0,2,0] [] [] t4255 = true := by
  decide +kernel
def t4254 : CertTree := (.advance 0 2 t13228)
theorem t4254_ok : checkTreeNode 11 72 6 [5,1,0,3,0,4,0,0,2,0] [] [] t4254 = true := by
  dsimp only [t4254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13228_ok]
  decide +kernel
def t4253 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729068a310b),(2,p 0x54a524aaa41cc3c62905883109),(2,p 0x54a524a9e39cc3452903863107),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t4253_ok : checkTreeNode 11 72 6 [0,1,0,3,0,4,0,0,2,0] [5] [] t4253 = true := by
  decide +kernel
def t1054 : CertTree := (.dual 30 [(1,p 0xa94a49555520c51e68a310b),(2,p 0xa94a4955511cc51a5883109),(2,p 0xa94a4953cf18c5163863107),(1,p 0xa94a48f18c6084205),(9,p 0x14a503)] [])
theorem t1054_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,0,0,2,0] [4] [] t1054 = true := by
  decide +kernel
def t1053 : CertTree := (.branch false t4260 [(0,t4261),(2,t4262),(4,t4263),(5,t4264),(6,t4265),(7,t4266)])
theorem t1053_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,0,0,2,4] [] [] t1053 = true := by
  dsimp only [t1053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4260_ok,t4261_ok,t4262_ok,t4263_ok,t4264_ok,t4265_ok,t4266_ok]
  decide +kernel
def t1052 : CertTree := (.dual 10002 [(1667,p 0x54a52452904d13462904883109),(833,p 0xa94a48a52089a58a5205),(833,p 0x1529491a58a5205)] [])
theorem t1052_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,0,4,2,0] [] [] t1052 = true := by
  decide +kernel
def t1051 : CertTree := (.dual 8 [(1,p 0x54a524a9483933c729058a3109),(2,p 0xa94a485)] [])
theorem t1051_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,4,0,2,0] [] [] t1051 = true := by
  decide +kernel
def t1050 : CertTree := (.branch false t4253 [(0,t4254),(2,t4255),(4,t4256),(6,t4257),(7,t4258),(9,t4259)])
theorem t1050_ok : checkTreeNode 11 72 5 [0,1,0,3,0,4,0,0,2,0] [] [] t1050 = true := by
  dsimp only [t1050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4253_ok,t4254_ok,t4255_ok,t4256_ok,t4257_ok,t4258_ok,t4259_ok]
  decide +kernel
end Pure11L72
