import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228754 : CertTree := (.conflictDup 3 6 7 10)
theorem t228754_ok : checkTreeNode 11 72 17 [1,3,10,12,8,7,2,16,6,5] [] [] t228754 = true := by
  decide +kernel
def t228753 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t228753_ok : checkTreeNode 11 72 17 [1,3,10,12,8,7,2,0,6,5] [16] [] t228753 = true := by
  decide +kernel
def t228752 : CertTree := (.conflictDup 0 4 7 10)
theorem t228752_ok : checkTreeNode 11 72 17 [1,3,9,14,7,8,2,16,6,5] [] [] t228752 = true := by
  decide +kernel
def t228751 : CertTree := (.dual 1 [] [])
theorem t228751_ok : checkTreeNode 11 72 17 [1,3,9,14,7,8,2,0,6,5] [16] [] t228751 = true := by
  decide +kernel
def t226299 : CertTree := (.branch false t228753 [(7,t228754)])
theorem t226299_ok : checkTreeNode 11 72 16 [1,3,10,12,8,7,2,0,6,5] [] [] t226299 = true := by
  dsimp only [t226299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228753_ok,t228754_ok]
  decide +kernel
def t226298 : CertTree := (.branch false t228751 [(7,t228752)])
theorem t226298_ok : checkTreeNode 11 72 16 [1,3,9,14,7,8,2,0,6,5] [] [] t226298 = true := by
  dsimp only [t226298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228751_ok,t228752_ok]
  decide +kernel
def t226297 : CertTree := (.conflictDup 3 5 7 9)
theorem t226297_ok : checkTreeNode 11 72 16 [1,3,9,7,14,8,2,15,6,5] [] [] t226297 = true := by
  decide +kernel
def t226296 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t226296_ok : checkTreeNode 11 72 16 [1,3,9,7,14,8,2,0,6,5] [15] [] t226296 = true := by
  decide +kernel
def t221466 : CertTree := (.conflictDup 1 4 7 10)
theorem t221466_ok : checkTreeNode 11 72 15 [1,6,11,9,10,3,2,14,8,4] [] [] t221466 = true := by
  decide +kernel
def t221465 : CertTree := (.dual 8 [(1,p 0xa948388418420a)] [])
theorem t221465_ok : checkTreeNode 11 72 15 [1,6,11,9,10,3,2,0,8,4] [14] [] t221465 = true := by
  decide +kernel
def t221391 : CertTree := (.advance 4 6 t226299)
theorem t221391_ok : checkTreeNode 11 72 15 [1,3,10,12,8,7,2,0,6,5] [] [] t221391 = true := by
  dsimp only [t221391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226299_ok]
  decide +kernel
def t221390 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221390_ok : checkTreeNode 11 72 15 [1,3,9,0,7,8,2,14,6,5] [] [] t221390 = true := by
  decide +kernel
def t221389 : CertTree := (.advance 4 6 t226298)
theorem t221389_ok : checkTreeNode 11 72 15 [1,3,9,14,7,8,2,0,6,5] [] [] t221389 = true := by
  dsimp only [t221389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226298_ok]
  decide +kernel
def t221388 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t221388_ok : checkTreeNode 11 72 15 [1,3,9,0,7,8,2,0,6,5] [14] [] t221388 = true := by
  decide +kernel
def t221387 : CertTree := (.conflictDup 0 4 7 9)
theorem t221387_ok : checkTreeNode 11 72 15 [1,3,9,7,0,8,2,14,6,5] [] [] t221387 = true := by
  decide +kernel
def t221386 : CertTree := (.branch false t226296 [(7,t226297)])
theorem t221386_ok : checkTreeNode 11 72 15 [1,3,9,7,14,8,2,0,6,5] [] [] t221386 = true := by
  dsimp only [t221386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226296_ok,t226297_ok]
  decide +kernel
def t221385 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t221385_ok : checkTreeNode 11 72 15 [1,3,9,7,0,8,2,0,6,5] [14] [] t221385 = true := by
  decide +kernel
def t210224 : CertTree := (.branch false t221465 [(7,t221466)])
theorem t210224_ok : checkTreeNode 11 72 14 [1,6,11,9,10,3,2,0,8,4] [] [] t210224 = true := by
  dsimp only [t210224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221465_ok,t221466_ok]
  decide +kernel
def t210075 : CertTree := (.advance 0 3 t221391)
theorem t210075_ok : checkTreeNode 11 72 14 [1,3,10,12,8,7,2,0,6,5] [] [] t210075 = true := by
  dsimp only [t210075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221391_ok]
  decide +kernel
def t210074 : CertTree := (.conflictDup 3 5 7 10)
theorem t210074_ok : checkTreeNode 11 72 14 [1,3,0,8,13,7,2,10,6,5] [] [] t210074 = true := by
  decide +kernel
def t210073 : CertTree := (.conflictDup 2 4 7 10)
theorem t210073_ok : checkTreeNode 11 72 14 [1,3,13,8,0,7,2,10,6,5] [] [] t210073 = true := by
  decide +kernel
def t210072 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210072_ok : checkTreeNode 11 72 14 [1,3,0,8,0,7,2,10,6,5] [13] [] t210072 = true := by
  decide +kernel
def t210071 : CertTree := (.conflictDup 0 4 7 10)
theorem t210071_ok : checkTreeNode 11 72 14 [1,3,12,8,10,7,2,13,6,5] [] [] t210071 = true := by
  decide +kernel
def t210070 : CertTree := (.dual 10 [(1,p 0xa94838a418420a)] [])
theorem t210070_ok : checkTreeNode 11 72 14 [1,3,12,8,10,7,2,0,6,5] [13] [] t210070 = true := by
  decide +kernel
def t210069 : CertTree := (.conflictDup 1 4 6 10)
theorem t210069_ok : checkTreeNode 11 72 14 [1,3,13,9,7,8,2,12,6,5] [] [] t210069 = true := by
  decide +kernel
def t210068 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t210068_ok : checkTreeNode 11 72 14 [1,3,0,9,7,8,2,12,6,5] [13] [] t210068 = true := by
  decide +kernel
def t210067 : CertTree := (.branch false t221388 [(3,t221389),(7,t221390)])
theorem t210067_ok : checkTreeNode 11 72 14 [1,3,9,0,7,8,2,0,6,5] [] [] t210067 = true := by
  dsimp only [t210067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221388_ok,t221389_ok,t221390_ok]
  decide +kernel
def t210066 : CertTree := (.conflictDup 1 4 7 10)
theorem t210066_ok : checkTreeNode 11 72 14 [1,3,13,7,9,8,2,12,6,5] [] [] t210066 = true := by
  decide +kernel
def t210065 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t210065_ok : checkTreeNode 11 72 14 [1,3,0,7,9,8,2,12,6,5] [13] [] t210065 = true := by
  decide +kernel
def t210064 : CertTree := (.branch false t221385 [(4,t221386),(7,t221387)])
theorem t210064_ok : checkTreeNode 11 72 14 [1,3,9,7,0,8,2,0,6,5] [] [] t210064 = true := by
  dsimp only [t210064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221385_ok,t221386_ok,t221387_ok]
  decide +kernel
def t188305 : CertTree := (.conflictDup 1 4 7 10)
theorem t188305_ok : checkTreeNode 11 72 13 [1,9,6,8,0,3,2,12,7,4] [] [] t188305 = true := by
  decide +kernel
def t188304 : CertTree := (.conflictDup 1 3 4 6)
theorem t188304_ok : checkTreeNode 11 72 13 [1,9,6,8,12,3,2,0,7,4] [] [] t188304 = true := by
  decide +kernel
def t188303 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t188303_ok : checkTreeNode 11 72 13 [1,9,6,8,0,3,2,0,7,4] [12] [] t188303 = true := by
  decide +kernel
def t188302 : CertTree := (.conflictDup 0 4 6 10)
theorem t188302_ok : checkTreeNode 11 72 13 [1,8,6,10,0,3,2,12,7,4] [] [] t188302 = true := by
  decide +kernel
def t188301 : CertTree := (.conflictDup 0 3 4 6)
theorem t188301_ok : checkTreeNode 11 72 13 [1,8,6,10,12,3,2,0,7,4] [] [] t188301 = true := by
  decide +kernel
def t188300 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188300_ok : checkTreeNode 11 72 13 [1,8,6,10,0,3,2,0,7,4] [12] [] t188300 = true := by
  decide +kernel
def t188299 : CertTree := (.advance 4 6 t210224)
theorem t188299_ok : checkTreeNode 11 72 13 [1,6,11,9,10,3,2,0,8,4] [] [] t188299 = true := by
  dsimp only [t188299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210224_ok]
  decide +kernel
def t188298 : CertTree := (.conflictDup 6 8 8 10)
theorem t188298_ok : checkTreeNode 11 72 13 [1,6,0,9,8,3,2,12,10,4] [] [] t188298 = true := by
  decide +kernel
def t188297 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t188297_ok : checkTreeNode 11 72 13 [1,6,12,9,8,3,2,0,10,4] [] [] t188297 = true := by
  decide +kernel
def t188296 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188296_ok : checkTreeNode 11 72 13 [1,6,0,9,8,3,2,0,10,4] [12] [] t188296 = true := by
  decide +kernel
def t188120 : CertTree := (.conflictDup 3 5 7 9)
theorem t188120_ok : checkTreeNode 11 72 13 [1,3,0,10,8,7,2,12,6,5] [] [] t188120 = true := by
  decide +kernel
def t188119 : CertTree := (.conflictDup 1 3 4 6)
theorem t188119_ok : checkTreeNode 11 72 13 [1,3,12,10,8,7,2,0,6,5] [] [] t188119 = true := by
  decide +kernel
def t188118 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t188118_ok : checkTreeNode 11 72 13 [1,3,0,10,8,7,2,0,6,5] [12] [] t188118 = true := by
  decide +kernel
def t188117 : CertTree := (.conflictDup 0 3 6 8)
theorem t188117_ok : checkTreeNode 11 72 13 [1,3,10,0,8,7,2,12,6,5] [] [] t188117 = true := by
  decide +kernel
def t188116 : CertTree := (.advance 1 3 t210075)
theorem t188116_ok : checkTreeNode 11 72 13 [1,3,10,12,8,7,2,0,6,5] [] [] t188116 = true := by
  dsimp only [t188116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210075_ok]
  decide +kernel
def t188115 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e2106122106),(6666,p 0x2108)] [])
theorem t188115_ok : checkTreeNode 11 72 13 [1,3,10,0,8,7,2,0,6,5] [12] [] t188115 = true := by
  decide +kernel
def t188114 : CertTree := (.branch false t210072 [(2,t210073),(4,t210074)])
theorem t188114_ok : checkTreeNode 11 72 13 [1,3,0,8,0,7,2,10,6,5] [] [] t188114 = true := by
  dsimp only [t188114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210072_ok,t210073_ok,t210074_ok]
  decide +kernel
def t188113 : CertTree := (.conflictDup 3 5 7 9)
theorem t188113_ok : checkTreeNode 11 72 13 [1,3,0,8,10,7,2,12,6,5] [] [] t188113 = true := by
  decide +kernel
def t188112 : CertTree := (.branch false t210070 [(7,t210071)])
theorem t188112_ok : checkTreeNode 11 72 13 [1,3,12,8,10,7,2,0,6,5] [] [] t188112 = true := by
  dsimp only [t188112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210070_ok,t210071_ok]
  decide +kernel
def t188111 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t188111_ok : checkTreeNode 11 72 13 [1,3,0,8,10,7,2,0,6,5] [12] [] t188111 = true := by
  decide +kernel
def t188110 : CertTree := (.conflictDup 2 4 7 9)
theorem t188110_ok : checkTreeNode 11 72 13 [1,3,10,8,0,7,2,12,6,5] [] [] t188110 = true := by
  decide +kernel
def t188109 : CertTree := (.conflictDup 1 4 4 7)
theorem t188109_ok : checkTreeNode 11 72 13 [1,3,10,8,12,7,2,0,6,5] [] [] t188109 = true := by
  decide +kernel
def t188108 : CertTree := (.dual 10 [(1,p 0x2a520e25061e3948),(2,p 0x8420314a)] [])
theorem t188108_ok : checkTreeNode 11 72 13 [1,3,10,8,0,7,2,0,6,5] [12] [] t188108 = true := by
  decide +kernel
def t188107 : CertTree := (.branch false t210068 [(2,t210069)])
theorem t188107_ok : checkTreeNode 11 72 13 [1,3,0,9,7,8,2,12,6,5] [] [] t188107 = true := by
  dsimp only [t188107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210068_ok,t210069_ok]
  decide +kernel
def t188106 : CertTree := (.conflictDup 1 3 4 6)
theorem t188106_ok : checkTreeNode 11 72 13 [1,3,12,9,7,8,2,0,6,5] [] [] t188106 = true := by
  decide +kernel
def t188105 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t188105_ok : checkTreeNode 11 72 13 [1,3,0,9,7,8,2,0,6,5] [12] [] t188105 = true := by
  decide +kernel
def t188104 : CertTree := (.advance 0 3 t210067)
theorem t188104_ok : checkTreeNode 11 72 13 [1,3,9,0,7,8,2,0,6,5] [] [] t188104 = true := by
  dsimp only [t188104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210067_ok]
  decide +kernel
def t188103 : CertTree := (.branch false t210065 [(2,t210066)])
theorem t188103_ok : checkTreeNode 11 72 13 [1,3,0,7,9,8,2,12,6,5] [] [] t188103 = true := by
  dsimp only [t188103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210065_ok,t210066_ok]
  decide +kernel
def t188102 : CertTree := (.conflictDup 2 4 4 7)
theorem t188102_ok : checkTreeNode 11 72 13 [1,3,12,7,9,8,2,0,6,5] [] [] t188102 = true := by
  decide +kernel
def t188101 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t188101_ok : checkTreeNode 11 72 13 [1,3,0,7,9,8,2,0,6,5] [12] [] t188101 = true := by
  decide +kernel
def t188100 : CertTree := (.advance 0 3 t210064)
theorem t188100_ok : checkTreeNode 11 72 13 [1,3,9,7,0,8,2,0,6,5] [] [] t188100 = true := by
  dsimp only [t188100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210064_ok]
  decide +kernel
def t157787 : CertTree := (.branch false t188303 [(4,t188304),(7,t188305)])
theorem t157787_ok : checkTreeNode 11 72 12 [1,9,6,8,0,3,2,0,7,4] [] [] t157787 = true := by
  dsimp only [t157787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188303_ok,t188304_ok,t188305_ok]
  decide +kernel
def t157786 : CertTree := (.branch false t188300 [(4,t188301),(7,t188302)])
theorem t157786_ok : checkTreeNode 11 72 12 [1,8,6,10,0,3,2,0,7,4] [] [] t157786 = true := by
  dsimp only [t157786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188300_ok,t188301_ok,t188302_ok]
  decide +kernel
def t157785 : CertTree := (.conflictDup 0 4 7 10)
theorem t157785_ok : checkTreeNode 11 72 12 [1,9,6,7,0,3,2,11,8,4] [] [] t157785 = true := by
  decide +kernel
def t157784 : CertTree := (.conflictDup 0 3 4 7)
theorem t157784_ok : checkTreeNode 11 72 12 [1,9,6,7,11,3,2,0,8,4] [] [] t157784 = true := by
  decide +kernel
def t157783 : CertTree := (.dual 10 [(1,p 0x54a41c520c4472903146),(1,p 0x294a)] [])
theorem t157783_ok : checkTreeNode 11 72 12 [1,9,6,7,0,3,2,0,8,4] [11] [] t157783 = true := by
  decide +kernel
def t157782 : CertTree := (.conflictDup 3 5 7 9)
theorem t157782_ok : checkTreeNode 11 72 12 [1,6,0,9,10,3,2,11,8,4] [] [] t157782 = true := by
  decide +kernel
def t157781 : CertTree := (.advance 8 10 t188299)
theorem t157781_ok : checkTreeNode 11 72 12 [1,6,11,9,10,3,2,0,8,4] [] [] t157781 = true := by
  dsimp only [t157781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188299_ok]
  decide +kernel
def t157780 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157780_ok : checkTreeNode 11 72 12 [1,6,0,9,10,3,2,0,8,4] [11] [] t157780 = true := by
  decide +kernel
def t157779 : CertTree := (.conflictDup 2 4 7 9)
theorem t157779_ok : checkTreeNode 11 72 12 [1,6,10,9,0,3,2,11,8,4] [] [] t157779 = true := by
  decide +kernel
def t157778 : CertTree := (.conflictDup 1 3 4 7)
theorem t157778_ok : checkTreeNode 11 72 12 [1,6,10,9,11,3,2,0,8,4] [] [] t157778 = true := by
  decide +kernel
def t157777 : CertTree := (.dual 10 [(1,p 0x54a41c520c4472903146),(1,p 0x294a)] [])
theorem t157777_ok : checkTreeNode 11 72 12 [1,6,10,9,0,3,2,0,8,4] [11] [] t157777 = true := by
  decide +kernel
def t157776 : CertTree := (.conflictDup 2 4 7 9)
theorem t157776_ok : checkTreeNode 11 72 12 [1,6,9,10,0,3,2,11,8,4] [] [] t157776 = true := by
  decide +kernel
def t157775 : CertTree := (.conflictDup 0 3 4 7)
theorem t157775_ok : checkTreeNode 11 72 12 [1,6,9,10,11,3,2,0,8,4] [] [] t157775 = true := by
  decide +kernel
def t157774 : CertTree := (.dual 10 [(1,p 0x54a41c520c4472903146),(1,p 0x294a)] [])
theorem t157774_ok : checkTreeNode 11 72 12 [1,6,9,10,0,3,2,0,8,4] [11] [] t157774 = true := by
  decide +kernel
def t157773 : CertTree := (.branch false t188296 [(2,t188297),(7,t188298)])
theorem t157773_ok : checkTreeNode 11 72 12 [1,6,0,9,8,3,2,0,10,4] [] [] t157773 = true := by
  dsimp only [t157773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188296_ok,t188297_ok,t188298_ok]
  decide +kernel
def t157772 : CertTree := (.conflictDup 6 8 8 10)
theorem t157772_ok : checkTreeNode 11 72 12 [1,6,10,8,0,3,2,11,9,4] [] [] t157772 = true := by
  decide +kernel
def t157771 : CertTree := (.conflictDup 1 3 4 7)
theorem t157771_ok : checkTreeNode 11 72 12 [1,6,10,8,11,3,2,0,9,4] [] [] t157771 = true := by
  decide +kernel
def t157770 : CertTree := (.dual 10 [(1,p 0x54a41c520c4472903146),(1,p 0x294a)] [])
theorem t157770_ok : checkTreeNode 11 72 12 [1,6,10,8,0,3,2,0,9,4] [11] [] t157770 = true := by
  decide +kernel
def t157769 : CertTree := (.conflictDup 1 4 6 9)
theorem t157769_ok : checkTreeNode 11 72 12 [1,6,9,8,0,3,2,11,10,4] [] [] t157769 = true := by
  decide +kernel
def t157768 : CertTree := (.conflictDup 4 6 8 10)
theorem t157768_ok : checkTreeNode 11 72 12 [1,6,9,8,11,3,2,0,10,4] [] [] t157768 = true := by
  decide +kernel
def t157767 : CertTree := (.dual 10 [(1,p 0x54a41c520c4472903146),(1,p 0x294a)] [])
theorem t157767_ok : checkTreeNode 11 72 12 [1,6,9,8,0,3,2,0,10,4] [11] [] t157767 = true := by
  decide +kernel
def t157766 : CertTree := (.conflictDup 6 8 8 10)
theorem t157766_ok : checkTreeNode 11 72 12 [1,6,8,10,0,3,2,11,9,4] [] [] t157766 = true := by
  decide +kernel
def t157765 : CertTree := (.conflictDup 1 3 4 6)
theorem t157765_ok : checkTreeNode 11 72 12 [1,6,8,10,11,3,2,0,9,4] [] [] t157765 = true := by
  decide +kernel
def t157764 : CertTree := (.dual 10 [(1,p 0x54a41c520c4472903146),(1,p 0x294a)] [])
theorem t157764_ok : checkTreeNode 11 72 12 [1,6,8,10,0,3,2,0,9,4] [11] [] t157764 = true := by
  decide +kernel
def t157498 : CertTree := (.branch false t188118 [(2,t188119),(7,t188120)])
theorem t157498_ok : checkTreeNode 11 72 12 [1,3,0,10,8,7,2,0,6,5] [] [] t157498 = true := by
  dsimp only [t157498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188118_ok,t188119_ok,t188120_ok]
  decide +kernel
def t157497 : CertTree := (.branch false t188115 [(3,t188116),(7,t188117)])
theorem t157497_ok : checkTreeNode 11 72 12 [1,3,10,0,8,7,2,0,6,5] [] [] t157497 = true := by
  dsimp only [t157497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188115_ok,t188116_ok,t188117_ok]
  decide +kernel
def t157496 : CertTree := (.advance 6 8 t188114)
theorem t157496_ok : checkTreeNode 11 72 12 [1,3,0,8,0,7,2,10,6,5] [] [] t157496 = true := by
  dsimp only [t157496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188114_ok]
  decide +kernel
def t157495 : CertTree := (.branch false t188111 [(2,t188112),(7,t188113)])
theorem t157495_ok : checkTreeNode 11 72 12 [1,3,0,8,10,7,2,0,6,5] [] [] t157495 = true := by
  dsimp only [t157495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188111_ok,t188112_ok,t188113_ok]
  decide +kernel
def t157494 : CertTree := (.branch false t188108 [(4,t188109),(7,t188110)])
theorem t157494_ok : checkTreeNode 11 72 12 [1,3,10,8,0,7,2,0,6,5] [] [] t157494 = true := by
  dsimp only [t157494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188108_ok,t188109_ok,t188110_ok]
  decide +kernel
def t157493 : CertTree := (.branch false t188105 [(2,t188106),(7,t188107)])
theorem t157493_ok : checkTreeNode 11 72 12 [1,3,0,9,7,8,2,0,6,5] [] [] t157493 = true := by
  dsimp only [t157493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188105_ok,t188106_ok,t188107_ok]
  decide +kernel
def t157492 : CertTree := (.advance 1 3 t188104)
theorem t157492_ok : checkTreeNode 11 72 12 [1,3,9,0,7,8,2,0,6,5] [] [] t157492 = true := by
  dsimp only [t157492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188104_ok]
  decide +kernel
def t157491 : CertTree := (.branch false t188101 [(2,t188102),(7,t188103)])
theorem t157491_ok : checkTreeNode 11 72 12 [1,3,0,7,9,8,2,0,6,5] [] [] t157491 = true := by
  dsimp only [t157491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188101_ok,t188102_ok,t188103_ok]
  decide +kernel
def t157490 : CertTree := (.advance 1 3 t188100)
theorem t157490_ok : checkTreeNode 11 72 12 [1,3,9,7,0,8,2,0,6,5] [] [] t157490 = true := by
  dsimp only [t157490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188100_ok]
  decide +kernel
def t120828 : CertTree := (.advance 8 10 t157787)
theorem t120828_ok : checkTreeNode 11 72 11 [1,9,6,8,0,3,2,0,7,4] [] [] t120828 = true := by
  dsimp only [t120828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157787_ok]
  decide +kernel
def t120827 : CertTree := (.conflictDup 0 3 5 8)
theorem t120827_ok : checkTreeNode 11 72 11 [1,8,6,0,0,3,2,10,7,4] [] [] t120827 = true := by
  decide +kernel
def t120826 : CertTree := (.conflictDup 0 3 4 7)
theorem t120826_ok : checkTreeNode 11 72 11 [1,8,6,0,10,3,2,0,7,4] [] [] t120826 = true := by
  decide +kernel
def t120825 : CertTree := (.advance 8 10 t157786)
theorem t120825_ok : checkTreeNode 11 72 11 [1,8,6,10,0,3,2,0,7,4] [] [] t120825 = true := by
  dsimp only [t120825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157786_ok]
  decide +kernel
def t120824 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t120824_ok : checkTreeNode 11 72 11 [1,8,6,0,0,3,2,0,7,4] [10] [] t120824 = true := by
  decide +kernel
def t120823 : CertTree := (.branch false t157783 [(4,t157784),(7,t157785)])
theorem t120823_ok : checkTreeNode 11 72 11 [1,9,6,7,0,3,2,0,8,4] [] [] t120823 = true := by
  dsimp only [t120823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157783_ok,t157784_ok,t157785_ok]
  decide +kernel
def t120822 : CertTree := (.conflictDup 1 3 8 10)
theorem t120822_ok : checkTreeNode 11 72 11 [1,8,6,7,0,3,2,0,10,4] [] [] t120822 = true := by
  decide +kernel
def t120821 : CertTree := (.conflictDup 0 3 5 8)
theorem t120821_ok : checkTreeNode 11 72 11 [1,8,6,7,0,3,2,10,0,4] [] [] t120821 = true := by
  decide +kernel
def t120820 : CertTree := (.conflictDup 0 3 4 7)
theorem t120820_ok : checkTreeNode 11 72 11 [1,8,6,7,10,3,2,0,0,4] [] [] t120820 = true := by
  decide +kernel
def t120819 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t120819_ok : checkTreeNode 11 72 11 [1,8,6,7,0,3,2,0,0,4] [10] [] t120819 = true := by
  decide +kernel
def t120818 : CertTree := (.conflictDup 0 3 8 10)
theorem t120818_ok : checkTreeNode 11 72 11 [1,7,6,9,0,3,2,0,10,4] [] [] t120818 = true := by
  decide +kernel
def t120817 : CertTree := (.conflictDup 2 4 5 8)
theorem t120817_ok : checkTreeNode 11 72 11 [1,7,6,9,0,3,2,10,0,4] [] [] t120817 = true := by
  decide +kernel
def t120816 : CertTree := (.conflictDup 2 4 4 7)
theorem t120816_ok : checkTreeNode 11 72 11 [1,7,6,9,10,3,2,0,0,4] [] [] t120816 = true := by
  decide +kernel
def t120815 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t120815_ok : checkTreeNode 11 72 11 [1,7,6,9,0,3,2,0,0,4] [10] [] t120815 = true := by
  decide +kernel
def t120814 : CertTree := (.conflictDup 6 8 8 10)
theorem t120814_ok : checkTreeNode 11 72 11 [1,6,0,9,0,3,2,10,8,4] [] [] t120814 = true := by
  decide +kernel
def t120813 : CertTree := (.branch false t157780 [(2,t157781),(7,t157782)])
theorem t120813_ok : checkTreeNode 11 72 11 [1,6,0,9,10,3,2,0,8,4] [] [] t120813 = true := by
  dsimp only [t120813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157780_ok,t157781_ok,t157782_ok]
  decide +kernel
def t120812 : CertTree := (.branch false t157777 [(4,t157778),(7,t157779)])
theorem t120812_ok : checkTreeNode 11 72 11 [1,6,10,9,0,3,2,0,8,4] [] [] t120812 = true := by
  dsimp only [t120812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157777_ok,t157778_ok,t157779_ok]
  decide +kernel
def t120811 : CertTree := (.dual 9 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x10840629418c6),(2,p 0x529418c6)] [])
theorem t120811_ok : checkTreeNode 11 72 11 [1,6,0,9,0,3,2,0,8,4] [10] [] t120811 = true := by
  decide +kernel
def t120810 : CertTree := (.conflictDup 6 8 8 10)
theorem t120810_ok : checkTreeNode 11 72 11 [1,6,9,0,0,3,2,10,8,4] [] [] t120810 = true := by
  decide +kernel
def t120809 : CertTree := (.conflictDup 1 3 4 7)
theorem t120809_ok : checkTreeNode 11 72 11 [1,6,9,0,10,3,2,0,8,4] [] [] t120809 = true := by
  decide +kernel
def t120808 : CertTree := (.branch false t157774 [(4,t157775),(7,t157776)])
theorem t120808_ok : checkTreeNode 11 72 11 [1,6,9,10,0,3,2,0,8,4] [] [] t120808 = true := by
  dsimp only [t120808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157774_ok,t157775_ok,t157776_ok]
  decide +kernel
def t120807 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t120807_ok : checkTreeNode 11 72 11 [1,6,9,0,0,3,2,0,8,4] [10] [] t120807 = true := by
  decide +kernel
def t120806 : CertTree := (.advance 4 6 t157773)
theorem t120806_ok : checkTreeNode 11 72 11 [1,6,0,9,8,3,2,0,10,4] [] [] t120806 = true := by
  dsimp only [t120806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157773_ok]
  decide +kernel
def t120805 : CertTree := (.dual 9998 [(769,p 0x15292814938a4984a4a3c618830c2),(3077,p 0x4a52)] [])
theorem t120805_ok : checkTreeNode 11 72 11 [1,6,0,9,8,3,2,10,0,4] [] [] t120805 = true := by
  decide +kernel
def t120804 : CertTree := (.conflictDup 0 3 3 5)
theorem t120804_ok : checkTreeNode 11 72 11 [1,6,10,9,8,3,2,0,0,4] [] [] t120804 = true := by
  decide +kernel
def t120803 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t120803_ok : checkTreeNode 11 72 11 [1,6,0,9,8,3,2,0,0,4] [10] [] t120803 = true := by
  decide +kernel
def t120802 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t120802_ok : checkTreeNode 11 72 11 [1,6,0,8,0,3,2,10,9,4] [] [] t120802 = true := by
  decide +kernel
def t120801 : CertTree := (.conflictDup 4 6 8 10)
theorem t120801_ok : checkTreeNode 11 72 11 [1,6,0,8,10,3,2,0,9,4] [] [] t120801 = true := by
  decide +kernel
def t120800 : CertTree := (.branch false t157770 [(4,t157771),(7,t157772)])
theorem t120800_ok : checkTreeNode 11 72 11 [1,6,10,8,0,3,2,0,9,4] [] [] t120800 = true := by
  dsimp only [t120800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157770_ok,t157771_ok,t157772_ok]
  decide +kernel
def t120799 : CertTree := (.dual 9 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x10840629418c6),(2,p 0x529418c6)] [])
theorem t120799_ok : checkTreeNode 11 72 11 [1,6,0,8,0,3,2,0,9,4] [10] [] t120799 = true := by
  decide +kernel
def t120798 : CertTree := (.conflictDup 4 7 8 10)
theorem t120798_ok : checkTreeNode 11 72 11 [1,6,0,8,9,3,2,0,10,4] [] [] t120798 = true := by
  decide +kernel
def t120797 : CertTree := (.conflictDup 4 6 6 8)
theorem t120797_ok : checkTreeNode 11 72 11 [1,6,0,8,9,3,2,10,0,4] [] [] t120797 = true := by
  decide +kernel
def t120796 : CertTree := (.conflictDup 0 3 3 5)
theorem t120796_ok : checkTreeNode 11 72 11 [1,6,10,8,9,3,2,0,0,4] [] [] t120796 = true := by
  decide +kernel
def t120795 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t120795_ok : checkTreeNode 11 72 11 [1,6,0,8,9,3,2,0,0,4] [10] [] t120795 = true := by
  decide +kernel
def t120794 : CertTree := (.branch false t157767 [(4,t157768),(7,t157769)])
theorem t120794_ok : checkTreeNode 11 72 11 [1,6,9,8,0,3,2,0,10,4] [] [] t120794 = true := by
  dsimp only [t120794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157767_ok,t157768_ok,t157769_ok]
  decide +kernel
def t120793 : CertTree := (.conflictDup 1 3 5 8)
theorem t120793_ok : checkTreeNode 11 72 11 [1,6,9,8,0,3,2,10,0,4] [] [] t120793 = true := by
  decide +kernel
def t120792 : CertTree := (.conflictDup 1 3 4 7)
theorem t120792_ok : checkTreeNode 11 72 11 [1,6,9,8,10,3,2,0,0,4] [] [] t120792 = true := by
  decide +kernel
def t120791 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t120791_ok : checkTreeNode 11 72 11 [1,6,9,8,0,3,2,0,0,4] [10] [] t120791 = true := by
  decide +kernel
def t120790 : CertTree := (.conflictDup 0 3 5 8)
theorem t120790_ok : checkTreeNode 11 72 11 [1,6,8,0,0,3,2,10,9,4] [] [] t120790 = true := by
  decide +kernel
def t120789 : CertTree := (.conflictDup 4 6 8 10)
theorem t120789_ok : checkTreeNode 11 72 11 [1,6,8,0,10,3,2,0,9,4] [] [] t120789 = true := by
  decide +kernel
def t120788 : CertTree := (.branch false t157764 [(4,t157765),(7,t157766)])
theorem t120788_ok : checkTreeNode 11 72 11 [1,6,8,10,0,3,2,0,9,4] [] [] t120788 = true := by
  dsimp only [t120788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157764_ok,t157765_ok,t157766_ok]
  decide +kernel
def t120787 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t120787_ok : checkTreeNode 11 72 11 [1,6,8,0,0,3,2,0,9,4] [10] [] t120787 = true := by
  decide +kernel
def t120786 : CertTree := (.conflictDup 1 3 8 10)
theorem t120786_ok : checkTreeNode 11 72 11 [1,6,8,9,0,3,2,0,10,4] [] [] t120786 = true := by
  decide +kernel
def t120785 : CertTree := (.conflictDup 0 3 5 8)
theorem t120785_ok : checkTreeNode 11 72 11 [1,6,8,9,0,3,2,10,0,4] [] [] t120785 = true := by
  decide +kernel
def t120784 : CertTree := (.conflictDup 0 3 4 7)
theorem t120784_ok : checkTreeNode 11 72 11 [1,6,8,9,10,3,2,0,0,4] [] [] t120784 = true := by
  decide +kernel
def t120783 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t120783_ok : checkTreeNode 11 72 11 [1,6,8,9,0,3,2,0,0,4] [10] [] t120783 = true := by
  decide +kernel
def t120505 : CertTree := (.conflictDup 4 6 7 10)
theorem t120505_ok : checkTreeNode 11 72 11 [1,3,0,0,8,10,2,7,6,5] [] [] t120505 = true := by
  decide +kernel
def t120504 : CertTree := (.conflictDup 3 5 7 10)
theorem t120504_ok : checkTreeNode 11 72 11 [1,3,0,10,8,0,2,7,6,5] [] [] t120504 = true := by
  decide +kernel
def t120503 : CertTree := (.conflictDup 1 3 7 9)
theorem t120503_ok : checkTreeNode 11 72 11 [1,3,10,0,8,0,2,7,6,5] [] [] t120503 = true := by
  decide +kernel
def t120502 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120502_ok : checkTreeNode 11 72 11 [1,3,0,0,8,0,2,7,6,5] [10] [] t120502 = true := by
  decide +kernel
def t120501 : CertTree := (.dual 10002 [(1667,p 0x1a294824418820c2),(5000,p 0x294a)] [])
theorem t120501_ok : checkTreeNode 11 72 11 [1,3,0,8,0,10,2,7,6,5] [] [] t120501 = true := by
  decide +kernel
def t120500 : CertTree := (.conflictDup 3 5 7 10)
theorem t120500_ok : checkTreeNode 11 72 11 [1,3,0,8,10,0,2,7,6,5] [] [] t120500 = true := by
  decide +kernel
def t120499 : CertTree := (.conflictDup 2 4 7 10)
theorem t120499_ok : checkTreeNode 11 72 11 [1,3,10,8,0,0,2,7,6,5] [] [] t120499 = true := by
  decide +kernel
def t120498 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120498_ok : checkTreeNode 11 72 11 [1,3,0,8,0,0,2,7,6,5] [10] [] t120498 = true := by
  decide +kernel
def t120497 : CertTree := (.dual 10000 [(1667,p 0xb1c318818c2),(1666,p 0x91c318818c2),(5000,p 0x2108)] [])
theorem t120497_ok : checkTreeNode 11 72 11 [1,3,0,0,8,7,2,10,6,5] [] [] t120497 = true := by
  decide +kernel
def t120496 : CertTree := (.advance 8 10 t157498)
theorem t120496_ok : checkTreeNode 11 72 11 [1,3,0,10,8,7,2,0,6,5] [] [] t120496 = true := by
  dsimp only [t120496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157498_ok]
  decide +kernel
def t120495 : CertTree := (.advance 8 10 t157497)
theorem t120495_ok : checkTreeNode 11 72 11 [1,3,10,0,8,7,2,0,6,5] [] [] t120495 = true := by
  dsimp only [t120495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157497_ok]
  decide +kernel
def t120494 : CertTree := (.dual 10000 [(1667,p 0x992838b1c318818c2),(1666,p 0x89083891c318818c2),(5000,p 0x2108)] [])
theorem t120494_ok : checkTreeNode 11 72 11 [1,3,0,0,8,7,2,0,6,5] [10] [] t120494 = true := by
  decide +kernel
def t120493 : CertTree := (.advance 8 10 t157496)
theorem t120493_ok : checkTreeNode 11 72 11 [1,3,0,8,0,7,2,10,6,5] [] [] t120493 = true := by
  dsimp only [t120493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157496_ok]
  decide +kernel
def t120492 : CertTree := (.advance 8 10 t157495)
theorem t120492_ok : checkTreeNode 11 72 11 [1,3,0,8,10,7,2,0,6,5] [] [] t120492 = true := by
  dsimp only [t120492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157495_ok]
  decide +kernel
def t120491 : CertTree := (.advance 8 10 t157494)
theorem t120491_ok : checkTreeNode 11 72 11 [1,3,10,8,0,7,2,0,6,5] [] [] t120491 = true := by
  dsimp only [t120491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157494_ok]
  decide +kernel
def t120490 : CertTree := (.dual 9 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x10840629418c6),(2,p 0x529418c6)] [])
theorem t120490_ok : checkTreeNode 11 72 11 [1,3,0,8,0,7,2,0,6,5] [10] [] t120490 = true := by
  decide +kernel
def t120489 : CertTree := (.advance 8 10 t157493)
theorem t120489_ok : checkTreeNode 11 72 11 [1,3,0,9,7,8,2,0,6,5] [] [] t120489 = true := by
  dsimp only [t120489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157493_ok]
  decide +kernel
def t120488 : CertTree := (.advance 8 10 t157492)
theorem t120488_ok : checkTreeNode 11 72 11 [1,3,9,0,7,8,2,0,6,5] [] [] t120488 = true := by
  dsimp only [t120488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157492_ok]
  decide +kernel
def t120487 : CertTree := (.conflictDup 0 4 7 10)
theorem t120487_ok : checkTreeNode 11 72 11 [1,3,9,8,7,0,2,10,6,5] [] [] t120487 = true := by
  decide +kernel
def t120486 : CertTree := (.conflictDup 1 3 5 7)
theorem t120486_ok : checkTreeNode 11 72 11 [1,3,9,8,7,10,2,0,6,5] [] [] t120486 = true := by
  decide +kernel
def t120485 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t120485_ok : checkTreeNode 11 72 11 [1,3,9,8,7,0,2,0,6,5] [10] [] t120485 = true := by
  decide +kernel
def t120484 : CertTree := (.advance 8 10 t157491)
theorem t120484_ok : checkTreeNode 11 72 11 [1,3,0,7,9,8,2,0,6,5] [] [] t120484 = true := by
  dsimp only [t120484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157491_ok]
  decide +kernel
def t120483 : CertTree := (.advance 8 10 t157490)
theorem t120483_ok : checkTreeNode 11 72 11 [1,3,9,7,0,8,2,0,6,5] [] [] t120483 = true := by
  dsimp only [t120483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157490_ok]
  decide +kernel
def t120482 : CertTree := (.conflictDup 2 4 7 9)
theorem t120482_ok : checkTreeNode 11 72 11 [1,3,9,7,8,0,2,10,6,5] [] [] t120482 = true := by
  decide +kernel
def t120481 : CertTree := (.conflictDup 1 3 5 7)
theorem t120481_ok : checkTreeNode 11 72 11 [1,3,9,7,8,10,2,0,6,5] [] [] t120481 = true := by
  decide +kernel
def t120480 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t120480_ok : checkTreeNode 11 72 11 [1,3,9,7,8,0,2,0,6,5] [10] [] t120480 = true := by
  decide +kernel
def t82275 : CertTree := (.conflictDup 6 8 8 10)
theorem t82275_ok : checkTreeNode 11 72 10 [1,0,6,8,0,3,2,9,7,4] [] [] t82275 = true := by
  decide +kernel
def t82274 : CertTree := (.conflictDup 2 4 4 7)
theorem t82274_ok : checkTreeNode 11 72 10 [1,0,6,8,9,3,2,0,7,4] [] [] t82274 = true := by
  decide +kernel
def t82273 : CertTree := (.advance 0 2 t120828)
theorem t82273_ok : checkTreeNode 11 72 10 [1,9,6,8,0,3,2,0,7,4] [] [] t82273 = true := by
  dsimp only [t82273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120828_ok]
  decide +kernel
def t82272 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82272_ok : checkTreeNode 11 72 10 [1,0,6,8,0,3,2,0,7,4] [9] [] t82272 = true := by
  decide +kernel
def t82271 : CertTree := (.branch false t120824 [(3,t120825),(4,t120826),(7,t120827)])
theorem t82271_ok : checkTreeNode 11 72 10 [1,8,6,0,0,3,2,0,7,4] [] [] t82271 = true := by
  dsimp only [t82271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120824_ok,t120825_ok,t120826_ok,t120827_ok]
  decide +kernel
def t82270 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82270_ok : checkTreeNode 11 72 10 [1,0,6,7,0,3,2,9,8,4] [] [] t82270 = true := by
  decide +kernel
def t82269 : CertTree := (.conflictDup 4 6 8 10)
theorem t82269_ok : checkTreeNode 11 72 10 [1,0,6,7,9,3,2,0,8,4] [] [] t82269 = true := by
  decide +kernel
def t82268 : CertTree := (.advance 0 2 t120823)
theorem t82268_ok : checkTreeNode 11 72 10 [1,9,6,7,0,3,2,0,8,4] [] [] t82268 = true := by
  dsimp only [t82268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120823_ok]
  decide +kernel
def t82267 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82267_ok : checkTreeNode 11 72 10 [1,0,6,7,0,3,2,0,8,4] [9] [] t82267 = true := by
  decide +kernel
def t82266 : CertTree := (.branch false t120819 [(4,t120820),(7,t120821),(8,t120822)])
theorem t82266_ok : checkTreeNode 11 72 10 [1,8,6,7,0,3,2,0,0,4] [] [] t82266 = true := by
  dsimp only [t82266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120819_ok,t120820_ok,t120821_ok,t120822_ok]
  decide +kernel
def t82265 : CertTree := (.conflictDup 1 3 8 10)
theorem t82265_ok : checkTreeNode 11 72 10 [1,7,6,0,0,3,2,0,9,4] [] [] t82265 = true := by
  decide +kernel
def t82264 : CertTree := (.conflictDup 0 3 5 8)
theorem t82264_ok : checkTreeNode 11 72 10 [1,7,6,0,0,3,2,9,0,4] [] [] t82264 = true := by
  decide +kernel
def t82263 : CertTree := (.conflictDup 0 3 4 7)
theorem t82263_ok : checkTreeNode 11 72 10 [1,7,6,0,9,3,2,0,0,4] [] [] t82263 = true := by
  decide +kernel
def t82262 : CertTree := (.branch false t120815 [(4,t120816),(7,t120817),(8,t120818)])
theorem t82262_ok : checkTreeNode 11 72 10 [1,7,6,9,0,3,2,0,0,4] [] [] t82262 = true := by
  dsimp only [t82262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120815_ok,t120816_ok,t120817_ok,t120818_ok]
  decide +kernel
def t82261 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t82261_ok : checkTreeNode 11 72 10 [1,7,6,0,0,3,2,0,0,4] [9] [] t82261 = true := by
  decide +kernel
def t82260 : CertTree := (.dual 10001 [(909,p 0x44f24418820c2),(455,p 0x3cd24418820c2),(454,p 0x3c924318818c2)] [])
theorem t82260_ok : checkTreeNode 11 72 10 [1,6,0,0,0,3,2,9,8,4] [] [] t82260 = true := by
  decide +kernel
def t82259 : CertTree := (.conflictDup 4 6 8 10)
theorem t82259_ok : checkTreeNode 11 72 10 [1,6,0,0,9,3,2,0,8,4] [] [] t82259 = true := by
  decide +kernel
def t82258 : CertTree := (.branch false t120811 [(2,t120812),(4,t120813),(7,t120814)])
theorem t82258_ok : checkTreeNode 11 72 10 [1,6,0,9,0,3,2,0,8,4] [] [] t82258 = true := by
  dsimp only [t82258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120811_ok,t120812_ok,t120813_ok,t120814_ok]
  decide +kernel
def t82257 : CertTree := (.branch false t120807 [(3,t120808),(4,t120809),(7,t120810)])
theorem t82257_ok : checkTreeNode 11 72 10 [1,6,9,0,0,3,2,0,8,4] [] [] t82257 = true := by
  dsimp only [t82257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120807_ok,t120808_ok,t120809_ok,t120810_ok]
  decide +kernel
def t82256 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t82256_ok : checkTreeNode 11 72 10 [1,6,0,0,0,3,2,0,8,4] [9] [] t82256 = true := by
  decide +kernel
def t82255 : CertTree := (.conflictDup 4 7 8 10)
theorem t82255_ok : checkTreeNode 11 72 10 [1,6,0,0,8,3,2,0,9,4] [] [] t82255 = true := by
  decide +kernel
def t82254 : CertTree := (.conflictDup 4 6 6 8)
theorem t82254_ok : checkTreeNode 11 72 10 [1,6,0,0,8,3,2,9,0,4] [] [] t82254 = true := by
  decide +kernel
def t82253 : CertTree := (.branch false t120803 [(2,t120804),(7,t120805),(8,t120806)])
theorem t82253_ok : checkTreeNode 11 72 10 [1,6,0,9,8,3,2,0,0,4] [] [] t82253 = true := by
  dsimp only [t82253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120803_ok,t120804_ok,t120805_ok,t120806_ok]
  decide +kernel
def t82252 : CertTree := (.dual 9997 [(370,p 0x555290714830a41488e41872083902),(2593,p 0x1544841c2108),(1111,p 0x94a42108)] [])
theorem t82252_ok : checkTreeNode 11 72 10 [1,6,9,0,8,3,2,0,0,4] [] [] t82252 = true := by
  decide +kernel
def t82251 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t82251_ok : checkTreeNode 11 72 10 [1,6,0,0,8,3,2,0,0,4] [9] [] t82251 = true := by
  decide +kernel
def t82250 : CertTree := (.branch false t120799 [(2,t120800),(4,t120801),(7,t120802)])
theorem t82250_ok : checkTreeNode 11 72 10 [1,6,0,8,0,3,2,0,9,4] [] [] t82250 = true := by
  dsimp only [t82250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120799_ok,t120800_ok,t120801_ok,t120802_ok]
  decide +kernel
def t82249 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29262239482c418820c2)] [])
theorem t82249_ok : checkTreeNode 11 72 10 [1,6,0,8,0,3,2,9,0,4] [] [] t82249 = true := by
  decide +kernel
def t82248 : CertTree := (.branch false t120795 [(2,t120796),(7,t120797),(8,t120798)])
theorem t82248_ok : checkTreeNode 11 72 10 [1,6,0,8,9,3,2,0,0,4] [] [] t82248 = true := by
  dsimp only [t82248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120795_ok,t120796_ok,t120797_ok,t120798_ok]
  decide +kernel
def t82247 : CertTree := (.branch false t120791 [(4,t120792),(7,t120793),(8,t120794)])
theorem t82247_ok : checkTreeNode 11 72 10 [1,6,9,8,0,3,2,0,0,4] [] [] t82247 = true := by
  dsimp only [t82247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120791_ok,t120792_ok,t120793_ok,t120794_ok]
  decide +kernel
def t82246 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t82246_ok : checkTreeNode 11 72 10 [1,6,0,8,0,3,2,0,0,4] [9] [] t82246 = true := by
  decide +kernel
def t82245 : CertTree := (.branch false t120787 [(3,t120788),(4,t120789),(7,t120790)])
theorem t82245_ok : checkTreeNode 11 72 10 [1,6,8,0,0,3,2,0,9,4] [] [] t82245 = true := by
  dsimp only [t82245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120787_ok,t120788_ok,t120789_ok,t120790_ok]
  decide +kernel
def t82244 : CertTree := (.conflictDup 1 3 5 8)
theorem t82244_ok : checkTreeNode 11 72 10 [1,6,8,0,0,3,2,9,0,4] [] [] t82244 = true := by
  decide +kernel
def t82243 : CertTree := (.conflictDup 1 3 4 7)
theorem t82243_ok : checkTreeNode 11 72 10 [1,6,8,0,9,3,2,0,0,4] [] [] t82243 = true := by
  decide +kernel
def t82242 : CertTree := (.branch false t120783 [(4,t120784),(7,t120785),(8,t120786)])
theorem t82242_ok : checkTreeNode 11 72 10 [1,6,8,9,0,3,2,0,0,4] [] [] t82242 = true := by
  dsimp only [t82242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120783_ok,t120784_ok,t120785_ok,t120786_ok]
  decide +kernel
def t82241 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t82241_ok : checkTreeNode 11 72 10 [1,6,8,0,0,3,2,0,0,4] [9] [] t82241 = true := by
  decide +kernel
def t81927 : CertTree := (.branch false t120502 [(2,t120503),(3,t120504),(5,t120505)])
theorem t81927_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,2,7,6,5] [] [] t81927 = true := by
  dsimp only [t81927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120502_ok,t120503_ok,t120504_ok,t120505_ok]
  decide +kernel
def t81926 : CertTree := (.branch false t120498 [(2,t120499),(4,t120500),(5,t120501)])
theorem t81926_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,2,7,6,5] [] [] t81926 = true := by
  dsimp only [t81926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120498_ok,t120499_ok,t120500_ok,t120501_ok]
  decide +kernel
def t81925 : CertTree := (.branch false t120494 [(2,t120495),(3,t120496),(7,t120497)])
theorem t81925_ok : checkTreeNode 11 72 10 [1,3,0,0,8,7,2,0,6,5] [] [] t81925 = true := by
  dsimp only [t81925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120494_ok,t120495_ok,t120496_ok,t120497_ok]
  decide +kernel
def t81924 : CertTree := (.branch false t120490 [(2,t120491),(4,t120492),(7,t120493)])
theorem t81924_ok : checkTreeNode 11 72 10 [1,3,0,8,0,7,2,0,6,5] [] [] t81924 = true := by
  dsimp only [t81924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120490_ok,t120491_ok,t120492_ok,t120493_ok]
  decide +kernel
def t81923 : CertTree := (.conflictDup 5 7 8 10)
theorem t81923_ok : checkTreeNode 11 72 10 [1,3,0,0,7,9,2,8,6,5] [] [] t81923 = true := by
  decide +kernel
def t81922 : CertTree := (.conflictDup 3 5 6 9)
theorem t81922_ok : checkTreeNode 11 72 10 [1,3,0,9,7,0,2,8,6,5] [] [] t81922 = true := by
  decide +kernel
def t81921 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t81921_ok : checkTreeNode 11 72 10 [1,3,9,0,7,0,2,8,6,5] [] [] t81921 = true := by
  decide +kernel
def t81920 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81920_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,2,8,6,5] [9] [] t81920 = true := by
  decide +kernel
def t81919 : CertTree := (.conflictDup 6 8 8 10)
theorem t81919_ok : checkTreeNode 11 72 10 [1,3,0,0,7,8,2,9,6,5] [] [] t81919 = true := by
  decide +kernel
def t81918 : CertTree := (.advance 5 7 t120489)
theorem t81918_ok : checkTreeNode 11 72 10 [1,3,0,9,7,8,2,0,6,5] [] [] t81918 = true := by
  dsimp only [t81918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120489_ok]
  decide +kernel
def t81917 : CertTree := (.advance 5 7 t120488)
theorem t81917_ok : checkTreeNode 11 72 10 [1,3,9,0,7,8,2,0,6,5] [] [] t81917 = true := by
  dsimp only [t81917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120488_ok]
  decide +kernel
def t81916 : CertTree := (.dual 10 [(1,p 0x15290712830d24418820c2),(1,p 0x1284091c318818c2),(1,p 0x1218c6),(2,p 0x2108)] [])
theorem t81916_ok : checkTreeNode 11 72 10 [1,3,0,0,7,8,2,0,6,5] [9] [] t81916 = true := by
  decide +kernel
def t81915 : CertTree := (.conflictDup 6 8 8 10)
theorem t81915_ok : checkTreeNode 11 72 10 [1,3,0,8,7,0,2,9,6,5] [] [] t81915 = true := by
  decide +kernel
def t81914 : CertTree := (.conflictDup 5 7 8 10)
theorem t81914_ok : checkTreeNode 11 72 10 [1,3,0,8,7,9,2,0,6,5] [] [] t81914 = true := by
  decide +kernel
def t81913 : CertTree := (.branch false t120485 [(5,t120486),(7,t120487)])
theorem t81913_ok : checkTreeNode 11 72 10 [1,3,9,8,7,0,2,0,6,5] [] [] t81913 = true := by
  dsimp only [t81913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120485_ok,t120486_ok,t120487_ok]
  decide +kernel
def t81912 : CertTree := (.dual 49 [(3,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(1,p 0x1525071e398a1c318818c2)] [])
theorem t81912_ok : checkTreeNode 11 72 10 [1,3,0,8,7,0,2,0,6,5] [9] [] t81912 = true := by
  decide +kernel
def t81911 : CertTree := (.conflictDup 5 7 8 10)
theorem t81911_ok : checkTreeNode 11 72 10 [1,3,0,7,0,9,2,8,6,5] [] [] t81911 = true := by
  decide +kernel
def t81910 : CertTree := (.conflictDup 3 5 6 9)
theorem t81910_ok : checkTreeNode 11 72 10 [1,3,0,7,9,0,2,8,6,5] [] [] t81910 = true := by
  decide +kernel
def t81909 : CertTree := (.conflictDup 1 4 7 10)
theorem t81909_ok : checkTreeNode 11 72 10 [1,3,9,7,0,0,2,8,6,5] [] [] t81909 = true := by
  decide +kernel
def t81908 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81908_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,2,8,6,5] [9] [] t81908 = true := by
  decide +kernel
def t81907 : CertTree := (.conflictDup 6 8 8 10)
theorem t81907_ok : checkTreeNode 11 72 10 [1,3,0,7,0,8,2,9,6,5] [] [] t81907 = true := by
  decide +kernel
def t81906 : CertTree := (.advance 5 7 t120484)
theorem t81906_ok : checkTreeNode 11 72 10 [1,3,0,7,9,8,2,0,6,5] [] [] t81906 = true := by
  dsimp only [t81906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120484_ok]
  decide +kernel
def t81905 : CertTree := (.advance 5 7 t120483)
theorem t81905_ok : checkTreeNode 11 72 10 [1,3,9,7,0,8,2,0,6,5] [] [] t81905 = true := by
  dsimp only [t81905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120483_ok]
  decide +kernel
def t81904 : CertTree := (.dual 10 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x9420314a1c318818c2),(1,p 0x529418c6),(2,p 0x294a)] [])
theorem t81904_ok : checkTreeNode 11 72 10 [1,3,0,7,0,8,2,0,6,5] [9] [] t81904 = true := by
  decide +kernel
def t81903 : CertTree := (.conflictDup 6 8 8 10)
theorem t81903_ok : checkTreeNode 11 72 10 [1,3,0,7,8,0,2,9,6,5] [] [] t81903 = true := by
  decide +kernel
def t81902 : CertTree := (.conflictDup 5 7 8 10)
theorem t81902_ok : checkTreeNode 11 72 10 [1,3,0,7,8,9,2,0,6,5] [] [] t81902 = true := by
  decide +kernel
def t81901 : CertTree := (.branch false t120480 [(5,t120481),(7,t120482)])
theorem t81901_ok : checkTreeNode 11 72 10 [1,3,9,7,8,0,2,0,6,5] [] [] t81901 = true := by
  dsimp only [t81901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120480_ok,t120481_ok,t120482_ok]
  decide +kernel
def t81900 : CertTree := (.dual 49 [(3,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(1,p 0x1525071e398a1c318818c2)] [])
theorem t81900_ok : checkTreeNode 11 72 10 [1,3,0,7,8,0,2,0,6,5] [9] [] t81900 = true := by
  decide +kernel
def t48438 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t48438_ok : checkTreeNode 11 72 9 [1,0,6,0,0,3,2,8,7,4] [] [] t48438 = true := by
  decide +kernel
def t48437 : CertTree := (.conflictDup 4 6 8 10)
theorem t48437_ok : checkTreeNode 11 72 9 [1,0,6,0,8,3,2,0,7,4] [] [] t48437 = true := by
  decide +kernel
def t48436 : CertTree := (.branch false t82272 [(1,t82273),(4,t82274),(7,t82275)])
theorem t48436_ok : checkTreeNode 11 72 9 [1,0,6,8,0,3,2,0,7,4] [] [] t48436 = true := by
  dsimp only [t48436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82272_ok,t82273_ok,t82274_ok,t82275_ok]
  decide +kernel
def t48435 : CertTree := (.advance 0 2 t82271)
theorem t48435_ok : checkTreeNode 11 72 9 [1,8,6,0,0,3,2,0,7,4] [] [] t48435 = true := by
  dsimp only [t48435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82271_ok]
  decide +kernel
def t48434 : CertTree := (.dual 10005 [(556,p 0x54a41c520c44f1c831a2082),(1111,p 0x4c841c420c3c91083121882)] [])
theorem t48434_ok : checkTreeNode 11 72 9 [1,0,6,0,0,3,2,0,7,4] [8] [] t48434 = true := by
  decide +kernel
def t48433 : CertTree := (.conflictDup 4 7 8 10)
theorem t48433_ok : checkTreeNode 11 72 9 [1,0,6,0,7,3,2,0,8,4] [] [] t48433 = true := by
  decide +kernel
def t48432 : CertTree := (.conflictDup 4 6 6 8)
theorem t48432_ok : checkTreeNode 11 72 9 [1,0,6,0,7,3,2,8,0,4] [] [] t48432 = true := by
  decide +kernel
def t48431 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t48431_ok : checkTreeNode 11 72 9 [1,0,6,8,7,3,2,0,0,4] [] [] t48431 = true := by
  decide +kernel
def t48430 : CertTree := (.dual 10005 [(385,p 0x555290710830841478e41862083102),(769,p 0x1544841c2908),(2308,p 0x1544841c2108),(769,p 0x5484202108)] [])
theorem t48430_ok : checkTreeNode 11 72 9 [1,8,6,0,7,3,2,0,0,4] [] [] t48430 = true := by
  decide +kernel
def t48429 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t48429_ok : checkTreeNode 11 72 9 [1,0,6,0,7,3,2,0,0,4] [8] [] t48429 = true := by
  decide +kernel
def t48428 : CertTree := (.branch false t82267 [(1,t82268),(4,t82269),(7,t82270)])
theorem t48428_ok : checkTreeNode 11 72 9 [1,0,6,7,0,3,2,0,8,4] [] [] t48428 = true := by
  dsimp only [t48428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82267_ok,t82268_ok,t82269_ok,t82270_ok]
  decide +kernel
def t48427 : CertTree := (.conflictDup 2 4 5 8)
theorem t48427_ok : checkTreeNode 11 72 9 [1,0,6,7,0,3,2,8,0,4] [] [] t48427 = true := by
  decide +kernel
def t48426 : CertTree := (.conflictDup 2 4 4 7)
theorem t48426_ok : checkTreeNode 11 72 9 [1,0,6,7,8,3,2,0,0,4] [] [] t48426 = true := by
  decide +kernel
def t48425 : CertTree := (.advance 0 2 t82266)
theorem t48425_ok : checkTreeNode 11 72 9 [1,8,6,7,0,3,2,0,0,4] [] [] t48425 = true := by
  dsimp only [t48425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82266_ok]
  decide +kernel
def t48424 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t48424_ok : checkTreeNode 11 72 9 [1,0,6,7,0,3,2,0,0,4] [8] [] t48424 = true := by
  decide +kernel
def t48423 : CertTree := (.branch false t82261 [(3,t82262),(4,t82263),(7,t82264),(8,t82265)])
theorem t48423_ok : checkTreeNode 11 72 9 [1,7,6,0,0,3,2,0,0,4] [] [] t48423 = true := by
  dsimp only [t48423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82261_ok,t82262_ok,t82263_ok,t82264_ok,t82265_ok]
  decide +kernel
def t48422 : CertTree := (.branch false t82256 [(2,t82257),(3,t82258),(4,t82259),(7,t82260)])
theorem t48422_ok : checkTreeNode 11 72 9 [1,6,0,0,0,3,2,0,8,4] [] [] t48422 = true := by
  dsimp only [t48422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82256_ok,t82257_ok,t82258_ok,t82259_ok,t82260_ok]
  decide +kernel
def t48421 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c44f2c418820c2)] [])
theorem t48421_ok : checkTreeNode 11 72 9 [1,6,0,0,0,3,2,8,0,4] [] [] t48421 = true := by
  decide +kernel
def t48420 : CertTree := (.branch false t82251 [(2,t82252),(3,t82253),(7,t82254),(8,t82255)])
theorem t48420_ok : checkTreeNode 11 72 9 [1,6,0,0,8,3,2,0,0,4] [] [] t48420 = true := by
  dsimp only [t48420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82251_ok,t82252_ok,t82253_ok,t82254_ok,t82255_ok]
  decide +kernel
def t48419 : CertTree := (.branch false t82246 [(2,t82247),(4,t82248),(7,t82249),(8,t82250)])
theorem t48419_ok : checkTreeNode 11 72 9 [1,6,0,8,0,3,2,0,0,4] [] [] t48419 = true := by
  dsimp only [t48419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82246_ok,t82247_ok,t82248_ok,t82249_ok,t82250_ok]
  decide +kernel
def t48418 : CertTree := (.branch false t82241 [(3,t82242),(4,t82243),(7,t82244),(8,t82245)])
theorem t48418_ok : checkTreeNode 11 72 9 [1,6,8,0,0,3,2,0,0,4] [] [] t48418 = true := by
  dsimp only [t48418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82241_ok,t82242_ok,t82243_ok,t82244_ok,t82245_ok]
  decide +kernel
def t48417 : CertTree := (.dual 8 [(1,p 0x1554a41c420c3cd2c418820c2),(1,p 0x54842069218c6)] [])
theorem t48417_ok : checkTreeNode 11 72 9 [1,6,0,0,0,3,2,0,0,4] [8] [] t48417 = true := by
  decide +kernel
def t48009 : CertTree := (.dual 4 [(1,p 0x34b24318818c2),(1,p 0x162108)] [])
theorem t48009_ok : checkTreeNode 11 72 9 [1,3,0,0,0,8,2,7,6,5] [] [] t48009 = true := by
  decide +kernel
def t48008 : CertTree := (.advance 6 8 t81927)
theorem t48008_ok : checkTreeNode 11 72 9 [1,3,0,0,8,0,2,7,6,5] [] [] t48008 = true := by
  dsimp only [t48008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81927_ok]
  decide +kernel
def t48007 : CertTree := (.advance 6 8 t81926)
theorem t48007_ok : checkTreeNode 11 72 9 [1,3,0,8,0,0,2,7,6,5] [] [] t48007 = true := by
  dsimp only [t48007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81926_ok]
  decide +kernel
def t48006 : CertTree := (.conflictDup 1 3 8 10)
theorem t48006_ok : checkTreeNode 11 72 9 [1,3,8,0,0,0,2,7,6,5] [] [] t48006 = true := by
  decide +kernel
def t48005 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t48005_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,2,7,6,5] [8] [] t48005 = true := by
  decide +kernel
def t48004 : CertTree := (.dual 4 [(1,p 0x34b24318818c2),(1,p 0x162108)] [])
theorem t48004_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,2,8,6,5] [] [] t48004 = true := by
  decide +kernel
def t48003 : CertTree := (.advance 5 7 t81925)
theorem t48003_ok : checkTreeNode 11 72 9 [1,3,0,0,8,7,2,0,6,5] [] [] t48003 = true := by
  dsimp only [t48003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81925_ok]
  decide +kernel
def t48002 : CertTree := (.advance 5 7 t81924)
theorem t48002_ok : checkTreeNode 11 72 9 [1,3,0,8,0,7,2,0,6,5] [] [] t48002 = true := by
  dsimp only [t48002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81924_ok]
  decide +kernel
def t48001 : CertTree := (.conflictDup 1 3 8 10)
theorem t48001_ok : checkTreeNode 11 72 9 [1,3,8,0,0,7,2,0,6,5] [] [] t48001 = true := by
  decide +kernel
def t48000 : CertTree := (.dual 8 [(1,p 0x54a41c420c3cd2c418820c2),(1,p 0x842069218c6)] [])
theorem t48000_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,2,0,6,5] [8] [] t48000 = true := by
  decide +kernel
def t47999 : CertTree := (.branch false t81920 [(2,t81921),(3,t81922),(5,t81923)])
theorem t47999_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,2,8,6,5] [] [] t47999 = true := by
  dsimp only [t47999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81920_ok,t81921_ok,t81922_ok,t81923_ok]
  decide +kernel
def t47998 : CertTree := (.branch false t81916 [(2,t81917),(3,t81918),(7,t81919)])
theorem t47998_ok : checkTreeNode 11 72 9 [1,3,0,0,7,8,2,0,6,5] [] [] t47998 = true := by
  dsimp only [t47998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81916_ok,t81917_ok,t81918_ok,t81919_ok]
  decide +kernel
def t47997 : CertTree := (.branch false t81912 [(2,t81913),(5,t81914),(7,t81915)])
theorem t47997_ok : checkTreeNode 11 72 9 [1,3,0,8,7,0,2,0,6,5] [] [] t47997 = true := by
  dsimp only [t47997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81912_ok,t81913_ok,t81914_ok,t81915_ok]
  decide +kernel
def t47996 : CertTree := (.conflictDup 1 3 8 10)
theorem t47996_ok : checkTreeNode 11 72 9 [1,3,8,0,7,0,2,0,6,5] [] [] t47996 = true := by
  decide +kernel
def t47995 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(417,p 0x54941c78e628b1c318818c2),(417,p 0x4c841c78e628b1c318818c2)] [])
theorem t47995_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,2,0,6,5] [8] [] t47995 = true := by
  decide +kernel
def t47994 : CertTree := (.branch false t81908 [(2,t81909),(4,t81910),(5,t81911)])
theorem t47994_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,2,8,6,5] [] [] t47994 = true := by
  dsimp only [t47994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81908_ok,t81909_ok,t81910_ok,t81911_ok]
  decide +kernel
def t47993 : CertTree := (.branch false t81904 [(2,t81905),(4,t81906),(7,t81907)])
theorem t47993_ok : checkTreeNode 11 72 9 [1,3,0,7,0,8,2,0,6,5] [] [] t47993 = true := by
  dsimp only [t47993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81904_ok,t81905_ok,t81906_ok,t81907_ok]
  decide +kernel
def t47992 : CertTree := (.branch false t81900 [(2,t81901),(5,t81902),(7,t81903)])
theorem t47992_ok : checkTreeNode 11 72 9 [1,3,0,7,8,0,2,0,6,5] [] [] t47992 = true := by
  dsimp only [t47992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81900_ok,t81901_ok,t81902_ok,t81903_ok]
  decide +kernel
def t47991 : CertTree := (.conflictDup 1 3 8 10)
theorem t47991_ok : checkTreeNode 11 72 9 [1,3,8,7,0,0,2,0,6,5] [] [] t47991 = true := by
  decide +kernel
def t47990 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t47990_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,2,0,6,5] [8] [] t47990 = true := by
  decide +kernel
def t24449 : CertTree := (.branch false t48434 [(1,t48435),(3,t48436),(4,t48437),(7,t48438)])
theorem t24449_ok : checkTreeNode 11 72 8 [1,0,6,0,0,3,2,0,7,4] [] [] t24449 = true := by
  dsimp only [t24449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48434_ok,t48435_ok,t48436_ok,t48437_ok,t48438_ok]
  decide +kernel
def t24448 : CertTree := (.dual 5001 [(469,p 0xa94940a49c524c44f1883122082),(156,p 0xa94940a49c524c44b1083122082)] [])
theorem t24448_ok : checkTreeNode 11 72 8 [1,0,6,0,0,3,2,7,0,4] [] [] t24448 = true := by
  decide +kernel
def t24447 : CertTree := (.branch false t48429 [(1,t48430),(3,t48431),(7,t48432),(8,t48433)])
theorem t24447_ok : checkTreeNode 11 72 8 [1,0,6,0,7,3,2,0,0,4] [] [] t24447 = true := by
  dsimp only [t24447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48429_ok,t48430_ok,t48431_ok,t48432_ok,t48433_ok]
  decide +kernel
def t24446 : CertTree := (.branch false t48424 [(1,t48425),(4,t48426),(7,t48427),(8,t48428)])
theorem t24446_ok : checkTreeNode 11 72 8 [1,0,6,7,0,3,2,0,0,4] [] [] t24446 = true := by
  dsimp only [t24446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48424_ok,t48425_ok,t48426_ok,t48427_ok,t48428_ok]
  decide +kernel
def t24445 : CertTree := (.advance 0 2 t48423)
theorem t24445_ok : checkTreeNode 11 72 8 [1,7,6,0,0,3,2,0,0,4] [] [] t24445 = true := by
  dsimp only [t24445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48423_ok]
  decide +kernel
def t24444 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t24444_ok : checkTreeNode 11 72 8 [1,0,6,0,0,3,2,0,0,4] [7] [] t24444 = true := by
  decide +kernel
def t24443 : CertTree := (.branch false t48417 [(2,t48418),(3,t48419),(4,t48420),(7,t48421),(8,t48422)])
theorem t24443_ok : checkTreeNode 11 72 8 [1,6,0,0,0,3,2,0,0,4] [] [] t24443 = true := by
  dsimp only [t24443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48417_ok,t48418_ok,t48419_ok,t48420_ok,t48421_ok,t48422_ok]
  decide +kernel
def t24137 : CertTree := (.branch false t48005 [(2,t48006),(3,t48007),(4,t48008),(5,t48009)])
theorem t24137_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,2,7,6,5] [] [] t24137 = true := by
  dsimp only [t24137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48005_ok,t48006_ok,t48007_ok,t48008_ok,t48009_ok]
  decide +kernel
def t24136 : CertTree := (.branch false t48000 [(2,t48001),(3,t48002),(4,t48003),(7,t48004)])
theorem t24136_ok : checkTreeNode 11 72 8 [1,3,0,0,0,7,2,0,6,5] [] [] t24136 = true := by
  dsimp only [t24136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48000_ok,t48001_ok,t48002_ok,t48003_ok,t48004_ok]
  decide +kernel
def t24135 : CertTree := (.branch false t47995 [(2,t47996),(3,t47997),(5,t47998),(7,t47999)])
theorem t24135_ok : checkTreeNode 11 72 8 [1,3,0,0,7,0,2,0,6,5] [] [] t24135 = true := by
  dsimp only [t24135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47995_ok,t47996_ok,t47997_ok,t47998_ok,t47999_ok]
  decide +kernel
def t24134 : CertTree := (.branch false t47990 [(2,t47991),(4,t47992),(5,t47993),(7,t47994)])
theorem t24134_ok : checkTreeNode 11 72 8 [1,3,0,7,0,0,2,0,6,5] [] [] t24134 = true := by
  dsimp only [t24134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47990_ok,t47991_ok,t47992_ok,t47993_ok,t47994_ok]
  decide +kernel
def t24133 : CertTree := (.conflictDup 0 3 8 10)
theorem t24133_ok : checkTreeNode 11 72 8 [1,3,7,0,0,0,2,0,6,5] [] [] t24133 = true := by
  decide +kernel
def t24132 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t24132_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,2,0,6,5] [7] [] t24132 = true := by
  decide +kernel
def t9775 : CertTree := (.branch false t24444 [(1,t24445),(3,t24446),(4,t24447),(7,t24448),(8,t24449)])
theorem t9775_ok : checkTreeNode 11 72 7 [1,0,6,0,0,3,2,0,0,4] [] [] t9775 = true := by
  dsimp only [t9775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24444_ok,t24445_ok,t24446_ok,t24447_ok,t24448_ok,t24449_ok]
  decide +kernel
def t9774 : CertTree := (.advance 0 2 t24443)
theorem t9774_ok : checkTreeNode 11 72 7 [1,6,0,0,0,3,2,0,0,4] [] [] t9774 = true := by
  dsimp only [t9774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24443_ok]
  decide +kernel
def t9773 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e6962882),(2,p 0x2aa94838841879a5922082),(2,p 0x54a42069638e1882),(1,p 0x14948b10840a1082)] [])
theorem t9773_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,2,0,0,4] [6] [] t9773 = true := by
  decide +kernel
def t9516 : CertTree := (.branch false t24132 [(2,t24133),(3,t24134),(4,t24135),(5,t24136),(7,t24137)])
theorem t9516_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,2,0,6,5] [] [] t9516 = true := by
  dsimp only [t9516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24132_ok,t24133_ok,t24134_ok,t24135_ok,t24136_ok,t24137_ok]
  decide +kernel
end Pure11L72
