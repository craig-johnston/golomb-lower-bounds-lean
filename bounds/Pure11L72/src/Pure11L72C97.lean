import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228647 : CertTree := (.conflictDup 0 5 6 10)
theorem t228647_ok : checkTreeNode 11 72 17 [1,6,4,16,2,13,12,9,5,3] [] [] t228647 = true := by
  decide +kernel
def t228646 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t228646_ok : checkTreeNode 11 72 17 [1,6,4,0,2,13,12,9,5,3] [16] [] t228646 = true := by
  decide +kernel
def t228645 : CertTree := (.conflictDup 2 4 7 10)
theorem t228645_ok : checkTreeNode 11 72 17 [1,6,4,16,2,13,9,12,5,3] [14] [] t228645 = true := by
  decide +kernel
def t228644 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228644_ok : checkTreeNode 11 72 17 [1,6,4,0,2,13,9,12,5,3] [16,14] [] t228644 = true := by
  decide +kernel
def t228643 : CertTree := (.conflictDup 3 5 7 10)
theorem t228643_ok : checkTreeNode 11 72 17 [1,5,4,16,2,12,13,7,8,3] [] [] t228643 = true := by
  decide +kernel
def t228642 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t228642_ok : checkTreeNode 11 72 17 [1,5,4,0,2,12,13,7,8,3] [16] [] t228642 = true := by
  decide +kernel
def t226144 : CertTree := (.branch false t228646 [(3,t228647)])
theorem t226144_ok : checkTreeNode 11 72 16 [1,6,4,0,2,13,12,9,5,3] [] [] t226144 = true := by
  dsimp only [t226144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228646_ok,t228647_ok]
  decide +kernel
def t226143 : CertTree := (.branch false t228644 [(3,t228645)])
theorem t226143_ok : checkTreeNode 11 72 16 [1,6,4,0,2,13,9,12,5,3] [14] [] t226143 = true := by
  dsimp only [t226143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228644_ok,t228645_ok]
  decide +kernel
def t226142 : CertTree := (.conflictDup 4 6 7 10)
theorem t226142_ok : checkTreeNode 11 72 16 [1,6,4,0,2,15,8,5,9,3] [] [] t226142 = true := by
  decide +kernel
def t226141 : CertTree := (.conflictDup 3 5 7 10)
theorem t226141_ok : checkTreeNode 11 72 16 [1,6,4,15,2,0,8,5,9,3] [] [] t226141 = true := by
  decide +kernel
def t226140 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t226140_ok : checkTreeNode 11 72 16 [1,6,4,0,2,0,8,5,9,3] [15] [] t226140 = true := by
  decide +kernel
def t226139 : CertTree := (.conflictDup 3 5 7 9)
theorem t226139_ok : checkTreeNode 11 72 16 [1,6,4,15,2,14,5,8,9,3] [] [] t226139 = true := by
  decide +kernel
def t226138 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t226138_ok : checkTreeNode 11 72 16 [1,6,4,0,2,14,5,8,9,3] [15] [] t226138 = true := by
  decide +kernel
def t226137 : CertTree := (.branch false t228642 [(3,t228643)])
theorem t226137_ok : checkTreeNode 11 72 16 [1,5,4,0,2,12,13,7,8,3] [] [] t226137 = true := by
  dsimp only [t226137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228642_ok,t228643_ok]
  decide +kernel
def t221034 : CertTree := (.advance 4 6 t226144)
theorem t221034_ok : checkTreeNode 11 72 15 [1,6,4,0,2,13,12,9,5,3] [] [] t221034 = true := by
  dsimp only [t221034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226144_ok]
  decide +kernel
def t221033 : CertTree := (.conflictDup 2 5 7 10)
theorem t221033_ok : checkTreeNode 11 72 15 [1,6,4,14,2,13,9,12,5,3] [] [] t221033 = true := by
  decide +kernel
def t221032 : CertTree := (.advance 4 6 t226143)
theorem t221032_ok : checkTreeNode 11 72 15 [1,6,4,0,2,13,9,12,5,3] [14] [] t221032 = true := by
  dsimp only [t221032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226143_ok]
  decide +kernel
def t221031 : CertTree := (.branch false t226140 [(3,t226141),(5,t226142)])
theorem t221031_ok : checkTreeNode 11 72 15 [1,6,4,0,2,0,8,5,9,3] [] [] t221031 = true := by
  dsimp only [t221031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226140_ok,t226141_ok,t226142_ok]
  decide +kernel
def t221030 : CertTree := (.branch false t226138 [(3,t226139)])
theorem t221030_ok : checkTreeNode 11 72 15 [1,6,4,0,2,14,5,8,9,3] [] [] t221030 = true := by
  dsimp only [t221030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226138_ok,t226139_ok]
  decide +kernel
def t221029 : CertTree := (.conflictDup 2 5 7 10)
theorem t221029_ok : checkTreeNode 11 72 15 [1,6,4,14,2,0,5,8,9,3] [] [] t221029 = true := by
  decide +kernel
def t221028 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t221028_ok : checkTreeNode 11 72 15 [1,6,4,0,2,0,5,8,9,3] [14] [] t221028 = true := by
  decide +kernel
def t221027 : CertTree := (.advance 7 9 t226137)
theorem t221027_ok : checkTreeNode 11 72 15 [1,5,4,0,2,12,13,7,8,3] [] [] t221027 = true := by
  dsimp only [t221027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226137_ok]
  decide +kernel
def t209276 : CertTree := (.advance 7 9 t221034)
theorem t209276_ok : checkTreeNode 11 72 14 [1,6,4,0,2,13,12,9,5,3] [] [] t209276 = true := by
  dsimp only [t209276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221034_ok]
  decide +kernel
def t209275 : CertTree := (.conflictDup 2 4 7 10)
theorem t209275_ok : checkTreeNode 11 72 14 [1,6,4,13,2,0,12,9,5,3] [] [] t209275 = true := by
  decide +kernel
def t209274 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t209274_ok : checkTreeNode 11 72 14 [1,6,4,0,2,0,12,9,5,3] [13] [] t209274 = true := by
  decide +kernel
def t209273 : CertTree := (.branch false t221032 [(3,t221033)])
theorem t209273_ok : checkTreeNode 11 72 14 [1,6,4,0,2,13,9,12,5,3] [] [] t209273 = true := by
  dsimp only [t209273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221032_ok,t221033_ok]
  decide +kernel
def t209272 : CertTree := (.conflictDup 2 4 7 9)
theorem t209272_ok : checkTreeNode 11 72 14 [1,6,4,13,2,0,9,12,5,3] [] [] t209272 = true := by
  decide +kernel
def t209271 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t209271_ok : checkTreeNode 11 72 14 [1,6,4,0,2,0,9,12,5,3] [13] [] t209271 = true := by
  decide +kernel
def t209270 : CertTree := (.conflictDup 5 7 7 10)
theorem t209270_ok : checkTreeNode 11 72 14 [1,6,4,0,2,12,9,13,5,3] [] [] t209270 = true := by
  decide +kernel
def t209269 : CertTree := (.conflictDup 1 4 4 7)
theorem t209269_ok : checkTreeNode 11 72 14 [1,6,4,13,2,12,9,0,5,3] [] [] t209269 = true := by
  decide +kernel
def t209268 : CertTree := (.dual 4 [(1,p 0x2508162906),(2,p 0x4210)] [])
theorem t209268_ok : checkTreeNode 11 72 14 [1,6,4,0,2,12,9,0,5,3] [13] [] t209268 = true := by
  decide +kernel
def t209267 : CertTree := (.conflictDup 2 5 7 9)
theorem t209267_ok : checkTreeNode 11 72 14 [1,6,4,12,2,0,9,13,5,3] [] [] t209267 = true := by
  decide +kernel
def t209266 : CertTree := (.conflictDup 1 4 5 7)
theorem t209266_ok : checkTreeNode 11 72 14 [1,6,4,12,2,13,9,0,5,3] [] [] t209266 = true := by
  decide +kernel
def t209265 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t209265_ok : checkTreeNode 11 72 14 [1,6,4,12,2,0,9,0,5,3] [13] [] t209265 = true := by
  decide +kernel
def t209264 : CertTree := (.advance 7 9 t221031)
theorem t209264_ok : checkTreeNode 11 72 14 [1,6,4,0,2,0,8,5,9,3] [] [] t209264 = true := by
  dsimp only [t209264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221031_ok]
  decide +kernel
def t209263 : CertTree := (.conflictDup 4 6 6 8)
theorem t209263_ok : checkTreeNode 11 72 14 [1,7,4,0,2,13,5,10,6,3] [] [] t209263 = true := by
  decide +kernel
def t209262 : CertTree := (.conflictDup 2 5 7 10)
theorem t209262_ok : checkTreeNode 11 72 14 [1,7,4,13,2,0,5,10,6,3] [] [] t209262 = true := by
  decide +kernel
def t209261 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t209261_ok : checkTreeNode 11 72 14 [1,7,4,0,2,0,5,10,6,3] [13] [] t209261 = true := by
  decide +kernel
def t209260 : CertTree := (.branch false t221028 [(3,t221029),(5,t221030)])
theorem t209260_ok : checkTreeNode 11 72 14 [1,6,4,0,2,0,5,8,9,3] [] [] t209260 = true := by
  dsimp only [t209260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221028_ok,t221029_ok,t221030_ok]
  decide +kernel
def t209259 : CertTree := (.conflictDup 4 6 7 9)
theorem t209259_ok : checkTreeNode 11 72 14 [1,5,4,0,2,13,12,7,8,3] [] [] t209259 = true := by
  decide +kernel
def t209258 : CertTree := (.conflictDup 3 5 7 9)
theorem t209258_ok : checkTreeNode 11 72 14 [1,5,4,13,2,0,12,7,8,3] [] [] t209258 = true := by
  decide +kernel
def t209257 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t209257_ok : checkTreeNode 11 72 14 [1,5,4,0,2,0,12,7,8,3] [13] [] t209257 = true := by
  decide +kernel
def t209256 : CertTree := (.advance 4 6 t221027)
theorem t209256_ok : checkTreeNode 11 72 14 [1,5,4,0,2,12,13,7,8,3] [] [] t209256 = true := by
  dsimp only [t209256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221027_ok]
  decide +kernel
def t209255 : CertTree := (.conflictDup 3 5 7 9)
theorem t209255_ok : checkTreeNode 11 72 14 [1,5,4,13,2,12,0,7,8,3] [] [] t209255 = true := by
  decide +kernel
def t209254 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t209254_ok : checkTreeNode 11 72 14 [1,5,4,0,2,12,0,7,8,3] [13] [] t209254 = true := by
  decide +kernel
def t209253 : CertTree := (.conflictDup 5 7 7 9)
theorem t209253_ok : checkTreeNode 11 72 14 [1,5,4,0,2,13,7,12,8,3] [] [] t209253 = true := by
  decide +kernel
def t209252 : CertTree := (.conflictDup 0 4 7 10)
theorem t209252_ok : checkTreeNode 11 72 14 [1,5,4,13,2,0,7,12,8,3] [] [] t209252 = true := by
  decide +kernel
def t209251 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t209251_ok : checkTreeNode 11 72 14 [1,5,4,0,2,0,7,12,8,3] [13] [] t209251 = true := by
  decide +kernel
def t209250 : CertTree := (.conflictDup 4 7 7 9)
theorem t209250_ok : checkTreeNode 11 72 14 [1,5,4,0,2,12,7,13,8,3] [] [] t209250 = true := by
  decide +kernel
def t209249 : CertTree := (.conflictDup 2 5 5 7)
theorem t209249_ok : checkTreeNode 11 72 14 [1,5,4,13,2,12,7,0,8,3] [] [] t209249 = true := by
  decide +kernel
def t209248 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t209248_ok : checkTreeNode 11 72 14 [1,5,4,0,2,12,7,0,8,3] [13] [] t209248 = true := by
  decide +kernel
def t186776 : CertTree := (.conflictDup 3 5 7 10)
theorem t186776_ok : checkTreeNode 11 72 13 [1,0,4,12,2,7,10,6,5,3] [] [] t186776 = true := by
  decide +kernel
def t186775 : CertTree := (.conflictDup 1 3 6 8)
theorem t186775_ok : checkTreeNode 11 72 13 [1,12,4,0,2,7,10,6,5,3] [] [] t186775 = true := by
  decide +kernel
def t186774 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t186774_ok : checkTreeNode 11 72 13 [1,0,4,0,2,7,10,6,5,3] [12] [] t186774 = true := by
  decide +kernel
def t186773 : CertTree := (.conflictDup 5 7 7 10)
theorem t186773_ok : checkTreeNode 11 72 13 [1,0,4,7,2,12,6,10,5,3] [] [] t186773 = true := by
  decide +kernel
def t186772 : CertTree := (.conflictDup 0 4 6 10)
theorem t186772_ok : checkTreeNode 11 72 13 [1,12,4,7,2,0,6,10,5,3] [] [] t186772 = true := by
  decide +kernel
def t186771 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t186771_ok : checkTreeNode 11 72 13 [1,0,4,7,2,0,6,10,5,3] [12] [] t186771 = true := by
  decide +kernel
def t186770 : CertTree := (.branch false t209274 [(3,t209275),(5,t209276)])
theorem t186770_ok : checkTreeNode 11 72 13 [1,6,4,0,2,0,12,9,5,3] [] [] t186770 = true := by
  dsimp only [t186770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209274_ok,t209275_ok,t209276_ok]
  decide +kernel
def t186769 : CertTree := (.conflictDup 4 6 7 9)
theorem t186769_ok : checkTreeNode 11 72 13 [1,6,4,0,2,12,0,9,5,3] [] [] t186769 = true := by
  decide +kernel
def t186768 : CertTree := (.conflictDup 3 5 7 9)
theorem t186768_ok : checkTreeNode 11 72 13 [1,6,4,12,2,0,0,9,5,3] [] [] t186768 = true := by
  decide +kernel
def t186767 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t186767_ok : checkTreeNode 11 72 13 [1,6,4,0,2,0,0,9,5,3] [12] [] t186767 = true := by
  decide +kernel
def t186766 : CertTree := (.branch false t209271 [(3,t209272),(5,t209273)])
theorem t186766_ok : checkTreeNode 11 72 13 [1,6,4,0,2,0,9,12,5,3] [] [] t186766 = true := by
  dsimp only [t186766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209271_ok,t209272_ok,t209273_ok]
  decide +kernel
def t186765 : CertTree := (.branch false t209268 [(3,t209269),(7,t209270)])
theorem t186765_ok : checkTreeNode 11 72 13 [1,6,4,0,2,12,9,0,5,3] [] [] t186765 = true := by
  dsimp only [t186765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209268_ok,t209269_ok,t209270_ok]
  decide +kernel
def t186764 : CertTree := (.branch false t209265 [(5,t209266),(7,t209267)])
theorem t186764_ok : checkTreeNode 11 72 13 [1,6,4,12,2,0,9,0,5,3] [] [] t186764 = true := by
  dsimp only [t186764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209265_ok,t209266_ok,t209267_ok]
  decide +kernel
def t186763 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t186763_ok : checkTreeNode 11 72 13 [1,6,4,0,2,0,9,0,5,3] [12] [] t186763 = true := by
  decide +kernel
def t186762 : CertTree := (.advance 6 8 t209264)
theorem t186762_ok : checkTreeNode 11 72 13 [1,6,4,0,2,0,8,5,9,3] [] [] t186762 = true := by
  dsimp only [t186762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209264_ok]
  decide +kernel
def t186761 : CertTree := (.branch false t209261 [(3,t209262),(5,t209263)])
theorem t186761_ok : checkTreeNode 11 72 13 [1,7,4,0,2,0,5,10,6,3] [] [] t186761 = true := by
  dsimp only [t186761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209261_ok,t209262_ok,t209263_ok]
  decide +kernel
def t186760 : CertTree := (.advance 6 8 t209260)
theorem t186760_ok : checkTreeNode 11 72 13 [1,6,4,0,2,0,5,8,9,3] [] [] t186760 = true := by
  dsimp only [t186760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209260_ok]
  decide +kernel
def t186759 : CertTree := (.branch false t209257 [(3,t209258),(5,t209259)])
theorem t186759_ok : checkTreeNode 11 72 13 [1,5,4,0,2,0,12,7,8,3] [] [] t186759 = true := by
  dsimp only [t186759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209257_ok,t209258_ok,t209259_ok]
  decide +kernel
def t186758 : CertTree := (.branch false t209254 [(3,t209255),(6,t209256)])
theorem t186758_ok : checkTreeNode 11 72 13 [1,5,4,0,2,12,0,7,8,3] [] [] t186758 = true := by
  dsimp only [t186758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209254_ok,t209255_ok,t209256_ok]
  decide +kernel
def t186757 : CertTree := (.conflictDup 2 5 7 10)
theorem t186757_ok : checkTreeNode 11 72 13 [1,5,4,12,2,0,0,7,8,3] [] [] t186757 = true := by
  decide +kernel
def t186756 : CertTree := (.dual 10001 [(667,p 0x1544831468a41852082902),(666,p 0x99e398a2c520c2904),(1334,p 0x79a318a)] [])
theorem t186756_ok : checkTreeNode 11 72 13 [1,5,4,0,2,0,0,7,8,3] [12] [] t186756 = true := by
  decide +kernel
def t186755 : CertTree := (.conflictDup 4 6 8 10)
theorem t186755_ok : checkTreeNode 11 72 13 [1,5,4,0,2,12,8,7,11,3] [] [] t186755 = true := by
  decide +kernel
def t186754 : CertTree := (.conflictDup 3 5 8 10)
theorem t186754_ok : checkTreeNode 11 72 13 [1,5,4,12,2,0,8,7,11,3] [] [] t186754 = true := by
  decide +kernel
def t186753 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t186753_ok : checkTreeNode 11 72 13 [1,5,4,0,2,0,8,7,11,3] [12] [] t186753 = true := by
  decide +kernel
def t186752 : CertTree := (.conflictDup 6 8 8 10)
theorem t186752_ok : checkTreeNode 11 72 13 [1,5,4,0,2,11,8,7,12,3] [] [] t186752 = true := by
  decide +kernel
def t186751 : CertTree := (.conflictDup 1 4 4 7)
theorem t186751_ok : checkTreeNode 11 72 13 [1,5,4,12,2,11,8,7,0,3] [] [] t186751 = true := by
  decide +kernel
def t186750 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t186750_ok : checkTreeNode 11 72 13 [1,5,4,0,2,11,8,7,0,3] [12] [] t186750 = true := by
  decide +kernel
def t186749 : CertTree := (.branch false t209251 [(3,t209252),(5,t209253)])
theorem t186749_ok : checkTreeNode 11 72 13 [1,5,4,0,2,0,7,12,8,3] [] [] t186749 = true := by
  dsimp only [t186749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209251_ok,t209252_ok,t209253_ok]
  decide +kernel
def t186748 : CertTree := (.branch false t209248 [(3,t209249),(7,t209250)])
theorem t186748_ok : checkTreeNode 11 72 13 [1,5,4,0,2,12,7,0,8,3] [] [] t186748 = true := by
  dsimp only [t186748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209248_ok,t209249_ok,t209250_ok]
  decide +kernel
def t186747 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t186747_ok : checkTreeNode 11 72 13 [1,5,4,12,2,0,7,0,8,3] [] [] t186747 = true := by
  decide +kernel
def t186746 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t186746_ok : checkTreeNode 11 72 13 [1,5,4,0,2,0,7,0,8,3] [12] [] t186746 = true := by
  decide +kernel
def t186745 : CertTree := (.conflictDup 4 6 8 10)
theorem t186745_ok : checkTreeNode 11 72 13 [1,5,4,0,2,12,7,8,11,3] [] [] t186745 = true := by
  decide +kernel
def t186744 : CertTree := (.conflictDup 3 5 8 10)
theorem t186744_ok : checkTreeNode 11 72 13 [1,5,4,12,2,0,7,8,11,3] [] [] t186744 = true := by
  decide +kernel
def t186743 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t186743_ok : checkTreeNode 11 72 13 [1,5,4,0,2,0,7,8,11,3] [12] [] t186743 = true := by
  decide +kernel
def t186742 : CertTree := (.conflictDup 6 8 8 10)
theorem t186742_ok : checkTreeNode 11 72 13 [1,5,4,0,2,11,7,8,12,3] [] [] t186742 = true := by
  decide +kernel
def t186741 : CertTree := (.conflictDup 2 5 5 7)
theorem t186741_ok : checkTreeNode 11 72 13 [1,5,4,12,2,11,7,8,0,3] [] [] t186741 = true := by
  decide +kernel
def t186740 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t186740_ok : checkTreeNode 11 72 13 [1,5,4,0,2,11,7,8,0,3] [12] [] t186740 = true := by
  decide +kernel
def t155523 : CertTree := (.branch false t186774 [(1,t186775),(3,t186776)])
theorem t155523_ok : checkTreeNode 11 72 12 [1,0,4,0,2,7,10,6,5,3] [] [] t155523 = true := by
  dsimp only [t155523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186774_ok,t186775_ok,t186776_ok]
  decide +kernel
def t155522 : CertTree := (.branch false t186771 [(1,t186772),(5,t186773)])
theorem t155522_ok : checkTreeNode 11 72 12 [1,0,4,7,2,0,6,10,5,3] [] [] t155522 = true := by
  dsimp only [t155522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186771_ok,t186772_ok,t186773_ok]
  decide +kernel
def t155521 : CertTree := (.branch false t186767 [(3,t186768),(5,t186769),(6,t186770)])
theorem t155521_ok : checkTreeNode 11 72 12 [1,6,4,0,2,0,0,9,5,3] [] [] t155521 = true := by
  dsimp only [t155521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186767_ok,t186768_ok,t186769_ok,t186770_ok]
  decide +kernel
def t155520 : CertTree := (.branch false t186763 [(3,t186764),(5,t186765),(7,t186766)])
theorem t155520_ok : checkTreeNode 11 72 12 [1,6,4,0,2,0,9,0,5,3] [] [] t155520 = true := by
  dsimp only [t155520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186763_ok,t186764_ok,t186765_ok,t186766_ok]
  decide +kernel
def t155519 : CertTree := (.advance 8 10 t186762)
theorem t155519_ok : checkTreeNode 11 72 12 [1,6,4,0,2,0,8,5,9,3] [] [] t155519 = true := by
  dsimp only [t155519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186762_ok]
  decide +kernel
def t155518 : CertTree := (.advance 0 3 t186761)
theorem t155518_ok : checkTreeNode 11 72 12 [1,7,4,0,2,0,5,10,6,3] [] [] t155518 = true := by
  dsimp only [t155518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186761_ok]
  decide +kernel
def t155517 : CertTree := (.advance 8 10 t186760)
theorem t155517_ok : checkTreeNode 11 72 12 [1,6,4,0,2,0,5,8,9,3] [] [] t155517 = true := by
  dsimp only [t155517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186760_ok]
  decide +kernel
def t155516 : CertTree := (.conflictDup 3 6 6 8)
theorem t155516_ok : checkTreeNode 11 72 12 [1,0,4,11,2,5,8,10,6,3] [] [] t155516 = true := by
  decide +kernel
def t155515 : CertTree := (.conflictDup 0 3 7 9)
theorem t155515_ok : checkTreeNode 11 72 12 [1,11,4,0,2,5,8,10,6,3] [] [] t155515 = true := by
  decide +kernel
def t155514 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t155514_ok : checkTreeNode 11 72 12 [1,0,4,0,2,5,8,10,6,3] [11] [] t155514 = true := by
  decide +kernel
def t155513 : CertTree := (.conflictDup 4 7 7 9)
theorem t155513_ok : checkTreeNode 11 72 12 [1,8,4,0,2,5,10,6,11,3] [] [] t155513 = true := by
  decide +kernel
def t155512 : CertTree := (.conflictDup 2 4 5 7)
theorem t155512_ok : checkTreeNode 11 72 12 [1,8,4,11,2,5,10,6,0,3] [] [] t155512 = true := by
  decide +kernel
def t155511 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t155511_ok : checkTreeNode 11 72 12 [1,8,4,0,2,5,10,6,0,3] [11] [] t155511 = true := by
  decide +kernel
def t155510 : CertTree := (.branch false t186756 [(3,t186757),(5,t186758),(6,t186759)])
theorem t155510_ok : checkTreeNode 11 72 12 [1,5,4,0,2,0,0,7,8,3] [] [] t155510 = true := by
  dsimp only [t155510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186756_ok,t186757_ok,t186758_ok,t186759_ok]
  decide +kernel
def t155509 : CertTree := (.branch false t186753 [(3,t186754),(5,t186755)])
theorem t155509_ok : checkTreeNode 11 72 12 [1,5,4,0,2,0,8,7,11,3] [] [] t155509 = true := by
  dsimp only [t155509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186753_ok,t186754_ok,t186755_ok]
  decide +kernel
def t155508 : CertTree := (.branch false t186750 [(3,t186751),(8,t186752)])
theorem t155508_ok : checkTreeNode 11 72 12 [1,5,4,0,2,11,8,7,0,3] [] [] t155508 = true := by
  dsimp only [t155508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186750_ok,t186751_ok,t186752_ok]
  decide +kernel
def t155507 : CertTree := (.conflictDup 2 4 6 8)
theorem t155507_ok : checkTreeNode 11 72 12 [1,5,4,11,2,0,8,7,0,3] [] [] t155507 = true := by
  decide +kernel
def t155506 : CertTree := (.dual 10 [(1,p 0x54a4a0524e44831468c41852082902),(2,p 0x94a4318c)] [])
theorem t155506_ok : checkTreeNode 11 72 12 [1,5,4,0,2,0,8,7,0,3] [11] [] t155506 = true := by
  decide +kernel
def t155505 : CertTree := (.branch false t186746 [(3,t186747),(5,t186748),(7,t186749)])
theorem t155505_ok : checkTreeNode 11 72 12 [1,5,4,0,2,0,7,0,8,3] [] [] t155505 = true := by
  dsimp only [t155505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186746_ok,t186747_ok,t186748_ok,t186749_ok]
  decide +kernel
def t155504 : CertTree := (.branch false t186743 [(3,t186744),(5,t186745)])
theorem t155504_ok : checkTreeNode 11 72 12 [1,5,4,0,2,0,7,8,11,3] [] [] t155504 = true := by
  dsimp only [t155504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186743_ok,t186744_ok,t186745_ok]
  decide +kernel
def t155503 : CertTree := (.branch false t186740 [(3,t186741),(8,t186742)])
theorem t155503_ok : checkTreeNode 11 72 12 [1,5,4,0,2,11,7,8,0,3] [] [] t155503 = true := by
  dsimp only [t155503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186740_ok,t186741_ok,t186742_ok]
  decide +kernel
def t155502 : CertTree := (.conflictDup 2 4 6 8)
theorem t155502_ok : checkTreeNode 11 72 12 [1,5,4,11,2,0,7,8,0,3] [] [] t155502 = true := by
  decide +kernel
def t155501 : CertTree := (.dual 10 [(1,p 0x54a4a0524e44831468c41852082902),(2,p 0x94a4318c)] [])
theorem t155501_ok : checkTreeNode 11 72 12 [1,5,4,0,2,0,7,8,0,3] [11] [] t155501 = true := by
  decide +kernel
def t118050 : CertTree := (.advance 7 9 t155523)
theorem t118050_ok : checkTreeNode 11 72 11 [1,0,4,0,2,7,10,6,5,3] [] [] t118050 = true := by
  dsimp only [t118050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155523_ok]
  decide +kernel
def t118049 : CertTree := (.conflictDup 2 4 7 10)
theorem t118049_ok : checkTreeNode 11 72 11 [1,0,4,10,2,7,0,6,5,3] [] [] t118049 = true := by
  decide +kernel
def t118048 : CertTree := (.conflictDup 1 3 7 10)
theorem t118048_ok : checkTreeNode 11 72 11 [1,10,4,0,2,7,0,6,5,3] [] [] t118048 = true := by
  decide +kernel
def t118047 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t118047_ok : checkTreeNode 11 72 11 [1,0,4,0,2,7,0,6,5,3] [10] [] t118047 = true := by
  decide +kernel
def t118046 : CertTree := (.conflictDup 4 7 7 9)
theorem t118046_ok : checkTreeNode 11 72 11 [1,0,4,0,2,7,6,10,5,3] [] [] t118046 = true := by
  decide +kernel
def t118045 : CertTree := (.dual 8 [(1,p 0x54a41c420c2105162882)] [])
theorem t118045_ok : checkTreeNode 11 72 11 [1,0,4,10,2,7,6,0,5,3] [] [] t118045 = true := by
  decide +kernel
def t118044 : CertTree := (.conflictDup 0 3 4 7)
theorem t118044_ok : checkTreeNode 11 72 11 [1,10,4,0,2,7,6,0,5,3] [] [] t118044 = true := by
  decide +kernel
def t118043 : CertTree := (.dual 9997 [(625,p 0x2a520e290614828f1c831a2882),(208,p 0x2a520e290614828f1883161882)] [])
theorem t118043_ok : checkTreeNode 11 72 11 [1,0,4,0,2,7,6,0,5,3] [10] [] t118043 = true := by
  decide +kernel
def t118042 : CertTree := (.advance 2 4 t155522)
theorem t118042_ok : checkTreeNode 11 72 11 [1,0,4,7,2,0,6,10,5,3] [] [] t118042 = true := by
  dsimp only [t118042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155522_ok]
  decide +kernel
def t118041 : CertTree := (.dual 10000 [(833,p 0x54a41c4a0c2105162882),(417,p 0x152907162882)] [])
theorem t118041_ok : checkTreeNode 11 72 11 [1,0,4,7,2,10,6,0,5,3] [] [] t118041 = true := by
  decide +kernel
def t118040 : CertTree := (.conflictDup 0 2 2 4)
theorem t118040_ok : checkTreeNode 11 72 11 [1,10,4,7,2,0,6,0,5,3] [] [] t118040 = true := by
  decide +kernel
def t118039 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t118039_ok : checkTreeNode 11 72 11 [1,0,4,7,2,0,6,0,5,3] [10] [] t118039 = true := by
  decide +kernel
def t118038 : CertTree := (.advance 0 3 t155521)
theorem t118038_ok : checkTreeNode 11 72 11 [1,6,4,0,2,0,0,9,5,3] [] [] t118038 = true := by
  dsimp only [t118038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155521_ok]
  decide +kernel
def t118037 : CertTree := (.advance 0 3 t155520)
theorem t118037_ok : checkTreeNode 11 72 11 [1,6,4,0,2,0,9,0,5,3] [] [] t118037 = true := by
  dsimp only [t118037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155520_ok]
  decide +kernel
def t118036 : CertTree := (.advance 0 3 t155519)
theorem t118036_ok : checkTreeNode 11 72 11 [1,6,4,0,2,0,8,5,9,3] [] [] t118036 = true := by
  dsimp only [t118036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155519_ok]
  decide +kernel
def t118035 : CertTree := (.advance 1 3 t155518)
theorem t118035_ok : checkTreeNode 11 72 11 [1,7,4,0,2,0,5,10,6,3] [] [] t118035 = true := by
  dsimp only [t118035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155518_ok]
  decide +kernel
def t118034 : CertTree := (.conflictDup 0 3 4 6)
theorem t118034_ok : checkTreeNode 11 72 11 [1,7,4,0,2,10,5,0,6,3] [] [] t118034 = true := by
  decide +kernel
def t118033 : CertTree := (.conflictDup 0 3 3 5)
theorem t118033_ok : checkTreeNode 11 72 11 [1,7,4,10,2,0,5,0,6,3] [] [] t118033 = true := by
  decide +kernel
def t118032 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t118032_ok : checkTreeNode 11 72 11 [1,7,4,0,2,0,5,0,6,3] [10] [] t118032 = true := by
  decide +kernel
def t118031 : CertTree := (.advance 0 3 t155517)
theorem t118031_ok : checkTreeNode 11 72 11 [1,6,4,0,2,0,5,8,9,3] [] [] t118031 = true := by
  dsimp only [t118031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155517_ok]
  decide +kernel
def t118030 : CertTree := (.conflictDup 4 7 7 10)
theorem t118030_ok : checkTreeNode 11 72 11 [1,0,4,0,2,5,10,8,6,3] [] [] t118030 = true := by
  decide +kernel
def t118029 : CertTree := (.conflictDup 3 6 7 10)
theorem t118029_ok : checkTreeNode 11 72 11 [1,0,4,10,2,5,0,8,6,3] [] [] t118029 = true := by
  decide +kernel
def t118028 : CertTree := (.conflictDup 1 3 7 9)
theorem t118028_ok : checkTreeNode 11 72 11 [1,10,4,0,2,5,0,8,6,3] [] [] t118028 = true := by
  decide +kernel
def t118027 : CertTree := (.dual 14 [(1,p 0x1528e614728f1c831a3082)] [])
theorem t118027_ok : checkTreeNode 11 72 11 [1,0,4,0,2,5,0,8,6,3] [10] [] t118027 = true := by
  decide +kernel
def t118026 : CertTree := (.branch false t155514 [(1,t155515),(3,t155516)])
theorem t118026_ok : checkTreeNode 11 72 11 [1,0,4,0,2,5,8,10,6,3] [] [] t118026 = true := by
  dsimp only [t118026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155514_ok,t155515_ok,t155516_ok]
  decide +kernel
def t118025 : CertTree := (.dual 10000 [(833,p 0x54a41c4a0c2105162882),(417,p 0x152907162882)] [])
theorem t118025_ok : checkTreeNode 11 72 11 [1,0,4,10,2,5,8,0,6,3] [] [] t118025 = true := by
  decide +kernel
def t118024 : CertTree := (.conflictDup 0 3 4 7)
theorem t118024_ok : checkTreeNode 11 72 11 [1,10,4,0,2,5,8,0,6,3] [] [] t118024 = true := by
  decide +kernel
def t118023 : CertTree := (.dual 9997 [(625,p 0x2a520e290614828f1c831a2882),(208,p 0x2a520e290614828f1883161882)] [])
theorem t118023_ok : checkTreeNode 11 72 11 [1,0,4,0,2,5,8,0,6,3] [10] [] t118023 = true := by
  decide +kernel
def t118022 : CertTree := (.conflictDup 0 3 8 10)
theorem t118022_ok : checkTreeNode 11 72 11 [1,8,4,0,2,5,0,6,10,3] [] [] t118022 = true := by
  decide +kernel
def t118021 : CertTree := (.branch false t155511 [(3,t155512),(8,t155513)])
theorem t118021_ok : checkTreeNode 11 72 11 [1,8,4,0,2,5,10,6,0,3] [] [] t118021 = true := by
  dsimp only [t118021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155511_ok,t155512_ok,t155513_ok]
  decide +kernel
def t118020 : CertTree := (.conflictDup 1 3 3 5)
theorem t118020_ok : checkTreeNode 11 72 11 [1,8,4,10,2,5,0,6,0,3] [] [] t118020 = true := by
  decide +kernel
def t118019 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t118019_ok : checkTreeNode 11 72 11 [1,8,4,0,2,5,0,6,0,3] [10] [] t118019 = true := by
  decide +kernel
def t118018 : CertTree := (.advance 8 10 t155510)
theorem t118018_ok : checkTreeNode 11 72 11 [1,5,4,0,2,0,0,7,8,3] [] [] t118018 = true := by
  dsimp only [t118018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155510_ok]
  decide +kernel
def t118017 : CertTree := (.branch false t155506 [(3,t155507),(5,t155508),(8,t155509)])
theorem t118017_ok : checkTreeNode 11 72 11 [1,5,4,0,2,0,8,7,0,3] [] [] t118017 = true := by
  dsimp only [t118017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155506_ok,t155507_ok,t155508_ok,t155509_ok]
  decide +kernel
def t118016 : CertTree := (.advance 8 10 t155505)
theorem t118016_ok : checkTreeNode 11 72 11 [1,5,4,0,2,0,7,0,8,3] [] [] t118016 = true := by
  dsimp only [t118016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155505_ok]
  decide +kernel
def t118015 : CertTree := (.branch false t155501 [(3,t155502),(5,t155503),(8,t155504)])
theorem t118015_ok : checkTreeNode 11 72 11 [1,5,4,0,2,0,7,8,0,3] [] [] t118015 = true := by
  dsimp only [t118015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155501_ok,t155502_ok,t155503_ok,t155504_ok]
  decide +kernel
def t79531 : CertTree := (.conflictDup 4 6 7 9)
theorem t79531_ok : checkTreeNode 11 72 10 [1,0,4,0,2,9,7,6,5,3] [] [] t79531 = true := by
  decide +kernel
def t79530 : CertTree := (.conflictDup 3 5 7 9)
theorem t79530_ok : checkTreeNode 11 72 10 [1,0,4,9,2,0,7,6,5,3] [] [] t79530 = true := by
  decide +kernel
def t79529 : CertTree := (.conflictDup 0 3 7 10)
theorem t79529_ok : checkTreeNode 11 72 10 [1,9,4,0,2,0,7,6,5,3] [] [] t79529 = true := by
  decide +kernel
def t79528 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t79528_ok : checkTreeNode 11 72 10 [1,0,4,0,2,0,7,6,5,3] [9] [] t79528 = true := by
  decide +kernel
def t79527 : CertTree := (.branch false t118047 [(1,t118048),(3,t118049),(6,t118050)])
theorem t79527_ok : checkTreeNode 11 72 10 [1,0,4,0,2,7,0,6,5,3] [] [] t79527 = true := by
  dsimp only [t79527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118047_ok,t118048_ok,t118049_ok,t118050_ok]
  decide +kernel
def t79526 : CertTree := (.conflictDup 5 7 7 10)
theorem t79526_ok : checkTreeNode 11 72 10 [1,0,4,0,2,9,6,7,5,3] [] [] t79526 = true := by
  decide +kernel
def t79525 : CertTree := (.conflictDup 2 5 7 10)
theorem t79525_ok : checkTreeNode 11 72 10 [1,0,4,9,2,0,6,7,5,3] [] [] t79525 = true := by
  decide +kernel
def t79524 : CertTree := (.conflictDup 1 3 6 8)
theorem t79524_ok : checkTreeNode 11 72 10 [1,9,4,0,2,0,6,7,5,3] [] [] t79524 = true := by
  decide +kernel
def t79523 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t79523_ok : checkTreeNode 11 72 10 [1,0,4,0,2,0,6,7,5,3] [9] [] t79523 = true := by
  decide +kernel
def t79522 : CertTree := (.branch false t118043 [(1,t118044),(3,t118045),(7,t118046)])
theorem t79522_ok : checkTreeNode 11 72 10 [1,0,4,0,2,7,6,0,5,3] [] [] t79522 = true := by
  dsimp only [t79522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118043_ok,t118044_ok,t118045_ok,t118046_ok]
  decide +kernel
def t79521 : CertTree := (.branch false t118039 [(1,t118040),(5,t118041),(7,t118042)])
theorem t79521_ok : checkTreeNode 11 72 10 [1,0,4,7,2,0,6,0,5,3] [] [] t79521 = true := by
  dsimp only [t79521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118039_ok,t118040_ok,t118041_ok,t118042_ok]
  decide +kernel
def t79520 : CertTree := (.advance 1 3 t118038)
theorem t79520_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,0,9,5,3] [] [] t79520 = true := by
  dsimp only [t79520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118038_ok]
  decide +kernel
def t79519 : CertTree := (.advance 1 3 t118037)
theorem t79519_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,9,0,5,3] [] [] t79519 = true := by
  dsimp only [t79519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118037_ok]
  decide +kernel
def t79518 : CertTree := (.conflictDup 0 3 4 6)
theorem t79518_ok : checkTreeNode 11 72 10 [1,6,4,0,2,9,0,0,5,3] [] [] t79518 = true := by
  decide +kernel
def t79517 : CertTree := (.conflictDup 0 3 3 5)
theorem t79517_ok : checkTreeNode 11 72 10 [1,6,4,9,2,0,0,0,5,3] [] [] t79517 = true := by
  decide +kernel
def t79516 : CertTree := (.dual 5 [(1,p 0x153cf18c5162106),(1,p 0x4cf3463142908)] [])
theorem t79516_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,0,0,5,3] [9] [] t79516 = true := by
  decide +kernel
def t79515 : CertTree := (.conflictDup 5 7 7 10)
theorem t79515_ok : checkTreeNode 11 72 10 [1,0,4,0,2,6,9,5,7,3] [] [] t79515 = true := by
  decide +kernel
def t79514 : CertTree := (.conflictDup 2 5 7 10)
theorem t79514_ok : checkTreeNode 11 72 10 [1,0,4,9,2,6,0,5,7,3] [] [] t79514 = true := by
  decide +kernel
def t79513 : CertTree := (.conflictDup 0 2 8 10)
theorem t79513_ok : checkTreeNode 11 72 10 [1,9,4,0,2,6,0,5,7,3] [] [] t79513 = true := by
  decide +kernel
def t79512 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t79512_ok : checkTreeNode 11 72 10 [1,0,4,0,2,6,0,5,7,3] [9] [] t79512 = true := by
  decide +kernel
def t79511 : CertTree := (.advance 1 3 t118036)
theorem t79511_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,8,5,9,3] [] [] t79511 = true := by
  dsimp only [t79511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118036_ok]
  decide +kernel
def t79510 : CertTree := (.conflictDup 0 3 4 6)
theorem t79510_ok : checkTreeNode 11 72 10 [1,6,4,0,2,9,8,5,0,3] [] [] t79510 = true := by
  decide +kernel
def t79509 : CertTree := (.conflictDup 2 4 6 8)
theorem t79509_ok : checkTreeNode 11 72 10 [1,6,4,9,2,0,8,5,0,3] [] [] t79509 = true := by
  decide +kernel
def t79508 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79508_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,8,5,0,3] [9] [] t79508 = true := by
  decide +kernel
def t79507 : CertTree := (.branch false t118032 [(3,t118033),(5,t118034),(7,t118035)])
theorem t79507_ok : checkTreeNode 11 72 10 [1,7,4,0,2,0,5,0,6,3] [] [] t79507 = true := by
  dsimp only [t79507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118032_ok,t118033_ok,t118034_ok,t118035_ok]
  decide +kernel
def t79506 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t79506_ok : checkTreeNode 11 72 10 [1,0,4,0,2,6,5,9,7,3] [] [] t79506 = true := by
  decide +kernel
def t79505 : CertTree := (.conflictDup 3 5 5 7)
theorem t79505_ok : checkTreeNode 11 72 10 [1,0,4,9,2,6,5,0,7,3] [] [] t79505 = true := by
  decide +kernel
def t79504 : CertTree := (.conflictDup 0 2 8 10)
theorem t79504_ok : checkTreeNode 11 72 10 [1,9,4,0,2,6,5,0,7,3] [] [] t79504 = true := by
  decide +kernel
def t79503 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t79503_ok : checkTreeNode 11 72 10 [1,0,4,0,2,6,5,0,7,3] [9] [] t79503 = true := by
  decide +kernel
def t79502 : CertTree := (.advance 1 3 t118031)
theorem t79502_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,5,8,9,3] [] [] t79502 = true := by
  dsimp only [t79502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118031_ok]
  decide +kernel
def t79501 : CertTree := (.conflictDup 0 3 4 6)
theorem t79501_ok : checkTreeNode 11 72 10 [1,6,4,0,2,9,5,8,0,3] [] [] t79501 = true := by
  decide +kernel
def t79500 : CertTree := (.conflictDup 2 4 6 8)
theorem t79500_ok : checkTreeNode 11 72 10 [1,6,4,9,2,0,5,8,0,3] [] [] t79500 = true := by
  decide +kernel
def t79499 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79499_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,5,8,0,3] [9] [] t79499 = true := by
  decide +kernel
def t79498 : CertTree := (.branch false t118027 [(1,t118028),(3,t118029),(6,t118030)])
theorem t79498_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,0,8,6,3] [] [] t79498 = true := by
  dsimp only [t79498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118027_ok,t118028_ok,t118029_ok,t118030_ok]
  decide +kernel
def t79497 : CertTree := (.branch false t118023 [(1,t118024),(3,t118025),(7,t118026)])
theorem t79497_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,8,0,6,3] [] [] t79497 = true := by
  dsimp only [t79497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118023_ok,t118024_ok,t118025_ok,t118026_ok]
  decide +kernel
def t79496 : CertTree := (.conflictDup 5 7 7 9)
theorem t79496_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,9,6,8,3] [] [] t79496 = true := by
  decide +kernel
def t79495 : CertTree := (.conflictDup 3 5 8 10)
theorem t79495_ok : checkTreeNode 11 72 10 [1,0,4,9,2,5,0,6,8,3] [] [] t79495 = true := by
  decide +kernel
def t79494 : CertTree := (.conflictDup 0 3 7 9)
theorem t79494_ok : checkTreeNode 11 72 10 [1,9,4,0,2,5,0,6,8,3] [] [] t79494 = true := by
  decide +kernel
def t79493 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t79493_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,0,6,8,3] [9] [] t79493 = true := by
  decide +kernel
def t79492 : CertTree := (.conflictDup 4 7 7 9)
theorem t79492_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,8,6,9,3] [] [] t79492 = true := by
  decide +kernel
def t79491 : CertTree := (.conflictDup 2 4 5 7)
theorem t79491_ok : checkTreeNode 11 72 10 [1,0,4,9,2,5,8,6,0,3] [] [] t79491 = true := by
  decide +kernel
def t79490 : CertTree := (.conflictDup 0 3 6 8)
theorem t79490_ok : checkTreeNode 11 72 10 [1,9,4,0,2,5,8,6,0,3] [] [] t79490 = true := by
  decide +kernel
def t79489 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t79489_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,8,6,0,3] [9] [] t79489 = true := by
  decide +kernel
def t79488 : CertTree := (.branch false t118019 [(3,t118020),(6,t118021),(8,t118022)])
theorem t79488_ok : checkTreeNode 11 72 10 [1,8,4,0,2,5,0,6,0,3] [] [] t79488 = true := by
  dsimp only [t79488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118019_ok,t118020_ok,t118021_ok,t118022_ok]
  decide +kernel
def t79487 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t79487_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,6,8,9,3] [] [] t79487 = true := by
  decide +kernel
def t79486 : CertTree := (.conflictDup 3 5 5 7)
theorem t79486_ok : checkTreeNode 11 72 10 [1,0,4,9,2,5,6,8,0,3] [] [] t79486 = true := by
  decide +kernel
def t79485 : CertTree := (.conflictDup 0 3 6 8)
theorem t79485_ok : checkTreeNode 11 72 10 [1,9,4,0,2,5,6,8,0,3] [] [] t79485 = true := by
  decide +kernel
def t79484 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t79484_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,6,8,0,3] [9] [] t79484 = true := by
  decide +kernel
def t79483 : CertTree := (.advance 0 3 t118018)
theorem t79483_ok : checkTreeNode 11 72 10 [1,5,4,0,2,0,0,7,8,3] [] [] t79483 = true := by
  dsimp only [t79483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118018_ok]
  decide +kernel
def t79482 : CertTree := (.advance 0 3 t118017)
theorem t79482_ok : checkTreeNode 11 72 10 [1,5,4,0,2,0,8,7,0,3] [] [] t79482 = true := by
  dsimp only [t79482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118017_ok]
  decide +kernel
def t79481 : CertTree := (.advance 0 3 t118016)
theorem t79481_ok : checkTreeNode 11 72 10 [1,5,4,0,2,0,7,0,8,3] [] [] t79481 = true := by
  dsimp only [t79481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118016_ok]
  decide +kernel
def t79480 : CertTree := (.advance 0 3 t118015)
theorem t79480_ok : checkTreeNode 11 72 10 [1,5,4,0,2,0,7,8,0,3] [] [] t79480 = true := by
  dsimp only [t79480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118015_ok]
  decide +kernel
def t46058 : CertTree := (.branch false t79528 [(1,t79529),(3,t79530),(5,t79531)])
theorem t46058_ok : checkTreeNode 11 72 9 [1,0,4,0,2,0,7,6,5,3] [] [] t46058 = true := by
  dsimp only [t46058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79528_ok,t79529_ok,t79530_ok,t79531_ok]
  decide +kernel
def t46057 : CertTree := (.advance 4 6 t79527)
theorem t46057_ok : checkTreeNode 11 72 9 [1,0,4,0,2,7,0,6,5,3] [] [] t46057 = true := by
  dsimp only [t46057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79527_ok]
  decide +kernel
def t46056 : CertTree := (.branch false t79523 [(1,t79524),(3,t79525),(5,t79526)])
theorem t46056_ok : checkTreeNode 11 72 9 [1,0,4,0,2,0,6,7,5,3] [] [] t46056 = true := by
  dsimp only [t46056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79523_ok,t79524_ok,t79525_ok,t79526_ok]
  decide +kernel
def t46055 : CertTree := (.advance 4 6 t79522)
theorem t46055_ok : checkTreeNode 11 72 9 [1,0,4,0,2,7,6,0,5,3] [] [] t46055 = true := by
  dsimp only [t46055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79522_ok]
  decide +kernel
def t46054 : CertTree := (.advance 3 5 t79521)
theorem t46054_ok : checkTreeNode 11 72 9 [1,0,4,7,2,0,6,0,5,3] [] [] t46054 = true := by
  dsimp only [t46054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79521_ok]
  decide +kernel
def t46053 : CertTree := (.branch false t79516 [(3,t79517),(5,t79518),(6,t79519),(7,t79520)])
theorem t46053_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,0,0,5,3] [] [] t46053 = true := by
  dsimp only [t46053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79516_ok,t79517_ok,t79518_ok,t79519_ok,t79520_ok]
  decide +kernel
def t46052 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t46052_ok : checkTreeNode 11 72 9 [1,0,4,0,2,8,7,5,6,3] [] [] t46052 = true := by
  decide +kernel
def t46051 : CertTree := (.conflictDup 2 5 7 10)
theorem t46051_ok : checkTreeNode 11 72 9 [1,0,4,8,2,0,7,5,6,3] [] [] t46051 = true := by
  decide +kernel
def t46050 : CertTree := (.conflictDup 0 2 8 10)
theorem t46050_ok : checkTreeNode 11 72 9 [1,8,4,0,2,0,7,5,6,3] [] [] t46050 = true := by
  decide +kernel
def t46049 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t46049_ok : checkTreeNode 11 72 9 [1,0,4,0,2,0,7,5,6,3] [8] [] t46049 = true := by
  decide +kernel
def t46048 : CertTree := (.conflictDup 4 6 8 10)
theorem t46048_ok : checkTreeNode 11 72 9 [1,0,4,0,2,8,6,5,7,3] [] [] t46048 = true := by
  decide +kernel
def t46047 : CertTree := (.conflictDup 3 5 8 10)
theorem t46047_ok : checkTreeNode 11 72 9 [1,0,4,8,2,0,6,5,7,3] [] [] t46047 = true := by
  decide +kernel
def t46046 : CertTree := (.conflictDup 1 3 7 9)
theorem t46046_ok : checkTreeNode 11 72 9 [1,8,4,0,2,0,6,5,7,3] [] [] t46046 = true := by
  decide +kernel
def t46045 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t46045_ok : checkTreeNode 11 72 9 [1,0,4,0,2,0,6,5,7,3] [8] [] t46045 = true := by
  decide +kernel
def t46044 : CertTree := (.branch false t79512 [(1,t79513),(3,t79514),(6,t79515)])
theorem t46044_ok : checkTreeNode 11 72 9 [1,0,4,0,2,6,0,5,7,3] [] [] t46044 = true := by
  dsimp only [t46044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79512_ok,t79513_ok,t79514_ok,t79515_ok]
  decide +kernel
def t46043 : CertTree := (.conflictDup 0 3 8 10)
theorem t46043_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,0,5,8,3] [] [] t46043 = true := by
  decide +kernel
def t46042 : CertTree := (.branch false t79508 [(3,t79509),(5,t79510),(8,t79511)])
theorem t46042_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,8,5,0,3] [] [] t46042 = true := by
  dsimp only [t46042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79508_ok,t79509_ok,t79510_ok,t79511_ok]
  decide +kernel
def t46041 : CertTree := (.conflictDup 1 3 4 6)
theorem t46041_ok : checkTreeNode 11 72 9 [1,6,4,0,2,8,0,5,0,3] [] [] t46041 = true := by
  decide +kernel
def t46040 : CertTree := (.conflictDup 1 3 3 5)
theorem t46040_ok : checkTreeNode 11 72 9 [1,6,4,8,2,0,0,5,0,3] [] [] t46040 = true := by
  decide +kernel
def t46039 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t46039_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,0,5,0,3] [8] [] t46039 = true := by
  decide +kernel
def t46038 : CertTree := (.conflictDup 5 7 7 9)
theorem t46038_ok : checkTreeNode 11 72 9 [1,0,4,0,2,8,5,7,6,3] [] [] t46038 = true := by
  decide +kernel
def t46037 : CertTree := (.conflictDup 2 4 6 8)
theorem t46037_ok : checkTreeNode 11 72 9 [1,0,4,8,2,0,5,7,6,3] [] [] t46037 = true := by
  decide +kernel
def t46036 : CertTree := (.conflictDup 0 2 8 10)
theorem t46036_ok : checkTreeNode 11 72 9 [1,8,4,0,2,0,5,7,6,3] [] [] t46036 = true := by
  decide +kernel
def t46035 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t46035_ok : checkTreeNode 11 72 9 [1,0,4,0,2,0,5,7,6,3] [8] [] t46035 = true := by
  decide +kernel
def t46034 : CertTree := (.advance 8 10 t79507)
theorem t46034_ok : checkTreeNode 11 72 9 [1,7,4,0,2,0,5,0,6,3] [] [] t46034 = true := by
  dsimp only [t46034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79507_ok]
  decide +kernel
def t46033 : CertTree := (.conflictDup 4 6 8 10)
theorem t46033_ok : checkTreeNode 11 72 9 [1,0,4,0,2,8,5,6,7,3] [] [] t46033 = true := by
  decide +kernel
def t46032 : CertTree := (.conflictDup 3 5 8 10)
theorem t46032_ok : checkTreeNode 11 72 9 [1,0,4,8,2,0,5,6,7,3] [] [] t46032 = true := by
  decide +kernel
def t46031 : CertTree := (.conflictDup 0 3 7 9)
theorem t46031_ok : checkTreeNode 11 72 9 [1,8,4,0,2,0,5,6,7,3] [] [] t46031 = true := by
  decide +kernel
def t46030 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t46030_ok : checkTreeNode 11 72 9 [1,0,4,0,2,0,5,6,7,3] [8] [] t46030 = true := by
  decide +kernel
def t46029 : CertTree := (.branch false t79503 [(1,t79504),(3,t79505),(7,t79506)])
theorem t46029_ok : checkTreeNode 11 72 9 [1,0,4,0,2,6,5,0,7,3] [] [] t46029 = true := by
  dsimp only [t46029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79503_ok,t79504_ok,t79505_ok,t79506_ok]
  decide +kernel
def t46028 : CertTree := (.conflictDup 0 3 8 10)
theorem t46028_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,5,0,8,3] [] [] t46028 = true := by
  decide +kernel
def t46027 : CertTree := (.branch false t79499 [(3,t79500),(5,t79501),(8,t79502)])
theorem t46027_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,5,8,0,3] [] [] t46027 = true := by
  dsimp only [t46027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79499_ok,t79500_ok,t79501_ok,t79502_ok]
  decide +kernel
def t46026 : CertTree := (.conflictDup 1 3 4 6)
theorem t46026_ok : checkTreeNode 11 72 9 [1,6,4,0,2,8,5,0,0,3] [] [] t46026 = true := by
  decide +kernel
def t46025 : CertTree := (.conflictDup 1 3 3 5)
theorem t46025_ok : checkTreeNode 11 72 9 [1,6,4,8,2,0,5,0,0,3] [] [] t46025 = true := by
  decide +kernel
def t46024 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t46024_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,5,0,0,3] [8] [] t46024 = true := by
  decide +kernel
def t46023 : CertTree := (.advance 8 10 t79498)
theorem t46023_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,0,8,6,3] [] [] t46023 = true := by
  dsimp only [t46023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79498_ok]
  decide +kernel
def t46022 : CertTree := (.advance 8 10 t79497)
theorem t46022_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,8,0,6,3] [] [] t46022 = true := by
  dsimp only [t46022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79497_ok]
  decide +kernel
def t46021 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t46021_ok : checkTreeNode 11 72 9 [1,0,4,8,2,5,0,0,6,3] [] [] t46021 = true := by
  decide +kernel
def t46020 : CertTree := (.conflictDup 0 2 8 10)
theorem t46020_ok : checkTreeNode 11 72 9 [1,8,4,0,2,5,0,0,6,3] [] [] t46020 = true := by
  decide +kernel
def t46019 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t46019_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,0,0,6,3] [8] [] t46019 = true := by
  decide +kernel
def t46018 : CertTree := (.branch false t79493 [(1,t79494),(3,t79495),(6,t79496)])
theorem t46018_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,0,6,8,3] [] [] t46018 = true := by
  dsimp only [t46018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79493_ok,t79494_ok,t79495_ok,t79496_ok]
  decide +kernel
def t46017 : CertTree := (.branch false t79489 [(1,t79490),(3,t79491),(8,t79492)])
theorem t46017_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,8,6,0,3] [] [] t46017 = true := by
  dsimp only [t46017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79489_ok,t79490_ok,t79491_ok,t79492_ok]
  decide +kernel
def t46016 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce50e1882),(833,p 0xa94940f1ce60e1882)] [])
theorem t46016_ok : checkTreeNode 11 72 9 [1,0,4,8,2,5,0,6,0,3] [] [] t46016 = true := by
  decide +kernel
def t46015 : CertTree := (.advance 0 2 t79488)
theorem t46015_ok : checkTreeNode 11 72 9 [1,8,4,0,2,5,0,6,0,3] [] [] t46015 = true := by
  dsimp only [t46015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79488_ok]
  decide +kernel
def t46014 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t46014_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,0,6,0,3] [8] [] t46014 = true := by
  decide +kernel
def t46013 : CertTree := (.conflictDup 5 7 8 10)
theorem t46013_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,6,0,8,3] [] [] t46013 = true := by
  decide +kernel
def t46012 : CertTree := (.branch false t79484 [(1,t79485),(3,t79486),(8,t79487)])
theorem t46012_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,6,8,0,3] [] [] t46012 = true := by
  dsimp only [t46012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79484_ok,t79485_ok,t79486_ok,t79487_ok]
  decide +kernel
def t46011 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t46011_ok : checkTreeNode 11 72 9 [1,0,4,8,2,5,6,0,0,3] [] [] t46011 = true := by
  decide +kernel
def t46010 : CertTree := (.conflictDup 0 3 4 7)
theorem t46010_ok : checkTreeNode 11 72 9 [1,8,4,0,2,5,6,0,0,3] [] [] t46010 = true := by
  decide +kernel
def t46009 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t46009_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,6,0,0,3] [8] [] t46009 = true := by
  decide +kernel
def t46008 : CertTree := (.advance 1 3 t79483)
theorem t46008_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,0,7,8,3] [] [] t46008 = true := by
  dsimp only [t46008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79483_ok]
  decide +kernel
def t46007 : CertTree := (.advance 1 3 t79482)
theorem t46007_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,8,7,0,3] [] [] t46007 = true := by
  dsimp only [t46007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79482_ok]
  decide +kernel
def t46006 : CertTree := (.conflictDup 0 3 4 6)
theorem t46006_ok : checkTreeNode 11 72 9 [1,5,4,0,2,8,0,7,0,3] [] [] t46006 = true := by
  decide +kernel
def t46005 : CertTree := (.conflictDup 0 3 3 5)
theorem t46005_ok : checkTreeNode 11 72 9 [1,5,4,8,2,0,0,7,0,3] [] [] t46005 = true := by
  decide +kernel
def t46004 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t46004_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,0,7,0,3] [8] [] t46004 = true := by
  decide +kernel
def t46003 : CertTree := (.advance 1 3 t79481)
theorem t46003_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,7,0,8,3] [] [] t46003 = true := by
  dsimp only [t46003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79481_ok]
  decide +kernel
def t46002 : CertTree := (.advance 1 3 t79480)
theorem t46002_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,7,8,0,3] [] [] t46002 = true := by
  dsimp only [t46002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79480_ok]
  decide +kernel
def t46001 : CertTree := (.conflictDup 0 3 4 6)
theorem t46001_ok : checkTreeNode 11 72 9 [1,5,4,0,2,8,7,0,0,3] [] [] t46001 = true := by
  decide +kernel
def t46000 : CertTree := (.conflictDup 0 3 3 5)
theorem t46000_ok : checkTreeNode 11 72 9 [1,5,4,8,2,0,7,0,0,3] [] [] t46000 = true := by
  decide +kernel
def t45999 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t45999_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,7,0,0,3] [8] [] t45999 = true := by
  decide +kernel
def t22853 : CertTree := (.advance 8 10 t46058)
theorem t22853_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,7,6,5,3] [] [] t22853 = true := by
  dsimp only [t22853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46058_ok]
  decide +kernel
def t22852 : CertTree := (.advance 8 10 t46057)
theorem t22852_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,0,6,5,3] [] [] t22852 = true := by
  dsimp only [t22852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46057_ok]
  decide +kernel
def t22851 : CertTree := (.conflictDup 2 4 7 9)
theorem t22851_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,0,6,5,3] [] [] t22851 = true := by
  decide +kernel
def t22850 : CertTree := (.conflictDup 0 2 8 10)
theorem t22850_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,0,6,5,3] [] [] t22850 = true := by
  decide +kernel
def t22849 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22849_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,0,6,5,3] [7] [] t22849 = true := by
  decide +kernel
def t22848 : CertTree := (.advance 8 10 t46056)
theorem t22848_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,6,7,5,3] [] [] t22848 = true := by
  dsimp only [t22848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46056_ok]
  decide +kernel
def t22847 : CertTree := (.advance 8 10 t46055)
theorem t22847_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,6,0,5,3] [] [] t22847 = true := by
  dsimp only [t22847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46055_ok]
  decide +kernel
def t22846 : CertTree := (.advance 8 10 t46054)
theorem t22846_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,6,0,5,3] [] [] t22846 = true := by
  dsimp only [t22846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46054_ok]
  decide +kernel
def t22845 : CertTree := (.conflictDup 0 2 8 10)
theorem t22845_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,6,0,5,3] [] [] t22845 = true := by
  decide +kernel
def t22844 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t22844_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,6,0,5,3] [7] [] t22844 = true := by
  decide +kernel
def t22843 : CertTree := (.advance 8 10 t46053)
theorem t22843_ok : checkTreeNode 11 72 8 [1,6,4,0,2,0,0,0,5,3] [] [] t22843 = true := by
  dsimp only [t22843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46053_ok]
  decide +kernel
def t22842 : CertTree := (.branch false t46049 [(1,t46050),(3,t46051),(5,t46052)])
theorem t22842_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,7,5,6,3] [] [] t22842 = true := by
  dsimp only [t22842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46049_ok,t46050_ok,t46051_ok,t46052_ok]
  decide +kernel
def t22841 : CertTree := (.conflictDup 4 6 8 10)
theorem t22841_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,0,5,6,3] [] [] t22841 = true := by
  decide +kernel
def t22840 : CertTree := (.conflictDup 3 5 8 10)
theorem t22840_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,0,5,6,3] [] [] t22840 = true := by
  decide +kernel
def t22839 : CertTree := (.conflictDup 1 3 7 9)
theorem t22839_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,0,5,6,3] [] [] t22839 = true := by
  decide +kernel
def t22838 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22838_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,0,5,6,3] [7] [] t22838 = true := by
  decide +kernel
def t22837 : CertTree := (.branch false t46045 [(1,t46046),(3,t46047),(5,t46048)])
theorem t22837_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,6,5,7,3] [] [] t22837 = true := by
  dsimp only [t22837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46045_ok,t46046_ok,t46047_ok,t46048_ok]
  decide +kernel
def t22836 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t22836_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,6,5,0,3] [] [] t22836 = true := by
  decide +kernel
def t22835 : CertTree := (.conflictDup 2 4 6 8)
theorem t22835_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,6,5,0,3] [] [] t22835 = true := by
  decide +kernel
def t22834 : CertTree := (.conflictDup 1 3 6 8)
theorem t22834_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,6,5,0,3] [] [] t22834 = true := by
  decide +kernel
def t22833 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22833_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,6,5,0,3] [7] [] t22833 = true := by
  decide +kernel
def t22832 : CertTree := (.advance 4 6 t46044)
theorem t22832_ok : checkTreeNode 11 72 8 [1,0,4,0,2,6,0,5,7,3] [] [] t22832 = true := by
  dsimp only [t22832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46044_ok]
  decide +kernel
def t22831 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t22831_ok : checkTreeNode 11 72 8 [1,0,4,0,2,6,7,5,0,3] [] [] t22831 = true := by
  decide +kernel
def t22830 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t22830_ok : checkTreeNode 11 72 8 [1,0,4,7,2,6,0,5,0,3] [] [] t22830 = true := by
  decide +kernel
def t22829 : CertTree := (.conflictDup 0 2 4 6)
theorem t22829_ok : checkTreeNode 11 72 8 [1,7,4,0,2,6,0,5,0,3] [] [] t22829 = true := by
  decide +kernel
def t22828 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t22828_ok : checkTreeNode 11 72 8 [1,0,4,0,2,6,0,5,0,3] [7] [] t22828 = true := by
  decide +kernel
def t22827 : CertTree := (.conflictDup 2 4 8 10)
theorem t22827_ok : checkTreeNode 11 72 8 [1,0,4,6,2,0,0,5,7,3] [] [] t22827 = true := by
  decide +kernel
def t22826 : CertTree := (.conflictDup 2 5 6 8)
theorem t22826_ok : checkTreeNode 11 72 8 [1,0,4,6,2,0,7,5,0,3] [] [] t22826 = true := by
  decide +kernel
def t22825 : CertTree := (.dual 9998 [(219,p 0x54a4a0a94730a39451c81ce31a3082),(474,p 0x2a525054839841ca20e41a3082),(1460,p 0x2a4a501ce70a1082),(73,p 0x52521ce70a1082)] [])
theorem t22825_ok : checkTreeNode 11 72 8 [1,0,4,6,2,7,0,5,0,3] [] [] t22825 = true := by
  decide +kernel
def t22824 : CertTree := (.conflictDup 0 2 3 5)
theorem t22824_ok : checkTreeNode 11 72 8 [1,7,4,6,2,0,0,5,0,3] [] [] t22824 = true := by
  decide +kernel
def t22823 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t22823_ok : checkTreeNode 11 72 8 [1,0,4,6,2,0,0,5,0,3] [7] [] t22823 = true := by
  decide +kernel
def t22822 : CertTree := (.branch false t46039 [(3,t46040),(5,t46041),(6,t46042),(8,t46043)])
theorem t22822_ok : checkTreeNode 11 72 8 [1,6,4,0,2,0,0,5,0,3] [] [] t22822 = true := by
  dsimp only [t22822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46039_ok,t46040_ok,t46041_ok,t46042_ok,t46043_ok]
  decide +kernel
def t22821 : CertTree := (.branch false t46035 [(1,t46036),(3,t46037),(5,t46038)])
theorem t22821_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,5,7,6,3] [] [] t22821 = true := by
  dsimp only [t22821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46035_ok,t46036_ok,t46037_ok,t46038_ok]
  decide +kernel
def t22820 : CertTree := (.conflictDup 4 6 8 10)
theorem t22820_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,5,0,6,3] [] [] t22820 = true := by
  decide +kernel
def t22819 : CertTree := (.conflictDup 3 5 8 10)
theorem t22819_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,5,0,6,3] [] [] t22819 = true := by
  decide +kernel
def t22818 : CertTree := (.advance 0 2 t46034)
theorem t22818_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,5,0,6,3] [] [] t22818 = true := by
  dsimp only [t22818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46034_ok]
  decide +kernel
def t22817 : CertTree := (.dual 9998 [(217,p 0x54a41c990628f1883162882),(1087,p 0x54a41c88e628d1483122082),(435,p 0x10840f18c50e1882)] [])
theorem t22817_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,5,0,6,3] [7] [] t22817 = true := by
  decide +kernel
def t22816 : CertTree := (.branch false t46030 [(1,t46031),(3,t46032),(5,t46033)])
theorem t22816_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,5,6,7,3] [] [] t22816 = true := by
  dsimp only [t22816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46030_ok,t46031_ok,t46032_ok,t46033_ok]
  decide +kernel
def t22815 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t22815_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,5,6,0,3] [] [] t22815 = true := by
  decide +kernel
def t22814 : CertTree := (.conflictDup 2 4 6 8)
theorem t22814_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,5,6,0,3] [] [] t22814 = true := by
  decide +kernel
def t22813 : CertTree := (.conflictDup 1 3 6 8)
theorem t22813_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,5,6,0,3] [] [] t22813 = true := by
  decide +kernel
def t22812 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22812_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,5,6,0,3] [7] [] t22812 = true := by
  decide +kernel
def t22811 : CertTree := (.advance 4 6 t46029)
theorem t22811_ok : checkTreeNode 11 72 8 [1,0,4,0,2,6,5,0,7,3] [] [] t22811 = true := by
  dsimp only [t22811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46029_ok]
  decide +kernel
def t22810 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t22810_ok : checkTreeNode 11 72 8 [1,0,4,0,2,6,5,7,0,3] [] [] t22810 = true := by
  decide +kernel
def t22809 : CertTree := (.conflictDup 2 4 5 7)
theorem t22809_ok : checkTreeNode 11 72 8 [1,0,4,7,2,6,5,0,0,3] [] [] t22809 = true := by
  decide +kernel
def t22808 : CertTree := (.conflictDup 1 3 5 7)
theorem t22808_ok : checkTreeNode 11 72 8 [1,7,4,0,2,6,5,0,0,3] [] [] t22808 = true := by
  decide +kernel
def t22807 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t22807_ok : checkTreeNode 11 72 8 [1,0,4,0,2,6,5,0,0,3] [7] [] t22807 = true := by
  decide +kernel
def t22806 : CertTree := (.branch false t46024 [(3,t46025),(5,t46026),(7,t46027),(8,t46028)])
theorem t22806_ok : checkTreeNode 11 72 8 [1,6,4,0,2,0,5,0,0,3] [] [] t22806 = true := by
  dsimp only [t22806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46024_ok,t46025_ok,t46026_ok,t46027_ok,t46028_ok]
  decide +kernel
def t22805 : CertTree := (.branch false t46019 [(1,t46020),(3,t46021),(6,t46022),(7,t46023)])
theorem t22805_ok : checkTreeNode 11 72 8 [1,0,4,0,2,5,0,0,6,3] [] [] t22805 = true := by
  dsimp only [t22805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46019_ok,t46020_ok,t46021_ok,t46022_ok,t46023_ok]
  decide +kernel
def t22804 : CertTree := (.branch false t46014 [(1,t46015),(3,t46016),(6,t46017),(8,t46018)])
theorem t22804_ok : checkTreeNode 11 72 8 [1,0,4,0,2,5,0,6,0,3] [] [] t22804 = true := by
  dsimp only [t22804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46014_ok,t46015_ok,t46016_ok,t46017_ok,t46018_ok]
  decide +kernel
def t22803 : CertTree := (.branch false t46009 [(1,t46010),(3,t46011),(7,t46012),(8,t46013)])
theorem t22803_ok : checkTreeNode 11 72 8 [1,0,4,0,2,5,6,0,0,3] [] [] t22803 = true := by
  dsimp only [t22803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46009_ok,t46010_ok,t46011_ok,t46012_ok,t46013_ok]
  decide +kernel
def t22802 : CertTree := (.conflictDup 0 3 8 10)
theorem t22802_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,0,0,7,3] [] [] t22802 = true := by
  decide +kernel
def t22801 : CertTree := (.branch false t46004 [(3,t46005),(5,t46006),(6,t46007),(8,t46008)])
theorem t22801_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,0,7,0,3] [] [] t22801 = true := by
  dsimp only [t22801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46004_ok,t46005_ok,t46006_ok,t46007_ok,t46008_ok]
  decide +kernel
def t22800 : CertTree := (.branch false t45999 [(3,t46000),(5,t46001),(7,t46002),(8,t46003)])
theorem t22800_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,7,0,0,3] [] [] t22800 = true := by
  dsimp only [t22800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45999_ok,t46000_ok,t46001_ok,t46002_ok,t46003_ok]
  decide +kernel
def t22799 : CertTree := (.conflictDup 1 3 4 6)
theorem t22799_ok : checkTreeNode 11 72 8 [1,5,4,0,2,7,0,0,0,3] [] [] t22799 = true := by
  decide +kernel
def t22798 : CertTree := (.conflictDup 1 3 3 5)
theorem t22798_ok : checkTreeNode 11 72 8 [1,5,4,7,2,0,0,0,0,3] [] [] t22798 = true := by
  decide +kernel
def t22797 : CertTree := (.dual 10001 [(667,p 0x1555544831468a41852082902),(666,p 0xaaa99e398a2c520c2904),(1334,p 0xaa279a318a)] [])
theorem t22797_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,0,0,0,3] [7] [] t22797 = true := by
  decide +kernel
def t8803 : CertTree := (.branch false t22849 [(1,t22850),(3,t22851),(5,t22852),(6,t22853)])
theorem t8803_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,0,6,5,3] [] [] t8803 = true := by
  dsimp only [t8803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22849_ok,t22850_ok,t22851_ok,t22852_ok,t22853_ok]
  decide +kernel
def t8802 : CertTree := (.branch false t22844 [(1,t22845),(3,t22846),(5,t22847),(7,t22848)])
theorem t8802_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,6,0,5,3] [] [] t8802 = true := by
  dsimp only [t8802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22844_ok,t22845_ok,t22846_ok,t22847_ok,t22848_ok]
  decide +kernel
def t8801 : CertTree := (.conflictDup 4 6 8 10)
theorem t8801_ok : checkTreeNode 11 72 7 [1,0,4,0,2,6,0,0,5,3] [] [] t8801 = true := by
  decide +kernel
def t8800 : CertTree := (.conflictDup 3 5 8 10)
theorem t8800_ok : checkTreeNode 11 72 7 [1,0,4,6,2,0,0,0,5,3] [] [] t8800 = true := by
  decide +kernel
def t8799 : CertTree := (.advance 0 2 t22843)
theorem t8799_ok : checkTreeNode 11 72 7 [1,6,4,0,2,0,0,0,5,3] [] [] t8799 = true := by
  dsimp only [t8799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22843_ok]
  decide +kernel
def t8798 : CertTree := (.dual 10000 [(238,p 0xaaaa90628f1883162882),(714,p 0xaaa88e628d1483122082),(238,p 0xa9e78e628b14830e1882),(477,p 0x2a79e318a14840e1882),(238,p 0x2679e318a14840e1882)] [])
theorem t8798_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,0,0,5,3] [6] [] t8798 = true := by
  decide +kernel
def t8797 : CertTree := (.branch false t22838 [(1,t22839),(3,t22840),(5,t22841),(6,t22842)])
theorem t8797_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,0,5,6,3] [] [] t8797 = true := by
  dsimp only [t8797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22838_ok,t22839_ok,t22840_ok,t22841_ok,t22842_ok]
  decide +kernel
def t8796 : CertTree := (.branch false t22833 [(1,t22834),(3,t22835),(5,t22836),(8,t22837)])
theorem t8796_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,6,5,0,3] [] [] t8796 = true := by
  dsimp only [t8796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22833_ok,t22834_ok,t22835_ok,t22836_ok,t22837_ok]
  decide +kernel
def t8795 : CertTree := (.branch false t22828 [(1,t22829),(3,t22830),(6,t22831),(8,t22832)])
theorem t8795_ok : checkTreeNode 11 72 7 [1,0,4,0,2,6,0,5,0,3] [] [] t8795 = true := by
  dsimp only [t8795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22828_ok,t22829_ok,t22830_ok,t22831_ok,t22832_ok]
  decide +kernel
def t8794 : CertTree := (.branch false t22823 [(1,t22824),(5,t22825),(6,t22826),(8,t22827)])
theorem t8794_ok : checkTreeNode 11 72 7 [1,0,4,6,2,0,0,5,0,3] [] [] t8794 = true := by
  dsimp only [t8794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22823_ok,t22824_ok,t22825_ok,t22826_ok,t22827_ok]
  decide +kernel
def t8793 : CertTree := (.advance 0 2 t22822)
theorem t8793_ok : checkTreeNode 11 72 7 [1,6,4,0,2,0,0,5,0,3] [] [] t8793 = true := by
  dsimp only [t8793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22822_ok]
  decide +kernel
def t8792 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t8792_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,0,5,0,3] [6] [] t8792 = true := by
  decide +kernel
def t8791 : CertTree := (.branch false t22817 [(1,t22818),(3,t22819),(5,t22820),(7,t22821)])
theorem t8791_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,5,0,6,3] [] [] t8791 = true := by
  dsimp only [t8791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22817_ok,t22818_ok,t22819_ok,t22820_ok,t22821_ok]
  decide +kernel
def t8790 : CertTree := (.branch false t22812 [(1,t22813),(3,t22814),(5,t22815),(8,t22816)])
theorem t8790_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,5,6,0,3] [] [] t8790 = true := by
  dsimp only [t8790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22812_ok,t22813_ok,t22814_ok,t22815_ok,t22816_ok]
  decide +kernel
def t8789 : CertTree := (.branch false t22807 [(1,t22808),(3,t22809),(7,t22810),(8,t22811)])
theorem t8789_ok : checkTreeNode 11 72 7 [1,0,4,0,2,6,5,0,0,3] [] [] t8789 = true := by
  dsimp only [t8789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22807_ok,t22808_ok,t22809_ok,t22810_ok,t22811_ok]
  decide +kernel
def t8788 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t8788_ok : checkTreeNode 11 72 7 [1,0,4,6,2,0,5,0,0,3] [] [] t8788 = true := by
  decide +kernel
def t8787 : CertTree := (.advance 0 2 t22806)
theorem t8787_ok : checkTreeNode 11 72 7 [1,6,4,0,2,0,5,0,0,3] [] [] t8787 = true := by
  dsimp only [t8787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22806_ok]
  decide +kernel
def t8786 : CertTree := (.dual 9998 [(217,p 0x1554a41c990628f1883162882),(1087,p 0x1554a41c88e628d1483122082),(435,p 0xa90840f18c50e1882)] [])
theorem t8786_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,5,0,0,3] [6] [] t8786 = true := by
  decide +kernel
def t8785 : CertTree := (.advance 4 6 t22805)
theorem t8785_ok : checkTreeNode 11 72 7 [1,0,4,0,2,5,0,0,6,3] [] [] t8785 = true := by
  dsimp only [t8785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22805_ok]
  decide +kernel
def t8784 : CertTree := (.advance 4 6 t22804)
theorem t8784_ok : checkTreeNode 11 72 7 [1,0,4,0,2,5,0,6,0,3] [] [] t8784 = true := by
  dsimp only [t8784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22804_ok]
  decide +kernel
def t8783 : CertTree := (.advance 4 6 t22803)
theorem t8783_ok : checkTreeNode 11 72 7 [1,0,4,0,2,5,6,0,0,3] [] [] t8783 = true := by
  dsimp only [t8783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22803_ok]
  decide +kernel
def t8782 : CertTree := (.dual 10001 [(171,p 0xaaaa94730a39451c81ce31a3082),(641,p 0x55554939841ca20e41a3082),(43,p 0x5551ce70a1082),(897,p 0x1521080a1082)] [])
theorem t8782_ok : checkTreeNode 11 72 7 [1,0,4,6,2,5,0,0,0,3] [] [] t8782 = true := by
  decide +kernel
def t8781 : CertTree := (.conflictDup 0 2 4 6)
theorem t8781_ok : checkTreeNode 11 72 7 [1,6,4,0,2,5,0,0,0,3] [] [] t8781 = true := by
  decide +kernel
def t8780 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t8780_ok : checkTreeNode 11 72 7 [1,0,4,0,2,5,0,0,0,3] [6] [] t8780 = true := by
  decide +kernel
def t8779 : CertTree := (.branch false t22797 [(3,t22798),(5,t22799),(6,t22800),(7,t22801),(8,t22802)])
theorem t8779_ok : checkTreeNode 11 72 7 [1,5,4,0,2,0,0,0,0,3] [] [] t8779 = true := by
  dsimp only [t8779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22797_ok,t22798_ok,t22799_ok,t22800_ok,t22801_ok,t22802_ok]
  decide +kernel
def t2648 : CertTree := (.branch false t8798 [(1,t8799),(3,t8800),(5,t8801),(6,t8802),(7,t8803)])
theorem t2648_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,0,0,5,3] [] [] t2648 = true := by
  dsimp only [t2648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8798_ok,t8799_ok,t8800_ok,t8801_ok,t8802_ok,t8803_ok]
  decide +kernel
def t2647 : CertTree := (.branch false t8792 [(1,t8793),(3,t8794),(5,t8795),(6,t8796),(8,t8797)])
theorem t2647_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,0,5,0,3] [] [] t2647 = true := by
  dsimp only [t2647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8792_ok,t8793_ok,t8794_ok,t8795_ok,t8796_ok,t8797_ok]
  decide +kernel
def t2646 : CertTree := (.branch false t8786 [(1,t8787),(3,t8788),(5,t8789),(7,t8790),(8,t8791)])
theorem t2646_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,5,0,0,3] [] [] t2646 = true := by
  dsimp only [t2646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8786_ok,t8787_ok,t8788_ok,t8789_ok,t8790_ok,t8791_ok]
  decide +kernel
def t2645 : CertTree := (.branch false t8780 [(1,t8781),(3,t8782),(6,t8783),(7,t8784),(8,t8785)])
theorem t2645_ok : checkTreeNode 11 72 6 [1,0,4,0,2,5,0,0,0,3] [] [] t2645 = true := by
  dsimp only [t2645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8780_ok,t8781_ok,t8782_ok,t8783_ok,t8784_ok,t8785_ok]
  decide +kernel
def t2644 : CertTree := (.dual 10001 [(114,p 0x155554c831439881cc3162882),(1136,p 0x155553c7314398818c3162882),(795,p 0x2a99e318c)] [])
theorem t2644_ok : checkTreeNode 11 72 6 [1,0,4,5,2,0,0,0,0,3] [] [] t2644 = true := by
  decide +kernel
def t2643 : CertTree := (.advance 0 2 t8779)
theorem t2643_ok : checkTreeNode 11 72 6 [1,5,4,0,2,0,0,0,0,3] [] [] t2643 = true := by
  dsimp only [t2643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8779_ok]
  decide +kernel
def t2642 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t2642_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,0,0,0,3] [5] [] t2642 = true := by
  decide +kernel
def t556 : CertTree := (.branch false t2642 [(1,t2643),(3,t2644),(5,t2645),(6,t2646),(7,t2647),(8,t2648)])
theorem t556_ok : checkTreeNode 11 72 5 [1,0,4,0,2,0,0,0,0,3] [] [] t556 = true := by
  dsimp only [t556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2642_ok,t2643_ok,t2644_ok,t2645_ok,t2646_ok,t2647_ok,t2648_ok]
  decide +kernel
end Pure11L72
