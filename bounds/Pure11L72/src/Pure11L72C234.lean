import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227934 : CertTree := (.conflictDup 5 7 7 10)
theorem t227934_ok : checkTreeNode 11 72 16 [2,9,1,0,3,4,15,6,8,5] [] [] t227934 = true := by
  decide +kernel
def t227933 : CertTree := (.conflictDup 2 5 7 10)
theorem t227933_ok : checkTreeNode 11 72 16 [2,9,1,15,3,4,0,6,8,5] [] [] t227933 = true := by
  decide +kernel
def t227932 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t227932_ok : checkTreeNode 11 72 16 [2,9,1,0,3,4,0,6,8,5] [15] [] t227932 = true := by
  decide +kernel
def t227931 : CertTree := (.conflictDup 5 7 7 10)
theorem t227931_ok : checkTreeNode 11 72 16 [2,9,1,0,3,4,15,5,8,6] [] [] t227931 = true := by
  decide +kernel
def t227930 : CertTree := (.conflictDup 2 5 7 10)
theorem t227930_ok : checkTreeNode 11 72 16 [2,9,1,15,3,4,0,5,8,6] [] [] t227930 = true := by
  decide +kernel
def t227929 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t227929_ok : checkTreeNode 11 72 16 [2,9,1,0,3,4,0,5,8,6] [15] [] t227929 = true := by
  decide +kernel
def t224770 : CertTree := (.conflictDup 0 4 7 10)
theorem t224770_ok : checkTreeNode 11 72 15 [2,7,1,14,3,12,4,13,5,6] [] [] t224770 = true := by
  decide +kernel
def t224769 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224769_ok : checkTreeNode 11 72 15 [2,7,1,0,3,12,4,13,5,6] [14] [] t224769 = true := by
  decide +kernel
def t224768 : CertTree := (.branch false t227932 [(3,t227933),(6,t227934)])
theorem t224768_ok : checkTreeNode 11 72 15 [2,9,1,0,3,4,0,6,8,5] [] [] t224768 = true := by
  dsimp only [t224768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227932_ok,t227933_ok,t227934_ok]
  decide +kernel
def t224767 : CertTree := (.branch false t227929 [(3,t227930),(6,t227931)])
theorem t224767_ok : checkTreeNode 11 72 15 [2,9,1,0,3,4,0,5,8,6] [] [] t224767 = true := by
  dsimp only [t224767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227929_ok,t227930_ok,t227931_ok]
  decide +kernel
def t217638 : CertTree := (.conflictDup 4 6 6 8)
theorem t217638_ok : checkTreeNode 11 72 14 [2,7,1,0,3,13,4,12,6,5] [] [] t217638 = true := by
  decide +kernel
def t217637 : CertTree := (.conflictDup 0 4 7 10)
theorem t217637_ok : checkTreeNode 11 72 14 [2,7,1,13,3,0,4,12,6,5] [] [] t217637 = true := by
  decide +kernel
def t217636 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217636_ok : checkTreeNode 11 72 14 [2,7,1,0,3,0,4,12,6,5] [13] [] t217636 = true := by
  decide +kernel
def t217635 : CertTree := (.conflictDup 4 7 7 9)
theorem t217635_ok : checkTreeNode 11 72 14 [2,7,1,0,3,12,4,13,6,5] [] [] t217635 = true := by
  decide +kernel
def t217634 : CertTree := (.conflictDup 3 5 5 7)
theorem t217634_ok : checkTreeNode 11 72 14 [2,7,1,13,3,12,4,0,6,5] [] [] t217634 = true := by
  decide +kernel
def t217633 : CertTree := (.dual 12 [(1,p 0x15290714830a41478e41852082902)] [])
theorem t217633_ok : checkTreeNode 11 72 14 [2,7,1,0,3,12,4,0,6,5] [13] [] t217633 = true := by
  decide +kernel
def t217632 : CertTree := (.conflictDup 5 7 7 9)
theorem t217632_ok : checkTreeNode 11 72 14 [2,7,1,0,3,13,4,12,5,6] [] [] t217632 = true := by
  decide +kernel
def t217631 : CertTree := (.conflictDup 0 4 7 10)
theorem t217631_ok : checkTreeNode 11 72 14 [2,7,1,13,3,0,4,12,5,6] [] [] t217631 = true := by
  decide +kernel
def t217630 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217630_ok : checkTreeNode 11 72 14 [2,7,1,0,3,0,4,12,5,6] [13] [] t217630 = true := by
  decide +kernel
def t217629 : CertTree := (.branch false t224769 [(3,t224770)])
theorem t217629_ok : checkTreeNode 11 72 14 [2,7,1,0,3,12,4,13,5,6] [] [] t217629 = true := by
  dsimp only [t217629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224769_ok,t224770_ok]
  decide +kernel
def t217628 : CertTree := (.conflictDup 3 5 5 7)
theorem t217628_ok : checkTreeNode 11 72 14 [2,7,1,13,3,12,4,0,5,6] [] [] t217628 = true := by
  decide +kernel
def t217627 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217627_ok : checkTreeNode 11 72 14 [2,7,1,0,3,12,4,0,5,6] [13] [] t217627 = true := by
  decide +kernel
def t217626 : CertTree := (.advance 7 9 t224768)
theorem t217626_ok : checkTreeNode 11 72 14 [2,9,1,0,3,4,0,6,8,5] [] [] t217626 = true := by
  dsimp only [t217626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224768_ok]
  decide +kernel
def t217625 : CertTree := (.advance 8 10 t224767)
theorem t217625_ok : checkTreeNode 11 72 14 [2,9,1,0,3,4,0,5,8,6] [] [] t217625 = true := by
  dsimp only [t217625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224767_ok]
  decide +kernel
def t203157 : CertTree := (.conflictDup 4 6 7 9)
theorem t203157_ok : checkTreeNode 11 72 13 [2,6,1,0,3,12,10,4,11,5] [] [] t203157 = true := by
  decide +kernel
def t203156 : CertTree := (.conflictDup 2 5 8 10)
theorem t203156_ok : checkTreeNode 11 72 13 [2,6,1,12,3,0,10,4,11,5] [] [] t203156 = true := by
  decide +kernel
def t203155 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203155_ok : checkTreeNode 11 72 13 [2,6,1,0,3,0,10,4,11,5] [12] [] t203155 = true := by
  decide +kernel
def t203154 : CertTree := (.conflictDup 6 8 8 10)
theorem t203154_ok : checkTreeNode 11 72 13 [2,6,1,0,3,10,12,4,11,5] [] [] t203154 = true := by
  decide +kernel
def t203153 : CertTree := (.conflictDup 2 5 8 10)
theorem t203153_ok : checkTreeNode 11 72 13 [2,6,1,12,3,10,0,4,11,5] [] [] t203153 = true := by
  decide +kernel
def t203152 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t203152_ok : checkTreeNode 11 72 13 [2,6,1,0,3,10,0,4,11,5] [12] [] t203152 = true := by
  decide +kernel
def t203151 : CertTree := (.branch false t217636 [(3,t217637),(5,t217638)])
theorem t203151_ok : checkTreeNode 11 72 13 [2,7,1,0,3,0,4,12,6,5] [] [] t203151 = true := by
  dsimp only [t203151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217636_ok,t217637_ok,t217638_ok]
  decide +kernel
def t203150 : CertTree := (.branch false t217633 [(3,t217634),(7,t217635)])
theorem t203150_ok : checkTreeNode 11 72 13 [2,7,1,0,3,12,4,0,6,5] [] [] t203150 = true := by
  dsimp only [t203150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217633_ok,t217634_ok,t217635_ok]
  decide +kernel
def t203149 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t203149_ok : checkTreeNode 11 72 13 [2,7,1,12,3,0,4,0,6,5] [] [] t203149 = true := by
  decide +kernel
def t203148 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t203148_ok : checkTreeNode 11 72 13 [2,7,1,0,3,0,4,0,6,5] [12] [] t203148 = true := by
  decide +kernel
def t203147 : CertTree := (.conflictDup 5 7 8 10)
theorem t203147_ok : checkTreeNode 11 72 13 [2,6,1,0,3,12,4,10,11,5] [] [] t203147 = true := by
  decide +kernel
def t203146 : CertTree := (.conflictDup 2 5 8 10)
theorem t203146_ok : checkTreeNode 11 72 13 [2,6,1,12,3,0,4,10,11,5] [] [] t203146 = true := by
  decide +kernel
def t203145 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203145_ok : checkTreeNode 11 72 13 [2,6,1,0,3,0,4,10,11,5] [12] [] t203145 = true := by
  decide +kernel
def t203144 : CertTree := (.branch false t217630 [(3,t217631),(5,t217632)])
theorem t203144_ok : checkTreeNode 11 72 13 [2,7,1,0,3,0,4,12,5,6] [] [] t203144 = true := by
  dsimp only [t203144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217630_ok,t217631_ok,t217632_ok]
  decide +kernel
def t203143 : CertTree := (.branch false t217627 [(3,t217628),(7,t217629)])
theorem t203143_ok : checkTreeNode 11 72 13 [2,7,1,0,3,12,4,0,5,6] [] [] t203143 = true := by
  dsimp only [t203143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217627_ok,t217628_ok,t217629_ok]
  decide +kernel
def t203142 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t203142_ok : checkTreeNode 11 72 13 [2,7,1,12,3,0,4,0,5,6] [] [] t203142 = true := by
  decide +kernel
def t203141 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t203141_ok : checkTreeNode 11 72 13 [2,7,1,0,3,0,4,0,5,6] [12] [] t203141 = true := by
  decide +kernel
def t203140 : CertTree := (.advance 8 10 t217626)
theorem t203140_ok : checkTreeNode 11 72 13 [2,9,1,0,3,4,0,6,8,5] [] [] t203140 = true := by
  dsimp only [t203140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217626_ok]
  decide +kernel
def t203139 : CertTree := (.advance 7 9 t217625)
theorem t203139_ok : checkTreeNode 11 72 13 [2,9,1,0,3,4,0,5,8,6] [] [] t203139 = true := by
  dsimp only [t203139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217625_ok]
  decide +kernel
def t177044 : CertTree := (.conflictDup 6 8 8 10)
theorem t177044_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,11,4,10,5] [] [] t177044 = true := by
  decide +kernel
def t177043 : CertTree := (.conflictDup 4 6 7 9)
theorem t177043_ok : checkTreeNode 11 72 12 [2,6,1,0,3,11,0,4,10,5] [] [] t177043 = true := by
  decide +kernel
def t177042 : CertTree := (.conflictDup 2 5 8 10)
theorem t177042_ok : checkTreeNode 11 72 12 [2,6,1,11,3,0,0,4,10,5] [] [] t177042 = true := by
  decide +kernel
def t177041 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t177041_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,0,4,10,5] [11] [] t177041 = true := by
  decide +kernel
def t177040 : CertTree := (.branch false t203155 [(3,t203156),(5,t203157)])
theorem t177040_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,10,4,11,5] [] [] t177040 = true := by
  dsimp only [t177040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203155_ok,t203156_ok,t203157_ok]
  decide +kernel
def t177039 : CertTree := (.conflictDup 4 6 6 8)
theorem t177039_ok : checkTreeNode 11 72 12 [2,6,1,0,3,11,10,4,0,5] [] [] t177039 = true := by
  decide +kernel
def t177038 : CertTree := (.conflictDup 3 5 6 8)
theorem t177038_ok : checkTreeNode 11 72 12 [2,6,1,11,3,0,10,4,0,5] [] [] t177038 = true := by
  decide +kernel
def t177037 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177037_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,10,4,0,5] [11] [] t177037 = true := by
  decide +kernel
def t177036 : CertTree := (.branch false t203152 [(3,t203153),(6,t203154)])
theorem t177036_ok : checkTreeNode 11 72 12 [2,6,1,0,3,10,0,4,11,5] [] [] t177036 = true := by
  dsimp only [t177036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203152_ok,t203153_ok,t203154_ok]
  decide +kernel
def t177035 : CertTree := (.dual 10 [(1,p 0xa94940a49c68c41852082902)] [])
theorem t177035_ok : checkTreeNode 11 72 12 [2,6,1,0,3,10,11,4,0,5] [] [] t177035 = true := by
  decide +kernel
def t177034 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177034_ok : checkTreeNode 11 72 12 [2,6,1,11,3,10,0,4,0,5] [] [] t177034 = true := by
  decide +kernel
def t177033 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177033_ok : checkTreeNode 11 72 12 [2,6,1,0,3,10,0,4,0,5] [11] [] t177033 = true := by
  decide +kernel
def t177032 : CertTree := (.branch false t203148 [(3,t203149),(5,t203150),(7,t203151)])
theorem t177032_ok : checkTreeNode 11 72 12 [2,7,1,0,3,0,4,0,6,5] [] [] t177032 = true := by
  dsimp only [t177032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203148_ok,t203149_ok,t203150_ok,t203151_ok]
  decide +kernel
def t177031 : CertTree := (.conflictDup 6 8 8 10)
theorem t177031_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,4,11,10,5] [] [] t177031 = true := by
  decide +kernel
def t177030 : CertTree := (.conflictDup 5 7 8 10)
theorem t177030_ok : checkTreeNode 11 72 12 [2,6,1,0,3,11,4,0,10,5] [] [] t177030 = true := by
  decide +kernel
def t177029 : CertTree := (.conflictDup 2 5 8 10)
theorem t177029_ok : checkTreeNode 11 72 12 [2,6,1,11,3,0,4,0,10,5] [] [] t177029 = true := by
  decide +kernel
def t177028 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t177028_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,4,0,10,5] [11] [] t177028 = true := by
  decide +kernel
def t177027 : CertTree := (.branch false t203145 [(3,t203146),(5,t203147)])
theorem t177027_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,4,10,11,5] [] [] t177027 = true := by
  dsimp only [t177027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203145_ok,t203146_ok,t203147_ok]
  decide +kernel
def t177026 : CertTree := (.conflictDup 4 6 6 8)
theorem t177026_ok : checkTreeNode 11 72 12 [2,6,1,0,3,11,4,10,0,5] [] [] t177026 = true := by
  decide +kernel
def t177025 : CertTree := (.conflictDup 3 5 6 8)
theorem t177025_ok : checkTreeNode 11 72 12 [2,6,1,11,3,0,4,10,0,5] [] [] t177025 = true := by
  decide +kernel
def t177024 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177024_ok : checkTreeNode 11 72 12 [2,6,1,0,3,0,4,10,0,5] [11] [] t177024 = true := by
  decide +kernel
def t177023 : CertTree := (.branch false t203141 [(3,t203142),(5,t203143),(7,t203144)])
theorem t177023_ok : checkTreeNode 11 72 12 [2,7,1,0,3,0,4,0,5,6] [] [] t177023 = true := by
  dsimp only [t177023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203141_ok,t203142_ok,t203143_ok,t203144_ok]
  decide +kernel
def t177022 : CertTree := (.advance 0 3 t203140)
theorem t177022_ok : checkTreeNode 11 72 12 [2,9,1,0,3,4,0,6,8,5] [] [] t177022 = true := by
  dsimp only [t177022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203140_ok]
  decide +kernel
def t177021 : CertTree := (.advance 0 3 t203139)
theorem t177021_ok : checkTreeNode 11 72 12 [2,9,1,0,3,4,0,5,8,6] [] [] t177021 = true := by
  dsimp only [t177021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203139_ok]
  decide +kernel
def t142568 : CertTree := (.branch false t177041 [(3,t177042),(5,t177043),(6,t177044)])
theorem t142568_ok : checkTreeNode 11 72 11 [2,6,1,0,3,0,0,4,10,5] [] [] t142568 = true := by
  dsimp only [t142568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177041_ok,t177042_ok,t177043_ok,t177044_ok]
  decide +kernel
def t142567 : CertTree := (.branch false t177037 [(3,t177038),(5,t177039),(8,t177040)])
theorem t142567_ok : checkTreeNode 11 72 11 [2,6,1,0,3,0,10,4,0,5] [] [] t142567 = true := by
  dsimp only [t142567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177037_ok,t177038_ok,t177039_ok,t177040_ok]
  decide +kernel
def t142566 : CertTree := (.branch false t177033 [(3,t177034),(6,t177035),(8,t177036)])
theorem t142566_ok : checkTreeNode 11 72 11 [2,6,1,0,3,10,0,4,0,5] [] [] t142566 = true := by
  dsimp only [t142566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177033_ok,t177034_ok,t177035_ok,t177036_ok]
  decide +kernel
def t142565 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t142565_ok : checkTreeNode 11 72 11 [2,6,1,10,3,0,0,4,0,5] [] [] t142565 = true := by
  decide +kernel
def t142564 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t142564_ok : checkTreeNode 11 72 11 [2,6,1,0,3,0,0,4,0,5] [10] [] t142564 = true := by
  decide +kernel
def t142563 : CertTree := (.advance 8 10 t177032)
theorem t142563_ok : checkTreeNode 11 72 11 [2,7,1,0,3,0,4,0,6,5] [] [] t142563 = true := by
  dsimp only [t142563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177032_ok]
  decide +kernel
def t142562 : CertTree := (.branch false t177028 [(3,t177029),(5,t177030),(7,t177031)])
theorem t142562_ok : checkTreeNode 11 72 11 [2,6,1,0,3,0,4,0,10,5] [] [] t142562 = true := by
  dsimp only [t142562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177028_ok,t177029_ok,t177030_ok,t177031_ok]
  decide +kernel
def t142561 : CertTree := (.branch false t177024 [(3,t177025),(5,t177026),(8,t177027)])
theorem t142561_ok : checkTreeNode 11 72 11 [2,6,1,0,3,0,4,10,0,5] [] [] t142561 = true := by
  dsimp only [t142561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177024_ok,t177025_ok,t177026_ok,t177027_ok]
  decide +kernel
def t142560 : CertTree := (.dual 2 [(1,p 0x5512107122106)] [])
theorem t142560_ok : checkTreeNode 11 72 11 [2,6,1,0,3,10,4,0,0,5] [] [] t142560 = true := by
  decide +kernel
def t142559 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t142559_ok : checkTreeNode 11 72 11 [2,6,1,10,3,0,4,0,0,5] [] [] t142559 = true := by
  decide +kernel
def t142558 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t142558_ok : checkTreeNode 11 72 11 [2,6,1,0,3,0,4,0,0,5] [10] [] t142558 = true := by
  decide +kernel
def t142557 : CertTree := (.advance 8 10 t177023)
theorem t142557_ok : checkTreeNode 11 72 11 [2,7,1,0,3,0,4,0,5,6] [] [] t142557 = true := by
  dsimp only [t142557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177023_ok]
  decide +kernel
def t142556 : CertTree := (.advance 0 2 t177022)
theorem t142556_ok : checkTreeNode 11 72 11 [2,9,1,0,3,4,0,6,8,5] [] [] t142556 = true := by
  dsimp only [t142556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177022_ok]
  decide +kernel
def t142555 : CertTree := (.advance 0 2 t177021)
theorem t142555_ok : checkTreeNode 11 72 11 [2,9,1,0,3,4,0,5,8,6] [] [] t142555 = true := by
  dsimp only [t142555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177021_ok]
  decide +kernel
def t103105 : CertTree := (.branch false t142564 [(3,t142565),(5,t142566),(6,t142567),(8,t142568)])
theorem t103105_ok : checkTreeNode 11 72 10 [2,6,1,0,3,0,0,4,0,5] [] [] t103105 = true := by
  dsimp only [t103105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142564_ok,t142565_ok,t142566_ok,t142567_ok,t142568_ok]
  decide +kernel
def t103104 : CertTree := (.conflictDup 6 8 8 10)
theorem t103104_ok : checkTreeNode 11 72 10 [2,0,1,0,3,5,9,4,7,6] [] [] t103104 = true := by
  decide +kernel
def t103103 : CertTree := (.conflictDup 2 5 8 10)
theorem t103103_ok : checkTreeNode 11 72 10 [2,0,1,9,3,5,0,4,7,6] [] [] t103103 = true := by
  decide +kernel
def t103102 : CertTree := (.conflictDup 0 2 7 9)
theorem t103102_ok : checkTreeNode 11 72 10 [2,9,1,0,3,5,0,4,7,6] [] [] t103102 = true := by
  decide +kernel
def t103101 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103101_ok : checkTreeNode 11 72 10 [2,0,1,0,3,5,0,4,7,6] [9] [] t103101 = true := by
  decide +kernel
def t103100 : CertTree := (.advance 0 3 t142563)
theorem t103100_ok : checkTreeNode 11 72 10 [2,7,1,0,3,0,4,0,6,5] [] [] t103100 = true := by
  dsimp only [t103100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142563_ok]
  decide +kernel
def t103099 : CertTree := (.branch false t142558 [(3,t142559),(5,t142560),(7,t142561),(8,t142562)])
theorem t103099_ok : checkTreeNode 11 72 10 [2,6,1,0,3,0,4,0,0,5] [] [] t103099 = true := by
  dsimp only [t103099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142558_ok,t142559_ok,t142560_ok,t142561_ok,t142562_ok]
  decide +kernel
def t103098 : CertTree := (.advance 0 3 t142557)
theorem t103098_ok : checkTreeNode 11 72 10 [2,7,1,0,3,0,4,0,5,6] [] [] t103098 = true := by
  dsimp only [t103098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142557_ok]
  decide +kernel
def t103097 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t103097_ok : checkTreeNode 11 72 10 [2,0,1,0,3,4,9,8,6,5] [] [] t103097 = true := by
  decide +kernel
def t103096 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t103096_ok : checkTreeNode 11 72 10 [2,0,1,9,3,4,0,8,6,5] [] [] t103096 = true := by
  decide +kernel
def t103095 : CertTree := (.conflictDup 0 2 8 10)
theorem t103095_ok : checkTreeNode 11 72 10 [2,9,1,0,3,4,0,8,6,5] [] [] t103095 = true := by
  decide +kernel
def t103094 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103094_ok : checkTreeNode 11 72 10 [2,0,1,0,3,4,0,8,6,5] [9] [] t103094 = true := by
  decide +kernel
def t103093 : CertTree := (.conflictDup 5 7 8 10)
theorem t103093_ok : checkTreeNode 11 72 10 [2,0,1,0,3,4,9,6,8,5] [] [] t103093 = true := by
  decide +kernel
def t103092 : CertTree := (.conflictDup 2 5 8 10)
theorem t103092_ok : checkTreeNode 11 72 10 [2,0,1,9,3,4,0,6,8,5] [] [] t103092 = true := by
  decide +kernel
def t103091 : CertTree := (.advance 1 3 t142556)
theorem t103091_ok : checkTreeNode 11 72 10 [2,9,1,0,3,4,0,6,8,5] [] [] t103091 = true := by
  dsimp only [t103091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142556_ok]
  decide +kernel
def t103090 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103090_ok : checkTreeNode 11 72 10 [2,0,1,0,3,4,0,6,8,5] [9] [] t103090 = true := by
  decide +kernel
def t103089 : CertTree := (.conflictDup 5 7 7 9)
theorem t103089_ok : checkTreeNode 11 72 10 [2,0,1,0,3,4,9,8,5,6] [] [] t103089 = true := by
  decide +kernel
def t103088 : CertTree := (.conflictDup 2 5 7 9)
theorem t103088_ok : checkTreeNode 11 72 10 [2,0,1,9,3,4,0,8,5,6] [] [] t103088 = true := by
  decide +kernel
def t103087 : CertTree := (.conflictDup 0 2 8 10)
theorem t103087_ok : checkTreeNode 11 72 10 [2,9,1,0,3,4,0,8,5,6] [] [] t103087 = true := by
  decide +kernel
def t103086 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103086_ok : checkTreeNode 11 72 10 [2,0,1,0,3,4,0,8,5,6] [9] [] t103086 = true := by
  decide +kernel
def t103085 : CertTree := (.conflictDup 6 8 8 10)
theorem t103085_ok : checkTreeNode 11 72 10 [2,0,1,0,3,4,9,5,8,6] [] [] t103085 = true := by
  decide +kernel
def t103084 : CertTree := (.conflictDup 2 5 7 9)
theorem t103084_ok : checkTreeNode 11 72 10 [2,0,1,9,3,4,0,5,8,6] [] [] t103084 = true := by
  decide +kernel
def t103083 : CertTree := (.advance 1 3 t142555)
theorem t103083_ok : checkTreeNode 11 72 10 [2,9,1,0,3,4,0,5,8,6] [] [] t103083 = true := by
  dsimp only [t103083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142555_ok]
  decide +kernel
def t103082 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103082_ok : checkTreeNode 11 72 10 [2,0,1,0,3,4,0,5,8,6] [9] [] t103082 = true := by
  decide +kernel
def t63835 : CertTree := (.conflictDup 6 8 8 10)
theorem t63835_ok : checkTreeNode 11 72 9 [2,0,1,0,3,6,8,4,7,5] [] [] t63835 = true := by
  decide +kernel
def t63834 : CertTree := (.conflictDup 2 5 8 10)
theorem t63834_ok : checkTreeNode 11 72 9 [2,0,1,8,3,6,0,4,7,5] [] [] t63834 = true := by
  decide +kernel
def t63833 : CertTree := (.conflictDup 0 3 7 9)
theorem t63833_ok : checkTreeNode 11 72 9 [2,8,1,0,3,6,0,4,7,5] [] [] t63833 = true := by
  decide +kernel
def t63832 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63832_ok : checkTreeNode 11 72 9 [2,0,1,0,3,6,0,4,7,5] [8] [] t63832 = true := by
  decide +kernel
def t63831 : CertTree := (.advance 0 3 t103105)
theorem t63831_ok : checkTreeNode 11 72 9 [2,6,1,0,3,0,0,4,0,5] [] [] t63831 = true := by
  dsimp only [t63831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103105_ok]
  decide +kernel
def t63830 : CertTree := (.conflictDup 5 7 7 10)
theorem t63830_ok : checkTreeNode 11 72 9 [2,0,1,0,3,7,8,4,5,6] [] [] t63830 = true := by
  decide +kernel
def t63829 : CertTree := (.conflictDup 3 5 8 10)
theorem t63829_ok : checkTreeNode 11 72 9 [2,0,1,8,3,7,0,4,5,6] [] [] t63829 = true := by
  decide +kernel
def t63828 : CertTree := (.conflictDup 0 3 8 10)
theorem t63828_ok : checkTreeNode 11 72 9 [2,8,1,0,3,7,0,4,5,6] [] [] t63828 = true := by
  decide +kernel
def t63827 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63827_ok : checkTreeNode 11 72 9 [2,0,1,0,3,7,0,4,5,6] [8] [] t63827 = true := by
  decide +kernel
def t63826 : CertTree := (.branch false t103101 [(1,t103102),(3,t103103),(6,t103104)])
theorem t63826_ok : checkTreeNode 11 72 9 [2,0,1,0,3,5,0,4,7,6] [] [] t63826 = true := by
  dsimp only [t63826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103101_ok,t103102_ok,t103103_ok,t103104_ok]
  decide +kernel
def t63825 : CertTree := (.advance 0 2 t103100)
theorem t63825_ok : checkTreeNode 11 72 9 [2,7,1,0,3,0,4,0,6,5] [] [] t63825 = true := by
  dsimp only [t63825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103100_ok]
  decide +kernel
def t63824 : CertTree := (.advance 0 3 t103099)
theorem t63824_ok : checkTreeNode 11 72 9 [2,6,1,0,3,0,4,0,0,5] [] [] t63824 = true := by
  dsimp only [t63824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103099_ok]
  decide +kernel
def t63823 : CertTree := (.advance 0 2 t103098)
theorem t63823_ok : checkTreeNode 11 72 9 [2,7,1,0,3,0,4,0,5,6] [] [] t63823 = true := by
  dsimp only [t63823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103098_ok]
  decide +kernel
def t63822 : CertTree := (.branch false t103094 [(1,t103095),(3,t103096),(6,t103097)])
theorem t63822_ok : checkTreeNode 11 72 9 [2,0,1,0,3,4,0,8,6,5] [] [] t63822 = true := by
  dsimp only [t63822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103094_ok,t103095_ok,t103096_ok,t103097_ok]
  decide +kernel
def t63821 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t63821_ok : checkTreeNode 11 72 9 [2,0,1,0,3,4,8,0,6,5] [] [] t63821 = true := by
  decide +kernel
def t63820 : CertTree := (.conflictDup 3 5 8 10)
theorem t63820_ok : checkTreeNode 11 72 9 [2,0,1,8,3,4,0,0,6,5] [] [] t63820 = true := by
  decide +kernel
def t63819 : CertTree := (.conflictDup 0 3 8 10)
theorem t63819_ok : checkTreeNode 11 72 9 [2,8,1,0,3,4,0,0,6,5] [] [] t63819 = true := by
  decide +kernel
def t63818 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63818_ok : checkTreeNode 11 72 9 [2,0,1,0,3,4,0,0,6,5] [8] [] t63818 = true := by
  decide +kernel
def t63817 : CertTree := (.branch false t103090 [(1,t103091),(3,t103092),(6,t103093)])
theorem t63817_ok : checkTreeNode 11 72 9 [2,0,1,0,3,4,0,6,8,5] [] [] t63817 = true := by
  dsimp only [t63817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103090_ok,t103091_ok,t103092_ok,t103093_ok]
  decide +kernel
def t63816 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t63816_ok : checkTreeNode 11 72 9 [2,0,1,0,3,4,8,6,0,5] [] [] t63816 = true := by
  decide +kernel
def t63815 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t63815_ok : checkTreeNode 11 72 9 [2,0,1,8,3,4,0,6,0,5] [] [] t63815 = true := by
  decide +kernel
def t63814 : CertTree := (.dual 9998 [(833,p 0x54a4a0992730839468c41862083102),(3334,p 0x94a439ce),(1666,p 0x4a52)] [])
theorem t63814_ok : checkTreeNode 11 72 9 [2,8,1,0,3,4,0,6,0,5] [] [] t63814 = true := by
  decide +kernel
def t63813 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t63813_ok : checkTreeNode 11 72 9 [2,0,1,0,3,4,0,6,0,5] [8] [] t63813 = true := by
  decide +kernel
def t63812 : CertTree := (.branch false t103086 [(1,t103087),(3,t103088),(6,t103089)])
theorem t63812_ok : checkTreeNode 11 72 9 [2,0,1,0,3,4,0,8,5,6] [] [] t63812 = true := by
  dsimp only [t63812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103086_ok,t103087_ok,t103088_ok,t103089_ok]
  decide +kernel
def t63811 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t63811_ok : checkTreeNode 11 72 9 [2,0,1,0,3,4,8,0,5,6] [] [] t63811 = true := by
  decide +kernel
def t63810 : CertTree := (.conflictDup 3 5 8 10)
theorem t63810_ok : checkTreeNode 11 72 9 [2,0,1,8,3,4,0,0,5,6] [] [] t63810 = true := by
  decide +kernel
def t63809 : CertTree := (.conflictDup 0 3 8 10)
theorem t63809_ok : checkTreeNode 11 72 9 [2,8,1,0,3,4,0,0,5,6] [] [] t63809 = true := by
  decide +kernel
def t63808 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63808_ok : checkTreeNode 11 72 9 [2,0,1,0,3,4,0,0,5,6] [8] [] t63808 = true := by
  decide +kernel
def t63807 : CertTree := (.branch false t103082 [(1,t103083),(3,t103084),(6,t103085)])
theorem t63807_ok : checkTreeNode 11 72 9 [2,0,1,0,3,4,0,5,8,6] [] [] t63807 = true := by
  dsimp only [t63807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103082_ok,t103083_ok,t103084_ok,t103085_ok]
  decide +kernel
def t63806 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t63806_ok : checkTreeNode 11 72 9 [2,0,1,0,3,4,8,5,0,6] [] [] t63806 = true := by
  decide +kernel
def t63805 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t63805_ok : checkTreeNode 11 72 9 [2,0,1,8,3,4,0,5,0,6] [] [] t63805 = true := by
  decide +kernel
def t63804 : CertTree := (.dual 9998 [(833,p 0x54a4a0992730839468c41862083102),(3334,p 0x94a439ce),(1666,p 0x4a52)] [])
theorem t63804_ok : checkTreeNode 11 72 9 [2,8,1,0,3,4,0,5,0,6] [] [] t63804 = true := by
  decide +kernel
def t63803 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t63803_ok : checkTreeNode 11 72 9 [2,0,1,0,3,4,0,5,0,6] [8] [] t63803 = true := by
  decide +kernel
def t32577 : CertTree := (.conflictDup 6 8 8 10)
theorem t32577_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,7,4,6,5] [] [] t32577 = true := by
  decide +kernel
def t32576 : CertTree := (.conflictDup 4 6 7 9)
theorem t32576_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,0,4,6,5] [] [] t32576 = true := by
  decide +kernel
def t32575 : CertTree := (.conflictDup 2 5 8 10)
theorem t32575_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,0,4,6,5] [] [] t32575 = true := by
  decide +kernel
def t32574 : CertTree := (.conflictDup 0 3 7 9)
theorem t32574_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,0,4,6,5] [] [] t32574 = true := by
  decide +kernel
def t32573 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32573_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,0,4,6,5] [7] [] t32573 = true := by
  decide +kernel
def t32572 : CertTree := (.branch false t63832 [(1,t63833),(3,t63834),(6,t63835)])
theorem t32572_ok : checkTreeNode 11 72 8 [2,0,1,0,3,6,0,4,7,5] [] [] t32572 = true := by
  dsimp only [t32572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63832_ok,t63833_ok,t63834_ok,t63835_ok]
  decide +kernel
def t32571 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t32571_ok : checkTreeNode 11 72 8 [2,0,1,0,3,6,7,4,0,5] [] [] t32571 = true := by
  decide +kernel
def t32570 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t32570_ok : checkTreeNode 11 72 8 [2,0,1,7,3,6,0,4,0,5] [] [] t32570 = true := by
  decide +kernel
def t32569 : CertTree := (.conflictDup 0 2 4 6)
theorem t32569_ok : checkTreeNode 11 72 8 [2,7,1,0,3,6,0,4,0,5] [] [] t32569 = true := by
  decide +kernel
def t32568 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32568_ok : checkTreeNode 11 72 8 [2,0,1,0,3,6,0,4,0,5] [7] [] t32568 = true := by
  decide +kernel
def t32567 : CertTree := (.advance 0 2 t63831)
theorem t32567_ok : checkTreeNode 11 72 8 [2,6,1,0,3,0,0,4,0,5] [] [] t32567 = true := by
  dsimp only [t32567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63831_ok]
  decide +kernel
def t32566 : CertTree := (.conflictDup 6 8 8 10)
theorem t32566_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,7,4,5,6] [] [] t32566 = true := by
  decide +kernel
def t32565 : CertTree := (.branch false t63827 [(1,t63828),(3,t63829),(6,t63830)])
theorem t32565_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,0,4,5,6] [] [] t32565 = true := by
  dsimp only [t32565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63827_ok,t63828_ok,t63829_ok,t63830_ok]
  decide +kernel
def t32564 : CertTree := (.conflictDup 2 5 8 10)
theorem t32564_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,0,4,5,6] [] [] t32564 = true := by
  decide +kernel
def t32563 : CertTree := (.conflictDup 0 2 7 9)
theorem t32563_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,0,4,5,6] [] [] t32563 = true := by
  decide +kernel
def t32562 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32562_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,0,4,5,6] [7] [] t32562 = true := by
  decide +kernel
def t32561 : CertTree := (.advance 4 6 t63826)
theorem t32561_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,0,4,7,6] [] [] t32561 = true := by
  dsimp only [t32561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63826_ok]
  decide +kernel
def t32560 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t32560_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,7,4,0,6] [] [] t32560 = true := by
  decide +kernel
def t32559 : CertTree := (.conflictDup 2 4 4 6)
theorem t32559_ok : checkTreeNode 11 72 8 [2,0,1,7,3,5,0,4,0,6] [] [] t32559 = true := by
  decide +kernel
def t32558 : CertTree := (.conflictDup 1 3 4 6)
theorem t32558_ok : checkTreeNode 11 72 8 [2,7,1,0,3,5,0,4,0,6] [] [] t32558 = true := by
  decide +kernel
def t32557 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32557_ok : checkTreeNode 11 72 8 [2,0,1,0,3,5,0,4,0,6] [7] [] t32557 = true := by
  decide +kernel
def t32556 : CertTree := (.conflictDup 6 8 8 10)
theorem t32556_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,4,7,6,5] [] [] t32556 = true := by
  decide +kernel
def t32555 : CertTree := (.conflictDup 5 7 8 10)
theorem t32555_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,4,0,6,5] [] [] t32555 = true := by
  decide +kernel
def t32554 : CertTree := (.conflictDup 2 5 8 10)
theorem t32554_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,4,0,6,5] [] [] t32554 = true := by
  decide +kernel
def t32553 : CertTree := (.advance 1 3 t63825)
theorem t32553_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,4,0,6,5] [] [] t32553 = true := by
  dsimp only [t32553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63825_ok]
  decide +kernel
def t32552 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32552_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,4,0,6,5] [7] [] t32552 = true := by
  decide +kernel
def t32551 : CertTree := (.advance 0 2 t63824)
theorem t32551_ok : checkTreeNode 11 72 8 [2,6,1,0,3,0,4,0,0,5] [] [] t32551 = true := by
  dsimp only [t32551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63824_ok]
  decide +kernel
def t32550 : CertTree := (.conflictDup 6 8 8 10)
theorem t32550_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,4,7,5,6] [] [] t32550 = true := by
  decide +kernel
def t32549 : CertTree := (.conflictDup 5 7 8 10)
theorem t32549_ok : checkTreeNode 11 72 8 [2,0,1,0,3,7,4,0,5,6] [] [] t32549 = true := by
  decide +kernel
def t32548 : CertTree := (.conflictDup 2 5 8 10)
theorem t32548_ok : checkTreeNode 11 72 8 [2,0,1,7,3,0,4,0,5,6] [] [] t32548 = true := by
  decide +kernel
def t32547 : CertTree := (.advance 1 3 t63823)
theorem t32547_ok : checkTreeNode 11 72 8 [2,7,1,0,3,0,4,0,5,6] [] [] t32547 = true := by
  dsimp only [t32547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63823_ok]
  decide +kernel
def t32546 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32546_ok : checkTreeNode 11 72 8 [2,0,1,0,3,0,4,0,5,6] [7] [] t32546 = true := by
  decide +kernel
def t32545 : CertTree := (.branch false t63818 [(1,t63819),(3,t63820),(6,t63821),(7,t63822)])
theorem t32545_ok : checkTreeNode 11 72 8 [2,0,1,0,3,4,0,0,6,5] [] [] t32545 = true := by
  dsimp only [t32545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63818_ok,t63819_ok,t63820_ok,t63821_ok,t63822_ok]
  decide +kernel
def t32544 : CertTree := (.branch false t63813 [(1,t63814),(3,t63815),(6,t63816),(8,t63817)])
theorem t32544_ok : checkTreeNode 11 72 8 [2,0,1,0,3,4,0,6,0,5] [] [] t32544 = true := by
  dsimp only [t32544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63813_ok,t63814_ok,t63815_ok,t63816_ok,t63817_ok]
  decide +kernel
def t32543 : CertTree := (.branch false t63808 [(1,t63809),(3,t63810),(6,t63811),(7,t63812)])
theorem t32543_ok : checkTreeNode 11 72 8 [2,0,1,0,3,4,0,0,5,6] [] [] t32543 = true := by
  dsimp only [t32543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63808_ok,t63809_ok,t63810_ok,t63811_ok,t63812_ok]
  decide +kernel
def t32542 : CertTree := (.branch false t63803 [(1,t63804),(3,t63805),(6,t63806),(8,t63807)])
theorem t32542_ok : checkTreeNode 11 72 8 [2,0,1,0,3,4,0,5,0,6] [] [] t32542 = true := by
  dsimp only [t32542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63803_ok,t63804_ok,t63805_ok,t63806_ok,t63807_ok]
  decide +kernel
def t13847 : CertTree := (.branch false t32573 [(1,t32574),(3,t32575),(5,t32576),(6,t32577)])
theorem t13847_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,0,4,6,5] [] [] t13847 = true := by
  dsimp only [t13847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32573_ok,t32574_ok,t32575_ok,t32576_ok,t32577_ok]
  decide +kernel
def t13846 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628b1483162882),(834,p 0xa94940a49c890628b14830e1882)] [])
theorem t13846_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,6,4,0,5] [] [] t13846 = true := by
  decide +kernel
def t13845 : CertTree := (.branch false t32568 [(1,t32569),(3,t32570),(6,t32571),(8,t32572)])
theorem t13845_ok : checkTreeNode 11 72 7 [2,0,1,0,3,6,0,4,0,5] [] [] t13845 = true := by
  dsimp only [t13845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32568_ok,t32569_ok,t32570_ok,t32571_ok,t32572_ok]
  decide +kernel
def t13844 : CertTree := (.dual 9999 [(833,p 0xa9494154c7314318818c3162082),(417,p 0xa949413446314318818c3122082),(208,p 0x2a525044f18c5122082),(209,p 0x52523c63181884),(416,p 0xa4a439ce)] [])
theorem t13844_ok : checkTreeNode 11 72 7 [2,0,1,6,3,0,0,4,0,5] [] [] t13844 = true := by
  decide +kernel
def t13843 : CertTree := (.advance 1 3 t32567)
theorem t13843_ok : checkTreeNode 11 72 7 [2,6,1,0,3,0,0,4,0,5] [] [] t13843 = true := by
  dsimp only [t13843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32567_ok]
  decide +kernel
def t13842 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t13842_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,0,4,0,5] [6] [] t13842 = true := by
  decide +kernel
def t13841 : CertTree := (.branch false t32562 [(1,t32563),(3,t32564),(5,t32565),(6,t32566)])
theorem t13841_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,0,4,5,6] [] [] t13841 = true := by
  dsimp only [t13841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32562_ok,t32563_ok,t32564_ok,t32565_ok,t32566_ok]
  decide +kernel
def t13840 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t13840_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,6,4,5,0] [] [] t13840 = true := by
  decide +kernel
def t13839 : CertTree := (.conflictDup 4 6 7 9)
theorem t13839_ok : checkTreeNode 11 72 7 [2,0,1,0,3,6,0,4,5,0] [] [] t13839 = true := by
  decide +kernel
def t13838 : CertTree := (.conflictDup 3 5 7 9)
theorem t13838_ok : checkTreeNode 11 72 7 [2,0,1,6,3,0,0,4,5,0] [] [] t13838 = true := by
  decide +kernel
def t13837 : CertTree := (.conflictDup 0 3 7 9)
theorem t13837_ok : checkTreeNode 11 72 7 [2,6,1,0,3,0,0,4,5,0] [] [] t13837 = true := by
  decide +kernel
def t13836 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t13836_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,0,4,5,0] [6] [] t13836 = true := by
  decide +kernel
def t13835 : CertTree := (.branch false t32557 [(1,t32558),(3,t32559),(6,t32560),(8,t32561)])
theorem t13835_ok : checkTreeNode 11 72 7 [2,0,1,0,3,5,0,4,0,6] [] [] t13835 = true := by
  dsimp only [t13835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32557_ok,t32558_ok,t32559_ok,t32560_ok,t32561_ok]
  decide +kernel
def t13834 : CertTree := (.dual 20 [(2,p 0x15294914a41524e612728d1883162882),(1,p 0x1529490e1882)] [])
theorem t13834_ok : checkTreeNode 11 72 7 [2,0,1,0,3,5,0,4,6,0] [] [] t13834 = true := by
  decide +kernel
def t13833 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t13833_ok : checkTreeNode 11 72 7 [2,0,1,0,3,5,6,4,0,0] [] [] t13833 = true := by
  decide +kernel
def t13832 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t13832_ok : checkTreeNode 11 72 7 [2,0,1,6,3,5,0,4,0,0] [] [] t13832 = true := by
  decide +kernel
def t13831 : CertTree := (.conflictDup 0 2 4 6)
theorem t13831_ok : checkTreeNode 11 72 7 [2,6,1,0,3,5,0,4,0,0] [] [] t13831 = true := by
  decide +kernel
def t13830 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t13830_ok : checkTreeNode 11 72 7 [2,0,1,0,3,5,0,4,0,0] [6] [] t13830 = true := by
  decide +kernel
def t13829 : CertTree := (.branch false t32552 [(1,t32553),(3,t32554),(5,t32555),(7,t32556)])
theorem t13829_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,4,0,6,5] [] [] t13829 = true := by
  dsimp only [t13829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32552_ok,t32553_ok,t32554_ok,t32555_ok,t32556_ok]
  decide +kernel
def t13828 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628b1483162882),(834,p 0xa94940a49c890628b14830e1882)] [])
theorem t13828_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,4,6,0,5] [] [] t13828 = true := by
  decide +kernel
def t13827 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t13827_ok : checkTreeNode 11 72 7 [2,0,1,0,3,6,4,0,0,5] [] [] t13827 = true := by
  decide +kernel
def t13826 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x2a4210)] [])
theorem t13826_ok : checkTreeNode 11 72 7 [2,0,1,6,3,0,4,0,0,5] [] [] t13826 = true := by
  decide +kernel
def t13825 : CertTree := (.advance 1 3 t32551)
theorem t13825_ok : checkTreeNode 11 72 7 [2,6,1,0,3,0,4,0,0,5] [] [] t13825 = true := by
  dsimp only [t13825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32551_ok]
  decide +kernel
def t13824 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t13824_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,4,0,0,5] [6] [] t13824 = true := by
  decide +kernel
def t13823 : CertTree := (.branch false t32546 [(1,t32547),(3,t32548),(5,t32549),(7,t32550)])
theorem t13823_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,4,0,5,6] [] [] t13823 = true := by
  dsimp only [t13823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32546_ok,t32547_ok,t32548_ok,t32549_ok,t32550_ok]
  decide +kernel
def t13822 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t13822_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,4,6,5,0] [] [] t13822 = true := by
  decide +kernel
def t13821 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t13821_ok : checkTreeNode 11 72 7 [2,0,1,0,3,6,4,0,5,0] [] [] t13821 = true := by
  decide +kernel
def t13820 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t13820_ok : checkTreeNode 11 72 7 [2,0,1,6,3,0,4,0,5,0] [] [] t13820 = true := by
  decide +kernel
def t13819 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t13819_ok : checkTreeNode 11 72 7 [2,6,1,0,3,0,4,0,5,0] [] [] t13819 = true := by
  decide +kernel
def t13818 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t13818_ok : checkTreeNode 11 72 7 [2,0,1,0,3,0,4,0,5,0] [6] [] t13818 = true := by
  decide +kernel
def t13817 : CertTree := (.advance 4 6 t32545)
theorem t13817_ok : checkTreeNode 11 72 7 [2,0,1,0,3,4,0,0,6,5] [] [] t13817 = true := by
  dsimp only [t13817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32545_ok]
  decide +kernel
def t13816 : CertTree := (.advance 4 6 t32544)
theorem t13816_ok : checkTreeNode 11 72 7 [2,0,1,0,3,4,0,6,0,5] [] [] t13816 = true := by
  dsimp only [t13816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32544_ok]
  decide +kernel
def t13815 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t13815_ok : checkTreeNode 11 72 7 [2,0,1,0,3,4,6,0,0,5] [] [] t13815 = true := by
  decide +kernel
def t13814 : CertTree := (.conflictDup 2 4 4 6)
theorem t13814_ok : checkTreeNode 11 72 7 [2,0,1,6,3,4,0,0,0,5] [] [] t13814 = true := by
  decide +kernel
def t13813 : CertTree := (.conflictDup 1 3 4 6)
theorem t13813_ok : checkTreeNode 11 72 7 [2,6,1,0,3,4,0,0,0,5] [] [] t13813 = true := by
  decide +kernel
def t13812 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t13812_ok : checkTreeNode 11 72 7 [2,0,1,0,3,4,0,0,0,5] [6] [] t13812 = true := by
  decide +kernel
def t13811 : CertTree := (.advance 4 6 t32543)
theorem t13811_ok : checkTreeNode 11 72 7 [2,0,1,0,3,4,0,0,5,6] [] [] t13811 = true := by
  dsimp only [t13811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32543_ok]
  decide +kernel
def t13810 : CertTree := (.dual 10000 [(714,p 0x15294914a41528e614728f1c831a3082),(715,p 0x1529490e1882),(3571,p 0x5294)] [])
theorem t13810_ok : checkTreeNode 11 72 7 [2,0,1,0,3,4,0,6,5,0] [] [] t13810 = true := by
  decide +kernel
def t13809 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t13809_ok : checkTreeNode 11 72 7 [2,0,1,0,3,4,6,0,5,0] [] [] t13809 = true := by
  decide +kernel
def t13808 : CertTree := (.conflictDup 2 4 4 6)
theorem t13808_ok : checkTreeNode 11 72 7 [2,0,1,6,3,4,0,0,5,0] [] [] t13808 = true := by
  decide +kernel
def t13807 : CertTree := (.conflictDup 1 3 4 6)
theorem t13807_ok : checkTreeNode 11 72 7 [2,6,1,0,3,4,0,0,5,0] [] [] t13807 = true := by
  decide +kernel
def t13806 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t13806_ok : checkTreeNode 11 72 7 [2,0,1,0,3,4,0,0,5,0] [6] [] t13806 = true := by
  decide +kernel
def t13805 : CertTree := (.advance 4 6 t32542)
theorem t13805_ok : checkTreeNode 11 72 7 [2,0,1,0,3,4,0,5,0,6] [] [] t13805 = true := by
  dsimp only [t13805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32542_ok]
  decide +kernel
def t13804 : CertTree := (.dual 10000 [(714,p 0x15294914a41528e614728f1c831a3082),(715,p 0x1529490e1882),(3571,p 0x5294)] [])
theorem t13804_ok : checkTreeNode 11 72 7 [2,0,1,0,3,4,0,5,6,0] [] [] t13804 = true := by
  decide +kernel
def t13803 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t13803_ok : checkTreeNode 11 72 7 [2,0,1,0,3,4,6,5,0,0] [] [] t13803 = true := by
  decide +kernel
def t13802 : CertTree := (.conflictDup 2 4 4 6)
theorem t13802_ok : checkTreeNode 11 72 7 [2,0,1,6,3,4,0,5,0,0] [] [] t13802 = true := by
  decide +kernel
def t13801 : CertTree := (.conflictDup 1 3 4 6)
theorem t13801_ok : checkTreeNode 11 72 7 [2,6,1,0,3,4,0,5,0,0] [] [] t13801 = true := by
  decide +kernel
def t13800 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t13800_ok : checkTreeNode 11 72 7 [2,0,1,0,3,4,0,5,0,0] [6] [] t13800 = true := by
  decide +kernel
def t4533 : CertTree := (.branch false t13842 [(1,t13843),(3,t13844),(5,t13845),(6,t13846),(8,t13847)])
theorem t4533_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,0,4,0,5] [] [] t4533 = true := by
  dsimp only [t4533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13842_ok,t13843_ok,t13844_ok,t13845_ok,t13846_ok,t13847_ok]
  decide +kernel
def t4532 : CertTree := (.branch false t13836 [(1,t13837),(3,t13838),(5,t13839),(6,t13840),(9,t13841)])
theorem t4532_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,0,4,5,0] [] [] t4532 = true := by
  dsimp only [t4532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13836_ok,t13837_ok,t13838_ok,t13839_ok,t13840_ok,t13841_ok]
  decide +kernel
def t4531 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t4531_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,5,4,0,0] [] [] t4531 = true := by
  decide +kernel
def t4530 : CertTree := (.branch false t13830 [(1,t13831),(3,t13832),(6,t13833),(8,t13834),(9,t13835)])
theorem t4530_ok : checkTreeNode 11 72 6 [2,0,1,0,3,5,0,4,0,0] [] [] t4530 = true := by
  dsimp only [t4530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13830_ok,t13831_ok,t13832_ok,t13833_ok,t13834_ok,t13835_ok]
  decide +kernel
def t4529 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398818c3162882),(2,p 0x1554a4a0aa2398a18c4122082),(2,p 0xaaa52503cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t4529_ok : checkTreeNode 11 72 6 [2,0,1,5,3,0,0,4,0,0] [] [] t4529 = true := by
  decide +kernel
def t4528 : CertTree := (.dual 10002 [(483,p 0x2aa9494154c831468c41862083102),(827,p 0x2aa9494113c631458841842082102),(69,p 0x2a99294113463142108),(1518,p 0x553252822318c),(69,p 0x154c94a0318c),(3931,p 0x5294)] [])
theorem t4528_ok : checkTreeNode 11 72 6 [2,5,1,0,3,0,0,4,0,0] [] [] t4528 = true := by
  decide +kernel
def t4527 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t4527_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,0,4,0,0] [5] [] t4527 = true := by
  decide +kernel
def t4526 : CertTree := (.branch false t13824 [(1,t13825),(3,t13826),(5,t13827),(7,t13828),(8,t13829)])
theorem t4526_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,4,0,0,5] [] [] t4526 = true := by
  dsimp only [t4526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13824_ok,t13825_ok,t13826_ok,t13827_ok,t13828_ok,t13829_ok]
  decide +kernel
def t4525 : CertTree := (.branch false t13818 [(1,t13819),(3,t13820),(5,t13821),(7,t13822),(9,t13823)])
theorem t4525_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,4,0,5,0] [] [] t4525 = true := by
  dsimp only [t4525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13818_ok,t13819_ok,t13820_ok,t13821_ok,t13822_ok,t13823_ok]
  decide +kernel
def t4524 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t4524_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,4,5,0,0] [] [] t4524 = true := by
  decide +kernel
def t4523 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4523_ok : checkTreeNode 11 72 6 [2,0,1,0,3,5,4,0,0,0] [] [] t4523 = true := by
  decide +kernel
def t4522 : CertTree := (.dual 10000 [(263,p 0x2aaaa520e4c731439881cc3162882),(921,p 0x2aaaa520e446314318818c3122082),(132,p 0x2aaaa4a0e3c6314318818c3122082),(263,p 0x2aaa6420e1cc6122082),(658,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t4522_ok : checkTreeNode 11 72 6 [2,0,1,5,3,0,4,0,0,0] [] [] t4522 = true := by
  decide +kernel
def t4521 : CertTree := (.dual 10000 [(769,p 0x2aaaa4a0e44731458a41852082102),(769,p 0x2aaa64a0e3c731458841842082102),(770,p 0xaaa89083873182108),(769,p 0x154c8420398c),(769,p 0x2a4a52),(3077,p 0x5294)] [])
theorem t4521_ok : checkTreeNode 11 72 6 [2,5,1,0,3,0,4,0,0,0] [] [] t4521 = true := by
  decide +kernel
def t4520 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t4520_ok : checkTreeNode 11 72 6 [2,0,1,0,3,0,4,0,0,0] [5] [] t4520 = true := by
  decide +kernel
def t4519 : CertTree := (.branch false t13812 [(1,t13813),(3,t13814),(6,t13815),(7,t13816),(8,t13817)])
theorem t4519_ok : checkTreeNode 11 72 6 [2,0,1,0,3,4,0,0,0,5] [] [] t4519 = true := by
  dsimp only [t4519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13812_ok,t13813_ok,t13814_ok,t13815_ok,t13816_ok,t13817_ok]
  decide +kernel
def t4518 : CertTree := (.branch false t13806 [(1,t13807),(3,t13808),(6,t13809),(7,t13810),(9,t13811)])
theorem t4518_ok : checkTreeNode 11 72 6 [2,0,1,0,3,4,0,0,5,0] [] [] t4518 = true := by
  dsimp only [t4518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13806_ok,t13807_ok,t13808_ok,t13809_ok,t13810_ok,t13811_ok]
  decide +kernel
def t4517 : CertTree := (.branch false t13800 [(1,t13801),(3,t13802),(6,t13803),(8,t13804),(9,t13805)])
theorem t4517_ok : checkTreeNode 11 72 6 [2,0,1,0,3,4,0,5,0,0] [] [] t4517 = true := by
  dsimp only [t4517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13800_ok,t13801_ok,t13802_ok,t13803_ok,t13804_ok,t13805_ok]
  decide +kernel
def t4516 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4516_ok : checkTreeNode 11 72 6 [2,0,1,0,3,4,5,0,0,0] [] [] t4516 = true := by
  decide +kernel
def t4515 : CertTree := (.dual 30 [(1,p 0x1555554a39841ca1ce4162882),(2,p 0xaaaaaa41cc1ce5122082),(2,p 0x55554f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t4515_ok : checkTreeNode 11 72 6 [2,0,1,5,3,4,0,0,0,0] [] [] t4515 = true := by
  decide +kernel
def t4514 : CertTree := (.conflictDup 0 2 4 6)
theorem t4514_ok : checkTreeNode 11 72 6 [2,5,1,0,3,4,0,0,0,0] [] [] t4514 = true := by
  decide +kernel
def t4513 : CertTree := (.dual 30 [(1,p 0x55555528e610728f1883162882),(2,p 0x55555520e60e728d1483122082),(2,p 0xaaaa9e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t4513_ok : checkTreeNode 11 72 6 [2,0,1,0,3,4,0,0,0,0] [5] [] t4513 = true := by
  decide +kernel
def t1141 : CertTree := (.branch false t4527 [(1,t4528),(3,t4529),(5,t4530),(6,t4531),(8,t4532),(9,t4533)])
theorem t1141_ok : checkTreeNode 11 72 5 [2,0,1,0,3,0,0,4,0,0] [] [] t1141 = true := by
  dsimp only [t1141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4527_ok,t4528_ok,t4529_ok,t4530_ok,t4531_ok,t4532_ok,t4533_ok]
  decide +kernel
def t1140 : CertTree := (.branch false t4520 [(1,t4521),(3,t4522),(5,t4523),(7,t4524),(8,t4525),(9,t4526)])
theorem t1140_ok : checkTreeNode 11 72 5 [2,0,1,0,3,0,4,0,0,0] [] [] t1140 = true := by
  dsimp only [t1140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4520_ok,t4521_ok,t4522_ok,t4523_ok,t4524_ok,t4525_ok,t4526_ok]
  decide +kernel
def t1139 : CertTree := (.branch false t4513 [(1,t4514),(3,t4515),(6,t4516),(7,t4517),(8,t4518),(9,t4519)])
theorem t1139_ok : checkTreeNode 11 72 5 [2,0,1,0,3,4,0,0,0,0] [] [] t1139 = true := by
  dsimp only [t1139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4513_ok,t4514_ok,t4515_ok,t4516_ok,t4517_ok,t4518_ok,t4519_ok]
  decide +kernel
end Pure11L72
