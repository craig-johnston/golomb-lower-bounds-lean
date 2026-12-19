import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203880 : CertTree := (.conflictDup 5 7 7 10)
theorem t203880_ok : checkTreeNode 11 72 13 [7,8,1,0,4,6,11,12,3,2] [] [] t203880 = true := by
  decide +kernel
def t203879 : CertTree := (.conflictDup 2 5 5 7)
theorem t203879_ok : checkTreeNode 11 72 13 [7,8,1,12,4,6,11,0,3,2] [] [] t203879 = true := by
  decide +kernel
def t203878 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203878_ok : checkTreeNode 11 72 13 [7,8,1,0,4,6,11,0,3,2] [12] [] t203878 = true := by
  decide +kernel
def t203877 : CertTree := (.conflictDup 5 7 7 10)
theorem t203877_ok : checkTreeNode 11 72 13 [6,8,1,0,4,7,10,12,3,2] [] [] t203877 = true := by
  decide +kernel
def t203876 : CertTree := (.conflictDup 2 5 5 7)
theorem t203876_ok : checkTreeNode 11 72 13 [6,8,1,12,4,7,10,0,3,2] [] [] t203876 = true := by
  decide +kernel
def t203875 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203875_ok : checkTreeNode 11 72 13 [6,8,1,0,4,7,10,0,3,2] [12] [] t203875 = true := by
  decide +kernel
def t178101 : CertTree := (.conflictDup 0 2 7 10)
theorem t178101_ok : checkTreeNode 11 72 12 [7,9,1,0,4,8,6,11,3,2] [] [] t178101 = true := by
  decide +kernel
def t178100 : CertTree := (.conflictDup 2 4 4 6)
theorem t178100_ok : checkTreeNode 11 72 12 [7,9,1,11,4,8,6,0,3,2] [] [] t178100 = true := by
  decide +kernel
def t178099 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t178099_ok : checkTreeNode 11 72 12 [7,9,1,0,4,8,6,0,3,2] [11] [] t178099 = true := by
  decide +kernel
def t178098 : CertTree := (.conflictDup 0 2 7 10)
theorem t178098_ok : checkTreeNode 11 72 12 [9,7,1,0,4,6,0,11,3,2] [] [] t178098 = true := by
  decide +kernel
def t178097 : CertTree := (.conflictDup 0 3 5 7)
theorem t178097_ok : checkTreeNode 11 72 12 [9,7,1,0,4,6,11,0,3,2] [] [] t178097 = true := by
  decide +kernel
def t178096 : CertTree := (.conflictDup 0 2 2 5)
theorem t178096_ok : checkTreeNode 11 72 12 [9,7,1,11,4,6,0,0,3,2] [] [] t178096 = true := by
  decide +kernel
def t178095 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t178095_ok : checkTreeNode 11 72 12 [9,7,1,0,4,6,0,0,3,2] [11] [] t178095 = true := by
  decide +kernel
def t178094 : CertTree := (.conflictDup 0 3 7 10)
theorem t178094_ok : checkTreeNode 11 72 12 [7,8,1,0,4,6,0,11,3,2] [] [] t178094 = true := by
  decide +kernel
def t178093 : CertTree := (.branch false t203878 [(3,t203879),(7,t203880)])
theorem t178093_ok : checkTreeNode 11 72 12 [7,8,1,0,4,6,11,0,3,2] [] [] t178093 = true := by
  dsimp only [t178093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203878_ok,t203879_ok,t203880_ok]
  decide +kernel
def t178092 : CertTree := (.conflictDup 0 2 3 5)
theorem t178092_ok : checkTreeNode 11 72 12 [7,8,1,11,4,6,0,0,3,2] [] [] t178092 = true := by
  decide +kernel
def t178091 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t178091_ok : checkTreeNode 11 72 12 [7,8,1,0,4,6,0,0,3,2] [11] [] t178091 = true := by
  decide +kernel
def t178090 : CertTree := (.conflictDup 0 3 7 10)
theorem t178090_ok : checkTreeNode 11 72 12 [9,6,1,0,4,8,10,11,3,2] [] [] t178090 = true := by
  decide +kernel
def t178089 : CertTree := (.conflictDup 1 4 5 7)
theorem t178089_ok : checkTreeNode 11 72 12 [9,6,1,11,4,8,10,0,3,2] [] [] t178089 = true := by
  decide +kernel
def t178088 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t178088_ok : checkTreeNode 11 72 12 [9,6,1,0,4,8,10,0,3,2] [11] [] t178088 = true := by
  decide +kernel
def t178087 : CertTree := (.conflictDup 0 2 7 9)
theorem t178087_ok : checkTreeNode 11 72 12 [8,6,1,0,4,9,10,11,3,2] [] [] t178087 = true := by
  decide +kernel
def t178086 : CertTree := (.conflictDup 0 3 3 5)
theorem t178086_ok : checkTreeNode 11 72 12 [8,6,1,11,4,9,10,0,3,2] [] [] t178086 = true := by
  decide +kernel
def t178085 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t178085_ok : checkTreeNode 11 72 12 [8,6,1,0,4,9,10,0,3,2] [11] [] t178085 = true := by
  decide +kernel
def t178084 : CertTree := (.branch false t203875 [(3,t203876),(7,t203877)])
theorem t178084_ok : checkTreeNode 11 72 12 [6,8,1,0,4,7,10,0,3,2] [] [] t178084 = true := by
  dsimp only [t178084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203875_ok,t203876_ok,t203877_ok]
  decide +kernel
def t144167 : CertTree := (.dual 9999 [(1333,p 0xd1483122082),(334,p 0x14840e1082)] [])
theorem t144167_ok : checkTreeNode 11 72 11 [7,0,1,0,4,8,10,6,3,2] [] [] t144167 = true := by
  decide +kernel
def t144166 : CertTree := (.conflictDup 2 4 7 10)
theorem t144166_ok : checkTreeNode 11 72 11 [7,0,1,10,4,8,0,6,3,2] [] [] t144166 = true := by
  decide +kernel
def t144165 : CertTree := (.conflictDup 1 3 7 10)
theorem t144165_ok : checkTreeNode 11 72 11 [7,10,1,0,4,8,0,6,3,2] [] [] t144165 = true := by
  decide +kernel
def t144164 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t144164_ok : checkTreeNode 11 72 11 [7,0,1,0,4,8,0,6,3,2] [10] [] t144164 = true := by
  decide +kernel
def t144163 : CertTree := (.branch false t178099 [(3,t178100),(7,t178101)])
theorem t144163_ok : checkTreeNode 11 72 11 [7,9,1,0,4,8,6,0,3,2] [] [] t144163 = true := by
  dsimp only [t144163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178099_ok,t178100_ok,t178101_ok]
  decide +kernel
def t144162 : CertTree := (.conflictDup 0 2 7 10)
theorem t144162_ok : checkTreeNode 11 72 11 [7,8,1,0,4,0,6,10,3,2] [] [] t144162 = true := by
  decide +kernel
def t144161 : CertTree := (.conflictDup 0 3 5 7)
theorem t144161_ok : checkTreeNode 11 72 11 [7,8,1,0,4,10,6,0,3,2] [] [] t144161 = true := by
  decide +kernel
def t144160 : CertTree := (.conflictDup 0 2 2 5)
theorem t144160_ok : checkTreeNode 11 72 11 [7,8,1,10,4,0,6,0,3,2] [] [] t144160 = true := by
  decide +kernel
def t144159 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t144159_ok : checkTreeNode 11 72 11 [7,8,1,0,4,0,6,0,3,2] [10] [] t144159 = true := by
  decide +kernel
def t144158 : CertTree := (.branch false t178095 [(3,t178096),(6,t178097),(7,t178098)])
theorem t144158_ok : checkTreeNode 11 72 11 [9,7,1,0,4,6,0,0,3,2] [] [] t144158 = true := by
  dsimp only [t144158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178095_ok,t178096_ok,t178097_ok,t178098_ok]
  decide +kernel
def t144157 : CertTree := (.branch false t178091 [(3,t178092),(6,t178093),(7,t178094)])
theorem t144157_ok : checkTreeNode 11 72 11 [7,8,1,0,4,6,0,0,3,2] [] [] t144157 = true := by
  dsimp only [t144157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178091_ok,t178092_ok,t178093_ok,t178094_ok]
  decide +kernel
def t144156 : CertTree := (.conflictDup 0 2 7 10)
theorem t144156_ok : checkTreeNode 11 72 11 [9,6,1,0,4,8,0,10,3,2] [] [] t144156 = true := by
  decide +kernel
def t144155 : CertTree := (.branch false t178088 [(3,t178089),(7,t178090)])
theorem t144155_ok : checkTreeNode 11 72 11 [9,6,1,0,4,8,10,0,3,2] [] [] t144155 = true := by
  dsimp only [t144155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178088_ok,t178089_ok,t178090_ok]
  decide +kernel
def t144154 : CertTree := (.conflictDup 0 2 2 5)
theorem t144154_ok : checkTreeNode 11 72 11 [9,6,1,10,4,8,0,0,3,2] [] [] t144154 = true := by
  decide +kernel
def t144153 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t144153_ok : checkTreeNode 11 72 11 [9,6,1,0,4,8,0,0,3,2] [10] [] t144153 = true := by
  decide +kernel
def t144152 : CertTree := (.conflictDup 0 3 7 10)
theorem t144152_ok : checkTreeNode 11 72 11 [8,6,1,0,4,0,9,10,3,2] [] [] t144152 = true := by
  decide +kernel
def t144151 : CertTree := (.conflictDup 0 2 4 6)
theorem t144151_ok : checkTreeNode 11 72 11 [8,6,1,0,4,10,9,0,3,2] [] [] t144151 = true := by
  decide +kernel
def t144150 : CertTree := (.conflictDup 0 2 3 5)
theorem t144150_ok : checkTreeNode 11 72 11 [8,6,1,10,4,0,9,0,3,2] [] [] t144150 = true := by
  decide +kernel
def t144149 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t144149_ok : checkTreeNode 11 72 11 [8,6,1,0,4,0,9,0,3,2] [10] [] t144149 = true := by
  decide +kernel
def t144148 : CertTree := (.conflictDup 0 3 7 10)
theorem t144148_ok : checkTreeNode 11 72 11 [8,6,1,0,4,9,0,10,3,2] [] [] t144148 = true := by
  decide +kernel
def t144147 : CertTree := (.branch false t178085 [(3,t178086),(7,t178087)])
theorem t144147_ok : checkTreeNode 11 72 11 [8,6,1,0,4,9,10,0,3,2] [] [] t144147 = true := by
  dsimp only [t144147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178085_ok,t178086_ok,t178087_ok]
  decide +kernel
def t144146 : CertTree := (.conflictDup 0 2 3 5)
theorem t144146_ok : checkTreeNode 11 72 11 [8,6,1,10,4,9,0,0,3,2] [] [] t144146 = true := by
  decide +kernel
def t144145 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t144145_ok : checkTreeNode 11 72 11 [8,6,1,0,4,9,0,0,3,2] [10] [] t144145 = true := by
  decide +kernel
def t144144 : CertTree := (.conflictDup 0 3 7 10)
theorem t144144_ok : checkTreeNode 11 72 11 [6,8,1,0,4,0,7,10,3,2] [] [] t144144 = true := by
  decide +kernel
def t144143 : CertTree := (.conflictDup 0 2 4 6)
theorem t144143_ok : checkTreeNode 11 72 11 [6,8,1,0,4,10,7,0,3,2] [] [] t144143 = true := by
  decide +kernel
def t144142 : CertTree := (.conflictDup 0 2 3 5)
theorem t144142_ok : checkTreeNode 11 72 11 [6,8,1,10,4,0,7,0,3,2] [] [] t144142 = true := by
  decide +kernel
def t144141 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t144141_ok : checkTreeNode 11 72 11 [6,8,1,0,4,0,7,0,3,2] [10] [] t144141 = true := by
  decide +kernel
def t144140 : CertTree := (.conflictDup 0 3 7 10)
theorem t144140_ok : checkTreeNode 11 72 11 [6,8,1,0,4,7,0,10,3,2] [] [] t144140 = true := by
  decide +kernel
def t144139 : CertTree := (.advance 4 6 t178084)
theorem t144139_ok : checkTreeNode 11 72 11 [6,8,1,0,4,7,10,0,3,2] [] [] t144139 = true := by
  dsimp only [t144139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178084_ok]
  decide +kernel
def t144138 : CertTree := (.conflictDup 2 4 4 6)
theorem t144138_ok : checkTreeNode 11 72 11 [6,8,1,10,4,7,0,0,3,2] [] [] t144138 = true := by
  decide +kernel
def t144137 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t144137_ok : checkTreeNode 11 72 11 [6,8,1,0,4,7,0,0,3,2] [10] [] t144137 = true := by
  decide +kernel
def t144136 : CertTree := (.conflictDup 0 2 7 9)
theorem t144136_ok : checkTreeNode 11 72 11 [6,7,1,0,4,0,9,10,3,2] [] [] t144136 = true := by
  decide +kernel
def t144135 : CertTree := (.conflictDup 0 3 4 6)
theorem t144135_ok : checkTreeNode 11 72 11 [6,7,1,0,4,10,9,0,3,2] [] [] t144135 = true := by
  decide +kernel
def t144134 : CertTree := (.conflictDup 0 3 3 5)
theorem t144134_ok : checkTreeNode 11 72 11 [6,7,1,10,4,0,9,0,3,2] [] [] t144134 = true := by
  decide +kernel
def t144133 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t144133_ok : checkTreeNode 11 72 11 [6,7,1,0,4,0,9,0,3,2] [10] [] t144133 = true := by
  decide +kernel
def t104759 : CertTree := (.branch false t144164 [(1,t144165),(3,t144166),(6,t144167)])
theorem t104759_ok : checkTreeNode 11 72 10 [7,0,1,0,4,8,0,6,3,2] [] [] t104759 = true := by
  dsimp only [t104759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144164_ok,t144165_ok,t144166_ok,t144167_ok]
  decide +kernel
def t104758 : CertTree := (.conflictDup 5 7 7 10)
theorem t104758_ok : checkTreeNode 11 72 10 [7,0,1,0,4,8,6,9,3,2] [] [] t104758 = true := by
  decide +kernel
def t104757 : CertTree := (.conflictDup 2 5 5 7)
theorem t104757_ok : checkTreeNode 11 72 10 [7,0,1,9,4,8,6,0,3,2] [] [] t104757 = true := by
  decide +kernel
def t104756 : CertTree := (.advance 1 3 t144163)
theorem t104756_ok : checkTreeNode 11 72 10 [7,9,1,0,4,8,6,0,3,2] [] [] t104756 = true := by
  dsimp only [t104756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144163_ok]
  decide +kernel
def t104755 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104755_ok : checkTreeNode 11 72 10 [7,0,1,0,4,8,6,0,3,2] [9] [] t104755 = true := by
  decide +kernel
def t104754 : CertTree := (.branch false t144159 [(3,t144160),(5,t144161),(7,t144162)])
theorem t104754_ok : checkTreeNode 11 72 10 [7,8,1,0,4,0,6,0,3,2] [] [] t104754 = true := by
  dsimp only [t104754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144159_ok,t144160_ok,t144161_ok,t144162_ok]
  decide +kernel
def t104753 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c830c410d),(715,p 0x7),(3571,p 0x3)] [])
theorem t104753_ok : checkTreeNode 11 72 10 [0,7,1,0,4,6,0,9,3,2] [] [] t104753 = true := by
  decide +kernel
def t104752 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(5834,p 0x3)] [])
theorem t104752_ok : checkTreeNode 11 72 10 [0,7,1,0,4,6,9,0,3,2] [] [] t104752 = true := by
  decide +kernel
def t104751 : CertTree := (.conflictDup 2 4 4 6)
theorem t104751_ok : checkTreeNode 11 72 10 [0,7,1,9,4,6,0,0,3,2] [] [] t104751 = true := by
  decide +kernel
def t104750 : CertTree := (.advance 4 6 t144158)
theorem t104750_ok : checkTreeNode 11 72 10 [9,7,1,0,4,6,0,0,3,2] [] [] t104750 = true := by
  dsimp only [t104750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144158_ok]
  decide +kernel
def t104749 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t104749_ok : checkTreeNode 11 72 10 [0,7,1,0,4,6,0,0,3,2] [9] [] t104749 = true := by
  decide +kernel
def t104748 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t104748_ok : checkTreeNode 11 72 10 [7,0,1,0,4,6,9,8,3,2] [] [] t104748 = true := by
  decide +kernel
def t104747 : CertTree := (.conflictDup 3 5 7 10)
theorem t104747_ok : checkTreeNode 11 72 10 [7,0,1,9,4,6,0,8,3,2] [] [] t104747 = true := by
  decide +kernel
def t104746 : CertTree := (.conflictDup 1 3 4 6)
theorem t104746_ok : checkTreeNode 11 72 10 [7,9,1,0,4,6,0,8,3,2] [] [] t104746 = true := by
  decide +kernel
def t104745 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104745_ok : checkTreeNode 11 72 10 [7,0,1,0,4,6,0,8,3,2] [9] [] t104745 = true := by
  decide +kernel
def t104744 : CertTree := (.conflictDup 5 7 7 10)
theorem t104744_ok : checkTreeNode 11 72 10 [7,0,1,0,4,6,8,9,3,2] [] [] t104744 = true := by
  decide +kernel
def t104743 : CertTree := (.conflictDup 2 5 5 7)
theorem t104743_ok : checkTreeNode 11 72 10 [7,0,1,9,4,6,8,0,3,2] [] [] t104743 = true := by
  decide +kernel
def t104742 : CertTree := (.conflictDup 1 3 4 6)
theorem t104742_ok : checkTreeNode 11 72 10 [7,9,1,0,4,6,8,0,3,2] [] [] t104742 = true := by
  decide +kernel
def t104741 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104741_ok : checkTreeNode 11 72 10 [7,0,1,0,4,6,8,0,3,2] [9] [] t104741 = true := by
  decide +kernel
def t104740 : CertTree := (.advance 4 6 t144157)
theorem t104740_ok : checkTreeNode 11 72 10 [7,8,1,0,4,6,0,0,3,2] [] [] t104740 = true := by
  dsimp only [t104740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144157_ok]
  decide +kernel
def t104739 : CertTree := (.conflictDup 4 6 7 9)
theorem t104739_ok : checkTreeNode 11 72 10 [0,6,1,0,4,8,0,9,3,2] [] [] t104739 = true := by
  decide +kernel
def t104738 : CertTree := (.dual 5 [(1,p 0xa92838b1483084107)] [])
theorem t104738_ok : checkTreeNode 11 72 10 [0,6,1,0,4,8,9,0,3,2] [] [] t104738 = true := by
  decide +kernel
def t104737 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t104737_ok : checkTreeNode 11 72 10 [0,6,1,9,4,8,0,0,3,2] [] [] t104737 = true := by
  decide +kernel
def t104736 : CertTree := (.branch false t144153 [(3,t144154),(6,t144155),(7,t144156)])
theorem t104736_ok : checkTreeNode 11 72 10 [9,6,1,0,4,8,0,0,3,2] [] [] t104736 = true := by
  dsimp only [t104736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144153_ok,t144154_ok,t144155_ok,t144156_ok]
  decide +kernel
def t104735 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t104735_ok : checkTreeNode 11 72 10 [0,6,1,0,4,8,0,0,3,2] [9] [] t104735 = true := by
  decide +kernel
def t104734 : CertTree := (.conflictDup 0 2 7 10)
theorem t104734_ok : checkTreeNode 11 72 10 [8,6,1,0,4,0,0,9,3,2] [] [] t104734 = true := by
  decide +kernel
def t104733 : CertTree := (.branch false t144149 [(3,t144150),(5,t144151),(7,t144152)])
theorem t104733_ok : checkTreeNode 11 72 10 [8,6,1,0,4,0,9,0,3,2] [] [] t104733 = true := by
  dsimp only [t104733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144149_ok,t144150_ok,t144151_ok,t144152_ok]
  decide +kernel
def t104732 : CertTree := (.branch false t144145 [(3,t144146),(6,t144147),(7,t144148)])
theorem t104732_ok : checkTreeNode 11 72 10 [8,6,1,0,4,9,0,0,3,2] [] [] t104732 = true := by
  dsimp only [t104732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144145_ok,t144146_ok,t144147_ok,t144148_ok]
  decide +kernel
def t104731 : CertTree := (.conflictDup 0 2 2 5)
theorem t104731_ok : checkTreeNode 11 72 10 [8,6,1,9,4,0,0,0,3,2] [] [] t104731 = true := by
  decide +kernel
def t104730 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t104730_ok : checkTreeNode 11 72 10 [8,6,1,0,4,0,0,0,3,2] [9] [] t104730 = true := by
  decide +kernel
def t104729 : CertTree := (.conflictDup 4 6 7 9)
theorem t104729_ok : checkTreeNode 11 72 10 [6,0,1,0,4,8,7,9,3,2] [] [] t104729 = true := by
  decide +kernel
def t104728 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104728_ok : checkTreeNode 11 72 10 [6,0,1,9,4,8,7,0,3,2] [] [] t104728 = true := by
  decide +kernel
def t104727 : CertTree := (.conflictDup 0 2 5 7)
theorem t104727_ok : checkTreeNode 11 72 10 [6,9,1,0,4,8,7,0,3,2] [] [] t104727 = true := by
  decide +kernel
def t104726 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104726_ok : checkTreeNode 11 72 10 [6,0,1,0,4,8,7,0,3,2] [9] [] t104726 = true := by
  decide +kernel
def t104725 : CertTree := (.branch false t144141 [(3,t144142),(5,t144143),(7,t144144)])
theorem t104725_ok : checkTreeNode 11 72 10 [6,8,1,0,4,0,7,0,3,2] [] [] t104725 = true := by
  dsimp only [t104725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144141_ok,t144142_ok,t144143_ok,t144144_ok]
  decide +kernel
def t104724 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t104724_ok : checkTreeNode 11 72 10 [6,0,1,0,4,7,8,9,3,2] [] [] t104724 = true := by
  decide +kernel
def t104723 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104723_ok : checkTreeNode 11 72 10 [6,0,1,9,4,7,8,0,3,2] [] [] t104723 = true := by
  decide +kernel
def t104722 : CertTree := (.conflictDup 0 2 5 7)
theorem t104722_ok : checkTreeNode 11 72 10 [6,9,1,0,4,7,8,0,3,2] [] [] t104722 = true := by
  decide +kernel
def t104721 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104721_ok : checkTreeNode 11 72 10 [6,0,1,0,4,7,8,0,3,2] [9] [] t104721 = true := by
  decide +kernel
def t104720 : CertTree := (.branch false t144137 [(3,t144138),(6,t144139),(7,t144140)])
theorem t104720_ok : checkTreeNode 11 72 10 [6,8,1,0,4,7,0,0,3,2] [] [] t104720 = true := by
  dsimp only [t104720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144137_ok,t144138_ok,t144139_ok,t144140_ok]
  decide +kernel
def t104719 : CertTree := (.conflictDup 0 3 7 10)
theorem t104719_ok : checkTreeNode 11 72 10 [6,7,1,0,4,0,0,9,3,2] [] [] t104719 = true := by
  decide +kernel
def t104718 : CertTree := (.branch false t144133 [(3,t144134),(5,t144135),(7,t144136)])
theorem t104718_ok : checkTreeNode 11 72 10 [6,7,1,0,4,0,9,0,3,2] [] [] t104718 = true := by
  dsimp only [t104718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144133_ok,t144134_ok,t144135_ok,t144136_ok]
  decide +kernel
def t104717 : CertTree := (.conflictDup 0 2 4 6)
theorem t104717_ok : checkTreeNode 11 72 10 [6,7,1,0,4,9,0,0,3,2] [] [] t104717 = true := by
  decide +kernel
def t104716 : CertTree := (.conflictDup 0 2 3 5)
theorem t104716_ok : checkTreeNode 11 72 10 [6,7,1,9,4,0,0,0,3,2] [] [] t104716 = true := by
  decide +kernel
def t104715 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t104715_ok : checkTreeNode 11 72 10 [6,7,1,0,4,0,0,0,3,2] [9] [] t104715 = true := by
  decide +kernel
def t65853 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65853_ok : checkTreeNode 11 72 9 [7,0,1,0,4,0,8,6,3,2] [] [] t65853 = true := by
  decide +kernel
def t65852 : CertTree := (.advance 7 9 t104759)
theorem t65852_ok : checkTreeNode 11 72 9 [7,0,1,0,4,8,0,6,3,2] [] [] t65852 = true := by
  dsimp only [t65852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104759_ok]
  decide +kernel
def t65851 : CertTree := (.conflictDup 2 4 7 9)
theorem t65851_ok : checkTreeNode 11 72 9 [7,0,1,8,4,0,0,6,3,2] [] [] t65851 = true := by
  decide +kernel
def t65850 : CertTree := (.conflictDup 1 3 7 9)
theorem t65850_ok : checkTreeNode 11 72 9 [7,8,1,0,4,0,0,6,3,2] [] [] t65850 = true := by
  decide +kernel
def t65849 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t65849_ok : checkTreeNode 11 72 9 [7,0,1,0,4,0,0,6,3,2] [8] [] t65849 = true := by
  decide +kernel
def t65848 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65848_ok : checkTreeNode 11 72 9 [7,0,1,0,4,0,6,8,3,2] [] [] t65848 = true := by
  decide +kernel
def t65847 : CertTree := (.branch false t104755 [(1,t104756),(3,t104757),(7,t104758)])
theorem t65847_ok : checkTreeNode 11 72 9 [7,0,1,0,4,8,6,0,3,2] [] [] t65847 = true := by
  dsimp only [t65847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104755_ok,t104756_ok,t104757_ok,t104758_ok]
  decide +kernel
def t65846 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t65846_ok : checkTreeNode 11 72 9 [7,0,1,8,4,0,6,0,3,2] [] [] t65846 = true := by
  decide +kernel
def t65845 : CertTree := (.advance 1 3 t104754)
theorem t65845_ok : checkTreeNode 11 72 9 [7,8,1,0,4,0,6,0,3,2] [] [] t65845 = true := by
  dsimp only [t65845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104754_ok]
  decide +kernel
def t65844 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65844_ok : checkTreeNode 11 72 9 [7,0,1,0,4,0,6,0,3,2] [8] [] t65844 = true := by
  decide +kernel
def t65843 : CertTree := (.branch false t104749 [(0,t104750),(3,t104751),(6,t104752),(7,t104753)])
theorem t65843_ok : checkTreeNode 11 72 9 [0,7,1,0,4,6,0,0,3,2] [] [] t65843 = true := by
  dsimp only [t65843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104749_ok,t104750_ok,t104751_ok,t104752_ok,t104753_ok]
  decide +kernel
def t65842 : CertTree := (.branch false t104745 [(1,t104746),(3,t104747),(6,t104748)])
theorem t65842_ok : checkTreeNode 11 72 9 [7,0,1,0,4,6,0,8,3,2] [] [] t65842 = true := by
  dsimp only [t65842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104745_ok,t104746_ok,t104747_ok,t104748_ok]
  decide +kernel
def t65841 : CertTree := (.branch false t104741 [(1,t104742),(3,t104743),(7,t104744)])
theorem t65841_ok : checkTreeNode 11 72 9 [7,0,1,0,4,6,8,0,3,2] [] [] t65841 = true := by
  dsimp only [t65841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104741_ok,t104742_ok,t104743_ok,t104744_ok]
  decide +kernel
def t65840 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t65840_ok : checkTreeNode 11 72 9 [7,0,1,8,4,6,0,0,3,2] [] [] t65840 = true := by
  decide +kernel
def t65839 : CertTree := (.advance 1 3 t104740)
theorem t65839_ok : checkTreeNode 11 72 9 [7,8,1,0,4,6,0,0,3,2] [] [] t65839 = true := by
  dsimp only [t65839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104740_ok]
  decide +kernel
def t65838 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65838_ok : checkTreeNode 11 72 9 [7,0,1,0,4,6,0,0,3,2] [8] [] t65838 = true := by
  decide +kernel
def t65837 : CertTree := (.dual 16 [(1,p 0x2a78e628b14830a4107),(1,p 0x2a78e628b1483084107),(1,p 0x2678c628b1483084107),(5,p 0xc6303)] [])
theorem t65837_ok : checkTreeNode 11 72 9 [0,6,1,0,4,0,0,8,3,2] [] [] t65837 = true := by
  decide +kernel
def t65836 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303)] [])
theorem t65836_ok : checkTreeNode 11 72 9 [0,6,1,0,4,0,8,0,3,2] [] [] t65836 = true := by
  decide +kernel
def t65835 : CertTree := (.branch false t104735 [(0,t104736),(3,t104737),(6,t104738),(7,t104739)])
theorem t65835_ok : checkTreeNode 11 72 9 [0,6,1,0,4,8,0,0,3,2] [] [] t65835 = true := by
  dsimp only [t65835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104735_ok,t104736_ok,t104737_ok,t104738_ok,t104739_ok]
  decide +kernel
def t65834 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t65834_ok : checkTreeNode 11 72 9 [0,6,1,8,4,0,0,0,3,2] [] [] t65834 = true := by
  decide +kernel
def t65833 : CertTree := (.branch false t104730 [(3,t104731),(5,t104732),(6,t104733),(7,t104734)])
theorem t65833_ok : checkTreeNode 11 72 9 [8,6,1,0,4,0,0,0,3,2] [] [] t65833 = true := by
  dsimp only [t65833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104730_ok,t104731_ok,t104732_ok,t104733_ok,t104734_ok]
  decide +kernel
def t65832 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t65832_ok : checkTreeNode 11 72 9 [0,6,1,0,4,0,0,0,3,2] [8] [] t65832 = true := by
  decide +kernel
def t65831 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65831_ok : checkTreeNode 11 72 9 [6,0,1,0,4,0,8,7,3,2] [] [] t65831 = true := by
  decide +kernel
def t65830 : CertTree := (.conflictDup 4 6 7 10)
theorem t65830_ok : checkTreeNode 11 72 9 [6,0,1,0,4,8,0,7,3,2] [] [] t65830 = true := by
  decide +kernel
def t65829 : CertTree := (.conflictDup 3 5 7 10)
theorem t65829_ok : checkTreeNode 11 72 9 [6,0,1,8,4,0,0,7,3,2] [] [] t65829 = true := by
  decide +kernel
def t65828 : CertTree := (.dual 2 [(1,p 0x44d18c5122106)] [])
theorem t65828_ok : checkTreeNode 11 72 9 [6,8,1,0,4,0,0,7,3,2] [] [] t65828 = true := by
  decide +kernel
def t65827 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t65827_ok : checkTreeNode 11 72 9 [6,0,1,0,4,0,0,7,3,2] [8] [] t65827 = true := by
  decide +kernel
def t65826 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65826_ok : checkTreeNode 11 72 9 [6,0,1,0,4,0,7,8,3,2] [] [] t65826 = true := by
  decide +kernel
def t65825 : CertTree := (.branch false t104726 [(1,t104727),(3,t104728),(7,t104729)])
theorem t65825_ok : checkTreeNode 11 72 9 [6,0,1,0,4,8,7,0,3,2] [] [] t65825 = true := by
  dsimp only [t65825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104726_ok,t104727_ok,t104728_ok,t104729_ok]
  decide +kernel
def t65824 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t65824_ok : checkTreeNode 11 72 9 [6,0,1,8,4,0,7,0,3,2] [] [] t65824 = true := by
  decide +kernel
def t65823 : CertTree := (.advance 1 3 t104725)
theorem t65823_ok : checkTreeNode 11 72 9 [6,8,1,0,4,0,7,0,3,2] [] [] t65823 = true := by
  dsimp only [t65823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104725_ok]
  decide +kernel
def t65822 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65822_ok : checkTreeNode 11 72 9 [6,0,1,0,4,0,7,0,3,2] [8] [] t65822 = true := by
  decide +kernel
def t65821 : CertTree := (.conflictDup 4 6 7 9)
theorem t65821_ok : checkTreeNode 11 72 9 [6,0,1,0,4,7,0,8,3,2] [] [] t65821 = true := by
  decide +kernel
def t65820 : CertTree := (.branch false t104721 [(1,t104722),(3,t104723),(7,t104724)])
theorem t65820_ok : checkTreeNode 11 72 9 [6,0,1,0,4,7,8,0,3,2] [] [] t65820 = true := by
  dsimp only [t65820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104721_ok,t104722_ok,t104723_ok,t104724_ok]
  decide +kernel
def t65819 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t65819_ok : checkTreeNode 11 72 9 [6,0,1,8,4,7,0,0,3,2] [] [] t65819 = true := by
  decide +kernel
def t65818 : CertTree := (.advance 1 3 t104720)
theorem t65818_ok : checkTreeNode 11 72 9 [6,8,1,0,4,7,0,0,3,2] [] [] t65818 = true := by
  dsimp only [t65818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104720_ok]
  decide +kernel
def t65817 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65817_ok : checkTreeNode 11 72 9 [6,0,1,0,4,7,0,0,3,2] [8] [] t65817 = true := by
  decide +kernel
def t65816 : CertTree := (.branch false t104715 [(3,t104716),(5,t104717),(6,t104718),(7,t104719)])
theorem t65816_ok : checkTreeNode 11 72 9 [6,7,1,0,4,0,0,0,3,2] [] [] t65816 = true := by
  dsimp only [t65816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104715_ok,t104716_ok,t104717_ok,t104718_ok,t104719_ok]
  decide +kernel
def t34821 : CertTree := (.dual 11 [(1,p 0x111cc51a2906249),(1,p 0x111cc51629061c7)] [])
theorem t34821_ok : checkTreeNode 11 72 8 [0,0,1,0,4,0,7,6,3,2] [] [] t34821 = true := by
  decide +kernel
def t34820 : CertTree := (.conflictDup 4 6 7 10)
theorem t34820_ok : checkTreeNode 11 72 8 [0,0,1,0,4,7,0,6,3,2] [] [] t34820 = true := by
  decide +kernel
def t34819 : CertTree := (.conflictDup 3 5 7 10)
theorem t34819_ok : checkTreeNode 11 72 8 [0,0,1,7,4,0,0,6,3,2] [] [] t34819 = true := by
  decide +kernel
def t34818 : CertTree := (.dual 10001 [(741,p 0x2a88e628b14830a4107),(1111,p 0x2278c628b1483084107),(1481,p 0x1e68c6287)] [])
theorem t34818_ok : checkTreeNode 11 72 8 [0,7,1,0,4,0,0,6,3,2] [] [] t34818 = true := by
  decide +kernel
def t34817 : CertTree := (.branch false t65849 [(1,t65850),(3,t65851),(5,t65852),(6,t65853)])
theorem t34817_ok : checkTreeNode 11 72 8 [7,0,1,0,4,0,0,6,3,2] [] [] t34817 = true := by
  dsimp only [t34817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65849_ok,t65850_ok,t65851_ok,t65852_ok,t65853_ok]
  decide +kernel
def t34816 : CertTree := (.dual 30 [(1,p 0x55520c51e31062cb),(2,p 0x5511cc51a2906249),(2,p 0xf3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t34816_ok : checkTreeNode 11 72 8 [0,0,1,0,4,0,0,6,3,2] [7] [] t34816 = true := by
  decide +kernel
def t34815 : CertTree := (.dual 11 [(1,p 0x111cc51a2906249),(1,p 0x111cc51629061c7)] [])
theorem t34815_ok : checkTreeNode 11 72 8 [0,0,1,0,4,0,6,7,3,2] [] [] t34815 = true := by
  decide +kernel
def t34814 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34814_ok : checkTreeNode 11 72 8 [0,0,1,0,4,7,6,0,3,2] [] [] t34814 = true := by
  decide +kernel
def t34813 : CertTree := (.dual 9999 [(667,p 0x2a520e4c731439882c9),(666,p 0x2a520e4473143988249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t34813_ok : checkTreeNode 11 72 8 [0,0,1,7,4,0,6,0,3,2] [] [] t34813 = true := by
  decide +kernel
def t34812 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303),(1667,p 0x3)] [])
theorem t34812_ok : checkTreeNode 11 72 8 [0,7,1,0,4,0,6,0,3,2] [] [] t34812 = true := by
  decide +kernel
def t34811 : CertTree := (.branch false t65844 [(1,t65845),(3,t65846),(5,t65847),(7,t65848)])
theorem t34811_ok : checkTreeNode 11 72 8 [7,0,1,0,4,0,6,0,3,2] [] [] t34811 = true := by
  dsimp only [t34811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65844_ok,t65845_ok,t65846_ok,t65847_ok,t65848_ok]
  decide +kernel
def t34810 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t34810_ok : checkTreeNode 11 72 8 [0,0,1,0,4,0,6,0,3,2] [7] [] t34810 = true := by
  decide +kernel
def t34809 : CertTree := (.conflictDup 4 6 7 9)
theorem t34809_ok : checkTreeNode 11 72 8 [0,0,1,0,4,6,0,7,3,2] [] [] t34809 = true := by
  decide +kernel
def t34808 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34808_ok : checkTreeNode 11 72 8 [0,0,1,0,4,6,7,0,3,2] [] [] t34808 = true := by
  decide +kernel
def t34807 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c82cb),(2,p 0x1554839839ca249),(2,p 0xa9e39cc1c7),(1,p 0x39ce145),(9,p 0x3)] [])
theorem t34807_ok : checkTreeNode 11 72 8 [0,0,1,7,4,6,0,0,3,2] [] [] t34807 = true := by
  decide +kernel
def t34806 : CertTree := (.advance 1 3 t65843)
theorem t34806_ok : checkTreeNode 11 72 8 [0,7,1,0,4,6,0,0,3,2] [] [] t34806 = true := by
  dsimp only [t34806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65843_ok]
  decide +kernel
def t34805 : CertTree := (.branch false t65838 [(1,t65839),(3,t65840),(6,t65841),(7,t65842)])
theorem t34805_ok : checkTreeNode 11 72 8 [7,0,1,0,4,6,0,0,3,2] [] [] t34805 = true := by
  dsimp only [t34805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65838_ok,t65839_ok,t65840_ok,t65841_ok,t65842_ok]
  decide +kernel
def t34804 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e31062cb),(2,p 0xaaa41cc1ce51a2906249),(2,p 0x153c739829081c7),(1,p 0x739c2108145),(9,p 0x3)] [])
theorem t34804_ok : checkTreeNode 11 72 8 [0,0,1,0,4,6,0,0,3,2] [7] [] t34804 = true := by
  decide +kernel
def t34803 : CertTree := (.branch false t65832 [(0,t65833),(3,t65834),(5,t65835),(6,t65836),(7,t65837)])
theorem t34803_ok : checkTreeNode 11 72 8 [0,6,1,0,4,0,0,0,3,2] [] [] t34803 = true := by
  dsimp only [t34803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65832_ok,t65833_ok,t65834_ok,t65835_ok,t65836_ok,t65837_ok]
  decide +kernel
def t34802 : CertTree := (.branch false t65827 [(1,t65828),(3,t65829),(5,t65830),(6,t65831)])
theorem t34802_ok : checkTreeNode 11 72 8 [6,0,1,0,4,0,0,7,3,2] [] [] t34802 = true := by
  dsimp only [t34802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65827_ok,t65828_ok,t65829_ok,t65830_ok,t65831_ok]
  decide +kernel
def t34801 : CertTree := (.branch false t65822 [(1,t65823),(3,t65824),(5,t65825),(7,t65826)])
theorem t34801_ok : checkTreeNode 11 72 8 [6,0,1,0,4,0,7,0,3,2] [] [] t34801 = true := by
  dsimp only [t34801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65822_ok,t65823_ok,t65824_ok,t65825_ok,t65826_ok]
  decide +kernel
def t34800 : CertTree := (.branch false t65817 [(1,t65818),(3,t65819),(6,t65820),(7,t65821)])
theorem t34800_ok : checkTreeNode 11 72 8 [6,0,1,0,4,7,0,0,3,2] [] [] t34800 = true := by
  dsimp only [t34800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65817_ok,t65818_ok,t65819_ok,t65820_ok,t65821_ok]
  decide +kernel
def t34799 : CertTree := (.dual 6 [(1,p 0x5553c7314318818c3122082)] [])
theorem t34799_ok : checkTreeNode 11 72 8 [6,0,1,7,4,0,0,0,3,2] [] [] t34799 = true := by
  decide +kernel
def t34798 : CertTree := (.advance 1 3 t65816)
theorem t34798_ok : checkTreeNode 11 72 8 [6,7,1,0,4,0,0,0,3,2] [] [] t34798 = true := by
  dsimp only [t34798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65816_ok]
  decide +kernel
def t34797 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t34797_ok : checkTreeNode 11 72 8 [6,0,1,0,4,0,0,0,3,2] [7] [] t34797 = true := by
  decide +kernel
def t15512 : CertTree := (.branch false t34816 [(0,t34817),(1,t34818),(3,t34819),(5,t34820),(6,t34821)])
theorem t15512_ok : checkTreeNode 11 72 7 [0,0,1,0,4,0,0,6,3,2] [] [] t15512 = true := by
  dsimp only [t15512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34816_ok,t34817_ok,t34818_ok,t34819_ok,t34820_ok,t34821_ok]
  decide +kernel
def t15511 : CertTree := (.branch false t34810 [(0,t34811),(1,t34812),(3,t34813),(5,t34814),(7,t34815)])
theorem t15511_ok : checkTreeNode 11 72 7 [0,0,1,0,4,0,6,0,3,2] [] [] t15511 = true := by
  dsimp only [t15511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34810_ok,t34811_ok,t34812_ok,t34813_ok,t34814_ok,t34815_ok]
  decide +kernel
def t15510 : CertTree := (.branch false t34804 [(0,t34805),(1,t34806),(3,t34807),(6,t34808),(7,t34809)])
theorem t15510_ok : checkTreeNode 11 72 7 [0,0,1,0,4,6,0,0,3,2] [] [] t15510 = true := by
  dsimp only [t15510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34804_ok,t34805_ok,t34806_ok,t34807_ok,t34808_ok,t34809_ok]
  decide +kernel
def t15509 : CertTree := (.dual 9999 [(833,p 0xaaa98e628631031862c9),(417,p 0xaa688c62863103186249),(208,p 0x2a89e318a249),(209,p 0x1e318c1c3),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t15509_ok : checkTreeNode 11 72 7 [0,0,1,6,4,0,0,0,3,2] [] [] t15509 = true := by
  decide +kernel
def t15508 : CertTree := (.advance 1 3 t34803)
theorem t15508_ok : checkTreeNode 11 72 7 [0,6,1,0,4,0,0,0,3,2] [] [] t15508 = true := by
  dsimp only [t15508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34803_ok]
  decide +kernel
def t15507 : CertTree := (.branch false t34797 [(1,t34798),(3,t34799),(5,t34800),(6,t34801),(7,t34802)])
theorem t15507_ok : checkTreeNode 11 72 7 [6,0,1,0,4,0,0,0,3,2] [] [] t15507 = true := by
  dsimp only [t15507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34797_ok,t34798_ok,t34799_ok,t34800_ok,t34801_ok,t34802_ok]
  decide +kernel
def t15506 : CertTree := (.dual 30 [(1,p 0x1555520c51e31062cb),(2,p 0x155511cc51a2906249),(2,p 0x54f3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t15506_ok : checkTreeNode 11 72 7 [0,0,1,0,4,0,0,0,3,2] [6] [] t15506 = true := by
  decide +kernel
def t5304 : CertTree := (.branch false t15506 [(0,t15507),(1,t15508),(3,t15509),(5,t15510),(6,t15511),(7,t15512)])
theorem t5304_ok : checkTreeNode 11 72 6 [0,0,1,0,4,0,0,0,3,2] [] [] t5304 = true := by
  dsimp only [t5304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15506_ok,t15507_ok,t15508_ok,t15509_ok,t15510_ok,t15511_ok,t15512_ok]
  decide +kernel
def t1405 : CertTree := (.advance 8 10 t5304)
theorem t1405_ok : checkTreeNode 11 72 5 [0,0,1,0,4,0,0,0,3,2] [] [] t1405 = true := by
  dsimp only [t1405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5304_ok]
  decide +kernel
end Pure11L72
