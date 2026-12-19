import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227438 : CertTree := (.conflictDup 1 3 6 8)
theorem t227438_ok : checkTreeNode 11 72 16 [1,8,13,12,7,4,6,15,3,2] [14] [] t227438 = true := by
  decide +kernel
def t227437 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227437_ok : checkTreeNode 11 72 16 [1,8,13,12,7,4,6,0,3,2] [15,14] [] t227437 = true := by
  decide +kernel
def t227436 : CertTree := (.conflictDup 1 3 7 10)
theorem t227436_ok : checkTreeNode 11 72 16 [1,8,12,13,6,4,7,15,3,2] [14] [] t227436 = true := by
  decide +kernel
def t227435 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227435_ok : checkTreeNode 11 72 16 [1,8,12,13,6,4,7,0,3,2] [15,14] [] t227435 = true := by
  decide +kernel
def t227434 : CertTree := (.conflictDup 2 6 6 9)
theorem t227434_ok : checkTreeNode 11 72 16 [1,8,12,7,6,4,15,11,3,2] [] [] t227434 = true := by
  decide +kernel
def t227433 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t227433_ok : checkTreeNode 11 72 16 [1,8,12,7,6,4,0,11,3,2] [15] [] t227433 = true := by
  decide +kernel
def t227432 : CertTree := (.conflictDup 0 3 7 10)
theorem t227432_ok : checkTreeNode 11 72 16 [1,8,11,7,6,4,12,15,3,2] [14] [] t227432 = true := by
  decide +kernel
def t227431 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227431_ok : checkTreeNode 11 72 16 [1,8,11,7,6,4,12,0,3,2] [15,14] [] t227431 = true := by
  decide +kernel
def t227430 : CertTree := (.conflictDup 3 6 6 9)
theorem t227430_ok : checkTreeNode 11 72 16 [1,7,11,15,6,4,13,9,3,2] [] [] t227430 = true := by
  decide +kernel
def t227429 : CertTree := (.dual 1 [] [])
theorem t227429_ok : checkTreeNode 11 72 16 [1,7,11,0,6,4,13,9,3,2] [15] [] t227429 = true := by
  decide +kernel
def t227428 : CertTree := (.conflictDup 0 3 6 9)
theorem t227428_ok : checkTreeNode 11 72 16 [1,7,15,12,6,4,9,11,3,2] [] [] t227428 = true := by
  decide +kernel
def t227427 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t227427_ok : checkTreeNode 11 72 16 [1,7,0,12,6,4,9,11,3,2] [15] [] t227427 = true := by
  decide +kernel
def t223818 : CertTree := (.conflictDup 3 5 7 10)
theorem t223818_ok : checkTreeNode 11 72 15 [1,8,13,12,7,4,6,14,3,2] [] [] t223818 = true := by
  decide +kernel
def t223817 : CertTree := (.branch false t227437 [(7,t227438)])
theorem t223817_ok : checkTreeNode 11 72 15 [1,8,13,12,7,4,6,0,3,2] [14] [] t223817 = true := by
  dsimp only [t223817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227437_ok,t227438_ok]
  decide +kernel
def t223816 : CertTree := (.conflictDup 2 4 5 9)
theorem t223816_ok : checkTreeNode 11 72 15 [1,8,12,14,7,4,6,13,3,2] [] [] t223816 = true := by
  decide +kernel
def t223815 : CertTree := (.dual 5 [(1,p 0x1a2906)] [])
theorem t223815_ok : checkTreeNode 11 72 15 [1,8,12,0,7,4,6,13,3,2] [14] [] t223815 = true := by
  decide +kernel
def t223814 : CertTree := (.conflictDup 4 6 7 9)
theorem t223814_ok : checkTreeNode 11 72 15 [1,8,7,11,13,4,6,14,3,2] [12] [] t223814 = true := by
  decide +kernel
def t223813 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223813_ok : checkTreeNode 11 72 15 [1,8,7,11,13,4,6,0,3,2] [14,12] [] t223813 = true := by
  decide +kernel
def t223812 : CertTree := (.conflictDup 2 4 7 10)
theorem t223812_ok : checkTreeNode 11 72 15 [1,8,7,12,13,4,6,14,3,2] [11] [] t223812 = true := by
  decide +kernel
def t223811 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223811_ok : checkTreeNode 11 72 15 [1,8,7,12,13,4,6,0,3,2] [14,11] [] t223811 = true := by
  decide +kernel
def t223810 : CertTree := (.conflictDup 1 3 6 9)
theorem t223810_ok : checkTreeNode 11 72 15 [1,7,14,11,9,4,6,12,3,2] [] [] t223810 = true := by
  decide +kernel
def t223809 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223809_ok : checkTreeNode 11 72 15 [1,7,0,11,9,4,6,12,3,2] [14] [] t223809 = true := by
  decide +kernel
def t223808 : CertTree := (.conflictDup 0 3 7 10)
theorem t223808_ok : checkTreeNode 11 72 15 [1,7,11,9,12,4,6,14,3,2] [13] [] t223808 = true := by
  decide +kernel
def t223807 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223807_ok : checkTreeNode 11 72 15 [1,7,11,9,12,4,6,0,3,2] [14,13] [] t223807 = true := by
  decide +kernel
def t223806 : CertTree := (.conflictDup 0 3 7 10)
theorem t223806_ok : checkTreeNode 11 72 15 [1,7,11,9,13,4,6,14,3,2] [12] [] t223806 = true := by
  decide +kernel
def t223805 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223805_ok : checkTreeNode 11 72 15 [1,7,11,9,13,4,6,0,3,2] [14,12] [] t223805 = true := by
  decide +kernel
def t223804 : CertTree := (.conflictDup 0 3 7 9)
theorem t223804_ok : checkTreeNode 11 72 15 [1,7,9,13,11,4,6,14,3,2] [12] [] t223804 = true := by
  decide +kernel
def t223803 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223803_ok : checkTreeNode 11 72 15 [1,7,9,13,11,4,6,0,3,2] [14,12] [] t223803 = true := by
  decide +kernel
def t223802 : CertTree := (.conflictDup 3 5 7 10)
theorem t223802_ok : checkTreeNode 11 72 15 [1,8,12,13,6,4,7,14,3,2] [] [] t223802 = true := by
  decide +kernel
def t223801 : CertTree := (.branch false t227435 [(7,t227436)])
theorem t223801_ok : checkTreeNode 11 72 15 [1,8,12,13,6,4,7,0,3,2] [14] [] t223801 = true := by
  dsimp only [t223801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227435_ok,t227436_ok]
  decide +kernel
def t223800 : CertTree := (.branch false t227433 [(6,t227434)])
theorem t223800_ok : checkTreeNode 11 72 15 [1,8,12,7,6,4,0,11,3,2] [] [] t223800 = true := by
  dsimp only [t223800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227433_ok,t227434_ok]
  decide +kernel
def t223799 : CertTree := (.conflictDup 1 3 7 10)
theorem t223799_ok : checkTreeNode 11 72 15 [1,8,11,7,6,4,12,14,3,2] [] [] t223799 = true := by
  decide +kernel
def t223798 : CertTree := (.branch false t227431 [(7,t227432)])
theorem t223798_ok : checkTreeNode 11 72 15 [1,8,11,7,6,4,12,0,3,2] [14] [] t223798 = true := by
  dsimp only [t223798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227431_ok,t227432_ok]
  decide +kernel
def t223797 : CertTree := (.branch false t227429 [(3,t227430)])
theorem t223797_ok : checkTreeNode 11 72 15 [1,7,11,0,6,4,13,9,3,2] [] [] t223797 = true := by
  dsimp only [t223797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227429_ok,t227430_ok]
  decide +kernel
def t223796 : CertTree := (.branch false t227427 [(2,t227428)])
theorem t223796_ok : checkTreeNode 11 72 15 [1,7,0,12,6,4,9,11,3,2] [] [] t223796 = true := by
  dsimp only [t223796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227427_ok,t227428_ok]
  decide +kernel
def t223795 : CertTree := (.conflictDup 3 5 7 10)
theorem t223795_ok : checkTreeNode 11 72 15 [1,7,9,13,6,4,11,14,3,2] [12] [] t223795 = true := by
  decide +kernel
def t223794 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223794_ok : checkTreeNode 11 72 15 [1,7,9,13,6,4,11,0,3,2] [14,12] [] t223794 = true := by
  decide +kernel
def t215209 : CertTree := (.conflictDup 3 5 6 8)
theorem t215209_ok : checkTreeNode 11 72 14 [1,8,0,12,7,4,6,13,3,2] [] [] t215209 = true := by
  decide +kernel
def t215208 : CertTree := (.branch false t223817 [(7,t223818)])
theorem t215208_ok : checkTreeNode 11 72 14 [1,8,13,12,7,4,6,0,3,2] [] [] t215208 = true := by
  dsimp only [t215208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223817_ok,t223818_ok]
  decide +kernel
def t215207 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t215207_ok : checkTreeNode 11 72 14 [1,8,0,12,7,4,6,0,3,2] [13] [] t215207 = true := by
  decide +kernel
def t215206 : CertTree := (.branch false t223815 [(3,t223816)])
theorem t215206_ok : checkTreeNode 11 72 14 [1,8,12,0,7,4,6,13,3,2] [] [] t215206 = true := by
  dsimp only [t215206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223815_ok,t223816_ok]
  decide +kernel
def t215205 : CertTree := (.conflictDup 1 3 3 5)
theorem t215205_ok : checkTreeNode 11 72 14 [1,8,12,13,7,4,6,0,3,2] [] [] t215205 = true := by
  decide +kernel
def t215204 : CertTree := (.dual 8 [(1,p 0x2a520e25061a2106),(4,p 0x2108)] [])
theorem t215204_ok : checkTreeNode 11 72 14 [1,8,12,0,7,4,6,0,3,2] [13] [] t215204 = true := by
  decide +kernel
def t215203 : CertTree := (.conflictDup 3 5 7 10)
theorem t215203_ok : checkTreeNode 11 72 14 [1,8,0,7,11,4,6,13,3,2] [12] [] t215203 = true := by
  decide +kernel
def t215202 : CertTree := (.conflictDup 1 3 4 7)
theorem t215202_ok : checkTreeNode 11 72 14 [1,8,13,7,11,4,6,0,3,2] [12] [] t215202 = true := by
  decide +kernel
def t215201 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215201_ok : checkTreeNode 11 72 14 [1,8,0,7,11,4,6,0,3,2] [13,12] [] t215201 = true := by
  decide +kernel
def t215200 : CertTree := (.conflictDup 2 4 7 10)
theorem t215200_ok : checkTreeNode 11 72 14 [1,8,11,7,0,4,6,13,3,2] [12] [] t215200 = true := by
  decide +kernel
def t215199 : CertTree := (.conflictDup 0 3 3 5)
theorem t215199_ok : checkTreeNode 11 72 14 [1,8,11,7,13,4,6,0,3,2] [12] [] t215199 = true := by
  decide +kernel
def t215198 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215198_ok : checkTreeNode 11 72 14 [1,8,11,7,0,4,6,0,3,2] [13,12] [] t215198 = true := by
  decide +kernel
def t215197 : CertTree := (.conflictDup 2 4 7 10)
theorem t215197_ok : checkTreeNode 11 72 14 [1,8,7,11,0,4,6,13,3,2] [12] [] t215197 = true := by
  decide +kernel
def t215196 : CertTree := (.branch false t223813 [(7,t223814)])
theorem t215196_ok : checkTreeNode 11 72 14 [1,8,7,11,13,4,6,0,3,2] [12] [] t215196 = true := by
  dsimp only [t215196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223813_ok,t223814_ok]
  decide +kernel
def t215195 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215195_ok : checkTreeNode 11 72 14 [1,8,7,11,0,4,6,0,3,2] [13,12] [] t215195 = true := by
  decide +kernel
def t215194 : CertTree := (.conflictDup 0 3 7 9)
theorem t215194_ok : checkTreeNode 11 72 14 [1,8,7,12,0,4,6,13,3,2] [11] [] t215194 = true := by
  decide +kernel
def t215193 : CertTree := (.branch false t223811 [(7,t223812)])
theorem t215193_ok : checkTreeNode 11 72 14 [1,8,7,12,13,4,6,0,3,2] [11] [] t215193 = true := by
  dsimp only [t215193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223811_ok,t223812_ok]
  decide +kernel
def t215192 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215192_ok : checkTreeNode 11 72 14 [1,8,7,12,0,4,6,0,3,2] [13,11] [] t215192 = true := by
  decide +kernel
def t215191 : CertTree := (.branch false t223809 [(2,t223810)])
theorem t215191_ok : checkTreeNode 11 72 14 [1,7,0,11,9,4,6,12,3,2] [] [] t215191 = true := by
  dsimp only [t215191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223809_ok,t223810_ok]
  decide +kernel
def t215190 : CertTree := (.conflictDup 3 6 6 10)
theorem t215190_ok : checkTreeNode 11 72 14 [1,7,0,9,11,4,6,13,3,2] [12] [] t215190 = true := by
  decide +kernel
def t215189 : CertTree := (.conflictDup 0 3 4 7)
theorem t215189_ok : checkTreeNode 11 72 14 [1,7,13,9,11,4,6,0,3,2] [12] [] t215189 = true := by
  decide +kernel
def t215188 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215188_ok : checkTreeNode 11 72 14 [1,7,0,9,11,4,6,0,3,2] [13,12] [] t215188 = true := by
  decide +kernel
def t215187 : CertTree := (.conflictDup 1 3 7 10)
theorem t215187_ok : checkTreeNode 11 72 14 [1,7,11,9,12,4,6,13,3,2] [] [] t215187 = true := by
  decide +kernel
def t215186 : CertTree := (.branch false t223807 [(7,t223808)])
theorem t215186_ok : checkTreeNode 11 72 14 [1,7,11,9,12,4,6,0,3,2] [13] [] t215186 = true := by
  dsimp only [t215186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223807_ok,t223808_ok]
  decide +kernel
def t215185 : CertTree := (.conflictDup 1 3 7 10)
theorem t215185_ok : checkTreeNode 11 72 14 [1,7,11,9,0,4,6,13,3,2] [12] [] t215185 = true := by
  decide +kernel
def t215184 : CertTree := (.branch false t223805 [(7,t223806)])
theorem t215184_ok : checkTreeNode 11 72 14 [1,7,11,9,13,4,6,0,3,2] [12] [] t215184 = true := by
  dsimp only [t215184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223805_ok,t223806_ok]
  decide +kernel
def t215183 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215183_ok : checkTreeNode 11 72 14 [1,7,11,9,0,4,6,0,3,2] [13,12] [] t215183 = true := by
  decide +kernel
def t215182 : CertTree := (.conflictDup 1 3 7 9)
theorem t215182_ok : checkTreeNode 11 72 14 [1,7,9,0,11,4,6,13,3,2] [12] [] t215182 = true := by
  decide +kernel
def t215181 : CertTree := (.branch false t223803 [(7,t223804)])
theorem t215181_ok : checkTreeNode 11 72 14 [1,7,9,13,11,4,6,0,3,2] [12] [] t215181 = true := by
  dsimp only [t215181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223803_ok,t223804_ok]
  decide +kernel
def t215180 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t215180_ok : checkTreeNode 11 72 14 [1,7,9,0,11,4,6,0,3,2] [13,12] [] t215180 = true := by
  decide +kernel
def t215179 : CertTree := (.conflictDup 1 3 7 9)
theorem t215179_ok : checkTreeNode 11 72 14 [1,7,9,11,0,4,6,13,3,2] [12] [] t215179 = true := by
  decide +kernel
def t215178 : CertTree := (.conflictDup 0 3 4 6)
theorem t215178_ok : checkTreeNode 11 72 14 [1,7,9,11,13,4,6,0,3,2] [12] [] t215178 = true := by
  decide +kernel
def t215177 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215177_ok : checkTreeNode 11 72 14 [1,7,9,11,0,4,6,0,3,2] [13,12] [] t215177 = true := by
  decide +kernel
def t215176 : CertTree := (.conflictDup 3 5 7 10)
theorem t215176_ok : checkTreeNode 11 72 14 [1,8,0,12,6,4,7,13,3,2] [] [] t215176 = true := by
  decide +kernel
def t215175 : CertTree := (.conflictDup 0 3 3 6)
theorem t215175_ok : checkTreeNode 11 72 14 [1,8,13,12,6,4,7,0,3,2] [] [] t215175 = true := by
  decide +kernel
def t215174 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t215174_ok : checkTreeNode 11 72 14 [1,8,0,12,6,4,7,0,3,2] [13] [] t215174 = true := by
  decide +kernel
def t215173 : CertTree := (.conflictDup 1 3 6 8)
theorem t215173_ok : checkTreeNode 11 72 14 [1,8,12,0,6,4,7,13,3,2] [] [] t215173 = true := by
  decide +kernel
def t215172 : CertTree := (.branch false t223801 [(7,t223802)])
theorem t215172_ok : checkTreeNode 11 72 14 [1,8,12,13,6,4,7,0,3,2] [] [] t215172 = true := by
  dsimp only [t215172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223801_ok,t223802_ok]
  decide +kernel
def t215171 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t215171_ok : checkTreeNode 11 72 14 [1,8,12,0,6,4,7,0,3,2] [13] [] t215171 = true := by
  decide +kernel
def t215170 : CertTree := (.advance 7 9 t223800)
theorem t215170_ok : checkTreeNode 11 72 14 [1,8,12,7,6,4,0,11,3,2] [] [] t215170 = true := by
  dsimp only [t215170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223800_ok]
  decide +kernel
def t215169 : CertTree := (.branch false t223798 [(7,t223799)])
theorem t215169_ok : checkTreeNode 11 72 14 [1,8,11,7,6,4,12,0,3,2] [] [] t215169 = true := by
  dsimp only [t215169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223798_ok,t223799_ok]
  decide +kernel
def t215168 : CertTree := (.conflictDup 3 5 5 7)
theorem t215168_ok : checkTreeNode 11 72 14 [1,7,0,11,6,4,13,9,3,2] [] [] t215168 = true := by
  decide +kernel
def t215167 : CertTree := (.conflictDup 0 3 3 6)
theorem t215167_ok : checkTreeNode 11 72 14 [1,7,13,11,6,4,0,9,3,2] [] [] t215167 = true := by
  decide +kernel
def t215166 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t215166_ok : checkTreeNode 11 72 14 [1,7,0,11,6,4,0,9,3,2] [13] [] t215166 = true := by
  decide +kernel
def t215165 : CertTree := (.advance 7 10 t223797)
theorem t215165_ok : checkTreeNode 11 72 14 [1,7,11,0,6,4,13,9,3,2] [] [] t215165 = true := by
  dsimp only [t215165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223797_ok]
  decide +kernel
def t215164 : CertTree := (.conflictDup 0 3 3 5)
theorem t215164_ok : checkTreeNode 11 72 14 [1,7,11,13,6,4,0,9,3,2] [] [] t215164 = true := by
  decide +kernel
def t215163 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t215163_ok : checkTreeNode 11 72 14 [1,7,11,0,6,4,0,9,3,2] [13] [] t215163 = true := by
  decide +kernel
def t215162 : CertTree := (.advance 7 9 t223796)
theorem t215162_ok : checkTreeNode 11 72 14 [1,7,0,12,6,4,9,11,3,2] [] [] t215162 = true := by
  dsimp only [t215162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223796_ok]
  decide +kernel
def t215161 : CertTree := (.conflictDup 5 7 7 9)
theorem t215161_ok : checkTreeNode 11 72 14 [1,7,0,9,6,4,12,13,3,2] [11] [] t215161 = true := by
  decide +kernel
def t215160 : CertTree := (.conflictDup 2 4 4 7)
theorem t215160_ok : checkTreeNode 11 72 14 [1,7,13,9,6,4,12,0,3,2] [11] [] t215160 = true := by
  decide +kernel
def t215159 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215159_ok : checkTreeNode 11 72 14 [1,7,0,9,6,4,12,0,3,2] [13,11] [] t215159 = true := by
  decide +kernel
def t215158 : CertTree := (.conflictDup 1 3 7 9)
theorem t215158_ok : checkTreeNode 11 72 14 [1,7,9,0,6,4,11,13,3,2] [12] [] t215158 = true := by
  decide +kernel
def t215157 : CertTree := (.branch false t223794 [(7,t223795)])
theorem t215157_ok : checkTreeNode 11 72 14 [1,7,9,13,6,4,11,0,3,2] [12] [] t215157 = true := by
  dsimp only [t215157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223794_ok,t223795_ok]
  decide +kernel
def t215156 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t215156_ok : checkTreeNode 11 72 14 [1,7,9,0,6,4,11,0,3,2] [13,12] [] t215156 = true := by
  decide +kernel
def t197452 : CertTree := (.conflictDup 4 7 7 10)
theorem t197452_ok : checkTreeNode 11 72 13 [1,8,0,0,7,4,6,12,3,2] [] [] t197452 = true := by
  decide +kernel
def t197451 : CertTree := (.branch false t215207 [(2,t215208),(7,t215209)])
theorem t197451_ok : checkTreeNode 11 72 13 [1,8,0,12,7,4,6,0,3,2] [] [] t197451 = true := by
  dsimp only [t197451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215207_ok,t215208_ok,t215209_ok]
  decide +kernel
def t197450 : CertTree := (.branch false t215204 [(3,t215205),(7,t215206)])
theorem t197450_ok : checkTreeNode 11 72 13 [1,8,12,0,7,4,6,0,3,2] [] [] t197450 = true := by
  dsimp only [t197450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215204_ok,t215205_ok,t215206_ok]
  decide +kernel
def t197449 : CertTree := (.dual 2 [(1,p 0x25081218c6)] [])
theorem t197449_ok : checkTreeNode 11 72 13 [1,8,0,0,7,4,6,0,3,2] [12] [] t197449 = true := by
  decide +kernel
def t197448 : CertTree := (.conflictDup 4 6 7 10)
theorem t197448_ok : checkTreeNode 11 72 13 [1,8,0,7,12,4,6,11,3,2] [] [] t197448 = true := by
  decide +kernel
def t197447 : CertTree := (.conflictDup 1 3 6 9)
theorem t197447_ok : checkTreeNode 11 72 13 [1,8,12,7,0,4,6,11,3,2] [] [] t197447 = true := by
  decide +kernel
def t197446 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t197446_ok : checkTreeNode 11 72 13 [1,8,0,7,0,4,6,11,3,2] [12] [] t197446 = true := by
  decide +kernel
def t197445 : CertTree := (.conflictDup 4 6 7 9)
theorem t197445_ok : checkTreeNode 11 72 13 [1,8,0,7,11,4,6,12,3,2] [] [] t197445 = true := by
  decide +kernel
def t197444 : CertTree := (.conflictDup 0 3 4 7)
theorem t197444_ok : checkTreeNode 11 72 13 [1,8,12,7,11,4,6,0,3,2] [] [] t197444 = true := by
  decide +kernel
def t197443 : CertTree := (.branch false t215201 [(2,t215202),(7,t215203)])
theorem t197443_ok : checkTreeNode 11 72 13 [1,8,0,7,11,4,6,0,3,2] [12] [] t197443 = true := by
  dsimp only [t197443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215201_ok,t215202_ok,t215203_ok]
  decide +kernel
def t197442 : CertTree := (.conflictDup 2 4 6 8)
theorem t197442_ok : checkTreeNode 11 72 13 [1,8,11,7,0,4,6,12,3,2] [] [] t197442 = true := by
  decide +kernel
def t197441 : CertTree := (.conflictDup 1 3 3 5)
theorem t197441_ok : checkTreeNode 11 72 13 [1,8,11,7,12,4,6,0,3,2] [] [] t197441 = true := by
  decide +kernel
def t197440 : CertTree := (.branch false t215198 [(4,t215199),(7,t215200)])
theorem t197440_ok : checkTreeNode 11 72 13 [1,8,11,7,0,4,6,0,3,2] [12] [] t197440 = true := by
  dsimp only [t197440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215198_ok,t215199_ok,t215200_ok]
  decide +kernel
def t197439 : CertTree := (.conflictDup 1 3 7 9)
theorem t197439_ok : checkTreeNode 11 72 13 [1,8,7,11,0,4,6,12,3,2] [] [] t197439 = true := by
  decide +kernel
def t197438 : CertTree := (.conflictDup 0 3 4 6)
theorem t197438_ok : checkTreeNode 11 72 13 [1,8,7,11,12,4,6,0,3,2] [] [] t197438 = true := by
  decide +kernel
def t197437 : CertTree := (.branch false t215195 [(4,t215196),(7,t215197)])
theorem t197437_ok : checkTreeNode 11 72 13 [1,8,7,11,0,4,6,0,3,2] [12] [] t197437 = true := by
  dsimp only [t197437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215195_ok,t215196_ok,t215197_ok]
  decide +kernel
def t197436 : CertTree := (.conflictDup 1 3 7 9)
theorem t197436_ok : checkTreeNode 11 72 13 [1,8,7,0,0,4,6,12,3,2] [11] [] t197436 = true := by
  decide +kernel
def t197435 : CertTree := (.conflictDup 0 3 4 6)
theorem t197435_ok : checkTreeNode 11 72 13 [1,8,7,0,12,4,6,0,3,2] [11] [] t197435 = true := by
  decide +kernel
def t197434 : CertTree := (.branch false t215192 [(4,t215193),(7,t215194)])
theorem t197434_ok : checkTreeNode 11 72 13 [1,8,7,12,0,4,6,0,3,2] [11] [] t197434 = true := by
  dsimp only [t197434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215192_ok,t215193_ok,t215194_ok]
  decide +kernel
def t197433 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t197433_ok : checkTreeNode 11 72 13 [1,8,7,0,0,4,6,0,3,2] [12,11] [] t197433 = true := by
  decide +kernel
def t197432 : CertTree := (.conflictDup 3 5 5 8)
theorem t197432_ok : checkTreeNode 11 72 13 [1,7,0,12,9,4,6,11,3,2] [] [] t197432 = true := by
  decide +kernel
def t197431 : CertTree := (.conflictDup 0 3 6 9)
theorem t197431_ok : checkTreeNode 11 72 13 [1,7,12,0,9,4,6,11,3,2] [] [] t197431 = true := by
  decide +kernel
def t197430 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t197430_ok : checkTreeNode 11 72 13 [1,7,0,0,9,4,6,11,3,2] [12] [] t197430 = true := by
  decide +kernel
def t197429 : CertTree := (.advance 4 6 t215191)
theorem t197429_ok : checkTreeNode 11 72 13 [1,7,0,11,9,4,6,12,3,2] [] [] t197429 = true := by
  dsimp only [t197429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215191_ok]
  decide +kernel
def t197428 : CertTree := (.conflictDup 1 3 4 7)
theorem t197428_ok : checkTreeNode 11 72 13 [1,7,12,11,9,4,6,0,3,2] [] [] t197428 = true := by
  decide +kernel
def t197427 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t197427_ok : checkTreeNode 11 72 13 [1,7,0,11,9,4,6,0,3,2] [12] [] t197427 = true := by
  decide +kernel
def t197426 : CertTree := (.conflictDup 4 6 7 10)
theorem t197426_ok : checkTreeNode 11 72 13 [1,7,0,9,12,4,6,11,3,2] [] [] t197426 = true := by
  decide +kernel
def t197425 : CertTree := (.conflictDup 0 3 6 9)
theorem t197425_ok : checkTreeNode 11 72 13 [1,7,12,9,0,4,6,11,3,2] [] [] t197425 = true := by
  decide +kernel
def t197424 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t197424_ok : checkTreeNode 11 72 13 [1,7,0,9,0,4,6,11,3,2] [12] [] t197424 = true := by
  decide +kernel
def t197423 : CertTree := (.conflictDup 4 6 7 9)
theorem t197423_ok : checkTreeNode 11 72 13 [1,7,0,9,11,4,6,12,3,2] [] [] t197423 = true := by
  decide +kernel
def t197422 : CertTree := (.conflictDup 2 4 4 7)
theorem t197422_ok : checkTreeNode 11 72 13 [1,7,12,9,11,4,6,0,3,2] [] [] t197422 = true := by
  decide +kernel
def t197421 : CertTree := (.branch false t215188 [(2,t215189),(7,t215190)])
theorem t197421_ok : checkTreeNode 11 72 13 [1,7,0,9,11,4,6,0,3,2] [12] [] t197421 = true := by
  dsimp only [t197421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215188_ok,t215189_ok,t215190_ok]
  decide +kernel
def t197420 : CertTree := (.conflictDup 1 3 6 8)
theorem t197420_ok : checkTreeNode 11 72 13 [1,7,11,9,0,4,6,12,3,2] [] [] t197420 = true := by
  decide +kernel
def t197419 : CertTree := (.branch false t215186 [(7,t215187)])
theorem t197419_ok : checkTreeNode 11 72 13 [1,7,11,9,12,4,6,0,3,2] [] [] t197419 = true := by
  dsimp only [t197419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215186_ok,t215187_ok]
  decide +kernel
def t197418 : CertTree := (.branch false t215183 [(4,t215184),(7,t215185)])
theorem t197418_ok : checkTreeNode 11 72 13 [1,7,11,9,0,4,6,0,3,2] [12] [] t197418 = true := by
  dsimp only [t197418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215183_ok,t215184_ok,t215185_ok]
  decide +kernel
def t197417 : CertTree := (.conflictDup 0 3 7 10)
theorem t197417_ok : checkTreeNode 11 72 13 [1,7,9,0,11,4,6,12,3,2] [] [] t197417 = true := by
  decide +kernel
def t197416 : CertTree := (.conflictDup 2 4 4 7)
theorem t197416_ok : checkTreeNode 11 72 13 [1,7,9,12,11,4,6,0,3,2] [] [] t197416 = true := by
  decide +kernel
def t197415 : CertTree := (.branch false t215180 [(3,t215181),(7,t215182)])
theorem t197415_ok : checkTreeNode 11 72 13 [1,7,9,0,11,4,6,0,3,2] [12] [] t197415 = true := by
  dsimp only [t197415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215180_ok,t215181_ok,t215182_ok]
  decide +kernel
def t197414 : CertTree := (.conflictDup 0 3 7 10)
theorem t197414_ok : checkTreeNode 11 72 13 [1,7,9,11,0,4,6,12,3,2] [] [] t197414 = true := by
  decide +kernel
def t197413 : CertTree := (.conflictDup 1 3 4 6)
theorem t197413_ok : checkTreeNode 11 72 13 [1,7,9,11,12,4,6,0,3,2] [] [] t197413 = true := by
  decide +kernel
def t197412 : CertTree := (.branch false t215177 [(4,t215178),(7,t215179)])
theorem t197412_ok : checkTreeNode 11 72 13 [1,7,9,11,0,4,6,0,3,2] [12] [] t197412 = true := by
  dsimp only [t197412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215177_ok,t215178_ok,t215179_ok]
  decide +kernel
def t197411 : CertTree := (.conflictDup 4 7 7 10)
theorem t197411_ok : checkTreeNode 11 72 13 [1,8,0,0,6,4,7,12,3,2] [] [] t197411 = true := by
  decide +kernel
def t197410 : CertTree := (.branch false t215174 [(2,t215175),(7,t215176)])
theorem t197410_ok : checkTreeNode 11 72 13 [1,8,0,12,6,4,7,0,3,2] [] [] t197410 = true := by
  dsimp only [t197410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215174_ok,t215175_ok,t215176_ok]
  decide +kernel
def t197409 : CertTree := (.branch false t215171 [(3,t215172),(7,t215173)])
theorem t197409_ok : checkTreeNode 11 72 13 [1,8,12,0,6,4,7,0,3,2] [] [] t197409 = true := by
  dsimp only [t197409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215171_ok,t215172_ok,t215173_ok]
  decide +kernel
def t197408 : CertTree := (.dual 2 [(1,p 0x25081218c6)] [])
theorem t197408_ok : checkTreeNode 11 72 13 [1,8,0,0,6,4,7,0,3,2] [12] [] t197408 = true := by
  decide +kernel
def t197407 : CertTree := (.conflictDup 5 7 7 10)
theorem t197407_ok : checkTreeNode 11 72 13 [1,8,0,7,6,4,12,11,3,2] [] [] t197407 = true := by
  decide +kernel
def t197406 : CertTree := (.advance 3 5 t215170)
theorem t197406_ok : checkTreeNode 11 72 13 [1,8,12,7,6,4,0,11,3,2] [] [] t197406 = true := by
  dsimp only [t197406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215170_ok]
  decide +kernel
def t197405 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t197405_ok : checkTreeNode 11 72 13 [1,8,0,7,6,4,0,11,3,2] [12] [] t197405 = true := by
  decide +kernel
def t197404 : CertTree := (.conflictDup 3 6 7 10)
theorem t197404_ok : checkTreeNode 11 72 13 [1,8,0,7,6,4,11,12,3,2] [] [] t197404 = true := by
  decide +kernel
def t197403 : CertTree := (.conflictDup 0 3 4 7)
theorem t197403_ok : checkTreeNode 11 72 13 [1,8,12,7,6,4,11,0,3,2] [] [] t197403 = true := by
  decide +kernel
def t197402 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t197402_ok : checkTreeNode 11 72 13 [1,8,0,7,6,4,11,0,3,2] [12] [] t197402 = true := by
  decide +kernel
def t197401 : CertTree := (.conflictDup 3 6 7 10)
theorem t197401_ok : checkTreeNode 11 72 13 [1,8,11,7,6,4,0,12,3,2] [] [] t197401 = true := by
  decide +kernel
def t197400 : CertTree := (.advance 3 5 t215169)
theorem t197400_ok : checkTreeNode 11 72 13 [1,8,11,7,6,4,12,0,3,2] [] [] t197400 = true := by
  dsimp only [t197400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215169_ok]
  decide +kernel
def t197399 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t197399_ok : checkTreeNode 11 72 13 [1,8,11,7,6,4,0,0,3,2] [12] [] t197399 = true := by
  decide +kernel
def t197398 : CertTree := (.conflictDup 2 4 5 7)
theorem t197398_ok : checkTreeNode 11 72 13 [1,0,7,9,6,4,12,8,3,2] [] [] t197398 = true := by
  decide +kernel
def t197397 : CertTree := (.conflictDup 0 2 7 10)
theorem t197397_ok : checkTreeNode 11 72 13 [1,12,7,9,6,4,0,8,3,2] [] [] t197397 = true := by
  decide +kernel
def t197396 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t197396_ok : checkTreeNode 11 72 13 [1,0,7,9,6,4,0,8,3,2] [12] [] t197396 = true := by
  decide +kernel
def t197395 : CertTree := (.conflictDup 3 5 7 10)
theorem t197395_ok : checkTreeNode 11 72 13 [1,8,7,11,6,4,0,12,3,2] [] [] t197395 = true := by
  decide +kernel
def t197394 : CertTree := (.conflictDup 0 3 5 7)
theorem t197394_ok : checkTreeNode 11 72 13 [1,8,7,11,6,4,12,0,3,2] [] [] t197394 = true := by
  decide +kernel
def t197393 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t197393_ok : checkTreeNode 11 72 13 [1,8,7,11,6,4,0,0,3,2] [12] [] t197393 = true := by
  decide +kernel
def t197392 : CertTree := (.branch false t215166 [(2,t215167),(6,t215168)])
theorem t197392_ok : checkTreeNode 11 72 13 [1,7,0,11,6,4,0,9,3,2] [] [] t197392 = true := by
  dsimp only [t197392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215166_ok,t215167_ok,t215168_ok]
  decide +kernel
def t197391 : CertTree := (.branch false t215163 [(3,t215164),(6,t215165)])
theorem t197391_ok : checkTreeNode 11 72 13 [1,7,11,0,6,4,0,9,3,2] [] [] t197391 = true := by
  dsimp only [t197391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215163_ok,t215164_ok,t215165_ok]
  decide +kernel
def t197390 : CertTree := (.advance 5 7 t215162)
theorem t197390_ok : checkTreeNode 11 72 13 [1,7,0,12,6,4,9,11,3,2] [] [] t197390 = true := by
  dsimp only [t197390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215162_ok]
  decide +kernel
def t197389 : CertTree := (.conflictDup 0 3 6 8)
theorem t197389_ok : checkTreeNode 11 72 13 [1,7,12,0,6,4,9,11,3,2] [] [] t197389 = true := by
  decide +kernel
def t197388 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t197388_ok : checkTreeNode 11 72 13 [1,7,0,0,6,4,9,11,3,2] [12] [] t197388 = true := by
  decide +kernel
def t197387 : CertTree := (.conflictDup 3 5 7 10)
theorem t197387_ok : checkTreeNode 11 72 13 [1,7,0,11,6,4,9,12,3,2] [] [] t197387 = true := by
  decide +kernel
def t197386 : CertTree := (.conflictDup 1 3 4 7)
theorem t197386_ok : checkTreeNode 11 72 13 [1,7,12,11,6,4,9,0,3,2] [] [] t197386 = true := by
  decide +kernel
def t197385 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t197385_ok : checkTreeNode 11 72 13 [1,7,0,11,6,4,9,0,3,2] [12] [] t197385 = true := by
  decide +kernel
def t197384 : CertTree := (.conflictDup 5 7 7 10)
theorem t197384_ok : checkTreeNode 11 72 13 [1,7,0,9,6,4,12,11,3,2] [] [] t197384 = true := by
  decide +kernel
def t197383 : CertTree := (.conflictDup 1 3 3 6)
theorem t197383_ok : checkTreeNode 11 72 13 [1,7,12,9,6,4,0,11,3,2] [] [] t197383 = true := by
  decide +kernel
def t197382 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t197382_ok : checkTreeNode 11 72 13 [1,7,0,9,6,4,0,11,3,2] [12] [] t197382 = true := by
  decide +kernel
def t197381 : CertTree := (.conflictDup 3 5 7 9)
theorem t197381_ok : checkTreeNode 11 72 13 [1,7,0,9,6,4,0,12,3,2] [11] [] t197381 = true := by
  decide +kernel
def t197380 : CertTree := (.branch false t215159 [(2,t215160),(7,t215161)])
theorem t197380_ok : checkTreeNode 11 72 13 [1,7,0,9,6,4,12,0,3,2] [11] [] t197380 = true := by
  dsimp only [t197380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215159_ok,t215160_ok,t215161_ok]
  decide +kernel
def t197379 : CertTree := (.conflictDup 1 3 3 6)
theorem t197379_ok : checkTreeNode 11 72 13 [1,7,12,9,6,4,0,0,3,2] [11] [] t197379 = true := by
  decide +kernel
def t197378 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t197378_ok : checkTreeNode 11 72 13 [1,7,0,9,6,4,0,0,3,2] [12,11] [] t197378 = true := by
  decide +kernel
def t197377 : CertTree := (.conflictDup 0 3 7 10)
theorem t197377_ok : checkTreeNode 11 72 13 [1,7,9,0,6,4,11,12,3,2] [] [] t197377 = true := by
  decide +kernel
def t197376 : CertTree := (.conflictDup 2 4 4 7)
theorem t197376_ok : checkTreeNode 11 72 13 [1,7,9,12,6,4,11,0,3,2] [] [] t197376 = true := by
  decide +kernel
def t197375 : CertTree := (.branch false t215156 [(3,t215157),(7,t215158)])
theorem t197375_ok : checkTreeNode 11 72 13 [1,7,9,0,6,4,11,0,3,2] [12] [] t197375 = true := by
  dsimp only [t197375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215156_ok,t215157_ok,t215158_ok]
  decide +kernel
def t169193 : CertTree := (.branch false t197449 [(2,t197450),(3,t197451),(7,t197452)])
theorem t169193_ok : checkTreeNode 11 72 12 [1,8,0,0,7,4,6,0,3,2] [] [] t169193 = true := by
  dsimp only [t169193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197449_ok,t197450_ok,t197451_ok,t197452_ok]
  decide +kernel
def t169192 : CertTree := (.conflictDup 2 4 7 10)
theorem t169192_ok : checkTreeNode 11 72 12 [1,0,9,7,8,4,6,11,3,2] [] [] t169192 = true := by
  decide +kernel
def t169191 : CertTree := (.conflictDup 0 2 4 6)
theorem t169191_ok : checkTreeNode 11 72 12 [1,11,9,7,8,4,6,0,3,2] [] [] t169191 = true := by
  decide +kernel
def t169190 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t169190_ok : checkTreeNode 11 72 12 [1,0,9,7,8,4,6,0,3,2] [11] [] t169190 = true := by
  decide +kernel
def t169189 : CertTree := (.conflictDup 3 5 7 10)
theorem t169189_ok : checkTreeNode 11 72 12 [1,0,8,7,9,4,6,11,3,2] [] [] t169189 = true := by
  decide +kernel
def t169188 : CertTree := (.conflictDup 1 3 4 7)
theorem t169188_ok : checkTreeNode 11 72 12 [1,11,8,7,9,4,6,0,3,2] [] [] t169188 = true := by
  decide +kernel
def t169187 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t169187_ok : checkTreeNode 11 72 12 [1,0,8,7,9,4,6,0,3,2] [11] [] t169187 = true := by
  decide +kernel
def t169186 : CertTree := (.branch false t197446 [(2,t197447),(4,t197448)])
theorem t169186_ok : checkTreeNode 11 72 12 [1,8,0,7,0,4,6,11,3,2] [] [] t169186 = true := by
  dsimp only [t169186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197446_ok,t197447_ok,t197448_ok]
  decide +kernel
def t169185 : CertTree := (.branch false t197443 [(2,t197444),(7,t197445)])
theorem t169185_ok : checkTreeNode 11 72 12 [1,8,0,7,11,4,6,0,3,2] [] [] t169185 = true := by
  dsimp only [t169185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197443_ok,t197444_ok,t197445_ok]
  decide +kernel
def t169184 : CertTree := (.branch false t197440 [(4,t197441),(7,t197442)])
theorem t169184_ok : checkTreeNode 11 72 12 [1,8,11,7,0,4,6,0,3,2] [] [] t169184 = true := by
  dsimp only [t169184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197440_ok,t197441_ok,t197442_ok]
  decide +kernel
def t169183 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t169183_ok : checkTreeNode 11 72 12 [1,8,0,7,0,4,6,0,3,2] [11] [] t169183 = true := by
  decide +kernel
def t169182 : CertTree := (.conflictDup 2 4 7 10)
theorem t169182_ok : checkTreeNode 11 72 12 [1,0,7,9,8,4,6,11,3,2] [] [] t169182 = true := by
  decide +kernel
def t169181 : CertTree := (.conflictDup 1 3 4 7)
theorem t169181_ok : checkTreeNode 11 72 12 [1,11,7,9,8,4,6,0,3,2] [] [] t169181 = true := by
  decide +kernel
def t169180 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t169180_ok : checkTreeNode 11 72 12 [1,0,7,9,8,4,6,0,3,2] [11] [] t169180 = true := by
  decide +kernel
def t169179 : CertTree := (.conflictDup 3 5 6 8)
theorem t169179_ok : checkTreeNode 11 72 12 [1,0,7,8,9,4,6,11,3,2] [] [] t169179 = true := by
  decide +kernel
def t169178 : CertTree := (.conflictDup 0 3 4 7)
theorem t169178_ok : checkTreeNode 11 72 12 [1,11,7,8,9,4,6,0,3,2] [] [] t169178 = true := by
  decide +kernel
def t169177 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t169177_ok : checkTreeNode 11 72 12 [1,0,7,8,9,4,6,0,3,2] [11] [] t169177 = true := by
  decide +kernel
def t169176 : CertTree := (.conflictDup 0 3 7 10)
theorem t169176_ok : checkTreeNode 11 72 12 [1,8,7,0,0,4,6,11,3,2] [] [] t169176 = true := by
  decide +kernel
def t169175 : CertTree := (.conflictDup 1 3 4 6)
theorem t169175_ok : checkTreeNode 11 72 12 [1,8,7,0,11,4,6,0,3,2] [] [] t169175 = true := by
  decide +kernel
def t169174 : CertTree := (.branch false t197437 [(4,t197438),(7,t197439)])
theorem t169174_ok : checkTreeNode 11 72 12 [1,8,7,11,0,4,6,0,3,2] [] [] t169174 = true := by
  dsimp only [t169174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197437_ok,t197438_ok,t197439_ok]
  decide +kernel
def t169173 : CertTree := (.branch false t197433 [(3,t197434),(4,t197435),(7,t197436)])
theorem t169173_ok : checkTreeNode 11 72 12 [1,8,7,0,0,4,6,0,3,2] [11] [] t169173 = true := by
  dsimp only [t169173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197433_ok,t197434_ok,t197435_ok,t197436_ok]
  decide +kernel
def t169172 : CertTree := (.branch false t197430 [(2,t197431),(3,t197432)])
theorem t169172_ok : checkTreeNode 11 72 12 [1,7,0,0,9,4,6,11,3,2] [] [] t169172 = true := by
  dsimp only [t169172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197430_ok,t197431_ok,t197432_ok]
  decide +kernel
def t169171 : CertTree := (.branch false t197427 [(2,t197428),(7,t197429)])
theorem t169171_ok : checkTreeNode 11 72 12 [1,7,0,11,9,4,6,0,3,2] [] [] t169171 = true := by
  dsimp only [t169171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197427_ok,t197428_ok,t197429_ok]
  decide +kernel
def t169170 : CertTree := (.conflictDup 0 3 4 7)
theorem t169170_ok : checkTreeNode 11 72 12 [1,7,11,0,9,4,6,0,3,2] [] [] t169170 = true := by
  decide +kernel
def t169169 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t169169_ok : checkTreeNode 11 72 12 [1,7,0,0,9,4,6,0,3,2] [11] [] t169169 = true := by
  decide +kernel
def t169168 : CertTree := (.branch false t197424 [(2,t197425),(4,t197426)])
theorem t169168_ok : checkTreeNode 11 72 12 [1,7,0,9,0,4,6,11,3,2] [] [] t169168 = true := by
  dsimp only [t169168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197424_ok,t197425_ok,t197426_ok]
  decide +kernel
def t169167 : CertTree := (.branch false t197421 [(2,t197422),(7,t197423)])
theorem t169167_ok : checkTreeNode 11 72 12 [1,7,0,9,11,4,6,0,3,2] [] [] t169167 = true := by
  dsimp only [t169167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197421_ok,t197422_ok,t197423_ok]
  decide +kernel
def t169166 : CertTree := (.branch false t197418 [(4,t197419),(7,t197420)])
theorem t169166_ok : checkTreeNode 11 72 12 [1,7,11,9,0,4,6,0,3,2] [] [] t169166 = true := by
  dsimp only [t169166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197418_ok,t197419_ok,t197420_ok]
  decide +kernel
def t169165 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t169165_ok : checkTreeNode 11 72 12 [1,7,0,9,0,4,6,0,3,2] [11] [] t169165 = true := by
  decide +kernel
def t169164 : CertTree := (.conflictDup 1 3 7 10)
theorem t169164_ok : checkTreeNode 11 72 12 [1,7,9,0,0,4,6,11,3,2] [] [] t169164 = true := by
  decide +kernel
def t169163 : CertTree := (.branch false t197415 [(3,t197416),(7,t197417)])
theorem t169163_ok : checkTreeNode 11 72 12 [1,7,9,0,11,4,6,0,3,2] [] [] t169163 = true := by
  dsimp only [t169163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197415_ok,t197416_ok,t197417_ok]
  decide +kernel
def t169162 : CertTree := (.branch false t197412 [(4,t197413),(7,t197414)])
theorem t169162_ok : checkTreeNode 11 72 12 [1,7,9,11,0,4,6,0,3,2] [] [] t169162 = true := by
  dsimp only [t169162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197412_ok,t197413_ok,t197414_ok]
  decide +kernel
def t169161 : CertTree := (.dual 9 [(1,p 0x2a520e29061e68841842082102),(3,p 0x162108)] [])
theorem t169161_ok : checkTreeNode 11 72 12 [1,7,9,0,0,4,6,0,3,2] [11] [] t169161 = true := by
  decide +kernel
def t169160 : CertTree := (.branch false t197408 [(2,t197409),(3,t197410),(7,t197411)])
theorem t169160_ok : checkTreeNode 11 72 12 [1,8,0,0,6,4,7,0,3,2] [] [] t169160 = true := by
  dsimp only [t169160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197408_ok,t197409_ok,t197410_ok,t197411_ok]
  decide +kernel
def t169159 : CertTree := (.conflictDup 2 4 7 10)
theorem t169159_ok : checkTreeNode 11 72 12 [1,0,9,7,6,4,8,11,3,2] [] [] t169159 = true := by
  decide +kernel
def t169158 : CertTree := (.conflictDup 0 2 5 7)
theorem t169158_ok : checkTreeNode 11 72 12 [1,11,9,7,6,4,8,0,3,2] [] [] t169158 = true := by
  decide +kernel
def t169157 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t169157_ok : checkTreeNode 11 72 12 [1,0,9,7,6,4,8,0,3,2] [11] [] t169157 = true := by
  decide +kernel
def t169156 : CertTree := (.conflictDup 2 6 6 10)
theorem t169156_ok : checkTreeNode 11 72 12 [1,0,8,7,6,4,11,9,3,2] [] [] t169156 = true := by
  decide +kernel
def t169155 : CertTree := (.conflictDup 0 2 7 9)
theorem t169155_ok : checkTreeNode 11 72 12 [1,11,8,7,6,4,0,9,3,2] [] [] t169155 = true := by
  decide +kernel
def t169154 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t169154_ok : checkTreeNode 11 72 12 [1,0,8,7,6,4,0,9,3,2] [11] [] t169154 = true := by
  decide +kernel
def t169153 : CertTree := (.branch false t197405 [(2,t197406),(6,t197407)])
theorem t169153_ok : checkTreeNode 11 72 12 [1,8,0,7,6,4,0,11,3,2] [] [] t169153 = true := by
  dsimp only [t169153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197405_ok,t197406_ok,t197407_ok]
  decide +kernel
def t169152 : CertTree := (.branch false t197402 [(2,t197403),(7,t197404)])
theorem t169152_ok : checkTreeNode 11 72 12 [1,8,0,7,6,4,11,0,3,2] [] [] t169152 = true := by
  dsimp only [t169152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197402_ok,t197403_ok,t197404_ok]
  decide +kernel
def t169151 : CertTree := (.branch false t197399 [(6,t197400),(7,t197401)])
theorem t169151_ok : checkTreeNode 11 72 12 [1,8,11,7,6,4,0,0,3,2] [] [] t169151 = true := by
  dsimp only [t169151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197399_ok,t197400_ok,t197401_ok]
  decide +kernel
def t169150 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x133c739818c6)] [])
theorem t169150_ok : checkTreeNode 11 72 12 [1,8,0,7,6,4,0,0,3,2] [11] [] t169150 = true := by
  decide +kernel
def t169149 : CertTree := (.branch false t197396 [(1,t197397),(6,t197398)])
theorem t169149_ok : checkTreeNode 11 72 12 [1,0,7,9,6,4,0,8,3,2] [] [] t169149 = true := by
  dsimp only [t169149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197396_ok,t197397_ok,t197398_ok]
  decide +kernel
def t169148 : CertTree := (.conflictDup 2 4 7 10)
theorem t169148_ok : checkTreeNode 11 72 12 [1,0,7,9,6,4,8,11,3,2] [] [] t169148 = true := by
  decide +kernel
def t169147 : CertTree := (.conflictDup 0 2 5 7)
theorem t169147_ok : checkTreeNode 11 72 12 [1,11,7,9,6,4,8,0,3,2] [] [] t169147 = true := by
  decide +kernel
def t169146 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t169146_ok : checkTreeNode 11 72 12 [1,0,7,9,6,4,8,0,3,2] [11] [] t169146 = true := by
  decide +kernel
def t169145 : CertTree := (.conflictDup 3 5 7 9)
theorem t169145_ok : checkTreeNode 11 72 12 [1,0,7,8,6,4,9,11,3,2] [] [] t169145 = true := by
  decide +kernel
def t169144 : CertTree := (.conflictDup 0 3 4 7)
theorem t169144_ok : checkTreeNode 11 72 12 [1,11,7,8,6,4,9,0,3,2] [] [] t169144 = true := by
  decide +kernel
def t169143 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t169143_ok : checkTreeNode 11 72 12 [1,0,7,8,6,4,9,0,3,2] [11] [] t169143 = true := by
  decide +kernel
def t169142 : CertTree := (.conflictDup 0 3 7 10)
theorem t169142_ok : checkTreeNode 11 72 12 [1,8,7,0,6,4,0,11,3,2] [] [] t169142 = true := by
  decide +kernel
def t169141 : CertTree := (.conflictDup 1 3 5 7)
theorem t169141_ok : checkTreeNode 11 72 12 [1,8,7,0,6,4,11,0,3,2] [] [] t169141 = true := by
  decide +kernel
def t169140 : CertTree := (.branch false t197393 [(6,t197394),(7,t197395)])
theorem t169140_ok : checkTreeNode 11 72 12 [1,8,7,11,6,4,0,0,3,2] [] [] t169140 = true := by
  dsimp only [t169140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197393_ok,t197394_ok,t197395_ok]
  decide +kernel
def t169139 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce5162106)] [])
theorem t169139_ok : checkTreeNode 11 72 12 [1,8,7,0,6,4,0,0,3,2] [11] [] t169139 = true := by
  decide +kernel
def t169138 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t169138_ok : checkTreeNode 11 72 12 [1,7,0,0,6,4,11,9,3,2] [] [] t169138 = true := by
  decide +kernel
def t169137 : CertTree := (.advance 7 9 t197392)
theorem t169137_ok : checkTreeNode 11 72 12 [1,7,0,11,6,4,0,9,3,2] [] [] t169137 = true := by
  dsimp only [t169137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197392_ok]
  decide +kernel
def t169136 : CertTree := (.advance 7 9 t197391)
theorem t169136_ok : checkTreeNode 11 72 12 [1,7,11,0,6,4,0,9,3,2] [] [] t169136 = true := by
  dsimp only [t169136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197391_ok]
  decide +kernel
def t169135 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169135_ok : checkTreeNode 11 72 12 [1,7,0,0,6,4,0,9,3,2] [11] [] t169135 = true := by
  decide +kernel
def t169134 : CertTree := (.branch false t197388 [(2,t197389),(3,t197390)])
theorem t169134_ok : checkTreeNode 11 72 12 [1,7,0,0,6,4,9,11,3,2] [] [] t169134 = true := by
  dsimp only [t169134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197388_ok,t197389_ok,t197390_ok]
  decide +kernel
def t169133 : CertTree := (.branch false t197385 [(2,t197386),(7,t197387)])
theorem t169133_ok : checkTreeNode 11 72 12 [1,7,0,11,6,4,9,0,3,2] [] [] t169133 = true := by
  dsimp only [t169133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197385_ok,t197386_ok,t197387_ok]
  decide +kernel
def t169132 : CertTree := (.conflictDup 0 3 4 7)
theorem t169132_ok : checkTreeNode 11 72 12 [1,7,11,0,6,4,9,0,3,2] [] [] t169132 = true := by
  decide +kernel
def t169131 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t169131_ok : checkTreeNode 11 72 12 [1,7,0,0,6,4,9,0,3,2] [11] [] t169131 = true := by
  decide +kernel
def t169130 : CertTree := (.branch false t197382 [(2,t197383),(6,t197384)])
theorem t169130_ok : checkTreeNode 11 72 12 [1,7,0,9,6,4,0,11,3,2] [] [] t169130 = true := by
  dsimp only [t169130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197382_ok,t197383_ok,t197384_ok]
  decide +kernel
def t169129 : CertTree := (.conflictDup 3 5 5 7)
theorem t169129_ok : checkTreeNode 11 72 12 [1,7,0,9,6,4,11,0,3,2] [] [] t169129 = true := by
  decide +kernel
def t169128 : CertTree := (.conflictDup 0 3 3 6)
theorem t169128_ok : checkTreeNode 11 72 12 [1,7,11,9,6,4,0,0,3,2] [] [] t169128 = true := by
  decide +kernel
def t169127 : CertTree := (.branch false t197378 [(2,t197379),(6,t197380),(7,t197381)])
theorem t169127_ok : checkTreeNode 11 72 12 [1,7,0,9,6,4,0,0,3,2] [11] [] t169127 = true := by
  dsimp only [t169127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197378_ok,t197379_ok,t197380_ok,t197381_ok]
  decide +kernel
def t169126 : CertTree := (.conflictDup 1 3 7 10)
theorem t169126_ok : checkTreeNode 11 72 12 [1,7,9,0,6,4,0,11,3,2] [] [] t169126 = true := by
  decide +kernel
def t169125 : CertTree := (.branch false t197375 [(3,t197376),(7,t197377)])
theorem t169125_ok : checkTreeNode 11 72 12 [1,7,9,0,6,4,11,0,3,2] [] [] t169125 = true := by
  dsimp only [t169125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197375_ok,t197376_ok,t197377_ok]
  decide +kernel
def t169124 : CertTree := (.conflictDup 0 3 3 5)
theorem t169124_ok : checkTreeNode 11 72 12 [1,7,9,11,6,4,0,0,3,2] [] [] t169124 = true := by
  decide +kernel
def t169123 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t169123_ok : checkTreeNode 11 72 12 [1,7,9,0,6,4,0,0,3,2] [11] [] t169123 = true := by
  decide +kernel
def t132466 : CertTree := (.advance 4 6 t169193)
theorem t132466_ok : checkTreeNode 11 72 11 [1,8,0,0,7,4,6,0,3,2] [] [] t132466 = true := by
  dsimp only [t132466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169193_ok]
  decide +kernel
def t132465 : CertTree := (.branch false t169190 [(1,t169191),(7,t169192)])
theorem t132465_ok : checkTreeNode 11 72 11 [1,0,9,7,8,4,6,0,3,2] [] [] t132465 = true := by
  dsimp only [t132465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169190_ok,t169191_ok,t169192_ok]
  decide +kernel
def t132464 : CertTree := (.branch false t169187 [(1,t169188),(7,t169189)])
theorem t132464_ok : checkTreeNode 11 72 11 [1,0,8,7,9,4,6,0,3,2] [] [] t132464 = true := by
  dsimp only [t132464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169187_ok,t169188_ok,t169189_ok]
  decide +kernel
def t132463 : CertTree := (.branch false t169183 [(2,t169184),(4,t169185),(7,t169186)])
theorem t132463_ok : checkTreeNode 11 72 11 [1,8,0,7,0,4,6,0,3,2] [] [] t132463 = true := by
  dsimp only [t132463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169183_ok,t169184_ok,t169185_ok,t169186_ok]
  decide +kernel
def t132462 : CertTree := (.branch false t169180 [(1,t169181),(7,t169182)])
theorem t132462_ok : checkTreeNode 11 72 11 [1,0,7,9,8,4,6,0,3,2] [] [] t132462 = true := by
  dsimp only [t132462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169180_ok,t169181_ok,t169182_ok]
  decide +kernel
def t132461 : CertTree := (.branch false t169177 [(1,t169178),(7,t169179)])
theorem t132461_ok : checkTreeNode 11 72 11 [1,0,7,8,9,4,6,0,3,2] [] [] t132461 = true := by
  dsimp only [t132461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169177_ok,t169178_ok,t169179_ok]
  decide +kernel
def t132460 : CertTree := (.branch false t169173 [(3,t169174),(4,t169175),(7,t169176)])
theorem t132460_ok : checkTreeNode 11 72 11 [1,8,7,0,0,4,6,0,3,2] [] [] t132460 = true := by
  dsimp only [t132460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169173_ok,t169174_ok,t169175_ok,t169176_ok]
  decide +kernel
def t132459 : CertTree := (.branch false t169169 [(2,t169170),(3,t169171),(7,t169172)])
theorem t132459_ok : checkTreeNode 11 72 11 [1,7,0,0,9,4,6,0,3,2] [] [] t132459 = true := by
  dsimp only [t132459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169169_ok,t169170_ok,t169171_ok,t169172_ok]
  decide +kernel
def t132458 : CertTree := (.branch false t169165 [(2,t169166),(4,t169167),(7,t169168)])
theorem t132458_ok : checkTreeNode 11 72 11 [1,7,0,9,0,4,6,0,3,2] [] [] t132458 = true := by
  dsimp only [t132458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169165_ok,t169166_ok,t169167_ok,t169168_ok]
  decide +kernel
def t132457 : CertTree := (.branch false t169161 [(3,t169162),(4,t169163),(7,t169164)])
theorem t132457_ok : checkTreeNode 11 72 11 [1,7,9,0,0,4,6,0,3,2] [] [] t132457 = true := by
  dsimp only [t132457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169161_ok,t169162_ok,t169163_ok,t169164_ok]
  decide +kernel
def t132456 : CertTree := (.advance 5 7 t169160)
theorem t132456_ok : checkTreeNode 11 72 11 [1,8,0,0,6,4,7,0,3,2] [] [] t132456 = true := by
  dsimp only [t132456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169160_ok]
  decide +kernel
def t132455 : CertTree := (.branch false t169157 [(1,t169158),(7,t169159)])
theorem t132455_ok : checkTreeNode 11 72 11 [1,0,9,7,6,4,8,0,3,2] [] [] t132455 = true := by
  dsimp only [t132455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169157_ok,t169158_ok,t169159_ok]
  decide +kernel
def t132454 : CertTree := (.branch false t169154 [(1,t169155),(6,t169156)])
theorem t132454_ok : checkTreeNode 11 72 11 [1,0,8,7,6,4,0,9,3,2] [] [] t132454 = true := by
  dsimp only [t132454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169154_ok,t169155_ok,t169156_ok]
  decide +kernel
def t132453 : CertTree := (.branch false t169150 [(2,t169151),(6,t169152),(7,t169153)])
theorem t132453_ok : checkTreeNode 11 72 11 [1,8,0,7,6,4,0,0,3,2] [] [] t132453 = true := by
  dsimp only [t132453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169150_ok,t169151_ok,t169152_ok,t169153_ok]
  decide +kernel
def t132452 : CertTree := (.advance 7 9 t169149)
theorem t132452_ok : checkTreeNode 11 72 11 [1,0,7,9,6,4,0,8,3,2] [] [] t132452 = true := by
  dsimp only [t132452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169149_ok]
  decide +kernel
def t132451 : CertTree := (.branch false t169146 [(1,t169147),(7,t169148)])
theorem t132451_ok : checkTreeNode 11 72 11 [1,0,7,9,6,4,8,0,3,2] [] [] t132451 = true := by
  dsimp only [t132451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169146_ok,t169147_ok,t169148_ok]
  decide +kernel
def t132450 : CertTree := (.branch false t169143 [(1,t169144),(7,t169145)])
theorem t132450_ok : checkTreeNode 11 72 11 [1,0,7,8,6,4,9,0,3,2] [] [] t132450 = true := by
  dsimp only [t132450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169143_ok,t169144_ok,t169145_ok]
  decide +kernel
def t132449 : CertTree := (.branch false t169139 [(3,t169140),(6,t169141),(7,t169142)])
theorem t132449_ok : checkTreeNode 11 72 11 [1,8,7,0,6,4,0,0,3,2] [] [] t132449 = true := by
  dsimp only [t132449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169139_ok,t169140_ok,t169141_ok,t169142_ok]
  decide +kernel
def t132448 : CertTree := (.branch false t169135 [(2,t169136),(3,t169137),(6,t169138)])
theorem t132448_ok : checkTreeNode 11 72 11 [1,7,0,0,6,4,0,9,3,2] [] [] t132448 = true := by
  dsimp only [t132448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169135_ok,t169136_ok,t169137_ok,t169138_ok]
  decide +kernel
def t132447 : CertTree := (.branch false t169131 [(2,t169132),(3,t169133),(7,t169134)])
theorem t132447_ok : checkTreeNode 11 72 11 [1,7,0,0,6,4,9,0,3,2] [] [] t132447 = true := by
  dsimp only [t132447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169131_ok,t169132_ok,t169133_ok,t169134_ok]
  decide +kernel
def t132446 : CertTree := (.branch false t169127 [(2,t169128),(6,t169129),(7,t169130)])
theorem t132446_ok : checkTreeNode 11 72 11 [1,7,0,9,6,4,0,0,3,2] [] [] t132446 = true := by
  dsimp only [t132446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169127_ok,t169128_ok,t169129_ok,t169130_ok]
  decide +kernel
def t132445 : CertTree := (.branch false t169123 [(3,t169124),(6,t169125),(7,t169126)])
theorem t132445_ok : checkTreeNode 11 72 11 [1,7,9,0,6,4,0,0,3,2] [] [] t132445 = true := by
  dsimp only [t132445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169123_ok,t169124_ok,t169125_ok,t169126_ok]
  decide +kernel
def t92784 : CertTree := (.conflictDup 3 5 6 8)
theorem t92784_ok : checkTreeNode 11 72 10 [1,0,0,8,7,4,6,9,3,2] [] [] t92784 = true := by
  decide +kernel
def t92783 : CertTree := (.conflictDup 2 4 4 7)
theorem t92783_ok : checkTreeNode 11 72 10 [1,0,9,8,7,4,6,0,3,2] [] [] t92783 = true := by
  decide +kernel
def t92782 : CertTree := (.conflictDup 0 2 5 7)
theorem t92782_ok : checkTreeNode 11 72 10 [1,9,0,8,7,4,6,0,3,2] [] [] t92782 = true := by
  decide +kernel
def t92781 : CertTree := (.dual 10005 [(556,p 0x15290714830a4146922082),(3333,p 0x842038a1082)] [])
theorem t92781_ok : checkTreeNode 11 72 10 [1,0,0,8,7,4,6,0,3,2] [9] [] t92781 = true := by
  decide +kernel
def t92780 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t92780_ok : checkTreeNode 11 72 10 [1,0,8,0,7,4,6,9,3,2] [] [] t92780 = true := by
  decide +kernel
def t92779 : CertTree := (.conflictDup 2 4 4 7)
theorem t92779_ok : checkTreeNode 11 72 10 [1,0,8,9,7,4,6,0,3,2] [] [] t92779 = true := by
  decide +kernel
def t92778 : CertTree := (.conflictDup 0 2 5 7)
theorem t92778_ok : checkTreeNode 11 72 10 [1,9,8,0,7,4,6,0,3,2] [] [] t92778 = true := by
  decide +kernel
def t92777 : CertTree := (.dual 9998 [(833,p 0x15290714830f1883122082),(2500,p 0x421010840a1082)] [])
theorem t92777_ok : checkTreeNode 11 72 10 [1,0,8,0,7,4,6,0,3,2] [9] [] t92777 = true := by
  decide +kernel
def t92776 : CertTree := (.advance 5 7 t132466)
theorem t92776_ok : checkTreeNode 11 72 10 [1,8,0,0,7,4,6,0,3,2] [] [] t92776 = true := by
  dsimp only [t92776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132466_ok]
  decide +kernel
def t92775 : CertTree := (.conflictDup 4 6 7 9)
theorem t92775_ok : checkTreeNode 11 72 10 [1,0,0,7,8,4,6,9,3,2] [] [] t92775 = true := by
  decide +kernel
def t92774 : CertTree := (.advance 5 7 t132465)
theorem t92774_ok : checkTreeNode 11 72 10 [1,0,9,7,8,4,6,0,3,2] [] [] t92774 = true := by
  dsimp only [t92774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132465_ok]
  decide +kernel
def t92773 : CertTree := (.conflictDup 0 2 5 7)
theorem t92773_ok : checkTreeNode 11 72 10 [1,9,0,7,8,4,6,0,3,2] [] [] t92773 = true := by
  decide +kernel
def t92772 : CertTree := (.dual 10005 [(556,p 0x15290714830a4146922082),(3333,p 0x842038a1082)] [])
theorem t92772_ok : checkTreeNode 11 72 10 [1,0,0,7,8,4,6,0,3,2] [9] [] t92772 = true := by
  decide +kernel
def t92771 : CertTree := (.conflictDup 2 4 6 8)
theorem t92771_ok : checkTreeNode 11 72 10 [1,0,8,7,0,4,6,9,3,2] [] [] t92771 = true := by
  decide +kernel
def t92770 : CertTree := (.advance 5 7 t132464)
theorem t92770_ok : checkTreeNode 11 72 10 [1,0,8,7,9,4,6,0,3,2] [] [] t92770 = true := by
  dsimp only [t92770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132464_ok]
  decide +kernel
def t92769 : CertTree := (.conflictDup 0 2 5 7)
theorem t92769_ok : checkTreeNode 11 72 10 [1,9,8,7,0,4,6,0,3,2] [] [] t92769 = true := by
  decide +kernel
def t92768 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92768_ok : checkTreeNode 11 72 10 [1,0,8,7,0,4,6,0,3,2] [9] [] t92768 = true := by
  decide +kernel
def t92767 : CertTree := (.advance 5 7 t132463)
theorem t92767_ok : checkTreeNode 11 72 10 [1,8,0,7,0,4,6,0,3,2] [] [] t92767 = true := by
  dsimp only [t92767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132463_ok]
  decide +kernel
def t92766 : CertTree := (.conflictDup 4 6 7 9)
theorem t92766_ok : checkTreeNode 11 72 10 [1,0,7,0,8,4,6,9,3,2] [] [] t92766 = true := by
  decide +kernel
def t92765 : CertTree := (.advance 5 7 t132462)
theorem t92765_ok : checkTreeNode 11 72 10 [1,0,7,9,8,4,6,0,3,2] [] [] t92765 = true := by
  dsimp only [t92765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132462_ok]
  decide +kernel
def t92764 : CertTree := (.conflictDup 0 2 5 7)
theorem t92764_ok : checkTreeNode 11 72 10 [1,9,7,0,8,4,6,0,3,2] [] [] t92764 = true := by
  decide +kernel
def t92763 : CertTree := (.dual 9998 [(833,p 0x15290714830f1883122082),(2500,p 0x421010840a1082)] [])
theorem t92763_ok : checkTreeNode 11 72 10 [1,0,7,0,8,4,6,0,3,2] [9] [] t92763 = true := by
  decide +kernel
def t92762 : CertTree := (.conflictDup 2 4 6 8)
theorem t92762_ok : checkTreeNode 11 72 10 [1,0,7,8,0,4,6,9,3,2] [] [] t92762 = true := by
  decide +kernel
def t92761 : CertTree := (.advance 5 7 t132461)
theorem t92761_ok : checkTreeNode 11 72 10 [1,0,7,8,9,4,6,0,3,2] [] [] t92761 = true := by
  dsimp only [t92761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132461_ok]
  decide +kernel
def t92760 : CertTree := (.conflictDup 0 2 5 7)
theorem t92760_ok : checkTreeNode 11 72 10 [1,9,7,8,0,4,6,0,3,2] [] [] t92760 = true := by
  decide +kernel
def t92759 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92759_ok : checkTreeNode 11 72 10 [1,0,7,8,0,4,6,0,3,2] [9] [] t92759 = true := by
  decide +kernel
def t92758 : CertTree := (.advance 5 7 t132460)
theorem t92758_ok : checkTreeNode 11 72 10 [1,8,7,0,0,4,6,0,3,2] [] [] t92758 = true := by
  dsimp only [t92758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132460_ok]
  decide +kernel
def t92757 : CertTree := (.dual 10000 [(1429,p 0x34b24318818c2),(1428,p 0x3491c318818c2),(2857,p 0x162108)] [])
theorem t92757_ok : checkTreeNode 11 72 10 [1,7,0,0,0,4,6,9,3,2] [] [] t92757 = true := by
  decide +kernel
def t92756 : CertTree := (.advance 5 7 t132459)
theorem t92756_ok : checkTreeNode 11 72 10 [1,7,0,0,9,4,6,0,3,2] [] [] t92756 = true := by
  dsimp only [t92756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132459_ok]
  decide +kernel
def t92755 : CertTree := (.advance 5 7 t132458)
theorem t92755_ok : checkTreeNode 11 72 10 [1,7,0,9,0,4,6,0,3,2] [] [] t92755 = true := by
  dsimp only [t92755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132458_ok]
  decide +kernel
def t92754 : CertTree := (.advance 5 7 t132457)
theorem t92754_ok : checkTreeNode 11 72 10 [1,7,9,0,0,4,6,0,3,2] [] [] t92754 = true := by
  dsimp only [t92754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132457_ok]
  decide +kernel
def t92753 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t92753_ok : checkTreeNode 11 72 10 [1,7,0,0,0,4,6,0,3,2] [9] [] t92753 = true := by
  decide +kernel
def t92752 : CertTree := (.conflictDup 3 5 7 10)
theorem t92752_ok : checkTreeNode 11 72 10 [1,0,0,8,6,4,7,9,3,2] [] [] t92752 = true := by
  decide +kernel
def t92751 : CertTree := (.conflictDup 2 4 4 7)
theorem t92751_ok : checkTreeNode 11 72 10 [1,0,9,8,6,4,7,0,3,2] [] [] t92751 = true := by
  decide +kernel
def t92750 : CertTree := (.conflictDup 0 2 4 6)
theorem t92750_ok : checkTreeNode 11 72 10 [1,9,0,8,6,4,7,0,3,2] [] [] t92750 = true := by
  decide +kernel
def t92749 : CertTree := (.dual 10005 [(556,p 0x15290714830a4146922082),(3333,p 0x842038a1082)] [])
theorem t92749_ok : checkTreeNode 11 72 10 [1,0,0,8,6,4,7,0,3,2] [9] [] t92749 = true := by
  decide +kernel
def t92748 : CertTree := (.dual 9998 [(833,p 0xf1883122082),(2500,p 0x10840a1082)] [])
theorem t92748_ok : checkTreeNode 11 72 10 [1,0,8,0,6,4,7,9,3,2] [] [] t92748 = true := by
  decide +kernel
def t92747 : CertTree := (.conflictDup 2 4 4 7)
theorem t92747_ok : checkTreeNode 11 72 10 [1,0,8,9,6,4,7,0,3,2] [] [] t92747 = true := by
  decide +kernel
def t92746 : CertTree := (.conflictDup 1 3 4 7)
theorem t92746_ok : checkTreeNode 11 72 10 [1,9,8,0,6,4,7,0,3,2] [] [] t92746 = true := by
  decide +kernel
def t92745 : CertTree := (.dual 9998 [(833,p 0x15290714830f1883122082),(2500,p 0x421010840a1082)] [])
theorem t92745_ok : checkTreeNode 11 72 10 [1,0,8,0,6,4,7,0,3,2] [9] [] t92745 = true := by
  decide +kernel
def t92744 : CertTree := (.advance 4 6 t132456)
theorem t92744_ok : checkTreeNode 11 72 10 [1,8,0,0,6,4,7,0,3,2] [] [] t92744 = true := by
  dsimp only [t92744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132456_ok]
  decide +kernel
def t92743 : CertTree := (.conflictDup 5 7 7 9)
theorem t92743_ok : checkTreeNode 11 72 10 [1,0,0,7,6,4,8,9,3,2] [] [] t92743 = true := by
  decide +kernel
def t92742 : CertTree := (.advance 4 6 t132455)
theorem t92742_ok : checkTreeNode 11 72 10 [1,0,9,7,6,4,8,0,3,2] [] [] t92742 = true := by
  dsimp only [t92742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132455_ok]
  decide +kernel
def t92741 : CertTree := (.conflictDup 0 2 4 6)
theorem t92741_ok : checkTreeNode 11 72 10 [1,9,0,7,6,4,8,0,3,2] [] [] t92741 = true := by
  decide +kernel
def t92740 : CertTree := (.dual 10005 [(556,p 0x15290714830a4146922082),(3333,p 0x842038a1082)] [])
theorem t92740_ok : checkTreeNode 11 72 10 [1,0,0,7,6,4,8,0,3,2] [9] [] t92740 = true := by
  decide +kernel
def t92739 : CertTree := (.advance 4 6 t132454)
theorem t92739_ok : checkTreeNode 11 72 10 [1,0,8,7,6,4,0,9,3,2] [] [] t92739 = true := by
  dsimp only [t92739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132454_ok]
  decide +kernel
def t92738 : CertTree := (.conflictDup 3 5 5 7)
theorem t92738_ok : checkTreeNode 11 72 10 [1,0,8,7,6,4,9,0,3,2] [] [] t92738 = true := by
  decide +kernel
def t92737 : CertTree := (.conflictDup 0 2 4 6)
theorem t92737_ok : checkTreeNode 11 72 10 [1,9,8,7,6,4,0,0,3,2] [] [] t92737 = true := by
  decide +kernel
def t92736 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92736_ok : checkTreeNode 11 72 10 [1,0,8,7,6,4,0,0,3,2] [9] [] t92736 = true := by
  decide +kernel
def t92735 : CertTree := (.advance 4 6 t132453)
theorem t92735_ok : checkTreeNode 11 72 10 [1,8,0,7,6,4,0,0,3,2] [] [] t92735 = true := by
  dsimp only [t92735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132453_ok]
  decide +kernel
def t92734 : CertTree := (.conflictDup 5 7 7 10)
theorem t92734_ok : checkTreeNode 11 72 10 [1,0,7,0,6,4,9,8,3,2] [] [] t92734 = true := by
  decide +kernel
def t92733 : CertTree := (.advance 4 6 t132452)
theorem t92733_ok : checkTreeNode 11 72 10 [1,0,7,9,6,4,0,8,3,2] [] [] t92733 = true := by
  dsimp only [t92733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132452_ok]
  decide +kernel
def t92732 : CertTree := (.conflictDup 0 2 4 6)
theorem t92732_ok : checkTreeNode 11 72 10 [1,9,7,0,6,4,0,8,3,2] [] [] t92732 = true := by
  decide +kernel
def t92731 : CertTree := (.dual 10005 [(556,p 0x1528e612728f1883122082),(833,p 0x1e39cc14840e1882),(1667,p 0x39ce14840a1082)] [])
theorem t92731_ok : checkTreeNode 11 72 10 [1,0,7,0,6,4,0,8,3,2] [9] [] t92731 = true := by
  decide +kernel
def t92730 : CertTree := (.conflictDup 5 7 7 9)
theorem t92730_ok : checkTreeNode 11 72 10 [1,0,7,0,6,4,8,9,3,2] [] [] t92730 = true := by
  decide +kernel
def t92729 : CertTree := (.advance 4 6 t132451)
theorem t92729_ok : checkTreeNode 11 72 10 [1,0,7,9,6,4,8,0,3,2] [] [] t92729 = true := by
  dsimp only [t92729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132451_ok]
  decide +kernel
def t92728 : CertTree := (.conflictDup 0 2 4 6)
theorem t92728_ok : checkTreeNode 11 72 10 [1,9,7,0,6,4,8,0,3,2] [] [] t92728 = true := by
  decide +kernel
def t92727 : CertTree := (.dual 16 [(1,p 0x2a520e290614828f1c83162882),(4,p 0x421010840a1082)] [])
theorem t92727_ok : checkTreeNode 11 72 10 [1,0,7,0,6,4,8,0,3,2] [9] [] t92727 = true := by
  decide +kernel
def t92726 : CertTree := (.conflictDup 3 5 7 10)
theorem t92726_ok : checkTreeNode 11 72 10 [1,0,7,8,6,4,0,9,3,2] [] [] t92726 = true := by
  decide +kernel
def t92725 : CertTree := (.advance 4 6 t132450)
theorem t92725_ok : checkTreeNode 11 72 10 [1,0,7,8,6,4,9,0,3,2] [] [] t92725 = true := by
  dsimp only [t92725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132450_ok]
  decide +kernel
def t92724 : CertTree := (.conflictDup 0 2 4 6)
theorem t92724_ok : checkTreeNode 11 72 10 [1,9,7,8,6,4,0,0,3,2] [] [] t92724 = true := by
  decide +kernel
def t92723 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92723_ok : checkTreeNode 11 72 10 [1,0,7,8,6,4,0,0,3,2] [9] [] t92723 = true := by
  decide +kernel
def t92722 : CertTree := (.advance 4 6 t132449)
theorem t92722_ok : checkTreeNode 11 72 10 [1,8,7,0,6,4,0,0,3,2] [] [] t92722 = true := by
  dsimp only [t92722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132449_ok]
  decide +kernel
def t92721 : CertTree := (.advance 4 6 t132448)
theorem t92721_ok : checkTreeNode 11 72 10 [1,7,0,0,6,4,0,9,3,2] [] [] t92721 = true := by
  dsimp only [t92721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132448_ok]
  decide +kernel
def t92720 : CertTree := (.advance 4 6 t132447)
theorem t92720_ok : checkTreeNode 11 72 10 [1,7,0,0,6,4,9,0,3,2] [] [] t92720 = true := by
  dsimp only [t92720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132447_ok]
  decide +kernel
def t92719 : CertTree := (.advance 4 6 t132446)
theorem t92719_ok : checkTreeNode 11 72 10 [1,7,0,9,6,4,0,0,3,2] [] [] t92719 = true := by
  dsimp only [t92719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132446_ok]
  decide +kernel
def t92718 : CertTree := (.advance 4 6 t132445)
theorem t92718_ok : checkTreeNode 11 72 10 [1,7,9,0,6,4,0,0,3,2] [] [] t92718 = true := by
  dsimp only [t92718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132445_ok]
  decide +kernel
def t92717 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t92717_ok : checkTreeNode 11 72 10 [1,7,0,0,6,4,0,0,3,2] [9] [] t92717 = true := by
  decide +kernel
def t56100 : CertTree := (.conflictDup 4 6 7 9)
theorem t56100_ok : checkTreeNode 11 72 9 [1,0,0,0,7,4,6,8,3,2] [] [] t56100 = true := by
  decide +kernel
def t56099 : CertTree := (.branch false t92781 [(1,t92782),(2,t92783),(7,t92784)])
theorem t56099_ok : checkTreeNode 11 72 9 [1,0,0,8,7,4,6,0,3,2] [] [] t56099 = true := by
  dsimp only [t56099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92781_ok,t92782_ok,t92783_ok,t92784_ok]
  decide +kernel
def t56098 : CertTree := (.branch false t92777 [(1,t92778),(3,t92779),(7,t92780)])
theorem t56098_ok : checkTreeNode 11 72 9 [1,0,8,0,7,4,6,0,3,2] [] [] t56098 = true := by
  dsimp only [t56098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92777_ok,t92778_ok,t92779_ok,t92780_ok]
  decide +kernel
def t56097 : CertTree := (.advance 0 2 t92776)
theorem t56097_ok : checkTreeNode 11 72 9 [1,8,0,0,7,4,6,0,3,2] [] [] t56097 = true := by
  dsimp only [t56097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92776_ok]
  decide +kernel
def t56096 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t56096_ok : checkTreeNode 11 72 9 [1,0,0,0,7,4,6,0,3,2] [8] [] t56096 = true := by
  decide +kernel
def t56095 : CertTree := (.dual 16 [(1,p 0x3c72904922082),(1,p 0x3c62904922082),(1,p 0x3c629048e1882)] [])
theorem t56095_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,6,8,3,2] [] [] t56095 = true := by
  decide +kernel
def t56094 : CertTree := (.branch false t92772 [(1,t92773),(2,t92774),(7,t92775)])
theorem t56094_ok : checkTreeNode 11 72 9 [1,0,0,7,8,4,6,0,3,2] [] [] t56094 = true := by
  dsimp only [t56094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92772_ok,t92773_ok,t92774_ok,t92775_ok]
  decide +kernel
def t56093 : CertTree := (.branch false t92768 [(1,t92769),(4,t92770),(7,t92771)])
theorem t56093_ok : checkTreeNode 11 72 9 [1,0,8,7,0,4,6,0,3,2] [] [] t56093 = true := by
  dsimp only [t56093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92768_ok,t92769_ok,t92770_ok,t92771_ok]
  decide +kernel
def t56092 : CertTree := (.advance 0 2 t92767)
theorem t56092_ok : checkTreeNode 11 72 9 [1,8,0,7,0,4,6,0,3,2] [] [] t56092 = true := by
  dsimp only [t56092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92767_ok]
  decide +kernel
def t56091 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72906922082),(1,p 0x529438a1082)] [])
theorem t56091_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,6,0,3,2] [8] [] t56091 = true := by
  decide +kernel
def t56090 : CertTree := (.dual 8 [(1,p 0x3cb14830e1882),(1,p 0x34b10830e1882),(1,p 0x2108)] [])
theorem t56090_ok : checkTreeNode 11 72 9 [1,0,7,0,0,4,6,8,3,2] [] [] t56090 = true := by
  decide +kernel
def t56089 : CertTree := (.branch false t92763 [(1,t92764),(3,t92765),(7,t92766)])
theorem t56089_ok : checkTreeNode 11 72 9 [1,0,7,0,8,4,6,0,3,2] [] [] t56089 = true := by
  dsimp only [t56089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92763_ok,t92764_ok,t92765_ok,t92766_ok]
  decide +kernel
def t56088 : CertTree := (.branch false t92759 [(1,t92760),(4,t92761),(7,t92762)])
theorem t56088_ok : checkTreeNode 11 72 9 [1,0,7,8,0,4,6,0,3,2] [] [] t56088 = true := by
  dsimp only [t56088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92759_ok,t92760_ok,t92761_ok,t92762_ok]
  decide +kernel
def t56087 : CertTree := (.advance 0 2 t92758)
theorem t56087_ok : checkTreeNode 11 72 9 [1,8,7,0,0,4,6,0,3,2] [] [] t56087 = true := by
  dsimp only [t56087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92758_ok]
  decide +kernel
def t56086 : CertTree := (.dual 5000 [(347,p 0x54a41c520c44f1883122082),(139,p 0x54a41c520c3cd1483122082),(139,p 0x12840d10840e1882),(764,p 0xb10840a1082)] [])
theorem t56086_ok : checkTreeNode 11 72 9 [1,0,7,0,0,4,6,0,3,2] [8] [] t56086 = true := by
  decide +kernel
def t56085 : CertTree := (.branch false t92753 [(2,t92754),(3,t92755),(4,t92756),(7,t92757)])
theorem t56085_ok : checkTreeNode 11 72 9 [1,7,0,0,0,4,6,0,3,2] [] [] t56085 = true := by
  dsimp only [t56085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92753_ok,t92754_ok,t92755_ok,t92756_ok,t92757_ok]
  decide +kernel
def t56084 : CertTree := (.conflictDup 5 7 7 9)
theorem t56084_ok : checkTreeNode 11 72 9 [1,0,0,0,6,4,7,8,3,2] [] [] t56084 = true := by
  decide +kernel
def t56083 : CertTree := (.branch false t92749 [(1,t92750),(2,t92751),(7,t92752)])
theorem t56083_ok : checkTreeNode 11 72 9 [1,0,0,8,6,4,7,0,3,2] [] [] t56083 = true := by
  dsimp only [t56083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92749_ok,t92750_ok,t92751_ok,t92752_ok]
  decide +kernel
def t56082 : CertTree := (.branch false t92745 [(1,t92746),(3,t92747),(7,t92748)])
theorem t56082_ok : checkTreeNode 11 72 9 [1,0,8,0,6,4,7,0,3,2] [] [] t56082 = true := by
  dsimp only [t56082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92745_ok,t92746_ok,t92747_ok,t92748_ok]
  decide +kernel
def t56081 : CertTree := (.advance 0 2 t92744)
theorem t56081_ok : checkTreeNode 11 72 9 [1,8,0,0,6,4,7,0,3,2] [] [] t56081 = true := by
  dsimp only [t56081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92744_ok]
  decide +kernel
def t56080 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t56080_ok : checkTreeNode 11 72 9 [1,0,0,0,6,4,7,0,3,2] [8] [] t56080 = true := by
  decide +kernel
def t56079 : CertTree := (.conflictDup 3 5 7 10)
theorem t56079_ok : checkTreeNode 11 72 9 [1,0,0,7,6,4,0,8,3,2] [] [] t56079 = true := by
  decide +kernel
def t56078 : CertTree := (.branch false t92740 [(1,t92741),(2,t92742),(7,t92743)])
theorem t56078_ok : checkTreeNode 11 72 9 [1,0,0,7,6,4,8,0,3,2] [] [] t56078 = true := by
  dsimp only [t56078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92740_ok,t92741_ok,t92742_ok,t92743_ok]
  decide +kernel
def t56077 : CertTree := (.branch false t92736 [(1,t92737),(6,t92738),(7,t92739)])
theorem t56077_ok : checkTreeNode 11 72 9 [1,0,8,7,6,4,0,0,3,2] [] [] t56077 = true := by
  dsimp only [t56077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92736_ok,t92737_ok,t92738_ok,t92739_ok]
  decide +kernel
def t56076 : CertTree := (.advance 0 2 t92735)
theorem t56076_ok : checkTreeNode 11 72 9 [1,8,0,7,6,4,0,0,3,2] [] [] t56076 = true := by
  dsimp only [t56076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92735_ok]
  decide +kernel
def t56075 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t56075_ok : checkTreeNode 11 72 9 [1,0,0,7,6,4,0,0,3,2] [8] [] t56075 = true := by
  decide +kernel
def t56074 : CertTree := (.branch false t92731 [(1,t92732),(3,t92733),(6,t92734)])
theorem t56074_ok : checkTreeNode 11 72 9 [1,0,7,0,6,4,0,8,3,2] [] [] t56074 = true := by
  dsimp only [t56074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92731_ok,t92732_ok,t92733_ok,t92734_ok]
  decide +kernel
def t56073 : CertTree := (.branch false t92727 [(1,t92728),(3,t92729),(7,t92730)])
theorem t56073_ok : checkTreeNode 11 72 9 [1,0,7,0,6,4,8,0,3,2] [] [] t56073 = true := by
  dsimp only [t56073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92727_ok,t92728_ok,t92729_ok,t92730_ok]
  decide +kernel
def t56072 : CertTree := (.branch false t92723 [(1,t92724),(6,t92725),(7,t92726)])
theorem t56072_ok : checkTreeNode 11 72 9 [1,0,7,8,6,4,0,0,3,2] [] [] t56072 = true := by
  dsimp only [t56072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92723_ok,t92724_ok,t92725_ok,t92726_ok]
  decide +kernel
def t56071 : CertTree := (.advance 0 2 t92722)
theorem t56071_ok : checkTreeNode 11 72 9 [1,8,7,0,6,4,0,0,3,2] [] [] t56071 = true := by
  dsimp only [t56071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92722_ok]
  decide +kernel
def t56070 : CertTree := (.dual 4 [(1,p 0x5511ce60e728d10830e1882)] [])
theorem t56070_ok : checkTreeNode 11 72 9 [1,0,7,0,6,4,0,0,3,2] [8] [] t56070 = true := by
  decide +kernel
def t56069 : CertTree := (.branch false t92717 [(2,t92718),(3,t92719),(6,t92720),(7,t92721)])
theorem t56069_ok : checkTreeNode 11 72 9 [1,7,0,0,6,4,0,0,3,2] [] [] t56069 = true := by
  dsimp only [t56069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92717_ok,t92718_ok,t92719_ok,t92720_ok,t92721_ok]
  decide +kernel
def t28932 : CertTree := (.conflictDup 5 7 7 9)
theorem t28932_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,6,7,3,2] [] [] t28932 = true := by
  decide +kernel
def t28931 : CertTree := (.branch false t56096 [(1,t56097),(2,t56098),(3,t56099),(7,t56100)])
theorem t28931_ok : checkTreeNode 11 72 8 [1,0,0,0,7,4,6,0,3,2] [] [] t28931 = true := by
  dsimp only [t28931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56096_ok,t56097_ok,t56098_ok,t56099_ok,t56100_ok]
  decide +kernel
def t28930 : CertTree := (.branch false t56091 [(1,t56092),(2,t56093),(4,t56094),(7,t56095)])
theorem t28930_ok : checkTreeNode 11 72 8 [1,0,0,7,0,4,6,0,3,2] [] [] t28930 = true := by
  dsimp only [t28930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56091_ok,t56092_ok,t56093_ok,t56094_ok,t56095_ok]
  decide +kernel
def t28929 : CertTree := (.branch false t56086 [(1,t56087),(3,t56088),(4,t56089),(7,t56090)])
theorem t28929_ok : checkTreeNode 11 72 8 [1,0,7,0,0,4,6,0,3,2] [] [] t28929 = true := by
  dsimp only [t28929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56086_ok,t56087_ok,t56088_ok,t56089_ok,t56090_ok]
  decide +kernel
def t28928 : CertTree := (.advance 0 2 t56085)
theorem t28928_ok : checkTreeNode 11 72 8 [1,7,0,0,0,4,6,0,3,2] [] [] t28928 = true := by
  dsimp only [t28928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56085_ok]
  decide +kernel
def t28927 : CertTree := (.dual 10001 [(806,p 0xa94838a41879e6922082),(162,p 0xa94838841879648e1882),(645,p 0x842069238a1082),(968,p 0x842059238a1082),(645,p 0x59238a1082)] [])
theorem t28927_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,6,0,3,2] [7] [] t28927 = true := by
  decide +kernel
def t28926 : CertTree := (.conflictDup 4 6 7 9)
theorem t28926_ok : checkTreeNode 11 72 8 [1,0,0,0,6,4,0,7,3,2] [] [] t28926 = true := by
  decide +kernel
def t28925 : CertTree := (.branch false t56080 [(1,t56081),(2,t56082),(3,t56083),(7,t56084)])
theorem t28925_ok : checkTreeNode 11 72 8 [1,0,0,0,6,4,7,0,3,2] [] [] t28925 = true := by
  dsimp only [t28925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56080_ok,t56081_ok,t56082_ok,t56083_ok,t56084_ok]
  decide +kernel
def t28924 : CertTree := (.branch false t56075 [(1,t56076),(2,t56077),(6,t56078),(7,t56079)])
theorem t28924_ok : checkTreeNode 11 72 8 [1,0,0,7,6,4,0,0,3,2] [] [] t28924 = true := by
  dsimp only [t28924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56075_ok,t56076_ok,t56077_ok,t56078_ok,t56079_ok]
  decide +kernel
def t28923 : CertTree := (.branch false t56070 [(1,t56071),(3,t56072),(6,t56073),(7,t56074)])
theorem t28923_ok : checkTreeNode 11 72 8 [1,0,7,0,6,4,0,0,3,2] [] [] t28923 = true := by
  dsimp only [t28923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56070_ok,t56071_ok,t56072_ok,t56073_ok,t56074_ok]
  decide +kernel
def t28922 : CertTree := (.advance 0 2 t56069)
theorem t28922_ok : checkTreeNode 11 72 8 [1,7,0,0,6,4,0,0,3,2] [] [] t28922 = true := by
  dsimp only [t28922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56069_ok]
  decide +kernel
def t28921 : CertTree := (.dual 10000 [(769,p 0xaa639cc1ce51a58e1882),(385,p 0xaa639cc1ce51a48e1882),(769,p 0xa9e39cc1ce51a48e1882),(385,p 0xa9e39cc1ce51638e1882),(384,p 0x4cf1ce61638a1082)] [])
theorem t28921_ok : checkTreeNode 11 72 8 [1,0,0,0,6,4,0,0,3,2] [7] [] t28921 = true := by
  decide +kernel
def t12072 : CertTree := (.branch false t28927 [(1,t28928),(2,t28929),(3,t28930),(4,t28931),(7,t28932)])
theorem t12072_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,6,0,3,2] [] [] t12072 = true := by
  dsimp only [t12072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28927_ok,t28928_ok,t28929_ok,t28930_ok,t28931_ok,t28932_ok]
  decide +kernel
def t12071 : CertTree := (.branch false t28921 [(1,t28922),(2,t28923),(3,t28924),(6,t28925),(7,t28926)])
theorem t12071_ok : checkTreeNode 11 72 7 [1,0,0,0,6,4,0,0,3,2] [] [] t12071 = true := by
  dsimp only [t12071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28921_ok,t28922_ok,t28923_ok,t28924_ok,t28925_ok,t28926_ok]
  decide +kernel
end Pure11L72
