import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230592 : CertTree := (.conflictDup 1 4 6 10)
theorem t230592_ok : checkTreeNode 11 72 20 [3,1,19,7,5,8,10,6,9,2] [14] [] t230592 = true := by
  decide +kernel
def t230591 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230591_ok : checkTreeNode 11 72 20 [3,1,0,7,5,8,10,6,9,2] [19,14] [] t230591 = true := by
  decide +kernel
def t230503 : CertTree := (.branch false t230591 [(2,t230592)])
theorem t230503_ok : checkTreeNode 11 72 19 [3,1,0,7,5,8,10,6,9,2] [14] [] t230503 = true := by
  dsimp only [t230503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230591_ok,t230592_ok]
  decide +kernel
def t230190 : CertTree := (.advance 5 7 t230503)
theorem t230190_ok : checkTreeNode 11 72 18 [3,1,0,7,5,8,10,6,9,2] [14] [] t230190 = true := by
  dsimp only [t230190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230503_ok]
  decide +kernel
def t229509 : CertTree := (.advance 7 10 t230190)
theorem t229509_ok : checkTreeNode 11 72 17 [3,1,0,7,5,8,10,6,9,2] [14] [] t229509 = true := by
  dsimp only [t229509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230190_ok]
  decide +kernel
def t229508 : CertTree := (.conflictDup 0 3 7 10)
theorem t229508_ok : checkTreeNode 11 72 17 [3,1,16,10,5,8,6,11,7,2] [12] [] t229508 = true := by
  decide +kernel
def t229507 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229507_ok : checkTreeNode 11 72 17 [3,1,0,10,5,8,6,11,7,2] [16,12] [] t229507 = true := by
  decide +kernel
def t229506 : CertTree := (.conflictDup 1 3 7 9)
theorem t229506_ok : checkTreeNode 11 72 17 [3,1,16,10,5,7,6,8,9,2] [] [] t229506 = true := by
  decide +kernel
def t229505 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229505_ok : checkTreeNode 11 72 17 [3,1,0,10,5,7,6,8,9,2] [16] [] t229505 = true := by
  decide +kernel
def t227759 : CertTree := (.advance 6 8 t229509)
theorem t227759_ok : checkTreeNode 11 72 16 [3,1,0,7,5,8,10,6,9,2] [14] [] t227759 = true := by
  dsimp only [t227759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229509_ok]
  decide +kernel
def t227758 : CertTree := (.conflictDup 0 5 6 10)
theorem t227758_ok : checkTreeNode 11 72 16 [3,1,7,15,5,9,13,6,10,2] [] [] t227758 = true := by
  decide +kernel
def t227757 : CertTree := (.dual 1 [] [])
theorem t227757_ok : checkTreeNode 11 72 16 [3,1,7,0,5,9,13,6,10,2] [15] [] t227757 = true := by
  decide +kernel
def t227756 : CertTree := (.branch false t229507 [(2,t229508)])
theorem t227756_ok : checkTreeNode 11 72 16 [3,1,0,10,5,8,6,11,7,2] [12] [] t227756 = true := by
  dsimp only [t227756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229507_ok,t229508_ok]
  decide +kernel
def t227755 : CertTree := (.branch false t229505 [(2,t229506)])
theorem t227755_ok : checkTreeNode 11 72 16 [3,1,0,10,5,7,6,8,9,2] [] [] t227755 = true := by
  dsimp only [t227755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229505_ok,t229506_ok]
  decide +kernel
def t224437 : CertTree := (.conflictDup 1 3 7 9)
theorem t224437_ok : checkTreeNode 11 72 15 [3,1,14,7,5,8,10,6,9,2] [] [] t224437 = true := by
  decide +kernel
def t224436 : CertTree := (.advance 7 9 t227759)
theorem t224436_ok : checkTreeNode 11 72 15 [3,1,0,7,5,8,10,6,9,2] [14] [] t224436 = true := by
  dsimp only [t224436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227759_ok]
  decide +kernel
def t224435 : CertTree := (.branch false t227757 [(3,t227758)])
theorem t224435_ok : checkTreeNode 11 72 15 [3,1,7,0,5,9,13,6,10,2] [] [] t224435 = true := by
  dsimp only [t224435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227757_ok,t227758_ok]
  decide +kernel
def t224434 : CertTree := (.advance 3 5 t227756)
theorem t224434_ok : checkTreeNode 11 72 15 [3,1,0,10,5,8,6,11,7,2] [12] [] t224434 = true := by
  dsimp only [t224434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227756_ok]
  decide +kernel
def t224433 : CertTree := (.conflictDup 0 3 7 9)
theorem t224433_ok : checkTreeNode 11 72 15 [3,1,14,8,5,10,6,11,7,2] [12] [] t224433 = true := by
  decide +kernel
def t224432 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224432_ok : checkTreeNode 11 72 15 [3,1,0,8,5,10,6,11,7,2] [14,12] [] t224432 = true := by
  decide +kernel
def t224431 : CertTree := (.conflictDup 2 5 6 10)
theorem t224431_ok : checkTreeNode 11 72 15 [3,1,14,8,5,11,6,12,7,2] [10] [] t224431 = true := by
  decide +kernel
def t224430 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224430_ok : checkTreeNode 11 72 15 [3,1,0,8,5,11,6,12,7,2] [14,10] [] t224430 = true := by
  decide +kernel
def t224429 : CertTree := (.advance 3 5 t227755)
theorem t224429_ok : checkTreeNode 11 72 15 [3,1,0,10,5,7,6,8,9,2] [] [] t224429 = true := by
  dsimp only [t224429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227755_ok]
  decide +kernel
def t216817 : CertTree := (.branch false t224436 [(2,t224437)])
theorem t216817_ok : checkTreeNode 11 72 14 [3,1,0,7,5,8,10,6,9,2] [] [] t216817 = true := by
  dsimp only [t216817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224436_ok,t224437_ok]
  decide +kernel
def t216816 : CertTree := (.conflictDup 4 6 7 10)
theorem t216816_ok : checkTreeNode 11 72 14 [3,1,7,0,5,13,9,6,10,2] [] [] t216816 = true := by
  decide +kernel
def t216815 : CertTree := (.conflictDup 3 5 7 10)
theorem t216815_ok : checkTreeNode 11 72 14 [3,1,7,13,5,0,9,6,10,2] [] [] t216815 = true := by
  decide +kernel
def t216814 : CertTree := (.dual 2 [(1,p 0x18c6122106)] [])
theorem t216814_ok : checkTreeNode 11 72 14 [3,1,7,0,5,0,9,6,10,2] [13] [] t216814 = true := by
  decide +kernel
def t216813 : CertTree := (.advance 4 6 t224435)
theorem t216813_ok : checkTreeNode 11 72 14 [3,1,7,0,5,9,13,6,10,2] [] [] t216813 = true := by
  dsimp only [t216813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224435_ok]
  decide +kernel
def t216812 : CertTree := (.conflictDup 3 5 7 10)
theorem t216812_ok : checkTreeNode 11 72 14 [3,1,7,13,5,9,0,6,10,2] [] [] t216812 = true := by
  decide +kernel
def t216811 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t216811_ok : checkTreeNode 11 72 14 [3,1,7,0,5,9,0,6,10,2] [13] [] t216811 = true := by
  decide +kernel
def t216810 : CertTree := (.advance 5 7 t224434)
theorem t216810_ok : checkTreeNode 11 72 14 [3,1,0,10,5,8,6,11,7,2] [12] [] t216810 = true := by
  dsimp only [t216810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224434_ok]
  decide +kernel
def t216809 : CertTree := (.branch false t224432 [(2,t224433)])
theorem t216809_ok : checkTreeNode 11 72 14 [3,1,0,8,5,10,6,11,7,2] [12] [] t216809 = true := by
  dsimp only [t216809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224432_ok,t224433_ok]
  decide +kernel
def t216808 : CertTree := (.branch false t224430 [(2,t224431)])
theorem t216808_ok : checkTreeNode 11 72 14 [3,1,0,8,5,11,6,12,7,2] [10] [] t216808 = true := by
  dsimp only [t216808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224430_ok,t224431_ok]
  decide +kernel
def t216807 : CertTree := (.conflictDup 0 4 6 10)
theorem t216807_ok : checkTreeNode 11 72 14 [3,1,13,10,5,11,6,12,7,2] [8] [] t216807 = true := by
  decide +kernel
def t216806 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216806_ok : checkTreeNode 11 72 14 [3,1,0,10,5,11,6,12,7,2] [13,8] [] t216806 = true := by
  decide +kernel
def t216805 : CertTree := (.advance 6 8 t224429)
theorem t216805_ok : checkTreeNode 11 72 14 [3,1,0,10,5,7,6,8,9,2] [] [] t216805 = true := by
  dsimp only [t216805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224429_ok]
  decide +kernel
def t216804 : CertTree := (.conflictDup 0 3 7 9)
theorem t216804_ok : checkTreeNode 11 72 14 [3,1,13,7,5,10,6,8,9,2] [] [] t216804 = true := by
  decide +kernel
def t216803 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t216803_ok : checkTreeNode 11 72 14 [3,1,0,7,5,10,6,8,9,2] [13] [] t216803 = true := by
  decide +kernel
def t216802 : CertTree := (.conflictDup 5 7 7 9)
theorem t216802_ok : checkTreeNode 11 72 14 [3,1,7,0,5,13,6,9,10,2] [] [] t216802 = true := by
  decide +kernel
def t216801 : CertTree := (.conflictDup 1 4 7 10)
theorem t216801_ok : checkTreeNode 11 72 14 [3,1,7,13,5,0,6,9,10,2] [] [] t216801 = true := by
  decide +kernel
def t216800 : CertTree := (.dual 10000 [(294,p 0x3c731458a41852082102),(1471,p 0x1e398a2c420c2104),(588,p 0x1e318a24420c2104),(294,p 0x63182108),(882,p 0x318c)] [])
theorem t216800_ok : checkTreeNode 11 72 14 [3,1,7,0,5,0,6,9,10,2] [13] [] t216800 = true := by
  decide +kernel
def t201160 : CertTree := (.advance 4 6 t216817)
theorem t201160_ok : checkTreeNode 11 72 13 [3,1,0,7,5,8,10,6,9,2] [] [] t201160 = true := by
  dsimp only [t201160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216817_ok]
  decide +kernel
def t201159 : CertTree := (.branch false t216814 [(3,t216815),(5,t216816)])
theorem t201159_ok : checkTreeNode 11 72 13 [3,1,7,0,5,0,9,6,10,2] [] [] t201159 = true := by
  dsimp only [t201159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216814_ok,t216815_ok,t216816_ok]
  decide +kernel
def t201158 : CertTree := (.branch false t216811 [(3,t216812),(6,t216813)])
theorem t201158_ok : checkTreeNode 11 72 13 [3,1,7,0,5,9,0,6,10,2] [] [] t201158 = true := by
  dsimp only [t201158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216811_ok,t216812_ok,t216813_ok]
  decide +kernel
def t201157 : CertTree := (.conflictDup 4 6 8 10)
theorem t201157_ok : checkTreeNode 11 72 13 [3,1,7,0,5,9,10,6,12,2] [] [] t201157 = true := by
  decide +kernel
def t201156 : CertTree := (.conflictDup 1 5 5 8)
theorem t201156_ok : checkTreeNode 11 72 13 [3,1,7,12,5,9,10,6,0,2] [] [] t201156 = true := by
  decide +kernel
def t201155 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t201155_ok : checkTreeNode 11 72 13 [3,1,7,0,5,9,10,6,0,2] [12] [] t201155 = true := by
  decide +kernel
def t201154 : CertTree := (.conflictDup 0 4 6 10)
theorem t201154_ok : checkTreeNode 11 72 13 [3,1,12,10,5,8,6,11,7,2] [] [] t201154 = true := by
  decide +kernel
def t201153 : CertTree := (.advance 4 6 t216810)
theorem t201153_ok : checkTreeNode 11 72 13 [3,1,0,10,5,8,6,11,7,2] [12] [] t201153 = true := by
  dsimp only [t201153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216810_ok]
  decide +kernel
def t201152 : CertTree := (.conflictDup 4 7 7 9)
theorem t201152_ok : checkTreeNode 11 72 13 [3,1,0,10,5,8,6,12,7,2] [11] [] t201152 = true := by
  decide +kernel
def t201151 : CertTree := (.conflictDup 1 3 4 6)
theorem t201151_ok : checkTreeNode 11 72 13 [3,1,12,10,5,8,6,0,7,2] [11] [] t201151 = true := by
  decide +kernel
def t201150 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201150_ok : checkTreeNode 11 72 13 [3,1,0,10,5,8,6,0,7,2] [12,11] [] t201150 = true := by
  decide +kernel
def t201149 : CertTree := (.conflictDup 4 6 7 9)
theorem t201149_ok : checkTreeNode 11 72 13 [3,1,0,8,5,12,6,10,7,2] [11] [] t201149 = true := by
  decide +kernel
def t201148 : CertTree := (.conflictDup 2 5 6 10)
theorem t201148_ok : checkTreeNode 11 72 13 [3,1,12,8,5,0,6,10,7,2] [11] [] t201148 = true := by
  decide +kernel
def t201147 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201147_ok : checkTreeNode 11 72 13 [3,1,0,8,5,0,6,10,7,2] [12,11] [] t201147 = true := by
  decide +kernel
def t201146 : CertTree := (.conflictDup 2 4 7 10)
theorem t201146_ok : checkTreeNode 11 72 13 [3,1,12,8,5,10,6,11,7,2] [] [] t201146 = true := by
  decide +kernel
def t201145 : CertTree := (.advance 3 5 t216809)
theorem t201145_ok : checkTreeNode 11 72 13 [3,1,0,8,5,10,6,11,7,2] [12] [] t201145 = true := by
  dsimp only [t201145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216809_ok]
  decide +kernel
def t201144 : CertTree := (.conflictDup 4 7 7 10)
theorem t201144_ok : checkTreeNode 11 72 13 [3,1,0,8,5,10,6,12,7,2] [11] [] t201144 = true := by
  decide +kernel
def t201143 : CertTree := (.conflictDup 0 3 5 7)
theorem t201143_ok : checkTreeNode 11 72 13 [3,1,12,8,5,10,6,0,7,2] [11] [] t201143 = true := by
  decide +kernel
def t201142 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201142_ok : checkTreeNode 11 72 13 [3,1,0,8,5,10,6,0,7,2] [12,11] [] t201142 = true := by
  decide +kernel
def t201141 : CertTree := (.conflictDup 1 4 7 9)
theorem t201141_ok : checkTreeNode 11 72 13 [3,1,10,8,5,0,6,12,7,2] [] [] t201141 = true := by
  decide +kernel
def t201140 : CertTree := (.conflictDup 2 4 5 7)
theorem t201140_ok : checkTreeNode 11 72 13 [3,1,10,8,5,12,6,0,7,2] [] [] t201140 = true := by
  decide +kernel
def t201139 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t201139_ok : checkTreeNode 11 72 13 [3,1,10,8,5,0,6,0,7,2] [12] [] t201139 = true := by
  decide +kernel
def t201138 : CertTree := (.conflictDup 5 7 7 9)
theorem t201138_ok : checkTreeNode 11 72 13 [3,1,0,8,5,12,6,11,7,2] [10] [] t201138 = true := by
  decide +kernel
def t201137 : CertTree := (.conflictDup 2 4 7 10)
theorem t201137_ok : checkTreeNode 11 72 13 [3,1,12,8,5,0,6,11,7,2] [10] [] t201137 = true := by
  decide +kernel
def t201136 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201136_ok : checkTreeNode 11 72 13 [3,1,0,8,5,0,6,11,7,2] [12,10] [] t201136 = true := by
  decide +kernel
def t201135 : CertTree := (.advance 3 5 t216808)
theorem t201135_ok : checkTreeNode 11 72 13 [3,1,0,8,5,11,6,12,7,2] [10] [] t201135 = true := by
  dsimp only [t201135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216808_ok]
  decide +kernel
def t201134 : CertTree := (.conflictDup 0 3 4 6)
theorem t201134_ok : checkTreeNode 11 72 13 [3,1,12,8,5,11,6,0,7,2] [10] [] t201134 = true := by
  decide +kernel
def t201133 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201133_ok : checkTreeNode 11 72 13 [3,1,0,8,5,11,6,0,7,2] [12,10] [] t201133 = true := by
  decide +kernel
def t201132 : CertTree := (.branch false t216806 [(2,t216807)])
theorem t201132_ok : checkTreeNode 11 72 13 [3,1,0,10,5,11,6,12,7,2] [8] [] t201132 = true := by
  dsimp only [t201132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216806_ok,t216807_ok]
  decide +kernel
def t201131 : CertTree := (.conflictDup 2 4 4 7)
theorem t201131_ok : checkTreeNode 11 72 13 [3,1,12,10,5,11,6,0,7,2] [8] [] t201131 = true := by
  decide +kernel
def t201130 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201130_ok : checkTreeNode 11 72 13 [3,1,0,10,5,11,6,0,7,2] [12,8] [] t201130 = true := by
  decide +kernel
def t201129 : CertTree := (.advance 5 7 t216805)
theorem t201129_ok : checkTreeNode 11 72 13 [3,1,0,10,5,7,6,8,9,2] [] [] t201129 = true := by
  dsimp only [t201129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216805_ok]
  decide +kernel
def t201128 : CertTree := (.branch false t216803 [(2,t216804)])
theorem t201128_ok : checkTreeNode 11 72 13 [3,1,0,7,5,10,6,8,9,2] [] [] t201128 = true := by
  dsimp only [t201128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216803_ok,t216804_ok]
  decide +kernel
def t201127 : CertTree := (.branch false t216800 [(3,t216801),(5,t216802)])
theorem t201127_ok : checkTreeNode 11 72 13 [3,1,7,0,5,0,6,9,10,2] [] [] t201127 = true := by
  dsimp only [t201127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216800_ok,t216801_ok,t216802_ok]
  decide +kernel
def t201126 : CertTree := (.conflictDup 4 6 8 10)
theorem t201126_ok : checkTreeNode 11 72 13 [3,1,7,0,5,9,6,10,12,2] [] [] t201126 = true := by
  decide +kernel
def t201125 : CertTree := (.conflictDup 1 5 5 8)
theorem t201125_ok : checkTreeNode 11 72 13 [3,1,7,12,5,9,6,10,0,2] [] [] t201125 = true := by
  decide +kernel
def t201124 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201124_ok : checkTreeNode 11 72 13 [3,1,7,0,5,9,6,10,0,2] [12] [] t201124 = true := by
  decide +kernel
def t174581 : CertTree := (.conflictDup 6 8 8 10)
theorem t174581_ok : checkTreeNode 11 72 12 [3,1,8,0,5,10,7,6,11,2] [] [] t174581 = true := by
  decide +kernel
def t174580 : CertTree := (.conflictDup 0 4 5 8)
theorem t174580_ok : checkTreeNode 11 72 12 [3,1,8,11,5,10,7,6,0,2] [] [] t174580 = true := by
  decide +kernel
def t174579 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t174579_ok : checkTreeNode 11 72 12 [3,1,8,0,5,10,7,6,0,2] [11] [] t174579 = true := by
  decide +kernel
def t174578 : CertTree := (.conflictDup 6 8 8 10)
theorem t174578_ok : checkTreeNode 11 72 12 [3,1,8,10,5,0,7,6,11,2] [] [] t174578 = true := by
  decide +kernel
def t174577 : CertTree := (.conflictDup 1 5 5 8)
theorem t174577_ok : checkTreeNode 11 72 12 [3,1,8,10,5,11,7,6,0,2] [] [] t174577 = true := by
  decide +kernel
def t174576 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t174576_ok : checkTreeNode 11 72 12 [3,1,8,10,5,0,7,6,0,2] [11] [] t174576 = true := by
  decide +kernel
def t174575 : CertTree := (.conflictDup 0 3 8 10)
theorem t174575_ok : checkTreeNode 11 72 12 [3,1,9,0,5,7,8,6,11,2] [] [] t174575 = true := by
  decide +kernel
def t174574 : CertTree := (.conflictDup 1 4 5 8)
theorem t174574_ok : checkTreeNode 11 72 12 [3,1,9,11,5,7,8,6,0,2] [] [] t174574 = true := by
  decide +kernel
def t174573 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t174573_ok : checkTreeNode 11 72 12 [3,1,9,0,5,7,8,6,0,2] [11] [] t174573 = true := by
  decide +kernel
def t174572 : CertTree := (.conflictDup 4 6 7 10)
theorem t174572_ok : checkTreeNode 11 72 12 [3,1,0,7,5,11,9,6,8,2] [] [] t174572 = true := by
  decide +kernel
def t174571 : CertTree := (.conflictDup 2 5 6 9)
theorem t174571_ok : checkTreeNode 11 72 12 [3,1,11,7,5,0,9,6,8,2] [] [] t174571 = true := by
  decide +kernel
def t174570 : CertTree := (.dual 2 [(1,p 0xd18c50e18c4)] [])
theorem t174570_ok : checkTreeNode 11 72 12 [3,1,0,7,5,0,9,6,8,2] [11] [] t174570 = true := by
  decide +kernel
def t174569 : CertTree := (.advance 3 5 t201160)
theorem t174569_ok : checkTreeNode 11 72 12 [3,1,0,7,5,8,10,6,9,2] [] [] t174569 = true := by
  dsimp only [t174569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201160_ok]
  decide +kernel
def t174568 : CertTree := (.advance 8 10 t201159)
theorem t174568_ok : checkTreeNode 11 72 12 [3,1,7,0,5,0,9,6,10,2] [] [] t174568 = true := by
  dsimp only [t174568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201159_ok]
  decide +kernel
def t174567 : CertTree := (.advance 8 10 t201158)
theorem t174567_ok : checkTreeNode 11 72 12 [3,1,7,0,5,9,0,6,10,2] [] [] t174567 = true := by
  dsimp only [t174567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201158_ok]
  decide +kernel
def t174566 : CertTree := (.branch false t201155 [(3,t201156),(8,t201157)])
theorem t174566_ok : checkTreeNode 11 72 12 [3,1,7,0,5,9,10,6,0,2] [] [] t174566 = true := by
  dsimp only [t174566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201155_ok,t201156_ok,t201157_ok]
  decide +kernel
def t174565 : CertTree := (.branch false t201153 [(2,t201154)])
theorem t174565_ok : checkTreeNode 11 72 12 [3,1,0,10,5,8,6,11,7,2] [] [] t174565 = true := by
  dsimp only [t174565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201153_ok,t201154_ok]
  decide +kernel
def t174564 : CertTree := (.conflictDup 0 3 3 5)
theorem t174564_ok : checkTreeNode 11 72 12 [3,1,11,10,5,8,6,0,7,2] [] [] t174564 = true := by
  decide +kernel
def t174563 : CertTree := (.branch false t201150 [(2,t201151),(7,t201152)])
theorem t174563_ok : checkTreeNode 11 72 12 [3,1,0,10,5,8,6,0,7,2] [11] [] t174563 = true := by
  dsimp only [t174563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201150_ok,t201151_ok,t201152_ok]
  decide +kernel
def t174562 : CertTree := (.conflictDup 5 7 7 9)
theorem t174562_ok : checkTreeNode 11 72 12 [3,1,0,8,5,11,6,10,7,2] [] [] t174562 = true := by
  decide +kernel
def t174561 : CertTree := (.conflictDup 2 4 7 10)
theorem t174561_ok : checkTreeNode 11 72 12 [3,1,11,8,5,0,6,10,7,2] [] [] t174561 = true := by
  decide +kernel
def t174560 : CertTree := (.branch false t201147 [(2,t201148),(5,t201149)])
theorem t174560_ok : checkTreeNode 11 72 12 [3,1,0,8,5,0,6,10,7,2] [11] [] t174560 = true := by
  dsimp only [t174560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201147_ok,t201148_ok,t201149_ok]
  decide +kernel
def t174559 : CertTree := (.branch false t201145 [(2,t201146)])
theorem t174559_ok : checkTreeNode 11 72 12 [3,1,0,8,5,10,6,11,7,2] [] [] t174559 = true := by
  dsimp only [t174559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201145_ok,t201146_ok]
  decide +kernel
def t174558 : CertTree := (.conflictDup 0 3 4 6)
theorem t174558_ok : checkTreeNode 11 72 12 [3,1,11,8,5,10,6,0,7,2] [] [] t174558 = true := by
  decide +kernel
def t174557 : CertTree := (.branch false t201142 [(2,t201143),(7,t201144)])
theorem t174557_ok : checkTreeNode 11 72 12 [3,1,0,8,5,10,6,0,7,2] [11] [] t174557 = true := by
  dsimp only [t174557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201142_ok,t201143_ok,t201144_ok]
  decide +kernel
def t174556 : CertTree := (.branch false t201139 [(5,t201140),(7,t201141)])
theorem t174556_ok : checkTreeNode 11 72 12 [3,1,10,8,5,0,6,0,7,2] [] [] t174556 = true := by
  dsimp only [t174556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201139_ok,t201140_ok,t201141_ok]
  decide +kernel
def t174555 : CertTree := (.branch false t201136 [(2,t201137),(5,t201138)])
theorem t174555_ok : checkTreeNode 11 72 12 [3,1,0,8,5,0,6,11,7,2] [10] [] t174555 = true := by
  dsimp only [t174555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201136_ok,t201137_ok,t201138_ok]
  decide +kernel
def t174554 : CertTree := (.branch false t201133 [(2,t201134),(7,t201135)])
theorem t174554_ok : checkTreeNode 11 72 12 [3,1,0,8,5,11,6,0,7,2] [10] [] t174554 = true := by
  dsimp only [t174554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201133_ok,t201134_ok,t201135_ok]
  decide +kernel
def t174553 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t174553_ok : checkTreeNode 11 72 12 [3,1,11,8,5,0,6,0,7,2] [10] [] t174553 = true := by
  decide +kernel
def t174552 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174552_ok : checkTreeNode 11 72 12 [3,1,0,8,5,0,6,0,7,2] [11,10] [] t174552 = true := by
  decide +kernel
def t174551 : CertTree := (.dual 8 [(1,p 0x44731431882c518820c2)] [])
theorem t174551_ok : checkTreeNode 11 72 12 [3,1,0,10,5,0,6,11,7,2] [8] [] t174551 = true := by
  decide +kernel
def t174550 : CertTree := (.branch false t201130 [(2,t201131),(7,t201132)])
theorem t174550_ok : checkTreeNode 11 72 12 [3,1,0,10,5,11,6,0,7,2] [8] [] t174550 = true := by
  dsimp only [t174550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201130_ok,t201131_ok,t201132_ok]
  decide +kernel
def t174549 : CertTree := (.conflictDup 0 3 3 5)
theorem t174549_ok : checkTreeNode 11 72 12 [3,1,11,10,5,0,6,0,7,2] [8] [] t174549 = true := by
  decide +kernel
def t174548 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174548_ok : checkTreeNode 11 72 12 [3,1,0,10,5,0,6,0,7,2] [11,8] [] t174548 = true := by
  decide +kernel
def t174547 : CertTree := (.conflictDup 5 7 7 10)
theorem t174547_ok : checkTreeNode 11 72 12 [3,1,0,9,5,11,6,7,8,2] [] [] t174547 = true := by
  decide +kernel
def t174546 : CertTree := (.conflictDup 0 3 7 9)
theorem t174546_ok : checkTreeNode 11 72 12 [3,1,11,9,5,0,6,7,8,2] [] [] t174546 = true := by
  decide +kernel
def t174545 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t174545_ok : checkTreeNode 11 72 12 [3,1,0,9,5,0,6,7,8,2] [11] [] t174545 = true := by
  decide +kernel
def t174544 : CertTree := (.conflictDup 6 8 8 10)
theorem t174544_ok : checkTreeNode 11 72 12 [3,1,8,0,5,10,6,7,11,2] [] [] t174544 = true := by
  decide +kernel
def t174543 : CertTree := (.conflictDup 0 4 5 8)
theorem t174543_ok : checkTreeNode 11 72 12 [3,1,8,11,5,10,6,7,0,2] [] [] t174543 = true := by
  decide +kernel
def t174542 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t174542_ok : checkTreeNode 11 72 12 [3,1,8,0,5,10,6,7,0,2] [11] [] t174542 = true := by
  decide +kernel
def t174541 : CertTree := (.conflictDup 6 8 8 10)
theorem t174541_ok : checkTreeNode 11 72 12 [3,1,8,10,5,0,6,7,11,2] [] [] t174541 = true := by
  decide +kernel
def t174540 : CertTree := (.conflictDup 1 5 5 8)
theorem t174540_ok : checkTreeNode 11 72 12 [3,1,8,10,5,11,6,7,0,2] [] [] t174540 = true := by
  decide +kernel
def t174539 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t174539_ok : checkTreeNode 11 72 12 [3,1,8,10,5,0,6,7,0,2] [11] [] t174539 = true := by
  decide +kernel
def t174538 : CertTree := (.conflictDup 3 6 6 9)
theorem t174538_ok : checkTreeNode 11 72 12 [3,1,0,11,5,7,6,9,8,2] [] [] t174538 = true := by
  decide +kernel
def t174537 : CertTree := (.conflictDup 0 3 6 8)
theorem t174537_ok : checkTreeNode 11 72 12 [3,1,11,0,5,7,6,9,8,2] [] [] t174537 = true := by
  decide +kernel
def t174536 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t174536_ok : checkTreeNode 11 72 12 [3,1,0,0,5,7,6,9,8,2] [11] [] t174536 = true := by
  decide +kernel
def t174535 : CertTree := (.conflictDup 3 6 7 10)
theorem t174535_ok : checkTreeNode 11 72 12 [3,1,0,9,5,7,6,11,8,2] [] [] t174535 = true := by
  decide +kernel
def t174534 : CertTree := (.conflictDup 1 3 4 6)
theorem t174534_ok : checkTreeNode 11 72 12 [3,1,11,9,5,7,6,0,8,2] [] [] t174534 = true := by
  decide +kernel
def t174533 : CertTree := (.dual 10000 [(3333,p 0x42101c318818c2),(6667,p 0x4210)] [])
theorem t174533_ok : checkTreeNode 11 72 12 [3,1,0,9,5,7,6,0,8,2] [11] [] t174533 = true := by
  decide +kernel
def t174532 : CertTree := (.advance 4 6 t201129)
theorem t174532_ok : checkTreeNode 11 72 12 [3,1,0,10,5,7,6,8,9,2] [] [] t174532 = true := by
  dsimp only [t174532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201129_ok]
  decide +kernel
def t174531 : CertTree := (.conflictDup 5 7 7 9)
theorem t174531_ok : checkTreeNode 11 72 12 [3,1,0,7,5,11,6,9,8,2] [] [] t174531 = true := by
  decide +kernel
def t174530 : CertTree := (.conflictDup 1 4 7 10)
theorem t174530_ok : checkTreeNode 11 72 12 [3,1,11,7,5,0,6,9,8,2] [] [] t174530 = true := by
  decide +kernel
def t174529 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t174529_ok : checkTreeNode 11 72 12 [3,1,0,7,5,0,6,9,8,2] [11] [] t174529 = true := by
  decide +kernel
def t174528 : CertTree := (.conflictDup 3 6 7 10)
theorem t174528_ok : checkTreeNode 11 72 12 [3,1,0,7,5,9,6,11,8,2] [] [] t174528 = true := by
  decide +kernel
def t174527 : CertTree := (.conflictDup 0 3 5 7)
theorem t174527_ok : checkTreeNode 11 72 12 [3,1,11,7,5,9,6,0,8,2] [] [] t174527 = true := by
  decide +kernel
def t174526 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t174526_ok : checkTreeNode 11 72 12 [3,1,0,7,5,9,6,0,8,2] [11] [] t174526 = true := by
  decide +kernel
def t174525 : CertTree := (.advance 3 5 t201128)
theorem t174525_ok : checkTreeNode 11 72 12 [3,1,0,7,5,10,6,8,9,2] [] [] t174525 = true := by
  dsimp only [t174525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201128_ok]
  decide +kernel
def t174524 : CertTree := (.advance 8 10 t201127)
theorem t174524_ok : checkTreeNode 11 72 12 [3,1,7,0,5,0,6,9,10,2] [] [] t174524 = true := by
  dsimp only [t174524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201127_ok]
  decide +kernel
def t174523 : CertTree := (.branch false t201124 [(3,t201125),(8,t201126)])
theorem t174523_ok : checkTreeNode 11 72 12 [3,1,7,0,5,9,6,10,0,2] [] [] t174523 = true := by
  dsimp only [t174523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201124_ok,t201125_ok,t201126_ok]
  decide +kernel
def t139892 : CertTree := (.conflictDup 4 6 7 10)
theorem t139892_ok : checkTreeNode 11 72 11 [3,1,0,0,5,10,8,6,7,2] [] [] t139892 = true := by
  decide +kernel
def t139891 : CertTree := (.conflictDup 3 5 7 10)
theorem t139891_ok : checkTreeNode 11 72 11 [3,1,0,10,5,0,8,6,7,2] [] [] t139891 = true := by
  decide +kernel
def t139890 : CertTree := (.conflictDup 0 3 6 8)
theorem t139890_ok : checkTreeNode 11 72 11 [3,1,10,0,5,0,8,6,7,2] [] [] t139890 = true := by
  decide +kernel
def t139889 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t139889_ok : checkTreeNode 11 72 11 [3,1,0,0,5,0,8,6,7,2] [10] [] t139889 = true := by
  decide +kernel
def t139888 : CertTree := (.conflictDup 0 3 8 10)
theorem t139888_ok : checkTreeNode 11 72 11 [3,1,8,0,5,0,7,6,10,2] [] [] t139888 = true := by
  decide +kernel
def t139887 : CertTree := (.branch false t174579 [(3,t174580),(8,t174581)])
theorem t139887_ok : checkTreeNode 11 72 11 [3,1,8,0,5,10,7,6,0,2] [] [] t139887 = true := by
  dsimp only [t139887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174579_ok,t174580_ok,t174581_ok]
  decide +kernel
def t139886 : CertTree := (.branch false t174576 [(5,t174577),(8,t174578)])
theorem t139886_ok : checkTreeNode 11 72 11 [3,1,8,10,5,0,7,6,0,2] [] [] t139886 = true := by
  dsimp only [t139886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174576_ok,t174577_ok,t174578_ok]
  decide +kernel
def t139885 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t139885_ok : checkTreeNode 11 72 11 [3,1,8,0,5,0,7,6,0,2] [10] [] t139885 = true := by
  decide +kernel
def t139884 : CertTree := (.branch false t174573 [(3,t174574),(8,t174575)])
theorem t139884_ok : checkTreeNode 11 72 11 [3,1,9,0,5,7,8,6,0,2] [] [] t139884 = true := by
  dsimp only [t139884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174573_ok,t174574_ok,t174575_ok]
  decide +kernel
def t139883 : CertTree := (.conflictDup 5 7 7 10)
theorem t139883_ok : checkTreeNode 11 72 11 [3,1,0,8,5,7,10,6,9,2] [] [] t139883 = true := by
  decide +kernel
def t139882 : CertTree := (.conflictDup 1 3 8 10)
theorem t139882_ok : checkTreeNode 11 72 11 [3,1,10,8,5,7,0,6,9,2] [] [] t139882 = true := by
  decide +kernel
def t139881 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4),(1,p 0x39ce)] [])
theorem t139881_ok : checkTreeNode 11 72 11 [3,1,0,8,5,7,0,6,9,2] [10] [] t139881 = true := by
  decide +kernel
def t139880 : CertTree := (.conflictDup 4 6 8 10)
theorem t139880_ok : checkTreeNode 11 72 11 [3,1,0,8,5,7,9,6,10,2] [] [] t139880 = true := by
  decide +kernel
def t139879 : CertTree := (.conflictDup 0 4 5 8)
theorem t139879_ok : checkTreeNode 11 72 11 [3,1,10,8,5,7,9,6,0,2] [] [] t139879 = true := by
  decide +kernel
def t139878 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139878_ok : checkTreeNode 11 72 11 [3,1,0,8,5,7,9,6,0,2] [10] [] t139878 = true := by
  decide +kernel
def t139877 : CertTree := (.branch false t174570 [(2,t174571),(5,t174572)])
theorem t139877_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,9,6,8,2] [] [] t139877 = true := by
  dsimp only [t139877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174570_ok,t174571_ok,t174572_ok]
  decide +kernel
def t139876 : CertTree := (.conflictDup 4 6 7 9)
theorem t139876_ok : checkTreeNode 11 72 11 [3,1,0,7,5,10,8,6,9,2] [] [] t139876 = true := by
  decide +kernel
def t139875 : CertTree := (.conflictDup 1 3 8 10)
theorem t139875_ok : checkTreeNode 11 72 11 [3,1,10,7,5,0,8,6,9,2] [] [] t139875 = true := by
  decide +kernel
def t139874 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t139874_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,8,6,9,2] [10] [] t139874 = true := by
  decide +kernel
def t139873 : CertTree := (.advance 8 10 t174569)
theorem t139873_ok : checkTreeNode 11 72 11 [3,1,0,7,5,8,10,6,9,2] [] [] t139873 = true := by
  dsimp only [t139873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174569_ok]
  decide +kernel
def t139872 : CertTree := (.conflictDup 1 3 8 10)
theorem t139872_ok : checkTreeNode 11 72 11 [3,1,10,7,5,8,0,6,9,2] [] [] t139872 = true := by
  decide +kernel
def t139871 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4),(1,p 0x39ce)] [])
theorem t139871_ok : checkTreeNode 11 72 11 [3,1,0,7,5,8,0,6,9,2] [10] [] t139871 = true := by
  decide +kernel
def t139870 : CertTree := (.conflictDup 3 5 8 10)
theorem t139870_ok : checkTreeNode 11 72 11 [3,1,0,7,5,8,9,6,10,2] [] [] t139870 = true := by
  decide +kernel
def t139869 : CertTree := (.conflictDup 1 5 5 8)
theorem t139869_ok : checkTreeNode 11 72 11 [3,1,10,7,5,8,9,6,0,2] [] [] t139869 = true := by
  decide +kernel
def t139868 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139868_ok : checkTreeNode 11 72 11 [3,1,0,7,5,8,9,6,0,2] [10] [] t139868 = true := by
  decide +kernel
def t139867 : CertTree := (.advance 0 3 t174568)
theorem t139867_ok : checkTreeNode 11 72 11 [3,1,7,0,5,0,9,6,10,2] [] [] t139867 = true := by
  dsimp only [t139867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174568_ok]
  decide +kernel
def t139866 : CertTree := (.conflictDup 4 6 6 8)
theorem t139866_ok : checkTreeNode 11 72 11 [3,1,7,0,5,10,9,6,0,2] [] [] t139866 = true := by
  decide +kernel
def t139865 : CertTree := (.conflictDup 3 5 6 8)
theorem t139865_ok : checkTreeNode 11 72 11 [3,1,7,10,5,0,9,6,0,2] [] [] t139865 = true := by
  decide +kernel
def t139864 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t139864_ok : checkTreeNode 11 72 11 [3,1,7,0,5,0,9,6,0,2] [10] [] t139864 = true := by
  decide +kernel
def t139863 : CertTree := (.advance 0 3 t174567)
theorem t139863_ok : checkTreeNode 11 72 11 [3,1,7,0,5,9,0,6,10,2] [] [] t139863 = true := by
  dsimp only [t139863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174567_ok]
  decide +kernel
def t139862 : CertTree := (.advance 0 3 t174566)
theorem t139862_ok : checkTreeNode 11 72 11 [3,1,7,0,5,9,10,6,0,2] [] [] t139862 = true := by
  dsimp only [t139862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174566_ok]
  decide +kernel
def t139861 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t139861_ok : checkTreeNode 11 72 11 [3,1,7,10,5,9,0,6,0,2] [] [] t139861 = true := by
  decide +kernel
def t139860 : CertTree := (.dual 9999 [(833,p 0x54a4a0a90730839468c41852082902),(1667,p 0x14948739c2108),(1667,p 0x94a439ce)] [])
theorem t139860_ok : checkTreeNode 11 72 11 [3,1,7,0,5,9,0,6,0,2] [10] [] t139860 = true := by
  decide +kernel
def t139859 : CertTree := (.conflictDup 4 6 7 9)
theorem t139859_ok : checkTreeNode 11 72 11 [3,1,0,0,5,10,6,8,7,2] [] [] t139859 = true := by
  decide +kernel
def t139858 : CertTree := (.conflictDup 3 5 7 9)
theorem t139858_ok : checkTreeNode 11 72 11 [3,1,0,10,5,0,6,8,7,2] [] [] t139858 = true := by
  decide +kernel
def t139857 : CertTree := (.conflictDup 0 3 6 8)
theorem t139857_ok : checkTreeNode 11 72 11 [3,1,10,0,5,0,6,8,7,2] [] [] t139857 = true := by
  decide +kernel
def t139856 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t139856_ok : checkTreeNode 11 72 11 [3,1,0,0,5,0,6,8,7,2] [10] [] t139856 = true := by
  decide +kernel
def t139855 : CertTree := (.conflictDup 4 7 7 10)
theorem t139855_ok : checkTreeNode 11 72 11 [3,1,0,0,5,8,6,10,7,2] [] [] t139855 = true := by
  decide +kernel
def t139854 : CertTree := (.branch false t174563 [(2,t174564),(7,t174565)])
theorem t139854_ok : checkTreeNode 11 72 11 [3,1,0,10,5,8,6,0,7,2] [] [] t139854 = true := by
  dsimp only [t139854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174563_ok,t174564_ok,t174565_ok]
  decide +kernel
def t139853 : CertTree := (.conflictDup 0 3 5 7)
theorem t139853_ok : checkTreeNode 11 72 11 [3,1,10,0,5,8,6,0,7,2] [] [] t139853 = true := by
  decide +kernel
def t139852 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t139852_ok : checkTreeNode 11 72 11 [3,1,0,0,5,8,6,0,7,2] [10] [] t139852 = true := by
  decide +kernel
def t139851 : CertTree := (.branch false t174560 [(2,t174561),(5,t174562)])
theorem t139851_ok : checkTreeNode 11 72 11 [3,1,0,8,5,0,6,10,7,2] [] [] t139851 = true := by
  dsimp only [t139851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174560_ok,t174561_ok,t174562_ok]
  decide +kernel
def t139850 : CertTree := (.branch false t174557 [(2,t174558),(7,t174559)])
theorem t139850_ok : checkTreeNode 11 72 11 [3,1,0,8,5,10,6,0,7,2] [] [] t139850 = true := by
  dsimp only [t139850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174557_ok,t174558_ok,t174559_ok]
  decide +kernel
def t139849 : CertTree := (.advance 1 3 t174556)
theorem t139849_ok : checkTreeNode 11 72 11 [3,1,10,8,5,0,6,0,7,2] [] [] t139849 = true := by
  dsimp only [t139849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174556_ok]
  decide +kernel
def t139848 : CertTree := (.branch false t174552 [(2,t174553),(5,t174554),(7,t174555)])
theorem t139848_ok : checkTreeNode 11 72 11 [3,1,0,8,5,0,6,0,7,2] [10] [] t139848 = true := by
  dsimp only [t139848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174552_ok,t174553_ok,t174554_ok,t174555_ok]
  decide +kernel
def t139847 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t139847_ok : checkTreeNode 11 72 11 [3,1,0,0,5,0,6,10,7,2] [8] [] t139847 = true := by
  decide +kernel
def t139846 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t139846_ok : checkTreeNode 11 72 11 [3,1,0,0,5,10,6,0,7,2] [8] [] t139846 = true := by
  decide +kernel
def t139845 : CertTree := (.branch false t174548 [(2,t174549),(5,t174550),(7,t174551)])
theorem t139845_ok : checkTreeNode 11 72 11 [3,1,0,10,5,0,6,0,7,2] [8] [] t139845 = true := by
  dsimp only [t139845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174548_ok,t174549_ok,t174550_ok,t174551_ok]
  decide +kernel
def t139844 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t139844_ok : checkTreeNode 11 72 11 [3,1,10,0,5,0,6,0,7,2] [8] [] t139844 = true := by
  decide +kernel
def t139843 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t139843_ok : checkTreeNode 11 72 11 [3,1,0,0,5,0,6,0,7,2] [10,8] [] t139843 = true := by
  decide +kernel
def t139842 : CertTree := (.branch false t174545 [(2,t174546),(5,t174547)])
theorem t139842_ok : checkTreeNode 11 72 11 [3,1,0,9,5,0,6,7,8,2] [] [] t139842 = true := by
  dsimp only [t139842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174545_ok,t174546_ok,t174547_ok]
  decide +kernel
def t139841 : CertTree := (.conflictDup 0 3 8 10)
theorem t139841_ok : checkTreeNode 11 72 11 [3,1,8,0,5,0,6,7,10,2] [] [] t139841 = true := by
  decide +kernel
def t139840 : CertTree := (.branch false t174542 [(3,t174543),(8,t174544)])
theorem t139840_ok : checkTreeNode 11 72 11 [3,1,8,0,5,10,6,7,0,2] [] [] t139840 = true := by
  dsimp only [t139840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174542_ok,t174543_ok,t174544_ok]
  decide +kernel
def t139839 : CertTree := (.branch false t174539 [(5,t174540),(8,t174541)])
theorem t139839_ok : checkTreeNode 11 72 11 [3,1,8,10,5,0,6,7,0,2] [] [] t139839 = true := by
  dsimp only [t139839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174539_ok,t174540_ok,t174541_ok]
  decide +kernel
def t139838 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t139838_ok : checkTreeNode 11 72 11 [3,1,8,0,5,0,6,7,0,2] [10] [] t139838 = true := by
  decide +kernel
def t139837 : CertTree := (.branch false t174536 [(2,t174537),(3,t174538)])
theorem t139837_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,6,9,8,2] [] [] t139837 = true := by
  dsimp only [t139837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174536_ok,t174537_ok,t174538_ok]
  decide +kernel
def t139836 : CertTree := (.branch false t174533 [(2,t174534),(7,t174535)])
theorem t139836_ok : checkTreeNode 11 72 11 [3,1,0,9,5,7,6,0,8,2] [] [] t139836 = true := by
  dsimp only [t139836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174533_ok,t174534_ok,t174535_ok]
  decide +kernel
def t139835 : CertTree := (.advance 8 10 t174532)
theorem t139835_ok : checkTreeNode 11 72 11 [3,1,0,10,5,7,6,8,9,2] [] [] t139835 = true := by
  dsimp only [t139835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174532_ok]
  decide +kernel
def t139834 : CertTree := (.conflictDup 1 3 8 10)
theorem t139834_ok : checkTreeNode 11 72 11 [3,1,10,0,5,7,6,8,9,2] [] [] t139834 = true := by
  decide +kernel
def t139833 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t139833_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,6,8,9,2] [10] [] t139833 = true := by
  decide +kernel
def t139832 : CertTree := (.branch false t174529 [(2,t174530),(5,t174531)])
theorem t139832_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,6,9,8,2] [] [] t139832 = true := by
  dsimp only [t139832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174529_ok,t174530_ok,t174531_ok]
  decide +kernel
def t139831 : CertTree := (.branch false t174526 [(2,t174527),(7,t174528)])
theorem t139831_ok : checkTreeNode 11 72 11 [3,1,0,7,5,9,6,0,8,2] [] [] t139831 = true := by
  dsimp only [t139831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174526_ok,t174527_ok,t174528_ok]
  decide +kernel
def t139830 : CertTree := (.advance 8 10 t174525)
theorem t139830_ok : checkTreeNode 11 72 11 [3,1,0,7,5,10,6,8,9,2] [] [] t139830 = true := by
  dsimp only [t139830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174525_ok]
  decide +kernel
def t139829 : CertTree := (.conflictDup 1 3 8 10)
theorem t139829_ok : checkTreeNode 11 72 11 [3,1,10,7,5,0,6,8,9,2] [] [] t139829 = true := by
  decide +kernel
def t139828 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t139828_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,6,8,9,2] [10] [] t139828 = true := by
  decide +kernel
def t139827 : CertTree := (.conflictDup 4 7 7 9)
theorem t139827_ok : checkTreeNode 11 72 11 [3,1,0,7,5,8,6,10,9,2] [] [] t139827 = true := by
  decide +kernel
def t139826 : CertTree := (.conflictDup 1 3 8 10)
theorem t139826_ok : checkTreeNode 11 72 11 [3,1,10,7,5,8,6,0,9,2] [] [] t139826 = true := by
  decide +kernel
def t139825 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t139825_ok : checkTreeNode 11 72 11 [3,1,0,7,5,8,6,0,9,2] [10] [] t139825 = true := by
  decide +kernel
def t139824 : CertTree := (.conflictDup 3 5 8 10)
theorem t139824_ok : checkTreeNode 11 72 11 [3,1,0,7,5,8,6,9,10,2] [] [] t139824 = true := by
  decide +kernel
def t139823 : CertTree := (.conflictDup 1 5 5 8)
theorem t139823_ok : checkTreeNode 11 72 11 [3,1,10,7,5,8,6,9,0,2] [] [] t139823 = true := by
  decide +kernel
def t139822 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139822_ok : checkTreeNode 11 72 11 [3,1,0,7,5,8,6,9,0,2] [10] [] t139822 = true := by
  decide +kernel
def t139821 : CertTree := (.advance 0 3 t174524)
theorem t139821_ok : checkTreeNode 11 72 11 [3,1,7,0,5,0,6,9,10,2] [] [] t139821 = true := by
  dsimp only [t139821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174524_ok]
  decide +kernel
def t139820 : CertTree := (.conflictDup 4 6 6 8)
theorem t139820_ok : checkTreeNode 11 72 11 [3,1,7,0,5,10,6,9,0,2] [] [] t139820 = true := by
  decide +kernel
def t139819 : CertTree := (.conflictDup 3 5 6 8)
theorem t139819_ok : checkTreeNode 11 72 11 [3,1,7,10,5,0,6,9,0,2] [] [] t139819 = true := by
  decide +kernel
def t139818 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t139818_ok : checkTreeNode 11 72 11 [3,1,7,0,5,0,6,9,0,2] [10] [] t139818 = true := by
  decide +kernel
def t139817 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t139817_ok : checkTreeNode 11 72 11 [3,1,7,0,5,9,6,0,10,2] [] [] t139817 = true := by
  decide +kernel
def t139816 : CertTree := (.advance 0 3 t174523)
theorem t139816_ok : checkTreeNode 11 72 11 [3,1,7,0,5,9,6,10,0,2] [] [] t139816 = true := by
  dsimp only [t139816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174523_ok]
  decide +kernel
def t139815 : CertTree := (.conflictDup 3 5 5 7)
theorem t139815_ok : checkTreeNode 11 72 11 [3,1,7,10,5,9,6,0,0,2] [] [] t139815 = true := by
  decide +kernel
def t139814 : CertTree := (.dual 10005 [(417,p 0x555290714830a41488e41872083902),(2291,p 0x1544841c2108),(625,p 0xa4a42108)] [])
theorem t139814_ok : checkTreeNode 11 72 11 [3,1,7,0,5,9,6,0,0,2] [10] [] t139814 = true := by
  decide +kernel
def t100765 : CertTree := (.branch false t139889 [(2,t139890),(3,t139891),(5,t139892)])
theorem t100765_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,8,6,7,2] [] [] t100765 = true := by
  dsimp only [t100765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139889_ok,t139890_ok,t139891_ok,t139892_ok]
  decide +kernel
def t100764 : CertTree := (.conflictDup 5 7 7 10)
theorem t100764_ok : checkTreeNode 11 72 10 [3,1,0,0,5,9,7,6,8,2] [] [] t100764 = true := by
  decide +kernel
def t100763 : CertTree := (.conflictDup 3 5 7 9)
theorem t100763_ok : checkTreeNode 11 72 10 [3,1,0,9,5,0,7,6,8,2] [] [] t100763 = true := by
  decide +kernel
def t100762 : CertTree := (.conflictDup 1 3 8 10)
theorem t100762_ok : checkTreeNode 11 72 10 [3,1,9,0,5,0,7,6,8,2] [] [] t100762 = true := by
  decide +kernel
def t100761 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100761_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,7,6,8,2] [9] [] t100761 = true := by
  decide +kernel
def t100760 : CertTree := (.branch false t139885 [(3,t139886),(5,t139887),(8,t139888)])
theorem t100760_ok : checkTreeNode 11 72 10 [3,1,8,0,5,0,7,6,0,2] [] [] t100760 = true := by
  dsimp only [t100760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139885_ok,t139886_ok,t139887_ok,t139888_ok]
  decide +kernel
def t100759 : CertTree := (.conflictDup 5 7 7 10)
theorem t100759_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,9,6,8,2] [] [] t100759 = true := by
  decide +kernel
def t100758 : CertTree := (.conflictDup 3 5 7 9)
theorem t100758_ok : checkTreeNode 11 72 10 [3,1,0,9,5,7,0,6,8,2] [] [] t100758 = true := by
  decide +kernel
def t100757 : CertTree := (.conflictDup 1 3 8 10)
theorem t100757_ok : checkTreeNode 11 72 10 [3,1,9,0,5,7,0,6,8,2] [] [] t100757 = true := by
  decide +kernel
def t100756 : CertTree := (.dual 2 [(1,p 0x739c58e18c4),(1,p 0x39ce)] [])
theorem t100756_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,0,6,8,2] [9] [] t100756 = true := by
  decide +kernel
def t100755 : CertTree := (.conflictDup 5 7 7 9)
theorem t100755_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,8,6,9,2] [] [] t100755 = true := by
  decide +kernel
def t100754 : CertTree := (.conflictDup 3 5 6 8)
theorem t100754_ok : checkTreeNode 11 72 10 [3,1,0,9,5,7,8,6,0,2] [] [] t100754 = true := by
  decide +kernel
def t100753 : CertTree := (.advance 1 3 t139884)
theorem t100753_ok : checkTreeNode 11 72 10 [3,1,9,0,5,7,8,6,0,2] [] [] t100753 = true := by
  dsimp only [t100753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139884_ok]
  decide +kernel
def t100752 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t100752_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,8,6,0,2] [9] [] t100752 = true := by
  decide +kernel
def t100751 : CertTree := (.branch false t139881 [(2,t139882),(6,t139883)])
theorem t100751_ok : checkTreeNode 11 72 10 [3,1,0,8,5,7,0,6,9,2] [] [] t100751 = true := by
  dsimp only [t100751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139881_ok,t139882_ok,t139883_ok]
  decide +kernel
def t100750 : CertTree := (.branch false t139878 [(2,t139879),(8,t139880)])
theorem t100750_ok : checkTreeNode 11 72 10 [3,1,0,8,5,7,9,6,0,2] [] [] t100750 = true := by
  dsimp only [t100750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139878_ok,t139879_ok,t139880_ok]
  decide +kernel
def t100749 : CertTree := (.conflictDup 0 3 3 5)
theorem t100749_ok : checkTreeNode 11 72 10 [3,1,9,8,5,7,0,6,0,2] [] [] t100749 = true := by
  decide +kernel
def t100748 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t100748_ok : checkTreeNode 11 72 10 [3,1,0,8,5,7,0,6,0,2] [9] [] t100748 = true := by
  decide +kernel
def t100747 : CertTree := (.advance 8 10 t139877)
theorem t100747_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,9,6,8,2] [] [] t100747 = true := by
  dsimp only [t100747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139877_ok]
  decide +kernel
def t100746 : CertTree := (.conflictDup 4 6 7 9)
theorem t100746_ok : checkTreeNode 11 72 10 [3,1,0,7,5,9,0,6,8,2] [] [] t100746 = true := by
  decide +kernel
def t100745 : CertTree := (.conflictDup 1 3 8 10)
theorem t100745_ok : checkTreeNode 11 72 10 [3,1,9,7,5,0,0,6,8,2] [] [] t100745 = true := by
  decide +kernel
def t100744 : CertTree := (.dual 2 [(1,p 0xf18c60e18c4),(1,p 0x1e318c)] [])
theorem t100744_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,0,6,8,2] [9] [] t100744 = true := by
  decide +kernel
def t100743 : CertTree := (.branch false t139874 [(2,t139875),(5,t139876)])
theorem t100743_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,8,6,9,2] [] [] t100743 = true := by
  dsimp only [t100743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139874_ok,t139875_ok,t139876_ok]
  decide +kernel
def t100742 : CertTree := (.conflictDup 4 6 6 8)
theorem t100742_ok : checkTreeNode 11 72 10 [3,1,0,7,5,9,8,6,0,2] [] [] t100742 = true := by
  decide +kernel
def t100741 : CertTree := (.dual 10000 [(147,p 0x2a5250292722418a1cc40c61863083182),(1029,p 0x54a4a0524e4473143188),(736,p 0x2a52503463143188)] [])
theorem t100741_ok : checkTreeNode 11 72 10 [3,1,9,7,5,0,8,6,0,2] [] [] t100741 = true := by
  decide +kernel
def t100740 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t100740_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,8,6,0,2] [9] [] t100740 = true := by
  decide +kernel
def t100739 : CertTree := (.branch false t139871 [(2,t139872),(6,t139873)])
theorem t100739_ok : checkTreeNode 11 72 10 [3,1,0,7,5,8,0,6,9,2] [] [] t100739 = true := by
  dsimp only [t100739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139871_ok,t139872_ok,t139873_ok]
  decide +kernel
def t100738 : CertTree := (.branch false t139868 [(2,t139869),(8,t139870)])
theorem t100738_ok : checkTreeNode 11 72 10 [3,1,0,7,5,8,9,6,0,2] [] [] t100738 = true := by
  dsimp only [t100738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139868_ok,t139869_ok,t139870_ok]
  decide +kernel
def t100737 : CertTree := (.conflictDup 0 3 4 6)
theorem t100737_ok : checkTreeNode 11 72 10 [3,1,9,7,5,8,0,6,0,2] [] [] t100737 = true := by
  decide +kernel
def t100736 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839439c834518828c2),(1,p 0xa4a439ce)] [])
theorem t100736_ok : checkTreeNode 11 72 10 [3,1,0,7,5,8,0,6,0,2] [9] [] t100736 = true := by
  decide +kernel
def t100735 : CertTree := (.conflictDup 0 3 8 10)
theorem t100735_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,0,6,9,2] [] [] t100735 = true := by
  decide +kernel
def t100734 : CertTree := (.branch false t139864 [(3,t139865),(5,t139866),(8,t139867)])
theorem t100734_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,9,6,0,2] [] [] t100734 = true := by
  dsimp only [t100734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139864_ok,t139865_ok,t139866_ok,t139867_ok]
  decide +kernel
def t100733 : CertTree := (.branch false t139860 [(3,t139861),(6,t139862),(8,t139863)])
theorem t100733_ok : checkTreeNode 11 72 10 [3,1,7,0,5,9,0,6,0,2] [] [] t100733 = true := by
  dsimp only [t100733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139860_ok,t139861_ok,t139862_ok,t139863_ok]
  decide +kernel
def t100732 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t100732_ok : checkTreeNode 11 72 10 [3,1,7,9,5,0,0,6,0,2] [] [] t100732 = true := by
  decide +kernel
def t100731 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t100731_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,0,6,0,2] [9] [] t100731 = true := by
  decide +kernel
def t100730 : CertTree := (.branch false t139856 [(2,t139857),(3,t139858),(5,t139859)])
theorem t100730_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,6,8,7,2] [] [] t100730 = true := by
  dsimp only [t100730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139856_ok,t139857_ok,t139858_ok,t139859_ok]
  decide +kernel
def t100729 : CertTree := (.branch false t139852 [(2,t139853),(3,t139854),(7,t139855)])
theorem t100729_ok : checkTreeNode 11 72 10 [3,1,0,0,5,8,6,0,7,2] [] [] t100729 = true := by
  dsimp only [t100729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139852_ok,t139853_ok,t139854_ok,t139855_ok]
  decide +kernel
def t100728 : CertTree := (.branch false t139848 [(2,t139849),(5,t139850),(7,t139851)])
theorem t100728_ok : checkTreeNode 11 72 10 [3,1,0,8,5,0,6,0,7,2] [] [] t100728 = true := by
  dsimp only [t100728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139848_ok,t139849_ok,t139850_ok,t139851_ok]
  decide +kernel
def t100727 : CertTree := (.branch false t139843 [(2,t139844),(3,t139845),(5,t139846),(7,t139847)])
theorem t100727_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,6,0,7,2] [8] [] t100727 = true := by
  dsimp only [t100727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139843_ok,t139844_ok,t139845_ok,t139846_ok,t139847_ok]
  decide +kernel
def t100726 : CertTree := (.conflictDup 5 7 7 9)
theorem t100726_ok : checkTreeNode 11 72 10 [3,1,0,0,5,9,6,7,8,2] [] [] t100726 = true := by
  decide +kernel
def t100725 : CertTree := (.advance 8 10 t139842)
theorem t100725_ok : checkTreeNode 11 72 10 [3,1,0,9,5,0,6,7,8,2] [] [] t100725 = true := by
  dsimp only [t100725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139842_ok]
  decide +kernel
def t100724 : CertTree := (.conflictDup 1 3 8 10)
theorem t100724_ok : checkTreeNode 11 72 10 [3,1,9,0,5,0,6,7,8,2] [] [] t100724 = true := by
  decide +kernel
def t100723 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100723_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,6,7,8,2] [9] [] t100723 = true := by
  decide +kernel
def t100722 : CertTree := (.branch false t139838 [(3,t139839),(5,t139840),(8,t139841)])
theorem t100722_ok : checkTreeNode 11 72 10 [3,1,8,0,5,0,6,7,0,2] [] [] t100722 = true := by
  dsimp only [t100722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139838_ok,t139839_ok,t139840_ok,t139841_ok]
  decide +kernel
def t100721 : CertTree := (.advance 8 10 t139837)
theorem t100721_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,6,9,8,2] [] [] t100721 = true := by
  dsimp only [t100721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139837_ok]
  decide +kernel
def t100720 : CertTree := (.advance 8 10 t139836)
theorem t100720_ok : checkTreeNode 11 72 10 [3,1,0,9,5,7,6,0,8,2] [] [] t100720 = true := by
  dsimp only [t100720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139836_ok]
  decide +kernel
def t100719 : CertTree := (.conflictDup 1 3 8 10)
theorem t100719_ok : checkTreeNode 11 72 10 [3,1,9,0,5,7,6,0,8,2] [] [] t100719 = true := by
  decide +kernel
def t100718 : CertTree := (.dual 10001 [(667,p 0x15290710830d1c318818c2),(2666,p 0x890838b1c318818c2),(2667,p 0x2108)] [])
theorem t100718_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,6,0,8,2] [9] [] t100718 = true := by
  decide +kernel
def t100717 : CertTree := (.branch false t139833 [(2,t139834),(3,t139835)])
theorem t100717_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,6,8,9,2] [] [] t100717 = true := by
  dsimp only [t100717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139833_ok,t139834_ok,t139835_ok]
  decide +kernel
def t100716 : CertTree := (.conflictDup 3 5 6 8)
theorem t100716_ok : checkTreeNode 11 72 10 [3,1,0,9,5,7,6,8,0,2] [] [] t100716 = true := by
  decide +kernel
def t100715 : CertTree := (.conflictDup 0 3 5 7)
theorem t100715_ok : checkTreeNode 11 72 10 [3,1,9,0,5,7,6,8,0,2] [] [] t100715 = true := by
  decide +kernel
def t100714 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t100714_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,6,8,0,2] [9] [] t100714 = true := by
  decide +kernel
def t100713 : CertTree := (.advance 8 10 t139832)
theorem t100713_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,6,9,8,2] [] [] t100713 = true := by
  dsimp only [t100713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139832_ok]
  decide +kernel
def t100712 : CertTree := (.advance 8 10 t139831)
theorem t100712_ok : checkTreeNode 11 72 10 [3,1,0,7,5,9,6,0,8,2] [] [] t100712 = true := by
  dsimp only [t100712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139831_ok]
  decide +kernel
def t100711 : CertTree := (.conflictDup 1 3 8 10)
theorem t100711_ok : checkTreeNode 11 72 10 [3,1,9,7,5,0,6,0,8,2] [] [] t100711 = true := by
  decide +kernel
def t100710 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t100710_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,6,0,8,2] [9] [] t100710 = true := by
  decide +kernel
def t100709 : CertTree := (.branch false t139828 [(2,t139829),(5,t139830)])
theorem t100709_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,6,8,9,2] [] [] t100709 = true := by
  dsimp only [t100709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139828_ok,t139829_ok,t139830_ok]
  decide +kernel
def t100708 : CertTree := (.conflictDup 4 6 6 8)
theorem t100708_ok : checkTreeNode 11 72 10 [3,1,0,7,5,9,6,8,0,2] [] [] t100708 = true := by
  decide +kernel
def t100707 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t100707_ok : checkTreeNode 11 72 10 [3,1,9,7,5,0,6,8,0,2] [] [] t100707 = true := by
  decide +kernel
def t100706 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t100706_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,6,8,0,2] [9] [] t100706 = true := by
  decide +kernel
def t100705 : CertTree := (.branch false t139825 [(2,t139826),(7,t139827)])
theorem t100705_ok : checkTreeNode 11 72 10 [3,1,0,7,5,8,6,0,9,2] [] [] t100705 = true := by
  dsimp only [t100705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139825_ok,t139826_ok,t139827_ok]
  decide +kernel
def t100704 : CertTree := (.branch false t139822 [(2,t139823),(8,t139824)])
theorem t100704_ok : checkTreeNode 11 72 10 [3,1,0,7,5,8,6,9,0,2] [] [] t100704 = true := by
  dsimp only [t100704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139822_ok,t139823_ok,t139824_ok]
  decide +kernel
def t100703 : CertTree := (.conflictDup 0 3 4 6)
theorem t100703_ok : checkTreeNode 11 72 10 [3,1,9,7,5,8,6,0,0,2] [] [] t100703 = true := by
  decide +kernel
def t100702 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t100702_ok : checkTreeNode 11 72 10 [3,1,0,7,5,8,6,0,0,2] [9] [] t100702 = true := by
  decide +kernel
def t100701 : CertTree := (.conflictDup 0 3 8 10)
theorem t100701_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,6,0,9,2] [] [] t100701 = true := by
  decide +kernel
def t100700 : CertTree := (.branch false t139818 [(3,t139819),(5,t139820),(8,t139821)])
theorem t100700_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,6,9,0,2] [] [] t100700 = true := by
  dsimp only [t100700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139818_ok,t139819_ok,t139820_ok,t139821_ok]
  decide +kernel
def t100699 : CertTree := (.branch false t139814 [(3,t139815),(7,t139816),(8,t139817)])
theorem t100699_ok : checkTreeNode 11 72 10 [3,1,7,0,5,9,6,0,0,2] [] [] t100699 = true := by
  dsimp only [t100699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139814_ok,t139815_ok,t139816_ok,t139817_ok]
  decide +kernel
def t100698 : CertTree := (.dual 8 [(1,p 0xaaa420e3c73143188),(1,p 0x55521071e318a)] [])
theorem t100698_ok : checkTreeNode 11 72 10 [3,1,7,9,5,0,6,0,0,2] [] [] t100698 = true := by
  decide +kernel
def t100697 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t100697_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,6,0,0,2] [9] [] t100697 = true := by
  decide +kernel
def t62227 : CertTree := (.advance 8 10 t100765)
theorem t62227_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,8,6,7,2] [] [] t62227 = true := by
  dsimp only [t62227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100765_ok]
  decide +kernel
def t62226 : CertTree := (.conflictDup 4 6 7 9)
theorem t62226_ok : checkTreeNode 11 72 9 [3,1,0,0,5,8,0,6,7,2] [] [] t62226 = true := by
  decide +kernel
def t62225 : CertTree := (.conflictDup 3 5 7 9)
theorem t62225_ok : checkTreeNode 11 72 9 [3,1,0,8,5,0,0,6,7,2] [] [] t62225 = true := by
  decide +kernel
def t62224 : CertTree := (.conflictDup 1 3 8 10)
theorem t62224_ok : checkTreeNode 11 72 9 [3,1,8,0,5,0,0,6,7,2] [] [] t62224 = true := by
  decide +kernel
def t62223 : CertTree := (.dual 10000 [(3333,p 0x2668c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t62223_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,0,6,7,2] [8] [] t62223 = true := by
  decide +kernel
def t62222 : CertTree := (.branch false t100761 [(2,t100762),(3,t100763),(5,t100764)])
theorem t62222_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,7,6,8,2] [] [] t62222 = true := by
  dsimp only [t62222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100761_ok,t100762_ok,t100763_ok,t100764_ok]
  decide +kernel
def t62221 : CertTree := (.conflictDup 4 6 6 8)
theorem t62221_ok : checkTreeNode 11 72 9 [3,1,0,0,5,8,7,6,0,2] [] [] t62221 = true := by
  decide +kernel
def t62220 : CertTree := (.conflictDup 3 5 6 8)
theorem t62220_ok : checkTreeNode 11 72 9 [3,1,0,8,5,0,7,6,0,2] [] [] t62220 = true := by
  decide +kernel
def t62219 : CertTree := (.advance 1 3 t100760)
theorem t62219_ok : checkTreeNode 11 72 9 [3,1,8,0,5,0,7,6,0,2] [] [] t62219 = true := by
  dsimp only [t62219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100760_ok]
  decide +kernel
def t62218 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t62218_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,7,6,0,2] [8] [] t62218 = true := by
  decide +kernel
def t62217 : CertTree := (.branch false t100756 [(2,t100757),(3,t100758),(6,t100759)])
theorem t62217_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,0,6,8,2] [] [] t62217 = true := by
  dsimp only [t62217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100756_ok,t100757_ok,t100758_ok,t100759_ok]
  decide +kernel
def t62216 : CertTree := (.branch false t100752 [(2,t100753),(3,t100754),(8,t100755)])
theorem t62216_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,8,6,0,2] [] [] t62216 = true := by
  dsimp only [t62216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100752_ok,t100753_ok,t100754_ok,t100755_ok]
  decide +kernel
def t62215 : CertTree := (.branch false t100748 [(2,t100749),(6,t100750),(8,t100751)])
theorem t62215_ok : checkTreeNode 11 72 9 [3,1,0,8,5,7,0,6,0,2] [] [] t62215 = true := by
  dsimp only [t62215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100748_ok,t100749_ok,t100750_ok,t100751_ok]
  decide +kernel
def t62214 : CertTree := (.conflictDup 0 3 4 6)
theorem t62214_ok : checkTreeNode 11 72 9 [3,1,8,0,5,7,0,6,0,2] [] [] t62214 = true := by
  decide +kernel
def t62213 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t62213_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,0,6,0,2] [8] [] t62213 = true := by
  decide +kernel
def t62212 : CertTree := (.branch false t100744 [(2,t100745),(5,t100746),(6,t100747)])
theorem t62212_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,0,6,8,2] [] [] t62212 = true := by
  dsimp only [t62212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100744_ok,t100745_ok,t100746_ok,t100747_ok]
  decide +kernel
def t62211 : CertTree := (.branch false t100740 [(2,t100741),(5,t100742),(8,t100743)])
theorem t62211_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,8,6,0,2] [] [] t62211 = true := by
  dsimp only [t62211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100740_ok,t100741_ok,t100742_ok,t100743_ok]
  decide +kernel
def t62210 : CertTree := (.branch false t100736 [(2,t100737),(6,t100738),(8,t100739)])
theorem t62210_ok : checkTreeNode 11 72 9 [3,1,0,7,5,8,0,6,0,2] [] [] t62210 = true := by
  dsimp only [t62210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100736_ok,t100737_ok,t100738_ok,t100739_ok]
  decide +kernel
def t62209 : CertTree := (.conflictDup 0 3 3 5)
theorem t62209_ok : checkTreeNode 11 72 9 [3,1,8,7,5,0,0,6,0,2] [] [] t62209 = true := by
  decide +kernel
def t62208 : CertTree := (.dual 10000 [(217,p 0xa949415548314398834518828c2),(870,p 0xa94941544731431882c518828c2),(1522,p 0x29291e318c)] [])
theorem t62208_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,0,6,0,2] [8] [] t62208 = true := by
  decide +kernel
def t62207 : CertTree := (.branch false t100731 [(3,t100732),(5,t100733),(6,t100734),(8,t100735)])
theorem t62207_ok : checkTreeNode 11 72 9 [3,1,7,0,5,0,0,6,0,2] [] [] t62207 = true := by
  dsimp only [t62207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100731_ok,t100732_ok,t100733_ok,t100734_ok,t100735_ok]
  decide +kernel
def t62206 : CertTree := (.advance 8 10 t100730)
theorem t62206_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,6,8,7,2] [] [] t62206 = true := by
  dsimp only [t62206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100730_ok]
  decide +kernel
def t62205 : CertTree := (.advance 8 10 t100729)
theorem t62205_ok : checkTreeNode 11 72 9 [3,1,0,0,5,8,6,0,7,2] [] [] t62205 = true := by
  dsimp only [t62205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100729_ok]
  decide +kernel
def t62204 : CertTree := (.advance 8 10 t100728)
theorem t62204_ok : checkTreeNode 11 72 9 [3,1,0,8,5,0,6,0,7,2] [] [] t62204 = true := by
  dsimp only [t62204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100728_ok]
  decide +kernel
def t62203 : CertTree := (.conflictDup 1 3 8 10)
theorem t62203_ok : checkTreeNode 11 72 9 [3,1,8,0,5,0,6,0,7,2] [] [] t62203 = true := by
  decide +kernel
def t62202 : CertTree := (.advance 8 10 t100727)
theorem t62202_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,6,0,7,2] [8] [] t62202 = true := by
  dsimp only [t62202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100727_ok]
  decide +kernel
def t62201 : CertTree := (.branch false t100723 [(2,t100724),(3,t100725),(5,t100726)])
theorem t62201_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,6,7,8,2] [] [] t62201 = true := by
  dsimp only [t62201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100723_ok,t100724_ok,t100725_ok,t100726_ok]
  decide +kernel
def t62200 : CertTree := (.conflictDup 4 6 6 8)
theorem t62200_ok : checkTreeNode 11 72 9 [3,1,0,0,5,8,6,7,0,2] [] [] t62200 = true := by
  decide +kernel
def t62199 : CertTree := (.conflictDup 3 5 6 8)
theorem t62199_ok : checkTreeNode 11 72 9 [3,1,0,8,5,0,6,7,0,2] [] [] t62199 = true := by
  decide +kernel
def t62198 : CertTree := (.advance 1 3 t100722)
theorem t62198_ok : checkTreeNode 11 72 9 [3,1,8,0,5,0,6,7,0,2] [] [] t62198 = true := by
  dsimp only [t62198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100722_ok]
  decide +kernel
def t62197 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t62197_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,6,7,0,2] [8] [] t62197 = true := by
  decide +kernel
def t62196 : CertTree := (.branch false t100718 [(2,t100719),(3,t100720),(7,t100721)])
theorem t62196_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,6,0,8,2] [] [] t62196 = true := by
  dsimp only [t62196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100718_ok,t100719_ok,t100720_ok,t100721_ok]
  decide +kernel
def t62195 : CertTree := (.branch false t100714 [(2,t100715),(3,t100716),(8,t100717)])
theorem t62195_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,6,8,0,2] [] [] t62195 = true := by
  dsimp only [t62195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100714_ok,t100715_ok,t100716_ok,t100717_ok]
  decide +kernel
def t62194 : CertTree := (.conflictDup 3 5 5 7)
theorem t62194_ok : checkTreeNode 11 72 9 [3,1,0,8,5,7,6,0,0,2] [] [] t62194 = true := by
  decide +kernel
def t62193 : CertTree := (.conflictDup 0 3 4 6)
theorem t62193_ok : checkTreeNode 11 72 9 [3,1,8,0,5,7,6,0,0,2] [] [] t62193 = true := by
  decide +kernel
def t62192 : CertTree := (.dual 20 [(1,p 0xaaa520e29061482913c718830c2),(2,p 0x2a990838b1c318818c2)] [])
theorem t62192_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,6,0,0,2] [8] [] t62192 = true := by
  decide +kernel
def t62191 : CertTree := (.branch false t100710 [(2,t100711),(5,t100712),(7,t100713)])
theorem t62191_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,6,0,8,2] [] [] t62191 = true := by
  dsimp only [t62191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100710_ok,t100711_ok,t100712_ok,t100713_ok]
  decide +kernel
def t62190 : CertTree := (.branch false t100706 [(2,t100707),(5,t100708),(8,t100709)])
theorem t62190_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,6,8,0,2] [] [] t62190 = true := by
  dsimp only [t62190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100706_ok,t100707_ok,t100708_ok,t100709_ok]
  decide +kernel
def t62189 : CertTree := (.branch false t100702 [(2,t100703),(7,t100704),(8,t100705)])
theorem t62189_ok : checkTreeNode 11 72 9 [3,1,0,7,5,8,6,0,0,2] [] [] t62189 = true := by
  dsimp only [t62189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100702_ok,t100703_ok,t100704_ok,t100705_ok]
  decide +kernel
def t62188 : CertTree := (.conflictDup 0 3 3 5)
theorem t62188_ok : checkTreeNode 11 72 9 [3,1,8,7,5,0,6,0,0,2] [] [] t62188 = true := by
  decide +kernel
def t62187 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t62187_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,6,0,0,2] [8] [] t62187 = true := by
  decide +kernel
def t62186 : CertTree := (.branch false t100697 [(3,t100698),(5,t100699),(7,t100700),(8,t100701)])
theorem t62186_ok : checkTreeNode 11 72 9 [3,1,7,0,5,0,6,0,0,2] [] [] t62186 = true := by
  dsimp only [t62186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100697_ok,t100698_ok,t100699_ok,t100700_ok,t100701_ok]
  decide +kernel
def t31802 : CertTree := (.branch false t62223 [(2,t62224),(3,t62225),(5,t62226),(6,t62227)])
theorem t31802_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,0,6,7,2] [] [] t31802 = true := by
  dsimp only [t31802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62223_ok,t62224_ok,t62225_ok,t62226_ok,t62227_ok]
  decide +kernel
def t31801 : CertTree := (.branch false t62218 [(2,t62219),(3,t62220),(5,t62221),(8,t62222)])
theorem t31801_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,7,6,0,2] [] [] t31801 = true := by
  dsimp only [t31801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62218_ok,t62219_ok,t62220_ok,t62221_ok,t62222_ok]
  decide +kernel
def t31800 : CertTree := (.branch false t62213 [(2,t62214),(3,t62215),(6,t62216),(8,t62217)])
theorem t31800_ok : checkTreeNode 11 72 8 [3,1,0,0,5,7,0,6,0,2] [] [] t31800 = true := by
  dsimp only [t31800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62213_ok,t62214_ok,t62215_ok,t62216_ok,t62217_ok]
  decide +kernel
def t31799 : CertTree := (.branch false t62208 [(2,t62209),(5,t62210),(6,t62211),(8,t62212)])
theorem t31799_ok : checkTreeNode 11 72 8 [3,1,0,7,5,0,0,6,0,2] [] [] t31799 = true := by
  dsimp only [t31799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62208_ok,t62209_ok,t62210_ok,t62211_ok,t62212_ok]
  decide +kernel
def t31798 : CertTree := (.advance 1 3 t62207)
theorem t31798_ok : checkTreeNode 11 72 8 [3,1,7,0,5,0,0,6,0,2] [] [] t31798 = true := by
  dsimp only [t31798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62207_ok]
  decide +kernel
def t31797 : CertTree := (.dual 10 [(1,p 0x1529282a88e628d2c418820c2),(1,p 0x1529282278c628d1c318818c2)] [])
theorem t31797_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,0,6,0,2] [7] [] t31797 = true := by
  decide +kernel
def t31796 : CertTree := (.branch false t62202 [(2,t62203),(3,t62204),(5,t62205),(7,t62206)])
theorem t31796_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,6,0,7,2] [] [] t31796 = true := by
  dsimp only [t31796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62202_ok,t62203_ok,t62204_ok,t62205_ok,t62206_ok]
  decide +kernel
def t31795 : CertTree := (.branch false t62197 [(2,t62198),(3,t62199),(5,t62200),(8,t62201)])
theorem t31795_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,6,7,0,2] [] [] t31795 = true := by
  dsimp only [t31795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62197_ok,t62198_ok,t62199_ok,t62200_ok,t62201_ok]
  decide +kernel
def t31794 : CertTree := (.branch false t62192 [(2,t62193),(3,t62194),(7,t62195),(8,t62196)])
theorem t31794_ok : checkTreeNode 11 72 8 [3,1,0,0,5,7,6,0,0,2] [] [] t31794 = true := by
  dsimp only [t31794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62192_ok,t62193_ok,t62194_ok,t62195_ok,t62196_ok]
  decide +kernel
def t31793 : CertTree := (.branch false t62187 [(2,t62188),(5,t62189),(7,t62190),(8,t62191)])
theorem t31793_ok : checkTreeNode 11 72 8 [3,1,0,7,5,0,6,0,0,2] [] [] t31793 = true := by
  dsimp only [t31793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62187_ok,t62188_ok,t62189_ok,t62190_ok,t62191_ok]
  decide +kernel
def t31792 : CertTree := (.advance 1 3 t62186)
theorem t31792_ok : checkTreeNode 11 72 8 [3,1,7,0,5,0,6,0,0,2] [] [] t31792 = true := by
  dsimp only [t31792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62186_ok]
  decide +kernel
def t31791 : CertTree := (.dual 80 [(1,p 0x1554a41ca90628f2c518828c2),(8,p 0x1554a41c88e628d2c418820c2),(3,p 0x1554841c78e628b1c318818c2),(2,p 0x54842078c628b1c318818c2),(4,p 0x1494863182108)] [])
theorem t31791_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,6,0,0,2] [7] [] t31791 = true := by
  decide +kernel
def t13328 : CertTree := (.branch false t31797 [(2,t31798),(3,t31799),(5,t31800),(6,t31801),(8,t31802)])
theorem t13328_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,0,6,0,2] [] [] t13328 = true := by
  dsimp only [t13328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31797_ok,t31798_ok,t31799_ok,t31800_ok,t31801_ok,t31802_ok]
  decide +kernel
def t13327 : CertTree := (.branch false t31791 [(2,t31792),(3,t31793),(5,t31794),(7,t31795),(8,t31796)])
theorem t13327_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,6,0,0,2] [] [] t13327 = true := by
  dsimp only [t13327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31791_ok,t31792_ok,t31793_ok,t31794_ok,t31795_ok,t31796_ok]
  decide +kernel
end Pure11L72
