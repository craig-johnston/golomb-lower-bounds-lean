import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230194 : CertTree := (.conflictDup 0 4 7 10)
theorem t230194_ok : checkTreeNode 11 72 18 [3,1,12,10,8,6,5,17,7,2] [15] [] t230194 = true := by
  decide +kernel
def t230193 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230193_ok : checkTreeNode 11 72 18 [3,1,12,10,8,6,5,0,7,2] [17,15] [] t230193 = true := by
  decide +kernel
def t229525 : CertTree := (.conflictDup 5 8 8 10)
theorem t229525_ok : checkTreeNode 11 72 17 [3,1,9,14,8,7,5,6,16,2] [] [] t229525 = true := by
  decide +kernel
def t229524 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t229524_ok : checkTreeNode 11 72 17 [3,1,9,14,8,7,5,6,0,2] [16] [] t229524 = true := by
  decide +kernel
def t229523 : CertTree := (.branch false t230193 [(7,t230194)])
theorem t229523_ok : checkTreeNode 11 72 17 [3,1,12,10,8,6,5,0,7,2] [15] [] t229523 = true := by
  dsimp only [t229523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230193_ok,t230194_ok]
  decide +kernel
def t227789 : CertTree := (.conflictDup 1 3 7 10)
theorem t227789_ok : checkTreeNode 11 72 16 [3,1,15,9,13,7,5,6,8,2] [] [] t227789 = true := by
  decide +kernel
def t227788 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227788_ok : checkTreeNode 11 72 16 [3,1,0,9,13,7,5,6,8,2] [15] [] t227788 = true := by
  decide +kernel
def t227787 : CertTree := (.branch false t229524 [(8,t229525)])
theorem t227787_ok : checkTreeNode 11 72 16 [3,1,9,14,8,7,5,6,0,2] [] [] t227787 = true := by
  dsimp only [t227787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229524_ok,t229525_ok]
  decide +kernel
def t227786 : CertTree := (.conflictDup 3 6 7 10)
theorem t227786_ok : checkTreeNode 11 72 16 [3,1,12,10,8,6,5,15,7,2] [] [] t227786 = true := by
  decide +kernel
def t227785 : CertTree := (.advance 0 3 t229523)
theorem t227785_ok : checkTreeNode 11 72 16 [3,1,12,10,8,6,5,0,7,2] [15] [] t227785 = true := by
  dsimp only [t227785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229523_ok]
  decide +kernel
def t224497 : CertTree := (.branch false t227788 [(2,t227789)])
theorem t224497_ok : checkTreeNode 11 72 15 [3,1,0,9,13,7,5,6,8,2] [] [] t224497 = true := by
  dsimp only [t224497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227788_ok,t227789_ok]
  decide +kernel
def t224496 : CertTree := (.conflictDup 4 7 7 9)
theorem t224496_ok : checkTreeNode 11 72 15 [3,1,9,0,8,7,5,6,14,2] [] [] t224496 = true := by
  decide +kernel
def t224495 : CertTree := (.advance 4 6 t227787)
theorem t224495_ok : checkTreeNode 11 72 15 [3,1,9,14,8,7,5,6,0,2] [] [] t224495 = true := by
  dsimp only [t224495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227787_ok]
  decide +kernel
def t224494 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t224494_ok : checkTreeNode 11 72 15 [3,1,9,0,8,7,5,6,0,2] [14] [] t224494 = true := by
  decide +kernel
def t224493 : CertTree := (.conflictDup 1 4 8 10)
theorem t224493_ok : checkTreeNode 11 72 15 [3,1,8,7,10,13,5,6,14,2] [] [] t224493 = true := by
  decide +kernel
def t224492 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t224492_ok : checkTreeNode 11 72 15 [3,1,8,7,10,13,5,6,0,2] [14] [] t224492 = true := by
  decide +kernel
def t224491 : CertTree := (.branch false t227785 [(7,t227786)])
theorem t224491_ok : checkTreeNode 11 72 15 [3,1,12,10,8,6,5,0,7,2] [] [] t224491 = true := by
  dsimp only [t224491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227785_ok,t227786_ok]
  decide +kernel
def t224490 : CertTree := (.conflictDup 3 6 7 9)
theorem t224490_ok : checkTreeNode 11 72 15 [3,1,0,9,7,6,5,14,8,2] [12] [] t224490 = true := by
  decide +kernel
def t224489 : CertTree := (.conflictDup 0 3 4 7)
theorem t224489_ok : checkTreeNode 11 72 15 [3,1,14,9,7,6,5,0,8,2] [12] [] t224489 = true := by
  decide +kernel
def t224488 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224488_ok : checkTreeNode 11 72 15 [3,1,0,9,7,6,5,0,8,2] [14,12] [] t224488 = true := by
  decide +kernel
def t216954 : CertTree := (.advance 7 9 t224497)
theorem t216954_ok : checkTreeNode 11 72 14 [3,1,0,9,13,7,5,6,8,2] [] [] t216954 = true := by
  dsimp only [t216954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224497_ok]
  decide +kernel
def t216953 : CertTree := (.conflictDup 1 3 7 9)
theorem t216953_ok : checkTreeNode 11 72 14 [3,1,13,9,0,7,5,6,8,2] [] [] t216953 = true := by
  decide +kernel
def t216952 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t216952_ok : checkTreeNode 11 72 14 [3,1,0,9,0,7,5,6,8,2] [13] [] t216952 = true := by
  decide +kernel
def t216951 : CertTree := (.branch false t224494 [(3,t224495),(8,t224496)])
theorem t216951_ok : checkTreeNode 11 72 14 [3,1,9,0,8,7,5,6,0,2] [] [] t216951 = true := by
  dsimp only [t216951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224494_ok,t224495_ok,t224496_ok]
  decide +kernel
def t216950 : CertTree := (.conflictDup 5 7 8 10)
theorem t216950_ok : checkTreeNode 11 72 14 [3,1,8,0,7,10,5,6,13,2] [] [] t216950 = true := by
  decide +kernel
def t216949 : CertTree := (.conflictDup 2 4 5 8)
theorem t216949_ok : checkTreeNode 11 72 14 [3,1,8,13,7,10,5,6,0,2] [] [] t216949 = true := by
  decide +kernel
def t216948 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t216948_ok : checkTreeNode 11 72 14 [3,1,8,0,7,10,5,6,0,2] [13] [] t216948 = true := by
  decide +kernel
def t216947 : CertTree := (.conflictDup 1 4 7 9)
theorem t216947_ok : checkTreeNode 11 72 14 [3,1,8,10,7,0,5,6,13,2] [] [] t216947 = true := by
  decide +kernel
def t216946 : CertTree := (.conflictDup 2 4 5 7)
theorem t216946_ok : checkTreeNode 11 72 14 [3,1,8,10,7,13,5,6,0,2] [] [] t216946 = true := by
  decide +kernel
def t216945 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t216945_ok : checkTreeNode 11 72 14 [3,1,8,10,7,0,5,6,0,2] [13] [] t216945 = true := by
  decide +kernel
def t216944 : CertTree := (.conflictDup 1 4 6 9)
theorem t216944_ok : checkTreeNode 11 72 14 [3,1,13,7,8,9,5,6,10,2] [] [] t216944 = true := by
  decide +kernel
def t216943 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216943_ok : checkTreeNode 11 72 14 [3,1,0,7,8,9,5,6,10,2] [13] [] t216943 = true := by
  decide +kernel
def t216942 : CertTree := (.conflictDup 2 4 8 10)
theorem t216942_ok : checkTreeNode 11 72 14 [3,1,8,7,10,0,5,6,13,2] [] [] t216942 = true := by
  decide +kernel
def t216941 : CertTree := (.branch false t224492 [(8,t224493)])
theorem t216941_ok : checkTreeNode 11 72 14 [3,1,8,7,10,13,5,6,0,2] [] [] t216941 = true := by
  dsimp only [t216941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224492_ok,t224493_ok]
  decide +kernel
def t216940 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t216940_ok : checkTreeNode 11 72 14 [3,1,8,7,10,0,5,6,0,2] [13] [] t216940 = true := by
  decide +kernel
def t216939 : CertTree := (.advance 4 6 t224491)
theorem t216939_ok : checkTreeNode 11 72 14 [3,1,12,10,8,6,5,0,7,2] [] [] t216939 = true := by
  dsimp only [t216939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224491_ok]
  decide +kernel
def t216938 : CertTree := (.conflictDup 3 5 6 8)
theorem t216938_ok : checkTreeNode 11 72 14 [3,1,0,10,8,6,5,13,7,2] [12] [] t216938 = true := by
  decide +kernel
def t216937 : CertTree := (.conflictDup 1 3 4 6)
theorem t216937_ok : checkTreeNode 11 72 14 [3,1,13,10,8,6,5,0,7,2] [12] [] t216937 = true := by
  decide +kernel
def t216936 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216936_ok : checkTreeNode 11 72 14 [3,1,0,10,8,6,5,0,7,2] [13,12] [] t216936 = true := by
  decide +kernel
def t216935 : CertTree := (.conflictDup 0 3 7 9)
theorem t216935_ok : checkTreeNode 11 72 14 [3,1,13,8,12,6,5,10,7,2] [] [] t216935 = true := by
  decide +kernel
def t216934 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t216934_ok : checkTreeNode 11 72 14 [3,1,0,8,12,6,5,10,7,2] [13] [] t216934 = true := by
  decide +kernel
def t216933 : CertTree := (.conflictDup 3 5 6 8)
theorem t216933_ok : checkTreeNode 11 72 14 [3,1,0,8,10,6,5,13,7,2] [12] [] t216933 = true := by
  decide +kernel
def t216932 : CertTree := (.conflictDup 2 4 4 7)
theorem t216932_ok : checkTreeNode 11 72 14 [3,1,13,8,10,6,5,0,7,2] [12] [] t216932 = true := by
  decide +kernel
def t216931 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216931_ok : checkTreeNode 11 72 14 [3,1,0,8,10,6,5,0,7,2] [13,12] [] t216931 = true := by
  decide +kernel
def t216930 : CertTree := (.conflictDup 3 5 6 10)
theorem t216930_ok : checkTreeNode 11 72 14 [3,1,0,9,13,6,5,7,8,2] [] [] t216930 = true := by
  decide +kernel
def t216929 : CertTree := (.conflictDup 0 3 7 10)
theorem t216929_ok : checkTreeNode 11 72 14 [3,1,13,9,0,6,5,7,8,2] [] [] t216929 = true := by
  decide +kernel
def t216928 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t216928_ok : checkTreeNode 11 72 14 [3,1,0,9,0,6,5,7,8,2] [13] [] t216928 = true := by
  decide +kernel
def t216927 : CertTree := (.branch false t224488 [(2,t224489),(7,t224490)])
theorem t216927_ok : checkTreeNode 11 72 14 [3,1,0,9,7,6,5,0,8,2] [12] [] t216927 = true := by
  dsimp only [t216927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224488_ok,t224489_ok,t224490_ok]
  decide +kernel
def t216926 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t216926_ok : checkTreeNode 11 72 14 [3,1,0,7,9,6,5,13,8,2] [12] [] t216926 = true := by
  decide +kernel
def t216925 : CertTree := (.conflictDup 2 4 4 7)
theorem t216925_ok : checkTreeNode 11 72 14 [3,1,13,7,9,6,5,0,8,2] [12] [] t216925 = true := by
  decide +kernel
def t216924 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216924_ok : checkTreeNode 11 72 14 [3,1,0,7,9,6,5,0,8,2] [13,12] [] t216924 = true := by
  decide +kernel
def t201435 : CertTree := (.branch false t216952 [(2,t216953),(4,t216954)])
theorem t201435_ok : checkTreeNode 11 72 13 [3,1,0,9,0,7,5,6,8,2] [] [] t201435 = true := by
  dsimp only [t201435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216952_ok,t216953_ok,t216954_ok]
  decide +kernel
def t201434 : CertTree := (.advance 0 3 t216951)
theorem t201434_ok : checkTreeNode 11 72 13 [3,1,9,0,8,7,5,6,0,2] [] [] t201434 = true := by
  dsimp only [t201434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216951_ok]
  decide +kernel
def t201433 : CertTree := (.conflictDup 1 4 7 9)
theorem t201433_ok : checkTreeNode 11 72 13 [3,1,9,8,7,0,5,6,12,2] [] [] t201433 = true := by
  decide +kernel
def t201432 : CertTree := (.conflictDup 2 4 5 7)
theorem t201432_ok : checkTreeNode 11 72 13 [3,1,9,8,7,12,5,6,0,2] [] [] t201432 = true := by
  decide +kernel
def t201431 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t201431_ok : checkTreeNode 11 72 13 [3,1,9,8,7,0,5,6,0,2] [12] [] t201431 = true := by
  decide +kernel
def t201430 : CertTree := (.branch false t216948 [(3,t216949),(8,t216950)])
theorem t201430_ok : checkTreeNode 11 72 13 [3,1,8,0,7,10,5,6,0,2] [] [] t201430 = true := by
  dsimp only [t201430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216948_ok,t216949_ok,t216950_ok]
  decide +kernel
def t201429 : CertTree := (.branch false t216945 [(5,t216946),(8,t216947)])
theorem t201429_ok : checkTreeNode 11 72 13 [3,1,8,10,7,0,5,6,0,2] [] [] t201429 = true := by
  dsimp only [t201429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216945_ok,t216946_ok,t216947_ok]
  decide +kernel
def t201428 : CertTree := (.branch false t216943 [(2,t216944)])
theorem t201428_ok : checkTreeNode 11 72 13 [3,1,0,7,8,9,5,6,10,2] [] [] t201428 = true := by
  dsimp only [t201428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216943_ok,t216944_ok]
  decide +kernel
def t201427 : CertTree := (.conflictDup 0 4 7 10)
theorem t201427_ok : checkTreeNode 11 72 13 [3,1,9,7,8,0,5,6,12,2] [] [] t201427 = true := by
  decide +kernel
def t201426 : CertTree := (.conflictDup 1 4 5 7)
theorem t201426_ok : checkTreeNode 11 72 13 [3,1,9,7,8,12,5,6,0,2] [] [] t201426 = true := by
  decide +kernel
def t201425 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t201425_ok : checkTreeNode 11 72 13 [3,1,9,7,8,0,5,6,0,2] [12] [] t201425 = true := by
  decide +kernel
def t201424 : CertTree := (.branch false t216940 [(5,t216941),(8,t216942)])
theorem t201424_ok : checkTreeNode 11 72 13 [3,1,8,7,10,0,5,6,0,2] [] [] t201424 = true := by
  dsimp only [t201424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216940_ok,t216941_ok,t216942_ok]
  decide +kernel
def t201423 : CertTree := (.conflictDup 3 5 6 10)
theorem t201423_ok : checkTreeNode 11 72 13 [3,1,0,10,12,6,5,8,7,2] [] [] t201423 = true := by
  decide +kernel
def t201422 : CertTree := (.conflictDup 2 4 6 10)
theorem t201422_ok : checkTreeNode 11 72 13 [3,1,12,10,0,6,5,8,7,2] [] [] t201422 = true := by
  decide +kernel
def t201421 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201421_ok : checkTreeNode 11 72 13 [3,1,0,10,0,6,5,8,7,2] [12] [] t201421 = true := by
  decide +kernel
def t201420 : CertTree := (.conflictDup 4 7 7 9)
theorem t201420_ok : checkTreeNode 11 72 13 [3,1,0,10,8,6,5,12,7,2] [] [] t201420 = true := by
  decide +kernel
def t201419 : CertTree := (.advance 1 3 t216939)
theorem t201419_ok : checkTreeNode 11 72 13 [3,1,12,10,8,6,5,0,7,2] [] [] t201419 = true := by
  dsimp only [t201419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216939_ok]
  decide +kernel
def t201418 : CertTree := (.branch false t216936 [(2,t216937),(7,t216938)])
theorem t201418_ok : checkTreeNode 11 72 13 [3,1,0,10,8,6,5,0,7,2] [12] [] t201418 = true := by
  dsimp only [t201418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216936_ok,t216937_ok,t216938_ok]
  decide +kernel
def t201417 : CertTree := (.branch false t216934 [(2,t216935)])
theorem t201417_ok : checkTreeNode 11 72 13 [3,1,0,8,12,6,5,10,7,2] [] [] t201417 = true := by
  dsimp only [t201417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216934_ok,t216935_ok]
  decide +kernel
def t201416 : CertTree := (.conflictDup 0 4 6 10)
theorem t201416_ok : checkTreeNode 11 72 13 [3,1,12,8,0,6,5,10,7,2] [] [] t201416 = true := by
  decide +kernel
def t201415 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t201415_ok : checkTreeNode 11 72 13 [3,1,0,8,0,6,5,10,7,2] [12] [] t201415 = true := by
  decide +kernel
def t201414 : CertTree := (.conflictDup 4 7 7 10)
theorem t201414_ok : checkTreeNode 11 72 13 [3,1,0,8,10,6,5,12,7,2] [] [] t201414 = true := by
  decide +kernel
def t201413 : CertTree := (.conflictDup 1 4 4 7)
theorem t201413_ok : checkTreeNode 11 72 13 [3,1,12,8,10,6,5,0,7,2] [] [] t201413 = true := by
  decide +kernel
def t201412 : CertTree := (.branch false t216931 [(2,t216932),(7,t216933)])
theorem t201412_ok : checkTreeNode 11 72 13 [3,1,0,8,10,6,5,0,7,2] [12] [] t201412 = true := by
  dsimp only [t201412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216931_ok,t216932_ok,t216933_ok]
  decide +kernel
def t201411 : CertTree := (.branch false t216928 [(2,t216929),(4,t216930)])
theorem t201411_ok : checkTreeNode 11 72 13 [3,1,0,9,0,6,5,7,8,2] [] [] t201411 = true := by
  dsimp only [t201411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216928_ok,t216929_ok,t216930_ok]
  decide +kernel
def t201410 : CertTree := (.conflictDup 3 5 7 10)
theorem t201410_ok : checkTreeNode 11 72 13 [3,1,0,12,7,6,5,9,8,2] [] [] t201410 = true := by
  decide +kernel
def t201409 : CertTree := (.conflictDup 1 3 4 6)
theorem t201409_ok : checkTreeNode 11 72 13 [3,1,12,0,7,6,5,9,8,2] [] [] t201409 = true := by
  decide +kernel
def t201408 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t201408_ok : checkTreeNode 11 72 13 [3,1,0,0,7,6,5,9,8,2] [12] [] t201408 = true := by
  decide +kernel
def t201407 : CertTree := (.conflictDup 3 6 7 10)
theorem t201407_ok : checkTreeNode 11 72 13 [3,1,0,9,7,6,5,12,8,2] [] [] t201407 = true := by
  decide +kernel
def t201406 : CertTree := (.conflictDup 1 3 4 6)
theorem t201406_ok : checkTreeNode 11 72 13 [3,1,12,9,7,6,5,0,8,2] [] [] t201406 = true := by
  decide +kernel
def t201405 : CertTree := (.advance 4 6 t216927)
theorem t201405_ok : checkTreeNode 11 72 13 [3,1,0,9,7,6,5,0,8,2] [12] [] t201405 = true := by
  dsimp only [t201405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216927_ok]
  decide +kernel
def t201404 : CertTree := (.conflictDup 3 5 7 10)
theorem t201404_ok : checkTreeNode 11 72 13 [3,1,0,7,12,6,5,9,8,2] [] [] t201404 = true := by
  decide +kernel
def t201403 : CertTree := (.conflictDup 2 4 7 10)
theorem t201403_ok : checkTreeNode 11 72 13 [3,1,12,7,0,6,5,9,8,2] [] [] t201403 = true := by
  decide +kernel
def t201402 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t201402_ok : checkTreeNode 11 72 13 [3,1,0,7,0,6,5,9,8,2] [12] [] t201402 = true := by
  decide +kernel
def t201401 : CertTree := (.conflictDup 3 6 7 10)
theorem t201401_ok : checkTreeNode 11 72 13 [3,1,0,7,9,6,5,12,8,2] [] [] t201401 = true := by
  decide +kernel
def t201400 : CertTree := (.conflictDup 1 4 4 7)
theorem t201400_ok : checkTreeNode 11 72 13 [3,1,12,7,9,6,5,0,8,2] [] [] t201400 = true := by
  decide +kernel
def t201399 : CertTree := (.branch false t216924 [(2,t216925),(7,t216926)])
theorem t201399_ok : checkTreeNode 11 72 13 [3,1,0,7,9,6,5,0,8,2] [12] [] t201399 = true := by
  dsimp only [t201399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216924_ok,t216925_ok,t216926_ok]
  decide +kernel
def t174901 : CertTree := (.advance 5 7 t201435)
theorem t174901_ok : checkTreeNode 11 72 12 [3,1,0,9,0,7,5,6,8,2] [] [] t174901 = true := by
  dsimp only [t174901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201435_ok]
  decide +kernel
def t174900 : CertTree := (.advance 5 7 t201434)
theorem t174900_ok : checkTreeNode 11 72 12 [3,1,9,0,8,7,5,6,0,2] [] [] t174900 = true := by
  dsimp only [t174900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201434_ok]
  decide +kernel
def t174899 : CertTree := (.branch false t201431 [(5,t201432),(8,t201433)])
theorem t174899_ok : checkTreeNode 11 72 12 [3,1,9,8,7,0,5,6,0,2] [] [] t174899 = true := by
  dsimp only [t174899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201431_ok,t201432_ok,t201433_ok]
  decide +kernel
def t174898 : CertTree := (.advance 0 3 t201430)
theorem t174898_ok : checkTreeNode 11 72 12 [3,1,8,0,7,10,5,6,0,2] [] [] t174898 = true := by
  dsimp only [t174898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201430_ok]
  decide +kernel
def t174897 : CertTree := (.advance 0 3 t201429)
theorem t174897_ok : checkTreeNode 11 72 12 [3,1,8,10,7,0,5,6,0,2] [] [] t174897 = true := by
  dsimp only [t174897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201429_ok]
  decide +kernel
def t174896 : CertTree := (.advance 8 10 t201428)
theorem t174896_ok : checkTreeNode 11 72 12 [3,1,0,7,8,9,5,6,10,2] [] [] t174896 = true := by
  dsimp only [t174896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201428_ok]
  decide +kernel
def t174895 : CertTree := (.branch false t201425 [(5,t201426),(8,t201427)])
theorem t174895_ok : checkTreeNode 11 72 12 [3,1,9,7,8,0,5,6,0,2] [] [] t174895 = true := by
  dsimp only [t174895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201425_ok,t201426_ok,t201427_ok]
  decide +kernel
def t174894 : CertTree := (.advance 0 3 t201424)
theorem t174894_ok : checkTreeNode 11 72 12 [3,1,8,7,10,0,5,6,0,2] [] [] t174894 = true := by
  dsimp only [t174894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201424_ok]
  decide +kernel
def t174893 : CertTree := (.branch false t201421 [(2,t201422),(4,t201423)])
theorem t174893_ok : checkTreeNode 11 72 12 [3,1,0,10,0,6,5,8,7,2] [] [] t174893 = true := by
  dsimp only [t174893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201421_ok,t201422_ok,t201423_ok]
  decide +kernel
def t174892 : CertTree := (.branch false t201418 [(2,t201419),(7,t201420)])
theorem t174892_ok : checkTreeNode 11 72 12 [3,1,0,10,8,6,5,0,7,2] [] [] t174892 = true := by
  dsimp only [t174892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201418_ok,t201419_ok,t201420_ok]
  decide +kernel
def t174891 : CertTree := (.branch false t201415 [(2,t201416),(4,t201417)])
theorem t174891_ok : checkTreeNode 11 72 12 [3,1,0,8,0,6,5,10,7,2] [] [] t174891 = true := by
  dsimp only [t174891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201415_ok,t201416_ok,t201417_ok]
  decide +kernel
def t174890 : CertTree := (.branch false t201412 [(2,t201413),(7,t201414)])
theorem t174890_ok : checkTreeNode 11 72 12 [3,1,0,8,10,6,5,0,7,2] [] [] t174890 = true := by
  dsimp only [t174890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201412_ok,t201413_ok,t201414_ok]
  decide +kernel
def t174889 : CertTree := (.advance 6 8 t201411)
theorem t174889_ok : checkTreeNode 11 72 12 [3,1,0,9,0,6,5,7,8,2] [] [] t174889 = true := by
  dsimp only [t174889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201411_ok]
  decide +kernel
def t174888 : CertTree := (.branch false t201408 [(2,t201409),(3,t201410)])
theorem t174888_ok : checkTreeNode 11 72 12 [3,1,0,0,7,6,5,9,8,2] [] [] t174888 = true := by
  dsimp only [t174888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201408_ok,t201409_ok,t201410_ok]
  decide +kernel
def t174887 : CertTree := (.branch false t201405 [(2,t201406),(7,t201407)])
theorem t174887_ok : checkTreeNode 11 72 12 [3,1,0,9,7,6,5,0,8,2] [] [] t174887 = true := by
  dsimp only [t174887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201405_ok,t201406_ok,t201407_ok]
  decide +kernel
def t174886 : CertTree := (.branch false t201402 [(2,t201403),(4,t201404)])
theorem t174886_ok : checkTreeNode 11 72 12 [3,1,0,7,0,6,5,9,8,2] [] [] t174886 = true := by
  dsimp only [t174886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201402_ok,t201403_ok,t201404_ok]
  decide +kernel
def t174885 : CertTree := (.branch false t201399 [(2,t201400),(7,t201401)])
theorem t174885_ok : checkTreeNode 11 72 12 [3,1,0,7,9,6,5,0,8,2] [] [] t174885 = true := by
  dsimp only [t174885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201399_ok,t201400_ok,t201401_ok]
  decide +kernel
def t140291 : CertTree := (.conflictDup 5 7 7 10)
theorem t140291_ok : checkTreeNode 11 72 11 [3,1,0,0,8,10,5,6,7,2] [] [] t140291 = true := by
  decide +kernel
def t140290 : CertTree := (.conflictDup 3 5 6 9)
theorem t140290_ok : checkTreeNode 11 72 11 [3,1,0,10,8,0,5,6,7,2] [] [] t140290 = true := by
  decide +kernel
def t140289 : CertTree := (.conflictDup 1 3 6 8)
theorem t140289_ok : checkTreeNode 11 72 11 [3,1,10,0,8,0,5,6,7,2] [] [] t140289 = true := by
  decide +kernel
def t140288 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t140288_ok : checkTreeNode 11 72 11 [3,1,0,0,8,0,5,6,7,2] [10] [] t140288 = true := by
  decide +kernel
def t140287 : CertTree := (.conflictDup 5 7 7 10)
theorem t140287_ok : checkTreeNode 11 72 11 [3,1,0,8,0,10,5,6,7,2] [] [] t140287 = true := by
  decide +kernel
def t140286 : CertTree := (.conflictDup 3 5 6 9)
theorem t140286_ok : checkTreeNode 11 72 11 [3,1,0,8,10,0,5,6,7,2] [] [] t140286 = true := by
  decide +kernel
def t140285 : CertTree := (.conflictDup 2 4 6 9)
theorem t140285_ok : checkTreeNode 11 72 11 [3,1,10,8,0,0,5,6,7,2] [] [] t140285 = true := by
  decide +kernel
def t140284 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t140284_ok : checkTreeNode 11 72 11 [3,1,0,8,0,0,5,6,7,2] [10] [] t140284 = true := by
  decide +kernel
def t140283 : CertTree := (.advance 6 8 t174901)
theorem t140283_ok : checkTreeNode 11 72 11 [3,1,0,9,0,7,5,6,8,2] [] [] t140283 = true := by
  dsimp only [t140283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174901_ok]
  decide +kernel
def t140282 : CertTree := (.conflictDup 5 7 8 10)
theorem t140282_ok : checkTreeNode 11 72 11 [3,1,0,9,8,7,5,6,10,2] [] [] t140282 = true := by
  decide +kernel
def t140281 : CertTree := (.conflictDup 1 3 6 8)
theorem t140281_ok : checkTreeNode 11 72 11 [3,1,10,9,8,7,5,6,0,2] [] [] t140281 = true := by
  decide +kernel
def t140280 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140280_ok : checkTreeNode 11 72 11 [3,1,0,9,8,7,5,6,0,2] [10] [] t140280 = true := by
  decide +kernel
def t140279 : CertTree := (.advance 6 8 t174900)
theorem t140279_ok : checkTreeNode 11 72 11 [3,1,9,0,8,7,5,6,0,2] [] [] t140279 = true := by
  dsimp only [t140279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174900_ok]
  decide +kernel
def t140278 : CertTree := (.conflictDup 5 7 8 10)
theorem t140278_ok : checkTreeNode 11 72 11 [3,1,0,8,9,7,5,6,10,2] [] [] t140278 = true := by
  decide +kernel
def t140277 : CertTree := (.conflictDup 1 3 6 8)
theorem t140277_ok : checkTreeNode 11 72 11 [3,1,10,8,9,7,5,6,0,2] [] [] t140277 = true := by
  decide +kernel
def t140276 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140276_ok : checkTreeNode 11 72 11 [3,1,0,8,9,7,5,6,0,2] [10] [] t140276 = true := by
  decide +kernel
def t140275 : CertTree := (.conflictDup 3 5 7 9)
theorem t140275_ok : checkTreeNode 11 72 11 [3,1,0,9,7,8,5,6,10,2] [] [] t140275 = true := by
  decide +kernel
def t140274 : CertTree := (.conflictDup 1 3 6 8)
theorem t140274_ok : checkTreeNode 11 72 11 [3,1,10,9,7,8,5,6,0,2] [] [] t140274 = true := by
  decide +kernel
def t140273 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140273_ok : checkTreeNode 11 72 11 [3,1,0,9,7,8,5,6,0,2] [10] [] t140273 = true := by
  decide +kernel
def t140272 : CertTree := (.conflictDup 4 6 7 9)
theorem t140272_ok : checkTreeNode 11 72 11 [3,1,0,8,7,9,5,6,10,2] [] [] t140272 = true := by
  decide +kernel
def t140271 : CertTree := (.conflictDup 1 3 6 8)
theorem t140271_ok : checkTreeNode 11 72 11 [3,1,10,8,7,9,5,6,0,2] [] [] t140271 = true := by
  decide +kernel
def t140270 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140270_ok : checkTreeNode 11 72 11 [3,1,0,8,7,9,5,6,0,2] [10] [] t140270 = true := by
  decide +kernel
def t140269 : CertTree := (.advance 6 8 t174899)
theorem t140269_ok : checkTreeNode 11 72 11 [3,1,9,8,7,0,5,6,0,2] [] [] t140269 = true := by
  dsimp only [t140269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174899_ok]
  decide +kernel
def t140268 : CertTree := (.conflictDup 0 3 8 10)
theorem t140268_ok : checkTreeNode 11 72 11 [3,1,8,0,7,0,5,6,10,2] [] [] t140268 = true := by
  decide +kernel
def t140267 : CertTree := (.advance 6 8 t174898)
theorem t140267_ok : checkTreeNode 11 72 11 [3,1,8,0,7,10,5,6,0,2] [] [] t140267 = true := by
  dsimp only [t140267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174898_ok]
  decide +kernel
def t140266 : CertTree := (.advance 6 8 t174897)
theorem t140266_ok : checkTreeNode 11 72 11 [3,1,8,10,7,0,5,6,0,2] [] [] t140266 = true := by
  dsimp only [t140266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174897_ok]
  decide +kernel
def t140265 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t140265_ok : checkTreeNode 11 72 11 [3,1,8,0,7,0,5,6,0,2] [10] [] t140265 = true := by
  decide +kernel
def t140264 : CertTree := (.conflictDup 3 5 7 9)
theorem t140264_ok : checkTreeNode 11 72 11 [3,1,0,7,9,8,5,6,10,2] [] [] t140264 = true := by
  decide +kernel
def t140263 : CertTree := (.conflictDup 1 3 6 8)
theorem t140263_ok : checkTreeNode 11 72 11 [3,1,10,7,9,8,5,6,0,2] [] [] t140263 = true := by
  decide +kernel
def t140262 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140262_ok : checkTreeNode 11 72 11 [3,1,0,7,9,8,5,6,0,2] [10] [] t140262 = true := by
  decide +kernel
def t140261 : CertTree := (.advance 6 8 t174896)
theorem t140261_ok : checkTreeNode 11 72 11 [3,1,0,7,8,9,5,6,10,2] [] [] t140261 = true := by
  dsimp only [t140261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174896_ok]
  decide +kernel
def t140260 : CertTree := (.conflictDup 1 3 6 8)
theorem t140260_ok : checkTreeNode 11 72 11 [3,1,10,7,8,9,5,6,0,2] [] [] t140260 = true := by
  decide +kernel
def t140259 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140259_ok : checkTreeNode 11 72 11 [3,1,0,7,8,9,5,6,0,2] [10] [] t140259 = true := by
  decide +kernel
def t140258 : CertTree := (.advance 6 8 t174895)
theorem t140258_ok : checkTreeNode 11 72 11 [3,1,9,7,8,0,5,6,0,2] [] [] t140258 = true := by
  dsimp only [t140258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174895_ok]
  decide +kernel
def t140257 : CertTree := (.conflictDup 0 3 8 10)
theorem t140257_ok : checkTreeNode 11 72 11 [3,1,8,7,0,0,5,6,10,2] [] [] t140257 = true := by
  decide +kernel
def t140256 : CertTree := (.conflictDup 2 4 5 7)
theorem t140256_ok : checkTreeNode 11 72 11 [3,1,8,7,0,10,5,6,0,2] [] [] t140256 = true := by
  decide +kernel
def t140255 : CertTree := (.advance 6 8 t174894)
theorem t140255_ok : checkTreeNode 11 72 11 [3,1,8,7,10,0,5,6,0,2] [] [] t140255 = true := by
  dsimp only [t140255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174894_ok]
  decide +kernel
def t140254 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t140254_ok : checkTreeNode 11 72 11 [3,1,8,7,0,0,5,6,0,2] [10] [] t140254 = true := by
  decide +kernel
def t140253 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t140253_ok : checkTreeNode 11 72 11 [3,1,0,0,10,6,5,8,7,2] [] [] t140253 = true := by
  decide +kernel
def t140252 : CertTree := (.advance 5 7 t174893)
theorem t140252_ok : checkTreeNode 11 72 11 [3,1,0,10,0,6,5,8,7,2] [] [] t140252 = true := by
  dsimp only [t140252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174893_ok]
  decide +kernel
def t140251 : CertTree := (.conflictDup 1 3 5 7)
theorem t140251_ok : checkTreeNode 11 72 11 [3,1,10,0,0,6,5,8,7,2] [] [] t140251 = true := by
  decide +kernel
def t140250 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t140250_ok : checkTreeNode 11 72 11 [3,1,0,0,0,6,5,8,7,2] [10] [] t140250 = true := by
  decide +kernel
def t140249 : CertTree := (.conflictDup 4 7 7 10)
theorem t140249_ok : checkTreeNode 11 72 11 [3,1,0,0,8,6,5,10,7,2] [] [] t140249 = true := by
  decide +kernel
def t140248 : CertTree := (.advance 5 7 t174892)
theorem t140248_ok : checkTreeNode 11 72 11 [3,1,0,10,8,6,5,0,7,2] [] [] t140248 = true := by
  dsimp only [t140248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174892_ok]
  decide +kernel
def t140247 : CertTree := (.conflictDup 1 3 5 7)
theorem t140247_ok : checkTreeNode 11 72 11 [3,1,10,0,8,6,5,0,7,2] [] [] t140247 = true := by
  decide +kernel
def t140246 : CertTree := (.dual 5 [(1,p 0xa90838b1c318818c2),(1,p 0x842048e18c4)] [])
theorem t140246_ok : checkTreeNode 11 72 11 [3,1,0,0,8,6,5,0,7,2] [10] [] t140246 = true := by
  decide +kernel
def t140245 : CertTree := (.advance 5 7 t174891)
theorem t140245_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,5,10,7,2] [] [] t140245 = true := by
  dsimp only [t140245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174891_ok]
  decide +kernel
def t140244 : CertTree := (.advance 5 7 t174890)
theorem t140244_ok : checkTreeNode 11 72 11 [3,1,0,8,10,6,5,0,7,2] [] [] t140244 = true := by
  dsimp only [t140244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174890_ok]
  decide +kernel
def t140243 : CertTree := (.conflictDup 1 3 5 7)
theorem t140243_ok : checkTreeNode 11 72 11 [3,1,10,8,0,6,5,0,7,2] [] [] t140243 = true := by
  decide +kernel
def t140242 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(714,p 0x14a50e18c4),(2143,p 0x294a)] [])
theorem t140242_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,5,0,7,2] [10] [] t140242 = true := by
  decide +kernel
def t140241 : CertTree := (.advance 5 7 t174889)
theorem t140241_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,5,7,8,2] [] [] t140241 = true := by
  dsimp only [t140241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174889_ok]
  decide +kernel
def t140240 : CertTree := (.conflictDup 6 8 8 10)
theorem t140240_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,5,7,10,2] [] [] t140240 = true := by
  decide +kernel
def t140239 : CertTree := (.conflictDup 1 3 5 7)
theorem t140239_ok : checkTreeNode 11 72 11 [3,1,10,9,8,6,5,7,0,2] [] [] t140239 = true := by
  decide +kernel
def t140238 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140238_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,5,7,0,2] [10] [] t140238 = true := by
  decide +kernel
def t140237 : CertTree := (.conflictDup 6 8 8 10)
theorem t140237_ok : checkTreeNode 11 72 11 [3,1,0,8,9,6,5,7,10,2] [] [] t140237 = true := by
  decide +kernel
def t140236 : CertTree := (.conflictDup 2 4 5 8)
theorem t140236_ok : checkTreeNode 11 72 11 [3,1,10,8,9,6,5,7,0,2] [] [] t140236 = true := by
  decide +kernel
def t140235 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140235_ok : checkTreeNode 11 72 11 [3,1,0,8,9,6,5,7,0,2] [10] [] t140235 = true := by
  decide +kernel
def t140234 : CertTree := (.advance 5 7 t174888)
theorem t140234_ok : checkTreeNode 11 72 11 [3,1,0,0,7,6,5,9,8,2] [] [] t140234 = true := by
  dsimp only [t140234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174888_ok]
  decide +kernel
def t140233 : CertTree := (.advance 5 7 t174887)
theorem t140233_ok : checkTreeNode 11 72 11 [3,1,0,9,7,6,5,0,8,2] [] [] t140233 = true := by
  dsimp only [t140233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174887_ok]
  decide +kernel
def t140232 : CertTree := (.conflictDup 3 6 7 10)
theorem t140232_ok : checkTreeNode 11 72 11 [3,1,0,8,7,6,5,9,10,2] [] [] t140232 = true := by
  decide +kernel
def t140231 : CertTree := (.conflictDup 0 3 6 8)
theorem t140231_ok : checkTreeNode 11 72 11 [3,1,10,8,7,6,5,9,0,2] [] [] t140231 = true := by
  decide +kernel
def t140230 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140230_ok : checkTreeNode 11 72 11 [3,1,0,8,7,6,5,9,0,2] [10] [] t140230 = true := by
  decide +kernel
def t140229 : CertTree := (.conflictDup 0 3 8 10)
theorem t140229_ok : checkTreeNode 11 72 11 [3,1,8,0,7,6,5,0,10,2] [] [] t140229 = true := by
  decide +kernel
def t140228 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t140228_ok : checkTreeNode 11 72 11 [3,1,8,0,7,6,5,10,0,2] [] [] t140228 = true := by
  decide +kernel
def t140227 : CertTree := (.conflictDup 2 4 4 7)
theorem t140227_ok : checkTreeNode 11 72 11 [3,1,8,10,7,6,5,0,0,2] [] [] t140227 = true := by
  decide +kernel
def t140226 : CertTree := (.dual 10005 [(417,p 0x555290714830a41488e41872083902),(2291,p 0x1544841c2108),(625,p 0xa4a42108)] [])
theorem t140226_ok : checkTreeNode 11 72 11 [3,1,8,0,7,6,5,0,0,2] [10] [] t140226 = true := by
  decide +kernel
def t140225 : CertTree := (.advance 5 7 t174886)
theorem t140225_ok : checkTreeNode 11 72 11 [3,1,0,7,0,6,5,9,8,2] [] [] t140225 = true := by
  dsimp only [t140225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174886_ok]
  decide +kernel
def t140224 : CertTree := (.advance 5 7 t174885)
theorem t140224_ok : checkTreeNode 11 72 11 [3,1,0,7,9,6,5,0,8,2] [] [] t140224 = true := by
  dsimp only [t140224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174885_ok]
  decide +kernel
def t140223 : CertTree := (.conflictDup 4 7 7 10)
theorem t140223_ok : checkTreeNode 11 72 11 [3,1,0,7,9,6,5,8,10,2] [] [] t140223 = true := by
  decide +kernel
def t140222 : CertTree := (.conflictDup 1 3 5 7)
theorem t140222_ok : checkTreeNode 11 72 11 [3,1,10,7,9,6,5,8,0,2] [] [] t140222 = true := by
  decide +kernel
def t140221 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140221_ok : checkTreeNode 11 72 11 [3,1,0,7,9,6,5,8,0,2] [10] [] t140221 = true := by
  decide +kernel
def t101121 : CertTree := (.branch false t140288 [(2,t140289),(3,t140290),(5,t140291)])
theorem t101121_ok : checkTreeNode 11 72 10 [3,1,0,0,8,0,5,6,7,2] [] [] t101121 = true := by
  dsimp only [t101121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140288_ok,t140289_ok,t140290_ok,t140291_ok]
  decide +kernel
def t101120 : CertTree := (.branch false t140284 [(2,t140285),(4,t140286),(5,t140287)])
theorem t101120_ok : checkTreeNode 11 72 10 [3,1,0,8,0,0,5,6,7,2] [] [] t101120 = true := by
  dsimp only [t101120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140284_ok,t140285_ok,t140286_ok,t140287_ok]
  decide +kernel
def t101119 : CertTree := (.conflictDup 4 6 7 10)
theorem t101119_ok : checkTreeNode 11 72 10 [3,1,0,0,9,7,5,6,8,2] [] [] t101119 = true := by
  decide +kernel
def t101118 : CertTree := (.advance 8 10 t140283)
theorem t101118_ok : checkTreeNode 11 72 10 [3,1,0,9,0,7,5,6,8,2] [] [] t101118 = true := by
  dsimp only [t101118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140283_ok]
  decide +kernel
def t101117 : CertTree := (.conflictDup 1 3 8 10)
theorem t101117_ok : checkTreeNode 11 72 10 [3,1,9,0,0,7,5,6,8,2] [] [] t101117 = true := by
  decide +kernel
def t101116 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t101116_ok : checkTreeNode 11 72 10 [3,1,0,0,0,7,5,6,8,2] [9] [] t101116 = true := by
  decide +kernel
def t101115 : CertTree := (.conflictDup 6 8 8 10)
theorem t101115_ok : checkTreeNode 11 72 10 [3,1,0,0,8,7,5,6,9,2] [] [] t101115 = true := by
  decide +kernel
def t101114 : CertTree := (.branch false t140280 [(2,t140281),(8,t140282)])
theorem t101114_ok : checkTreeNode 11 72 10 [3,1,0,9,8,7,5,6,0,2] [] [] t101114 = true := by
  dsimp only [t101114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140280_ok,t140281_ok,t140282_ok]
  decide +kernel
def t101113 : CertTree := (.advance 1 3 t140279)
theorem t101113_ok : checkTreeNode 11 72 10 [3,1,9,0,8,7,5,6,0,2] [] [] t101113 = true := by
  dsimp only [t101113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140279_ok]
  decide +kernel
def t101112 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101112_ok : checkTreeNode 11 72 10 [3,1,0,0,8,7,5,6,0,2] [9] [] t101112 = true := by
  decide +kernel
def t101111 : CertTree := (.conflictDup 6 8 8 10)
theorem t101111_ok : checkTreeNode 11 72 10 [3,1,0,8,0,7,5,6,9,2] [] [] t101111 = true := by
  decide +kernel
def t101110 : CertTree := (.branch false t140276 [(2,t140277),(8,t140278)])
theorem t101110_ok : checkTreeNode 11 72 10 [3,1,0,8,9,7,5,6,0,2] [] [] t101110 = true := by
  dsimp only [t101110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140276_ok,t140277_ok,t140278_ok]
  decide +kernel
def t101109 : CertTree := (.conflictDup 1 4 5 8)
theorem t101109_ok : checkTreeNode 11 72 10 [3,1,9,8,0,7,5,6,0,2] [] [] t101109 = true := by
  decide +kernel
def t101108 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101108_ok : checkTreeNode 11 72 10 [3,1,0,8,0,7,5,6,0,2] [9] [] t101108 = true := by
  decide +kernel
def t101107 : CertTree := (.conflictDup 4 6 7 10)
theorem t101107_ok : checkTreeNode 11 72 10 [3,1,0,0,7,9,5,6,8,2] [] [] t101107 = true := by
  decide +kernel
def t101106 : CertTree := (.conflictDup 3 5 7 10)
theorem t101106_ok : checkTreeNode 11 72 10 [3,1,0,9,7,0,5,6,8,2] [] [] t101106 = true := by
  decide +kernel
def t101105 : CertTree := (.conflictDup 1 3 8 10)
theorem t101105_ok : checkTreeNode 11 72 10 [3,1,9,0,7,0,5,6,8,2] [] [] t101105 = true := by
  decide +kernel
def t101104 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t101104_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,5,6,8,2] [9] [] t101104 = true := by
  decide +kernel
def t101103 : CertTree := (.conflictDup 6 8 8 10)
theorem t101103_ok : checkTreeNode 11 72 10 [3,1,0,0,7,8,5,6,9,2] [] [] t101103 = true := by
  decide +kernel
def t101102 : CertTree := (.branch false t140273 [(2,t140274),(8,t140275)])
theorem t101102_ok : checkTreeNode 11 72 10 [3,1,0,9,7,8,5,6,0,2] [] [] t101102 = true := by
  dsimp only [t101102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140273_ok,t140274_ok,t140275_ok]
  decide +kernel
def t101101 : CertTree := (.conflictDup 0 3 5 7)
theorem t101101_ok : checkTreeNode 11 72 10 [3,1,9,0,7,8,5,6,0,2] [] [] t101101 = true := by
  decide +kernel
def t101100 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101100_ok : checkTreeNode 11 72 10 [3,1,0,0,7,8,5,6,0,2] [9] [] t101100 = true := by
  decide +kernel
def t101099 : CertTree := (.conflictDup 6 8 8 10)
theorem t101099_ok : checkTreeNode 11 72 10 [3,1,0,8,7,0,5,6,9,2] [] [] t101099 = true := by
  decide +kernel
def t101098 : CertTree := (.branch false t140270 [(2,t140271),(8,t140272)])
theorem t101098_ok : checkTreeNode 11 72 10 [3,1,0,8,7,9,5,6,0,2] [] [] t101098 = true := by
  dsimp only [t101098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140270_ok,t140271_ok,t140272_ok]
  decide +kernel
def t101097 : CertTree := (.advance 1 3 t140269)
theorem t101097_ok : checkTreeNode 11 72 10 [3,1,9,8,7,0,5,6,0,2] [] [] t101097 = true := by
  dsimp only [t101097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140269_ok]
  decide +kernel
def t101096 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101096_ok : checkTreeNode 11 72 10 [3,1,0,8,7,0,5,6,0,2] [9] [] t101096 = true := by
  decide +kernel
def t101095 : CertTree := (.branch false t140265 [(3,t140266),(5,t140267),(8,t140268)])
theorem t101095_ok : checkTreeNode 11 72 10 [3,1,8,0,7,0,5,6,0,2] [] [] t101095 = true := by
  dsimp only [t101095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140265_ok,t140266_ok,t140267_ok,t140268_ok]
  decide +kernel
def t101094 : CertTree := (.conflictDup 5 7 7 9)
theorem t101094_ok : checkTreeNode 11 72 10 [3,1,0,7,0,9,5,6,8,2] [] [] t101094 = true := by
  decide +kernel
def t101093 : CertTree := (.conflictDup 3 5 7 10)
theorem t101093_ok : checkTreeNode 11 72 10 [3,1,0,7,9,0,5,6,8,2] [] [] t101093 = true := by
  decide +kernel
def t101092 : CertTree := (.conflictDup 1 3 8 10)
theorem t101092_ok : checkTreeNode 11 72 10 [3,1,9,7,0,0,5,6,8,2] [] [] t101092 = true := by
  decide +kernel
def t101091 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t101091_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,5,6,8,2] [9] [] t101091 = true := by
  decide +kernel
def t101090 : CertTree := (.conflictDup 6 8 8 10)
theorem t101090_ok : checkTreeNode 11 72 10 [3,1,0,7,0,8,5,6,9,2] [] [] t101090 = true := by
  decide +kernel
def t101089 : CertTree := (.branch false t140262 [(2,t140263),(8,t140264)])
theorem t101089_ok : checkTreeNode 11 72 10 [3,1,0,7,9,8,5,6,0,2] [] [] t101089 = true := by
  dsimp only [t101089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140262_ok,t140263_ok,t140264_ok]
  decide +kernel
def t101088 : CertTree := (.conflictDup 0 3 5 7)
theorem t101088_ok : checkTreeNode 11 72 10 [3,1,9,7,0,8,5,6,0,2] [] [] t101088 = true := by
  decide +kernel
def t101087 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101087_ok : checkTreeNode 11 72 10 [3,1,0,7,0,8,5,6,0,2] [9] [] t101087 = true := by
  decide +kernel
def t101086 : CertTree := (.conflictDup 6 8 8 10)
theorem t101086_ok : checkTreeNode 11 72 10 [3,1,0,7,8,0,5,6,9,2] [] [] t101086 = true := by
  decide +kernel
def t101085 : CertTree := (.branch false t140259 [(2,t140260),(8,t140261)])
theorem t101085_ok : checkTreeNode 11 72 10 [3,1,0,7,8,9,5,6,0,2] [] [] t101085 = true := by
  dsimp only [t101085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140259_ok,t140260_ok,t140261_ok]
  decide +kernel
def t101084 : CertTree := (.advance 1 3 t140258)
theorem t101084_ok : checkTreeNode 11 72 10 [3,1,9,7,8,0,5,6,0,2] [] [] t101084 = true := by
  dsimp only [t101084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140258_ok]
  decide +kernel
def t101083 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101083_ok : checkTreeNode 11 72 10 [3,1,0,7,8,0,5,6,0,2] [9] [] t101083 = true := by
  decide +kernel
def t101082 : CertTree := (.branch false t140254 [(4,t140255),(5,t140256),(8,t140257)])
theorem t101082_ok : checkTreeNode 11 72 10 [3,1,8,7,0,0,5,6,0,2] [] [] t101082 = true := by
  dsimp only [t101082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140254_ok,t140255_ok,t140256_ok,t140257_ok]
  decide +kernel
def t101081 : CertTree := (.branch false t140250 [(2,t140251),(3,t140252),(4,t140253)])
theorem t101081_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,5,8,7,2] [] [] t101081 = true := by
  dsimp only [t101081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140250_ok,t140251_ok,t140252_ok,t140253_ok]
  decide +kernel
def t101080 : CertTree := (.branch false t140246 [(2,t140247),(3,t140248),(7,t140249)])
theorem t101080_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,5,0,7,2] [] [] t101080 = true := by
  dsimp only [t101080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140246_ok,t140247_ok,t140248_ok,t140249_ok]
  decide +kernel
def t101079 : CertTree := (.branch false t140242 [(2,t140243),(4,t140244),(7,t140245)])
theorem t101079_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,5,0,7,2] [] [] t101079 = true := by
  dsimp only [t101079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140242_ok,t140243_ok,t140244_ok,t140245_ok]
  decide +kernel
def t101078 : CertTree := (.conflictDup 4 6 7 9)
theorem t101078_ok : checkTreeNode 11 72 10 [3,1,0,0,9,6,5,7,8,2] [] [] t101078 = true := by
  decide +kernel
def t101077 : CertTree := (.advance 8 10 t140241)
theorem t101077_ok : checkTreeNode 11 72 10 [3,1,0,9,0,6,5,7,8,2] [] [] t101077 = true := by
  dsimp only [t101077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140241_ok]
  decide +kernel
def t101076 : CertTree := (.conflictDup 1 3 8 10)
theorem t101076_ok : checkTreeNode 11 72 10 [3,1,9,0,0,6,5,7,8,2] [] [] t101076 = true := by
  decide +kernel
def t101075 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t101075_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,5,7,8,2] [9] [] t101075 = true := by
  decide +kernel
def t101074 : CertTree := (.conflictDup 5 7 8 10)
theorem t101074_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,5,7,9,2] [] [] t101074 = true := by
  decide +kernel
def t101073 : CertTree := (.branch false t140238 [(2,t140239),(8,t140240)])
theorem t101073_ok : checkTreeNode 11 72 10 [3,1,0,9,8,6,5,7,0,2] [] [] t101073 = true := by
  dsimp only [t101073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140238_ok,t140239_ok,t140240_ok]
  decide +kernel
def t101072 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t101072_ok : checkTreeNode 11 72 10 [3,1,9,0,8,6,5,7,0,2] [] [] t101072 = true := by
  decide +kernel
def t101071 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101071_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,5,7,0,2] [9] [] t101071 = true := by
  decide +kernel
def t101070 : CertTree := (.conflictDup 5 7 8 10)
theorem t101070_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,5,7,9,2] [] [] t101070 = true := by
  decide +kernel
def t101069 : CertTree := (.branch false t140235 [(2,t140236),(8,t140237)])
theorem t101069_ok : checkTreeNode 11 72 10 [3,1,0,8,9,6,5,7,0,2] [] [] t101069 = true := by
  dsimp only [t101069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140235_ok,t140236_ok,t140237_ok]
  decide +kernel
def t101068 : CertTree := (.conflictDup 1 4 5 8)
theorem t101068_ok : checkTreeNode 11 72 10 [3,1,9,8,0,6,5,7,0,2] [] [] t101068 = true := by
  decide +kernel
def t101067 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101067_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,5,7,0,2] [9] [] t101067 = true := by
  decide +kernel
def t101066 : CertTree := (.advance 8 10 t140234)
theorem t101066_ok : checkTreeNode 11 72 10 [3,1,0,0,7,6,5,9,8,2] [] [] t101066 = true := by
  dsimp only [t101066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140234_ok]
  decide +kernel
def t101065 : CertTree := (.advance 8 10 t140233)
theorem t101065_ok : checkTreeNode 11 72 10 [3,1,0,9,7,6,5,0,8,2] [] [] t101065 = true := by
  dsimp only [t101065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140233_ok]
  decide +kernel
def t101064 : CertTree := (.conflictDup 1 3 8 10)
theorem t101064_ok : checkTreeNode 11 72 10 [3,1,9,0,7,6,5,0,8,2] [] [] t101064 = true := by
  decide +kernel
def t101063 : CertTree := (.dual 9998 [(833,p 0x15290712830d24418820c2),(2500,p 0x842048e18c4),(834,p 0x84202108)] [])
theorem t101063_ok : checkTreeNode 11 72 10 [3,1,0,0,7,6,5,0,8,2] [9] [] t101063 = true := by
  decide +kernel
def t101062 : CertTree := (.conflictDup 5 7 8 10)
theorem t101062_ok : checkTreeNode 11 72 10 [3,1,0,8,7,6,5,0,9,2] [] [] t101062 = true := by
  decide +kernel
def t101061 : CertTree := (.branch false t140230 [(2,t140231),(8,t140232)])
theorem t101061_ok : checkTreeNode 11 72 10 [3,1,0,8,7,6,5,9,0,2] [] [] t101061 = true := by
  dsimp only [t101061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140230_ok,t140231_ok,t140232_ok]
  decide +kernel
def t101060 : CertTree := (.conflictDup 1 4 4 7)
theorem t101060_ok : checkTreeNode 11 72 10 [3,1,9,8,7,6,5,0,0,2] [] [] t101060 = true := by
  decide +kernel
def t101059 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t101059_ok : checkTreeNode 11 72 10 [3,1,0,8,7,6,5,0,0,2] [9] [] t101059 = true := by
  decide +kernel
def t101058 : CertTree := (.branch false t140226 [(3,t140227),(7,t140228),(8,t140229)])
theorem t101058_ok : checkTreeNode 11 72 10 [3,1,8,0,7,6,5,0,0,2] [] [] t101058 = true := by
  dsimp only [t101058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140226_ok,t140227_ok,t140228_ok,t140229_ok]
  decide +kernel
def t101057 : CertTree := (.advance 8 10 t140225)
theorem t101057_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,5,9,8,2] [] [] t101057 = true := by
  dsimp only [t101057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140225_ok]
  decide +kernel
def t101056 : CertTree := (.advance 8 10 t140224)
theorem t101056_ok : checkTreeNode 11 72 10 [3,1,0,7,9,6,5,0,8,2] [] [] t101056 = true := by
  dsimp only [t101056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140224_ok]
  decide +kernel
def t101055 : CertTree := (.conflictDup 1 3 8 10)
theorem t101055_ok : checkTreeNode 11 72 10 [3,1,9,7,0,6,5,0,8,2] [] [] t101055 = true := by
  decide +kernel
def t101054 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t101054_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,5,0,8,2] [9] [] t101054 = true := by
  decide +kernel
def t101053 : CertTree := (.conflictDup 5 7 8 10)
theorem t101053_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,5,8,9,2] [] [] t101053 = true := by
  decide +kernel
def t101052 : CertTree := (.branch false t140221 [(2,t140222),(8,t140223)])
theorem t101052_ok : checkTreeNode 11 72 10 [3,1,0,7,9,6,5,8,0,2] [] [] t101052 = true := by
  dsimp only [t101052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140221_ok,t140222_ok,t140223_ok]
  decide +kernel
def t101051 : CertTree := (.conflictDup 0 3 6 8)
theorem t101051_ok : checkTreeNode 11 72 10 [3,1,9,7,0,6,5,8,0,2] [] [] t101051 = true := by
  decide +kernel
def t101050 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101050_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,5,8,0,2] [9] [] t101050 = true := by
  decide +kernel
def t101049 : CertTree := (.conflictDup 5 7 8 10)
theorem t101049_ok : checkTreeNode 11 72 10 [3,1,0,7,8,6,5,0,9,2] [] [] t101049 = true := by
  decide +kernel
def t101048 : CertTree := (.conflictDup 4 6 6 8)
theorem t101048_ok : checkTreeNode 11 72 10 [3,1,0,7,8,6,5,9,0,2] [] [] t101048 = true := by
  decide +kernel
def t101047 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t101047_ok : checkTreeNode 11 72 10 [3,1,9,7,8,6,5,0,0,2] [] [] t101047 = true := by
  decide +kernel
def t101046 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t101046_ok : checkTreeNode 11 72 10 [3,1,0,7,8,6,5,0,0,2] [9] [] t101046 = true := by
  decide +kernel
def t62409 : CertTree := (.conflictDup 5 7 7 9)
theorem t62409_ok : checkTreeNode 11 72 9 [3,1,0,0,0,8,5,6,7,2] [] [] t62409 = true := by
  decide +kernel
def t62408 : CertTree := (.advance 8 10 t101121)
theorem t62408_ok : checkTreeNode 11 72 9 [3,1,0,0,8,0,5,6,7,2] [] [] t62408 = true := by
  dsimp only [t62408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101121_ok]
  decide +kernel
def t62407 : CertTree := (.advance 8 10 t101120)
theorem t62407_ok : checkTreeNode 11 72 9 [3,1,0,8,0,0,5,6,7,2] [] [] t62407 = true := by
  dsimp only [t62407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101120_ok]
  decide +kernel
def t62406 : CertTree := (.conflictDup 1 3 8 10)
theorem t62406_ok : checkTreeNode 11 72 9 [3,1,8,0,0,0,5,6,7,2] [] [] t62406 = true := by
  decide +kernel
def t62405 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t62405_ok : checkTreeNode 11 72 9 [3,1,0,0,0,0,5,6,7,2] [8] [] t62405 = true := by
  decide +kernel
def t62404 : CertTree := (.branch false t101116 [(2,t101117),(3,t101118),(4,t101119)])
theorem t62404_ok : checkTreeNode 11 72 9 [3,1,0,0,0,7,5,6,8,2] [] [] t62404 = true := by
  dsimp only [t62404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101116_ok,t101117_ok,t101118_ok,t101119_ok]
  decide +kernel
def t62403 : CertTree := (.branch false t101112 [(2,t101113),(3,t101114),(8,t101115)])
theorem t62403_ok : checkTreeNode 11 72 9 [3,1,0,0,8,7,5,6,0,2] [] [] t62403 = true := by
  dsimp only [t62403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101112_ok,t101113_ok,t101114_ok,t101115_ok]
  decide +kernel
def t62402 : CertTree := (.branch false t101108 [(2,t101109),(4,t101110),(8,t101111)])
theorem t62402_ok : checkTreeNode 11 72 9 [3,1,0,8,0,7,5,6,0,2] [] [] t62402 = true := by
  dsimp only [t62402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101108_ok,t101109_ok,t101110_ok,t101111_ok]
  decide +kernel
def t62401 : CertTree := (.conflictDup 0 3 5 7)
theorem t62401_ok : checkTreeNode 11 72 9 [3,1,8,0,0,7,5,6,0,2] [] [] t62401 = true := by
  decide +kernel
def t62400 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t62400_ok : checkTreeNode 11 72 9 [3,1,0,0,0,7,5,6,0,2] [8] [] t62400 = true := by
  decide +kernel
def t62399 : CertTree := (.branch false t101104 [(2,t101105),(3,t101106),(5,t101107)])
theorem t62399_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,5,6,8,2] [] [] t62399 = true := by
  dsimp only [t62399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101104_ok,t101105_ok,t101106_ok,t101107_ok]
  decide +kernel
def t62398 : CertTree := (.branch false t101100 [(2,t101101),(3,t101102),(8,t101103)])
theorem t62398_ok : checkTreeNode 11 72 9 [3,1,0,0,7,8,5,6,0,2] [] [] t62398 = true := by
  dsimp only [t62398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101100_ok,t101101_ok,t101102_ok,t101103_ok]
  decide +kernel
def t62397 : CertTree := (.branch false t101096 [(2,t101097),(5,t101098),(8,t101099)])
theorem t62397_ok : checkTreeNode 11 72 9 [3,1,0,8,7,0,5,6,0,2] [] [] t62397 = true := by
  dsimp only [t62397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101096_ok,t101097_ok,t101098_ok,t101099_ok]
  decide +kernel
def t62396 : CertTree := (.advance 1 3 t101095)
theorem t62396_ok : checkTreeNode 11 72 9 [3,1,8,0,7,0,5,6,0,2] [] [] t62396 = true := by
  dsimp only [t62396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101095_ok]
  decide +kernel
def t62395 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t62395_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,5,6,0,2] [8] [] t62395 = true := by
  decide +kernel
def t62394 : CertTree := (.branch false t101091 [(2,t101092),(4,t101093),(5,t101094)])
theorem t62394_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,5,6,8,2] [] [] t62394 = true := by
  dsimp only [t62394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101091_ok,t101092_ok,t101093_ok,t101094_ok]
  decide +kernel
def t62393 : CertTree := (.branch false t101087 [(2,t101088),(4,t101089),(8,t101090)])
theorem t62393_ok : checkTreeNode 11 72 9 [3,1,0,7,0,8,5,6,0,2] [] [] t62393 = true := by
  dsimp only [t62393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101087_ok,t101088_ok,t101089_ok,t101090_ok]
  decide +kernel
def t62392 : CertTree := (.branch false t101083 [(2,t101084),(5,t101085),(8,t101086)])
theorem t62392_ok : checkTreeNode 11 72 9 [3,1,0,7,8,0,5,6,0,2] [] [] t62392 = true := by
  dsimp only [t62392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101083_ok,t101084_ok,t101085_ok,t101086_ok]
  decide +kernel
def t62391 : CertTree := (.advance 1 3 t101082)
theorem t62391_ok : checkTreeNode 11 72 9 [3,1,8,7,0,0,5,6,0,2] [] [] t62391 = true := by
  dsimp only [t62391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101082_ok]
  decide +kernel
def t62390 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t62390_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,5,6,0,2] [8] [] t62390 = true := by
  decide +kernel
def t62389 : CertTree := (.advance 8 10 t101081)
theorem t62389_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,5,8,7,2] [] [] t62389 = true := by
  dsimp only [t62389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101081_ok]
  decide +kernel
def t62388 : CertTree := (.advance 8 10 t101080)
theorem t62388_ok : checkTreeNode 11 72 9 [3,1,0,0,8,6,5,0,7,2] [] [] t62388 = true := by
  dsimp only [t62388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101080_ok]
  decide +kernel
def t62387 : CertTree := (.advance 8 10 t101079)
theorem t62387_ok : checkTreeNode 11 72 9 [3,1,0,8,0,6,5,0,7,2] [] [] t62387 = true := by
  dsimp only [t62387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101079_ok]
  decide +kernel
def t62386 : CertTree := (.conflictDup 1 3 8 10)
theorem t62386_ok : checkTreeNode 11 72 9 [3,1,8,0,0,6,5,0,7,2] [] [] t62386 = true := by
  decide +kernel
def t62385 : CertTree := (.dual 5002 [(278,p 0x54a41c520c44d24418820c2),(1111,p 0x42103491c318818c2),(1111,p 0x2108162108)] [])
theorem t62385_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,5,0,7,2] [8] [] t62385 = true := by
  decide +kernel
def t62384 : CertTree := (.branch false t101075 [(2,t101076),(3,t101077),(4,t101078)])
theorem t62384_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,5,7,8,2] [] [] t62384 = true := by
  dsimp only [t62384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101075_ok,t101076_ok,t101077_ok,t101078_ok]
  decide +kernel
def t62383 : CertTree := (.branch false t101071 [(2,t101072),(3,t101073),(8,t101074)])
theorem t62383_ok : checkTreeNode 11 72 9 [3,1,0,0,8,6,5,7,0,2] [] [] t62383 = true := by
  dsimp only [t62383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101071_ok,t101072_ok,t101073_ok,t101074_ok]
  decide +kernel
def t62382 : CertTree := (.branch false t101067 [(2,t101068),(4,t101069),(8,t101070)])
theorem t62382_ok : checkTreeNode 11 72 9 [3,1,0,8,0,6,5,7,0,2] [] [] t62382 = true := by
  dsimp only [t62382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101067_ok,t101068_ok,t101069_ok,t101070_ok]
  decide +kernel
def t62381 : CertTree := (.conflictDup 0 3 6 8)
theorem t62381_ok : checkTreeNode 11 72 9 [3,1,8,0,0,6,5,7,0,2] [] [] t62381 = true := by
  decide +kernel
def t62380 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t62380_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,5,7,0,2] [8] [] t62380 = true := by
  decide +kernel
def t62379 : CertTree := (.branch false t101063 [(2,t101064),(3,t101065),(7,t101066)])
theorem t62379_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,5,0,8,2] [] [] t62379 = true := by
  dsimp only [t62379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101063_ok,t101064_ok,t101065_ok,t101066_ok]
  decide +kernel
def t62378 : CertTree := (.conflictDup 4 6 6 8)
theorem t62378_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,5,8,0,2] [] [] t62378 = true := by
  decide +kernel
def t62377 : CertTree := (.branch false t101059 [(2,t101060),(7,t101061),(8,t101062)])
theorem t62377_ok : checkTreeNode 11 72 9 [3,1,0,8,7,6,5,0,0,2] [] [] t62377 = true := by
  dsimp only [t62377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101059_ok,t101060_ok,t101061_ok,t101062_ok]
  decide +kernel
def t62376 : CertTree := (.advance 1 3 t101058)
theorem t62376_ok : checkTreeNode 11 72 9 [3,1,8,0,7,6,5,0,0,2] [] [] t62376 = true := by
  dsimp only [t62376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101058_ok]
  decide +kernel
def t62375 : CertTree := (.dual 11 [(1,p 0xaaa520e290610828f2c518820c2),(1,p 0xa90840b1c318818c2)] [])
theorem t62375_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,5,0,0,2] [8] [] t62375 = true := by
  decide +kernel
def t62374 : CertTree := (.branch false t101054 [(2,t101055),(4,t101056),(7,t101057)])
theorem t62374_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,5,0,8,2] [] [] t62374 = true := by
  dsimp only [t62374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101054_ok,t101055_ok,t101056_ok,t101057_ok]
  decide +kernel
def t62373 : CertTree := (.branch false t101050 [(2,t101051),(4,t101052),(8,t101053)])
theorem t62373_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,5,8,0,2] [] [] t62373 = true := by
  dsimp only [t62373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101050_ok,t101051_ok,t101052_ok,t101053_ok]
  decide +kernel
def t62372 : CertTree := (.branch false t101046 [(2,t101047),(7,t101048),(8,t101049)])
theorem t62372_ok : checkTreeNode 11 72 9 [3,1,0,7,8,6,5,0,0,2] [] [] t62372 = true := by
  dsimp only [t62372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101046_ok,t101047_ok,t101048_ok,t101049_ok]
  decide +kernel
def t62371 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t62371_ok : checkTreeNode 11 72 9 [3,1,8,7,0,6,5,0,0,2] [] [] t62371 = true := by
  decide +kernel
def t62370 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t62370_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,5,0,0,2] [8] [] t62370 = true := by
  decide +kernel
def t31864 : CertTree := (.branch false t62405 [(2,t62406),(3,t62407),(4,t62408),(5,t62409)])
theorem t31864_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,5,6,7,2] [] [] t31864 = true := by
  dsimp only [t31864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62405_ok,t62406_ok,t62407_ok,t62408_ok,t62409_ok]
  decide +kernel
def t31863 : CertTree := (.branch false t62400 [(2,t62401),(3,t62402),(4,t62403),(8,t62404)])
theorem t31863_ok : checkTreeNode 11 72 8 [3,1,0,0,0,7,5,6,0,2] [] [] t31863 = true := by
  dsimp only [t31863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62400_ok,t62401_ok,t62402_ok,t62403_ok,t62404_ok]
  decide +kernel
def t31862 : CertTree := (.branch false t62395 [(2,t62396),(3,t62397),(5,t62398),(8,t62399)])
theorem t31862_ok : checkTreeNode 11 72 8 [3,1,0,0,7,0,5,6,0,2] [] [] t31862 = true := by
  dsimp only [t31862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62395_ok,t62396_ok,t62397_ok,t62398_ok,t62399_ok]
  decide +kernel
def t31861 : CertTree := (.branch false t62390 [(2,t62391),(4,t62392),(5,t62393),(8,t62394)])
theorem t31861_ok : checkTreeNode 11 72 8 [3,1,0,7,0,0,5,6,0,2] [] [] t31861 = true := by
  dsimp only [t31861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62390_ok,t62391_ok,t62392_ok,t62393_ok,t62394_ok]
  decide +kernel
def t31860 : CertTree := (.conflictDup 0 3 6 8)
theorem t31860_ok : checkTreeNode 11 72 8 [3,1,7,0,0,0,5,6,0,2] [] [] t31860 = true := by
  decide +kernel
def t31859 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t31859_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,5,6,0,2] [7] [] t31859 = true := by
  decide +kernel
def t31858 : CertTree := (.branch false t62385 [(2,t62386),(3,t62387),(4,t62388),(7,t62389)])
theorem t31858_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,5,0,7,2] [] [] t31858 = true := by
  dsimp only [t31858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62385_ok,t62386_ok,t62387_ok,t62388_ok,t62389_ok]
  decide +kernel
def t31857 : CertTree := (.branch false t62380 [(2,t62381),(3,t62382),(4,t62383),(8,t62384)])
theorem t31857_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,5,7,0,2] [] [] t31857 = true := by
  dsimp only [t31857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62380_ok,t62381_ok,t62382_ok,t62383_ok,t62384_ok]
  decide +kernel
def t31856 : CertTree := (.branch false t62375 [(2,t62376),(3,t62377),(7,t62378),(8,t62379)])
theorem t31856_ok : checkTreeNode 11 72 8 [3,1,0,0,7,6,5,0,0,2] [] [] t31856 = true := by
  dsimp only [t31856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62375_ok,t62376_ok,t62377_ok,t62378_ok,t62379_ok]
  decide +kernel
def t31855 : CertTree := (.branch false t62370 [(2,t62371),(4,t62372),(7,t62373),(8,t62374)])
theorem t31855_ok : checkTreeNode 11 72 8 [3,1,0,7,0,6,5,0,0,2] [] [] t31855 = true := by
  dsimp only [t31855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62370_ok,t62371_ok,t62372_ok,t62373_ok,t62374_ok]
  decide +kernel
def t31854 : CertTree := (.conflictDup 0 3 5 7)
theorem t31854_ok : checkTreeNode 11 72 8 [3,1,7,0,0,6,5,0,0,2] [] [] t31854 = true := by
  decide +kernel
def t31853 : CertTree := (.dual 8 [(1,p 0x1554a41c420c3cd2c418820c2),(1,p 0x54842069218c6)] [])
theorem t31853_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,5,0,0,2] [7] [] t31853 = true := by
  decide +kernel
def t13342 : CertTree := (.branch false t31859 [(2,t31860),(3,t31861),(4,t31862),(5,t31863),(8,t31864)])
theorem t13342_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,5,6,0,2] [] [] t13342 = true := by
  dsimp only [t13342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31859_ok,t31860_ok,t31861_ok,t31862_ok,t31863_ok,t31864_ok]
  decide +kernel
def t13341 : CertTree := (.branch false t31853 [(2,t31854),(3,t31855),(4,t31856),(7,t31857),(8,t31858)])
theorem t13341_ok : checkTreeNode 11 72 7 [3,1,0,0,0,6,5,0,0,2] [] [] t13341 = true := by
  dsimp only [t13341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31853_ok,t31854_ok,t31855_ok,t31856_ok,t31857_ok,t31858_ok]
  decide +kernel
end Pure11L72
