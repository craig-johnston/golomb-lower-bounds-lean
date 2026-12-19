import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228842 : CertTree := (.conflictDup 1 4 6 10)
theorem t228842_ok : checkTreeNode 11 72 17 [1,6,16,3,5,14,10,2,9,4] [] [] t228842 = true := by
  decide +kernel
def t228841 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228841_ok : checkTreeNode 11 72 17 [1,6,0,3,5,14,10,2,9,4] [16] [] t228841 = true := by
  decide +kernel
def t226438 : CertTree := (.branch false t228841 [(2,t228842)])
theorem t226438_ok : checkTreeNode 11 72 16 [1,6,0,3,5,14,10,2,9,4] [] [] t226438 = true := by
  dsimp only [t226438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228841_ok,t228842_ok]
  decide +kernel
def t226437 : CertTree := (.conflictDup 1 4 6 10)
theorem t226437_ok : checkTreeNode 11 72 16 [1,5,15,3,14,8,10,2,7,4] [] [] t226437 = true := by
  decide +kernel
def t226436 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226436_ok : checkTreeNode 11 72 16 [1,5,0,3,14,8,10,2,7,4] [15] [] t226436 = true := by
  decide +kernel
def t226435 : CertTree := (.conflictDup 0 3 6 10)
theorem t226435_ok : checkTreeNode 11 72 16 [1,5,15,3,13,11,7,2,8,4] [] [] t226435 = true := by
  decide +kernel
def t226434 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226434_ok : checkTreeNode 11 72 16 [1,5,0,3,13,11,7,2,8,4] [15] [] t226434 = true := by
  decide +kernel
def t226433 : CertTree := (.conflictDup 1 4 6 10)
theorem t226433_ok : checkTreeNode 11 72 16 [1,5,15,3,8,13,7,2,10,4] [] [] t226433 = true := by
  decide +kernel
def t226432 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226432_ok : checkTreeNode 11 72 16 [1,5,0,3,8,13,7,2,10,4] [15] [] t226432 = true := by
  decide +kernel
def t221636 : CertTree := (.advance 7 10 t226438)
theorem t221636_ok : checkTreeNode 11 72 15 [1,6,0,3,5,14,10,2,9,4] [] [] t221636 = true := by
  dsimp only [t221636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226438_ok]
  decide +kernel
def t221635 : CertTree := (.conflictDup 0 3 6 9)
theorem t221635_ok : checkTreeNode 11 72 15 [1,6,14,3,5,0,10,2,9,4] [] [] t221635 = true := by
  decide +kernel
def t221634 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t221634_ok : checkTreeNode 11 72 15 [1,6,0,3,5,0,10,2,9,4] [14] [] t221634 = true := by
  decide +kernel
def t221633 : CertTree := (.branch false t226436 [(2,t226437)])
theorem t221633_ok : checkTreeNode 11 72 15 [1,5,0,3,14,8,10,2,7,4] [] [] t221633 = true := by
  dsimp only [t221633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226436_ok,t226437_ok]
  decide +kernel
def t221632 : CertTree := (.conflictDup 0 4 6 10)
theorem t221632_ok : checkTreeNode 11 72 15 [1,5,14,3,0,8,10,2,7,4] [] [] t221632 = true := by
  decide +kernel
def t221631 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t221631_ok : checkTreeNode 11 72 15 [1,5,0,3,0,8,10,2,7,4] [14] [] t221631 = true := by
  decide +kernel
def t221630 : CertTree := (.branch false t226434 [(2,t226435)])
theorem t221630_ok : checkTreeNode 11 72 15 [1,5,0,3,13,11,7,2,8,4] [] [] t221630 = true := by
  dsimp only [t221630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226434_ok,t226435_ok]
  decide +kernel
def t221629 : CertTree := (.branch false t226432 [(2,t226433)])
theorem t221629_ok : checkTreeNode 11 72 15 [1,5,0,3,8,13,7,2,10,4] [] [] t221629 = true := by
  dsimp only [t221629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226432_ok,t226433_ok]
  decide +kernel
def t210608 : CertTree := (.branch false t221634 [(2,t221635),(5,t221636)])
theorem t210608_ok : checkTreeNode 11 72 14 [1,6,0,3,5,0,10,2,9,4] [] [] t210608 = true := by
  dsimp only [t210608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221634_ok,t221635_ok,t221636_ok]
  decide +kernel
def t210607 : CertTree := (.conflictDup 3 6 6 9)
theorem t210607_ok : checkTreeNode 11 72 14 [1,6,0,3,5,13,9,2,10,4] [] [] t210607 = true := by
  decide +kernel
def t210606 : CertTree := (.conflictDup 2 4 7 10)
theorem t210606_ok : checkTreeNode 11 72 14 [1,6,13,3,5,0,9,2,10,4] [] [] t210606 = true := by
  decide +kernel
def t210605 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t210605_ok : checkTreeNode 11 72 14 [1,6,0,3,5,0,9,2,10,4] [13] [] t210605 = true := by
  decide +kernel
def t210604 : CertTree := (.branch false t221631 [(2,t221632),(4,t221633)])
theorem t210604_ok : checkTreeNode 11 72 14 [1,5,0,3,0,8,10,2,7,4] [] [] t210604 = true := by
  dsimp only [t210604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221631_ok,t221632_ok,t221633_ok]
  decide +kernel
def t210603 : CertTree := (.advance 7 10 t221630)
theorem t210603_ok : checkTreeNode 11 72 14 [1,5,0,3,13,11,7,2,8,4] [] [] t210603 = true := by
  dsimp only [t210603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221630_ok]
  decide +kernel
def t210602 : CertTree := (.conflictDup 1 4 6 10)
theorem t210602_ok : checkTreeNode 11 72 14 [1,5,13,3,0,11,7,2,8,4] [] [] t210602 = true := by
  decide +kernel
def t210601 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210601_ok : checkTreeNode 11 72 14 [1,5,0,3,0,11,7,2,8,4] [13] [] t210601 = true := by
  decide +kernel
def t210600 : CertTree := (.advance 8 10 t221629)
theorem t210600_ok : checkTreeNode 11 72 14 [1,5,0,3,8,13,7,2,10,4] [] [] t210600 = true := by
  dsimp only [t210600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221629_ok]
  decide +kernel
def t210599 : CertTree := (.conflictDup 2 4 7 10)
theorem t210599_ok : checkTreeNode 11 72 14 [1,5,13,3,8,0,7,2,10,4] [] [] t210599 = true := by
  decide +kernel
def t210598 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210598_ok : checkTreeNode 11 72 14 [1,5,0,3,8,0,7,2,10,4] [13] [] t210598 = true := by
  decide +kernel
def t210597 : CertTree := (.conflictDup 3 6 6 10)
theorem t210597_ok : checkTreeNode 11 72 14 [1,5,0,3,13,7,9,2,8,4] [] [] t210597 = true := by
  decide +kernel
def t210596 : CertTree := (.conflictDup 0 3 6 9)
theorem t210596_ok : checkTreeNode 11 72 14 [1,5,13,3,0,7,9,2,8,4] [] [] t210596 = true := by
  decide +kernel
def t210595 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210595_ok : checkTreeNode 11 72 14 [1,5,0,3,0,7,9,2,8,4] [13] [] t210595 = true := by
  decide +kernel
def t189183 : CertTree := (.advance 8 10 t210608)
theorem t189183_ok : checkTreeNode 11 72 13 [1,6,0,3,5,0,10,2,9,4] [] [] t189183 = true := by
  dsimp only [t189183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210608_ok]
  decide +kernel
def t189182 : CertTree := (.branch false t210605 [(2,t210606),(5,t210607)])
theorem t189182_ok : checkTreeNode 11 72 13 [1,6,0,3,5,0,9,2,10,4] [] [] t189182 = true := by
  dsimp only [t189182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210605_ok,t210606_ok,t210607_ok]
  decide +kernel
def t189181 : CertTree := (.conflictDup 3 6 7 10)
theorem t189181_ok : checkTreeNode 11 72 13 [1,6,0,3,5,10,9,2,12,4] [] [] t189181 = true := by
  decide +kernel
def t189180 : CertTree := (.conflictDup 1 4 5 8)
theorem t189180_ok : checkTreeNode 11 72 13 [1,6,12,3,5,10,9,2,0,4] [] [] t189180 = true := by
  decide +kernel
def t189179 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t189179_ok : checkTreeNode 11 72 13 [1,6,0,3,5,10,9,2,0,4] [12] [] t189179 = true := by
  decide +kernel
def t189178 : CertTree := (.advance 7 10 t210604)
theorem t189178_ok : checkTreeNode 11 72 13 [1,5,0,3,0,8,10,2,7,4] [] [] t189178 = true := by
  dsimp only [t189178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210604_ok]
  decide +kernel
def t189177 : CertTree := (.branch false t210601 [(2,t210602),(4,t210603)])
theorem t189177_ok : checkTreeNode 11 72 13 [1,5,0,3,0,11,7,2,8,4] [] [] t189177 = true := by
  dsimp only [t189177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210601_ok,t210602_ok,t210603_ok]
  decide +kernel
def t189176 : CertTree := (.branch false t210598 [(2,t210599),(5,t210600)])
theorem t189176_ok : checkTreeNode 11 72 13 [1,5,0,3,8,0,7,2,10,4] [] [] t189176 = true := by
  dsimp only [t189176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210598_ok,t210599_ok,t210600_ok]
  decide +kernel
def t189175 : CertTree := (.conflictDup 4 6 7 10)
theorem t189175_ok : checkTreeNode 11 72 13 [1,5,0,3,8,10,7,2,12,4] [] [] t189175 = true := by
  decide +kernel
def t189174 : CertTree := (.conflictDup 1 3 5 7)
theorem t189174_ok : checkTreeNode 11 72 13 [1,5,12,3,8,10,7,2,0,4] [] [] t189174 = true := by
  decide +kernel
def t189173 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t189173_ok : checkTreeNode 11 72 13 [1,5,0,3,8,10,7,2,0,4] [12] [] t189173 = true := by
  decide +kernel
def t189172 : CertTree := (.branch false t210595 [(2,t210596),(4,t210597)])
theorem t189172_ok : checkTreeNode 11 72 13 [1,5,0,3,0,7,9,2,8,4] [] [] t189172 = true := by
  dsimp only [t189172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210595_ok,t210596_ok,t210597_ok]
  decide +kernel
def t189171 : CertTree := (.conflictDup 3 6 7 10)
theorem t189171_ok : checkTreeNode 11 72 13 [1,5,0,3,7,8,9,2,12,4] [] [] t189171 = true := by
  decide +kernel
def t189170 : CertTree := (.conflictDup 1 3 5 7)
theorem t189170_ok : checkTreeNode 11 72 13 [1,5,12,3,7,8,9,2,0,4] [] [] t189170 = true := by
  decide +kernel
def t189169 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t189169_ok : checkTreeNode 11 72 13 [1,5,0,3,7,8,9,2,0,4] [12] [] t189169 = true := by
  decide +kernel
def t158982 : CertTree := (.advance 6 8 t189183)
theorem t158982_ok : checkTreeNode 11 72 12 [1,6,0,3,5,0,10,2,9,4] [] [] t158982 = true := by
  dsimp only [t158982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189183_ok]
  decide +kernel
def t158981 : CertTree := (.advance 7 9 t189182)
theorem t158981_ok : checkTreeNode 11 72 12 [1,6,0,3,5,0,9,2,10,4] [] [] t158981 = true := by
  dsimp only [t158981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189182_ok]
  decide +kernel
def t158980 : CertTree := (.branch false t189179 [(2,t189180),(8,t189181)])
theorem t158980_ok : checkTreeNode 11 72 12 [1,6,0,3,5,10,9,2,0,4] [] [] t158980 = true := by
  dsimp only [t158980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189179_ok,t189180_ok,t189181_ok]
  decide +kernel
def t158979 : CertTree := (.conflictDup 3 6 7 10)
theorem t158979_ok : checkTreeNode 11 72 12 [1,6,0,3,5,9,10,2,11,4] [] [] t158979 = true := by
  decide +kernel
def t158978 : CertTree := (.conflictDup 0 4 5 8)
theorem t158978_ok : checkTreeNode 11 72 12 [1,6,11,3,5,9,10,2,0,4] [] [] t158978 = true := by
  decide +kernel
def t158977 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158977_ok : checkTreeNode 11 72 12 [1,6,0,3,5,9,10,2,0,4] [11] [] t158977 = true := by
  decide +kernel
def t158976 : CertTree := (.advance 6 8 t189178)
theorem t158976_ok : checkTreeNode 11 72 12 [1,5,0,3,0,8,10,2,7,4] [] [] t158976 = true := by
  dsimp only [t158976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189178_ok]
  decide +kernel
def t158975 : CertTree := (.advance 8 10 t189177)
theorem t158975_ok : checkTreeNode 11 72 12 [1,5,0,3,0,11,7,2,8,4] [] [] t158975 = true := by
  dsimp only [t158975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189177_ok]
  decide +kernel
def t158974 : CertTree := (.conflictDup 3 5 7 10)
theorem t158974_ok : checkTreeNode 11 72 12 [1,5,0,3,11,0,7,2,8,4] [] [] t158974 = true := by
  decide +kernel
def t158973 : CertTree := (.conflictDup 2 4 7 10)
theorem t158973_ok : checkTreeNode 11 72 12 [1,5,11,3,0,0,7,2,8,4] [] [] t158973 = true := by
  decide +kernel
def t158972 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t158972_ok : checkTreeNode 11 72 12 [1,5,0,3,0,0,7,2,8,4] [11] [] t158972 = true := by
  decide +kernel
def t158971 : CertTree := (.conflictDup 3 5 8 10)
theorem t158971_ok : checkTreeNode 11 72 12 [1,5,0,3,11,8,7,2,10,4] [] [] t158971 = true := by
  decide +kernel
def t158970 : CertTree := (.conflictDup 2 4 8 10)
theorem t158970_ok : checkTreeNode 11 72 12 [1,5,11,3,0,8,7,2,10,4] [] [] t158970 = true := by
  decide +kernel
def t158969 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158969_ok : checkTreeNode 11 72 12 [1,5,0,3,0,8,7,2,10,4] [11] [] t158969 = true := by
  decide +kernel
def t158968 : CertTree := (.conflictDup 5 7 8 10)
theorem t158968_ok : checkTreeNode 11 72 12 [1,5,0,3,10,8,7,2,11,4] [] [] t158968 = true := by
  decide +kernel
def t158967 : CertTree := (.conflictDup 0 3 5 8)
theorem t158967_ok : checkTreeNode 11 72 12 [1,5,11,3,10,8,7,2,0,4] [] [] t158967 = true := by
  decide +kernel
def t158966 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158966_ok : checkTreeNode 11 72 12 [1,5,0,3,10,8,7,2,0,4] [11] [] t158966 = true := by
  decide +kernel
def t158965 : CertTree := (.advance 7 9 t189176)
theorem t158965_ok : checkTreeNode 11 72 12 [1,5,0,3,8,0,7,2,10,4] [] [] t158965 = true := by
  dsimp only [t158965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189176_ok]
  decide +kernel
def t158964 : CertTree := (.branch false t189173 [(2,t189174),(8,t189175)])
theorem t158964_ok : checkTreeNode 11 72 12 [1,5,0,3,8,10,7,2,0,4] [] [] t158964 = true := by
  dsimp only [t158964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189173_ok,t189174_ok,t189175_ok]
  decide +kernel
def t158963 : CertTree := (.advance 8 10 t189172)
theorem t158963_ok : checkTreeNode 11 72 12 [1,5,0,3,0,7,9,2,8,4] [] [] t158963 = true := by
  dsimp only [t158963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189172_ok]
  decide +kernel
def t158962 : CertTree := (.branch false t189169 [(2,t189170),(8,t189171)])
theorem t158962_ok : checkTreeNode 11 72 12 [1,5,0,3,7,8,9,2,0,4] [] [] t158962 = true := by
  dsimp only [t158962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189169_ok,t189170_ok,t189171_ok]
  decide +kernel
def t122292 : CertTree := (.conflictDup 3 6 8 10)
theorem t122292_ok : checkTreeNode 11 72 11 [1,7,0,3,6,5,0,2,10,4] [] [] t122292 = true := by
  decide +kernel
def t122291 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122291_ok : checkTreeNode 11 72 11 [1,7,0,3,6,5,10,2,0,4] [] [] t122291 = true := by
  decide +kernel
def t122290 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t122290_ok : checkTreeNode 11 72 11 [1,7,10,3,6,5,0,2,0,4] [] [] t122290 = true := by
  decide +kernel
def t122289 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t122289_ok : checkTreeNode 11 72 11 [1,7,0,3,6,5,0,2,0,4] [10] [] t122289 = true := by
  decide +kernel
def t122288 : CertTree := (.advance 7 9 t158982)
theorem t122288_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,10,2,9,4] [] [] t122288 = true := by
  dsimp only [t122288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158982_ok]
  decide +kernel
def t122287 : CertTree := (.conflictDup 4 6 7 10)
theorem t122287_ok : checkTreeNode 11 72 11 [1,6,0,3,5,10,0,2,9,4] [] [] t122287 = true := by
  decide +kernel
def t122286 : CertTree := (.conflictDup 2 4 8 10)
theorem t122286_ok : checkTreeNode 11 72 11 [1,6,10,3,5,0,0,2,9,4] [] [] t122286 = true := by
  decide +kernel
def t122285 : CertTree := (.dual 4 [(1,p 0x1134631420c6),(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t122285_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,0,2,9,4] [10] [] t122285 = true := by
  decide +kernel
def t122284 : CertTree := (.advance 6 8 t158981)
theorem t122284_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,9,2,10,4] [] [] t122284 = true := by
  dsimp only [t122284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158981_ok]
  decide +kernel
def t122283 : CertTree := (.advance 6 8 t158980)
theorem t122283_ok : checkTreeNode 11 72 11 [1,6,0,3,5,10,9,2,0,4] [] [] t122283 = true := by
  dsimp only [t122283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158980_ok]
  decide +kernel
def t122282 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t122282_ok : checkTreeNode 11 72 11 [1,6,10,3,5,0,9,2,0,4] [] [] t122282 = true := by
  decide +kernel
def t122281 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122281_ok : checkTreeNode 11 72 11 [1,6,0,3,5,0,9,2,0,4] [10] [] t122281 = true := by
  decide +kernel
def t122280 : CertTree := (.conflictDup 4 6 8 10)
theorem t122280_ok : checkTreeNode 11 72 11 [1,6,0,3,5,9,0,2,10,4] [] [] t122280 = true := by
  decide +kernel
def t122279 : CertTree := (.branch false t158977 [(2,t158978),(8,t158979)])
theorem t122279_ok : checkTreeNode 11 72 11 [1,6,0,3,5,9,10,2,0,4] [] [] t122279 = true := by
  dsimp only [t122279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158977_ok,t158978_ok,t158979_ok]
  decide +kernel
def t122278 : CertTree := (.conflictDup 0 3 3 6)
theorem t122278_ok : checkTreeNode 11 72 11 [1,6,10,3,5,9,0,2,0,4] [] [] t122278 = true := by
  decide +kernel
def t122277 : CertTree := (.dual 13 [(1,p 0x54a4a0a94730839439c834518828c2),(1,p 0x1529281e39cc1c318818c2)] [])
theorem t122277_ok : checkTreeNode 11 72 11 [1,6,0,3,5,9,0,2,0,4] [10] [] t122277 = true := by
  decide +kernel
def t122276 : CertTree := (.advance 8 10 t158976)
theorem t122276_ok : checkTreeNode 11 72 11 [1,5,0,3,0,8,10,2,7,4] [] [] t122276 = true := by
  dsimp only [t122276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158976_ok]
  decide +kernel
def t122275 : CertTree := (.conflictDup 3 5 7 10)
theorem t122275_ok : checkTreeNode 11 72 11 [1,5,0,3,10,8,0,2,7,4] [] [] t122275 = true := by
  decide +kernel
def t122274 : CertTree := (.conflictDup 2 4 7 10)
theorem t122274_ok : checkTreeNode 11 72 11 [1,5,10,3,0,8,0,2,7,4] [] [] t122274 = true := by
  decide +kernel
def t122273 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t122273_ok : checkTreeNode 11 72 11 [1,5,0,3,0,8,0,2,7,4] [10] [] t122273 = true := by
  decide +kernel
def t122272 : CertTree := (.branch false t158972 [(2,t158973),(4,t158974),(5,t158975)])
theorem t122272_ok : checkTreeNode 11 72 11 [1,5,0,3,0,0,7,2,8,4] [] [] t122272 = true := by
  dsimp only [t122272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158972_ok,t158973_ok,t158974_ok,t158975_ok]
  decide +kernel
def t122271 : CertTree := (.branch false t158969 [(2,t158970),(4,t158971)])
theorem t122271_ok : checkTreeNode 11 72 11 [1,5,0,3,0,8,7,2,10,4] [] [] t122271 = true := by
  dsimp only [t122271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158969_ok,t158970_ok,t158971_ok]
  decide +kernel
def t122270 : CertTree := (.branch false t158966 [(2,t158967),(8,t158968)])
theorem t122270_ok : checkTreeNode 11 72 11 [1,5,0,3,10,8,7,2,0,4] [] [] t122270 = true := by
  dsimp only [t122270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158966_ok,t158967_ok,t158968_ok]
  decide +kernel
def t122269 : CertTree := (.conflictDup 1 3 5 7)
theorem t122269_ok : checkTreeNode 11 72 11 [1,5,10,3,0,8,7,2,0,4] [] [] t122269 = true := by
  decide +kernel
def t122268 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t122268_ok : checkTreeNode 11 72 11 [1,5,0,3,0,8,7,2,0,4] [10] [] t122268 = true := by
  decide +kernel
def t122267 : CertTree := (.advance 3 5 t158965)
theorem t122267_ok : checkTreeNode 11 72 11 [1,5,0,3,8,0,7,2,10,4] [] [] t122267 = true := by
  dsimp only [t122267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158965_ok]
  decide +kernel
def t122266 : CertTree := (.advance 3 5 t158964)
theorem t122266_ok : checkTreeNode 11 72 11 [1,5,0,3,8,10,7,2,0,4] [] [] t122266 = true := by
  dsimp only [t122266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158964_ok]
  decide +kernel
def t122265 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t122265_ok : checkTreeNode 11 72 11 [1,5,10,3,8,0,7,2,0,4] [] [] t122265 = true := by
  decide +kernel
def t122264 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122264_ok : checkTreeNode 11 72 11 [1,5,0,3,8,0,7,2,0,4] [10] [] t122264 = true := by
  decide +kernel
def t122263 : CertTree := (.advance 6 8 t158963)
theorem t122263_ok : checkTreeNode 11 72 11 [1,5,0,3,0,7,9,2,8,4] [] [] t122263 = true := by
  dsimp only [t122263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158963_ok]
  decide +kernel
def t122262 : CertTree := (.advance 6 8 t158962)
theorem t122262_ok : checkTreeNode 11 72 11 [1,5,0,3,7,8,9,2,0,4] [] [] t122262 = true := by
  dsimp only [t122262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158962_ok]
  decide +kernel
def t83622 : CertTree := (.branch false t122289 [(2,t122290),(6,t122291),(8,t122292)])
theorem t83622_ok : checkTreeNode 11 72 10 [1,7,0,3,6,5,0,2,0,4] [] [] t83622 = true := by
  dsimp only [t83622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122289_ok,t122290_ok,t122291_ok,t122292_ok]
  decide +kernel
def t83621 : CertTree := (.conflictDup 5 7 7 10)
theorem t83621_ok : checkTreeNode 11 72 10 [1,6,0,3,0,5,9,2,8,4] [] [] t83621 = true := by
  decide +kernel
def t83620 : CertTree := (.conflictDup 3 5 8 10)
theorem t83620_ok : checkTreeNode 11 72 10 [1,6,0,3,9,5,0,2,8,4] [] [] t83620 = true := by
  decide +kernel
def t83619 : CertTree := (.conflictDup 2 4 8 10)
theorem t83619_ok : checkTreeNode 11 72 10 [1,6,9,3,0,5,0,2,8,4] [] [] t83619 = true := by
  decide +kernel
def t83618 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t83618_ok : checkTreeNode 11 72 10 [1,6,0,3,0,5,0,2,8,4] [9] [] t83618 = true := by
  decide +kernel
def t83617 : CertTree := (.conflictDup 5 7 8 10)
theorem t83617_ok : checkTreeNode 11 72 10 [1,6,0,3,0,5,8,2,9,4] [] [] t83617 = true := by
  decide +kernel
def t83616 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a2c518828c2)] [])
theorem t83616_ok : checkTreeNode 11 72 10 [1,6,0,3,9,5,8,2,0,4] [] [] t83616 = true := by
  decide +kernel
def t83615 : CertTree := (.conflictDup 1 3 5 8)
theorem t83615_ok : checkTreeNode 11 72 10 [1,6,9,3,0,5,8,2,0,4] [] [] t83615 = true := by
  decide +kernel
def t83614 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t83614_ok : checkTreeNode 11 72 10 [1,6,0,3,0,5,8,2,0,4] [9] [] t83614 = true := by
  decide +kernel
def t83613 : CertTree := (.conflictDup 4 6 8 10)
theorem t83613_ok : checkTreeNode 11 72 10 [1,6,0,3,8,5,0,2,9,4] [] [] t83613 = true := by
  decide +kernel
def t83612 : CertTree := (.conflictDup 3 5 6 8)
theorem t83612_ok : checkTreeNode 11 72 10 [1,6,0,3,8,5,9,2,0,4] [] [] t83612 = true := by
  decide +kernel
def t83611 : CertTree := (.conflictDup 0 3 3 6)
theorem t83611_ok : checkTreeNode 11 72 10 [1,6,9,3,8,5,0,2,0,4] [] [] t83611 = true := by
  decide +kernel
def t83610 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83610_ok : checkTreeNode 11 72 10 [1,6,0,3,8,5,0,2,0,4] [9] [] t83610 = true := by
  decide +kernel
def t83609 : CertTree := (.branch false t122285 [(2,t122286),(5,t122287),(6,t122288)])
theorem t83609_ok : checkTreeNode 11 72 10 [1,6,0,3,5,0,0,2,9,4] [] [] t83609 = true := by
  dsimp only [t83609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122285_ok,t122286_ok,t122287_ok,t122288_ok]
  decide +kernel
def t83608 : CertTree := (.branch false t122281 [(2,t122282),(5,t122283),(8,t122284)])
theorem t83608_ok : checkTreeNode 11 72 10 [1,6,0,3,5,0,9,2,0,4] [] [] t83608 = true := by
  dsimp only [t83608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122281_ok,t122282_ok,t122283_ok,t122284_ok]
  decide +kernel
def t83607 : CertTree := (.branch false t122277 [(2,t122278),(6,t122279),(8,t122280)])
theorem t83607_ok : checkTreeNode 11 72 10 [1,6,0,3,5,9,0,2,0,4] [] [] t83607 = true := by
  dsimp only [t83607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122277_ok,t122278_ok,t122279_ok,t122280_ok]
  decide +kernel
def t83606 : CertTree := (.dual 9999 [(278,p 0x1529282a88e62863103186),(833,p 0xa9494154473143188),(278,p 0xa9494113c73143188),(555,p 0x54a4a079e318a)] [])
theorem t83606_ok : checkTreeNode 11 72 10 [1,6,9,3,5,0,0,2,0,4] [] [] t83606 = true := by
  decide +kernel
def t83605 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t83605_ok : checkTreeNode 11 72 10 [1,6,0,3,5,0,0,2,0,4] [9] [] t83605 = true := by
  decide +kernel
def t83604 : CertTree := (.branch false t122273 [(2,t122274),(4,t122275),(6,t122276)])
theorem t83604_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,0,2,7,4] [] [] t83604 = true := by
  dsimp only [t83604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122273_ok,t122274_ok,t122275_ok,t122276_ok]
  decide +kernel
def t83603 : CertTree := (.advance 7 9 t122272)
theorem t83603_ok : checkTreeNode 11 72 10 [1,5,0,3,0,0,7,2,8,4] [] [] t83603 = true := by
  dsimp only [t83603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122272_ok]
  decide +kernel
def t83602 : CertTree := (.branch false t122268 [(2,t122269),(4,t122270),(8,t122271)])
theorem t83602_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,7,2,0,4] [] [] t83602 = true := by
  dsimp only [t83602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122268_ok,t122269_ok,t122270_ok,t122271_ok]
  decide +kernel
def t83601 : CertTree := (.branch false t122264 [(2,t122265),(5,t122266),(8,t122267)])
theorem t83601_ok : checkTreeNode 11 72 10 [1,5,0,3,8,0,7,2,0,4] [] [] t83601 = true := by
  dsimp only [t83601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122264_ok,t122265_ok,t122266_ok,t122267_ok]
  decide +kernel
def t83600 : CertTree := (.advance 7 9 t122263)
theorem t83600_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,9,2,8,4] [] [] t83600 = true := by
  dsimp only [t83600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122263_ok]
  decide +kernel
def t83599 : CertTree := (.conflictDup 3 5 8 10)
theorem t83599_ok : checkTreeNode 11 72 10 [1,5,0,3,9,7,0,2,8,4] [] [] t83599 = true := by
  decide +kernel
def t83598 : CertTree := (.conflictDup 2 4 8 10)
theorem t83598_ok : checkTreeNode 11 72 10 [1,5,9,3,0,7,0,2,8,4] [] [] t83598 = true := by
  decide +kernel
def t83597 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t83597_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,0,2,8,4] [9] [] t83597 = true := by
  decide +kernel
def t83596 : CertTree := (.conflictDup 5 7 7 10)
theorem t83596_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,8,2,9,4] [] [] t83596 = true := by
  decide +kernel
def t83595 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c2c418820c2)] [])
theorem t83595_ok : checkTreeNode 11 72 10 [1,5,0,3,9,7,8,2,0,4] [] [] t83595 = true := by
  decide +kernel
def t83594 : CertTree := (.conflictDup 1 4 5 8)
theorem t83594_ok : checkTreeNode 11 72 10 [1,5,9,3,0,7,8,2,0,4] [] [] t83594 = true := by
  decide +kernel
def t83593 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t83593_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,8,2,0,4] [9] [] t83593 = true := by
  decide +kernel
def t83592 : CertTree := (.conflictDup 4 6 7 10)
theorem t83592_ok : checkTreeNode 11 72 10 [1,5,0,3,8,7,0,2,9,4] [] [] t83592 = true := by
  decide +kernel
def t83591 : CertTree := (.conflictDup 3 5 6 8)
theorem t83591_ok : checkTreeNode 11 72 10 [1,5,0,3,8,7,9,2,0,4] [] [] t83591 = true := by
  decide +kernel
def t83590 : CertTree := (.conflictDup 0 3 4 6)
theorem t83590_ok : checkTreeNode 11 72 10 [1,5,9,3,8,7,0,2,0,4] [] [] t83590 = true := by
  decide +kernel
def t83589 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t83589_ok : checkTreeNode 11 72 10 [1,5,0,3,8,7,0,2,0,4] [9] [] t83589 = true := by
  decide +kernel
def t83588 : CertTree := (.conflictDup 4 6 7 10)
theorem t83588_ok : checkTreeNode 11 72 10 [1,5,0,3,7,8,0,2,9,4] [] [] t83588 = true := by
  decide +kernel
def t83587 : CertTree := (.advance 3 5 t122262)
theorem t83587_ok : checkTreeNode 11 72 10 [1,5,0,3,7,8,9,2,0,4] [] [] t83587 = true := by
  dsimp only [t83587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122262_ok]
  decide +kernel
def t83586 : CertTree := (.conflictDup 0 3 4 6)
theorem t83586_ok : checkTreeNode 11 72 10 [1,5,9,3,7,8,0,2,0,4] [] [] t83586 = true := by
  decide +kernel
def t83585 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t83585_ok : checkTreeNode 11 72 10 [1,5,0,3,7,8,0,2,0,4] [9] [] t83585 = true := by
  decide +kernel
def t49535 : CertTree := (.dual 10004 [(78,p 0x4c929069a2882),(310,p 0x3c62905922082),(930,p 0x3462905922082),(232,p 0x34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t49535_ok : checkTreeNode 11 72 9 [1,0,0,3,0,6,8,2,5,4] [] [] t49535 = true := by
  decide +kernel
def t49534 : CertTree := (.conflictDup 3 5 7 10)
theorem t49534_ok : checkTreeNode 11 72 9 [1,0,0,3,8,6,0,2,5,4] [] [] t49534 = true := by
  decide +kernel
def t49533 : CertTree := (.conflictDup 2 4 7 10)
theorem t49533_ok : checkTreeNode 11 72 9 [1,0,8,3,0,6,0,2,5,4] [] [] t49533 = true := by
  decide +kernel
def t49532 : CertTree := (.conflictDup 0 2 8 10)
theorem t49532_ok : checkTreeNode 11 72 9 [1,8,0,3,0,6,0,2,5,4] [] [] t49532 = true := by
  decide +kernel
def t49531 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t49531_ok : checkTreeNode 11 72 9 [1,0,0,3,0,6,0,2,5,4] [8] [] t49531 = true := by
  decide +kernel
def t49530 : CertTree := (.dual 10001 [(1667,p 0x3c731448a1082),(3333,p 0x631848a1082)] [])
theorem t49530_ok : checkTreeNode 11 72 9 [1,0,0,3,6,0,5,2,8,4] [] [] t49530 = true := by
  decide +kernel
def t49529 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t49529_ok : checkTreeNode 11 72 9 [1,0,0,3,6,8,5,2,0,4] [] [] t49529 = true := by
  decide +kernel
def t49528 : CertTree := (.dual 6 [(1,p 0x2a5250292722398a18c4122082)] [])
theorem t49528_ok : checkTreeNode 11 72 9 [1,0,8,3,6,0,5,2,0,4] [] [] t49528 = true := by
  decide +kernel
def t49527 : CertTree := (.conflictDup 0 2 3 5)
theorem t49527_ok : checkTreeNode 11 72 9 [1,8,0,3,6,0,5,2,0,4] [] [] t49527 = true := by
  decide +kernel
def t49526 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t49526_ok : checkTreeNode 11 72 9 [1,0,0,3,6,0,5,2,0,4] [8] [] t49526 = true := by
  decide +kernel
def t49525 : CertTree := (.advance 3 5 t83622)
theorem t49525_ok : checkTreeNode 11 72 9 [1,7,0,3,6,5,0,2,0,4] [] [] t49525 = true := by
  dsimp only [t49525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83622_ok]
  decide +kernel
def t49524 : CertTree := (.branch false t83618 [(2,t83619),(4,t83620),(6,t83621)])
theorem t49524_ok : checkTreeNode 11 72 9 [1,6,0,3,0,5,0,2,8,4] [] [] t49524 = true := by
  dsimp only [t49524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83618_ok,t83619_ok,t83620_ok,t83621_ok]
  decide +kernel
def t49523 : CertTree := (.branch false t83614 [(2,t83615),(4,t83616),(8,t83617)])
theorem t49523_ok : checkTreeNode 11 72 9 [1,6,0,3,0,5,8,2,0,4] [] [] t49523 = true := by
  dsimp only [t49523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83614_ok,t83615_ok,t83616_ok,t83617_ok]
  decide +kernel
def t49522 : CertTree := (.branch false t83610 [(2,t83611),(6,t83612),(8,t83613)])
theorem t49522_ok : checkTreeNode 11 72 9 [1,6,0,3,8,5,0,2,0,4] [] [] t49522 = true := by
  dsimp only [t49522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83610_ok,t83611_ok,t83612_ok,t83613_ok]
  decide +kernel
def t49521 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49521_ok : checkTreeNode 11 72 9 [1,6,8,3,0,5,0,2,0,4] [] [] t49521 = true := by
  decide +kernel
def t49520 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t49520_ok : checkTreeNode 11 72 9 [1,6,0,3,0,5,0,2,0,4] [8] [] t49520 = true := by
  decide +kernel
def t49519 : CertTree := (.branch false t83605 [(2,t83606),(5,t83607),(6,t83608),(8,t83609)])
theorem t49519_ok : checkTreeNode 11 72 9 [1,6,0,3,5,0,0,2,0,4] [] [] t49519 = true := by
  dsimp only [t49519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83605_ok,t83606_ok,t83607_ok,t83608_ok,t83609_ok]
  decide +kernel
def t49518 : CertTree := (.dual 8 [(1,p 0x896294824418820c2),(1,p 0xd2c529020c6),(4,p 0x1a294a)] [])
theorem t49518_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,8,2,7,4] [] [] t49518 = true := by
  decide +kernel
def t49517 : CertTree := (.advance 7 9 t83604)
theorem t49517_ok : checkTreeNode 11 72 9 [1,5,0,3,0,8,0,2,7,4] [] [] t49517 = true := by
  dsimp only [t49517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83604_ok]
  decide +kernel
def t49516 : CertTree := (.conflictDup 3 5 8 10)
theorem t49516_ok : checkTreeNode 11 72 9 [1,5,0,3,8,0,0,2,7,4] [] [] t49516 = true := by
  decide +kernel
def t49515 : CertTree := (.conflictDup 2 4 8 10)
theorem t49515_ok : checkTreeNode 11 72 9 [1,5,8,3,0,0,0,2,7,4] [] [] t49515 = true := by
  decide +kernel
def t49514 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t49514_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,0,2,7,4] [8] [] t49514 = true := by
  decide +kernel
def t49513 : CertTree := (.advance 6 8 t83603)
theorem t49513_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,7,2,8,4] [] [] t49513 = true := by
  dsimp only [t49513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83603_ok]
  decide +kernel
def t49512 : CertTree := (.advance 6 8 t83602)
theorem t49512_ok : checkTreeNode 11 72 9 [1,5,0,3,0,8,7,2,0,4] [] [] t49512 = true := by
  dsimp only [t49512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83602_ok]
  decide +kernel
def t49511 : CertTree := (.advance 6 8 t83601)
theorem t49511_ok : checkTreeNode 11 72 9 [1,5,0,3,8,0,7,2,0,4] [] [] t49511 = true := by
  dsimp only [t49511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83601_ok]
  decide +kernel
def t49510 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e44f18a40a51852882942),(1429,p 0x54a4a089a2948)] [])
theorem t49510_ok : checkTreeNode 11 72 9 [1,5,8,3,0,0,7,2,0,4] [] [] t49510 = true := by
  decide +kernel
def t49509 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t49509_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,7,2,0,4] [8] [] t49509 = true := by
  decide +kernel
def t49508 : CertTree := (.branch false t83597 [(2,t83598),(4,t83599),(6,t83600)])
theorem t49508_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,0,2,8,4] [] [] t49508 = true := by
  dsimp only [t49508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83597_ok,t83598_ok,t83599_ok,t83600_ok]
  decide +kernel
def t49507 : CertTree := (.branch false t83593 [(2,t83594),(4,t83595),(8,t83596)])
theorem t49507_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,8,2,0,4] [] [] t49507 = true := by
  dsimp only [t49507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83593_ok,t83594_ok,t83595_ok,t83596_ok]
  decide +kernel
def t49506 : CertTree := (.branch false t83589 [(2,t83590),(6,t83591),(8,t83592)])
theorem t49506_ok : checkTreeNode 11 72 9 [1,5,0,3,8,7,0,2,0,4] [] [] t49506 = true := by
  dsimp only [t49506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83589_ok,t83590_ok,t83591_ok,t83592_ok]
  decide +kernel
def t49505 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49505_ok : checkTreeNode 11 72 9 [1,5,8,3,0,7,0,2,0,4] [] [] t49505 = true := by
  decide +kernel
def t49504 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t49504_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,0,2,0,4] [8] [] t49504 = true := by
  decide +kernel
def t49503 : CertTree := (.conflictDup 3 5 7 9)
theorem t49503_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,0,2,8,4] [] [] t49503 = true := by
  decide +kernel
def t49502 : CertTree := (.conflictDup 3 5 6 8)
theorem t49502_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,8,2,0,4] [] [] t49502 = true := by
  decide +kernel
def t49501 : CertTree := (.branch false t83585 [(2,t83586),(6,t83587),(8,t83588)])
theorem t49501_ok : checkTreeNode 11 72 9 [1,5,0,3,7,8,0,2,0,4] [] [] t49501 = true := by
  dsimp only [t49501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83585_ok,t83586_ok,t83587_ok,t83588_ok]
  decide +kernel
def t49500 : CertTree := (.dual 10 [(1,p 0xa9494154473143188),(1,p 0xa9494113c63143188)] [])
theorem t49500_ok : checkTreeNode 11 72 9 [1,5,8,3,7,0,0,2,0,4] [] [] t49500 = true := by
  decide +kernel
def t49499 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t49499_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,0,2,0,4] [8] [] t49499 = true := by
  decide +kernel
def t25196 : CertTree := (.branch false t49531 [(1,t49532),(2,t49533),(4,t49534),(6,t49535)])
theorem t25196_ok : checkTreeNode 11 72 8 [1,0,0,3,0,6,0,2,5,4] [] [] t25196 = true := by
  dsimp only [t25196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49531_ok,t49532_ok,t49533_ok,t49534_ok,t49535_ok]
  decide +kernel
def t25195 : CertTree := (.branch false t49526 [(1,t49527),(2,t49528),(5,t49529),(8,t49530)])
theorem t25195_ok : checkTreeNode 11 72 8 [1,0,0,3,6,0,5,2,0,4] [] [] t25195 = true := by
  dsimp only [t25195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49526_ok,t49527_ok,t49528_ok,t49529_ok,t49530_ok]
  decide +kernel
def t25194 : CertTree := (.conflictDup 5 7 7 10)
theorem t25194_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,7,2,6,4] [] [] t25194 = true := by
  decide +kernel
def t25193 : CertTree := (.conflictDup 3 5 8 10)
theorem t25193_ok : checkTreeNode 11 72 8 [1,0,0,3,7,5,0,2,6,4] [] [] t25193 = true := by
  decide +kernel
def t25192 : CertTree := (.conflictDup 2 4 8 10)
theorem t25192_ok : checkTreeNode 11 72 8 [1,0,7,3,0,5,0,2,6,4] [] [] t25192 = true := by
  decide +kernel
def t25191 : CertTree := (.conflictDup 0 2 7 9)
theorem t25191_ok : checkTreeNode 11 72 8 [1,7,0,3,0,5,0,2,6,4] [] [] t25191 = true := by
  decide +kernel
def t25190 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t25190_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,0,2,6,4] [7] [] t25190 = true := by
  decide +kernel
def t25189 : CertTree := (.conflictDup 4 6 8 10)
theorem t25189_ok : checkTreeNode 11 72 8 [1,0,0,3,6,5,0,2,7,4] [] [] t25189 = true := by
  decide +kernel
def t25188 : CertTree := (.conflictDup 3 5 6 8)
theorem t25188_ok : checkTreeNode 11 72 8 [1,0,0,3,6,5,7,2,0,4] [] [] t25188 = true := by
  decide +kernel
def t25187 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25187_ok : checkTreeNode 11 72 8 [1,0,7,3,6,5,0,2,0,4] [] [] t25187 = true := by
  decide +kernel
def t25186 : CertTree := (.advance 0 2 t49525)
theorem t25186_ok : checkTreeNode 11 72 8 [1,7,0,3,6,5,0,2,0,4] [] [] t25186 = true := by
  dsimp only [t25186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49525_ok]
  decide +kernel
def t25185 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25185_ok : checkTreeNode 11 72 8 [1,0,0,3,6,5,0,2,0,4] [7] [] t25185 = true := by
  decide +kernel
def t25184 : CertTree := (.conflictDup 2 4 7 9)
theorem t25184_ok : checkTreeNode 11 72 8 [1,0,6,3,0,5,0,2,7,4] [] [] t25184 = true := by
  decide +kernel
def t25183 : CertTree := (.conflictDup 2 4 6 8)
theorem t25183_ok : checkTreeNode 11 72 8 [1,0,6,3,0,5,7,2,0,4] [] [] t25183 = true := by
  decide +kernel
def t25182 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25182_ok : checkTreeNode 11 72 8 [1,0,6,3,7,5,0,2,0,4] [] [] t25182 = true := by
  decide +kernel
def t25181 : CertTree := (.dual 5 [(1,p 0x1529282641cc3462902946)] [])
theorem t25181_ok : checkTreeNode 11 72 8 [1,7,6,3,0,5,0,2,0,4] [] [] t25181 = true := by
  decide +kernel
def t25180 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t25180_ok : checkTreeNode 11 72 8 [1,0,6,3,0,5,0,2,0,4] [7] [] t25180 = true := by
  decide +kernel
def t25179 : CertTree := (.branch false t49520 [(2,t49521),(4,t49522),(6,t49523),(8,t49524)])
theorem t25179_ok : checkTreeNode 11 72 8 [1,6,0,3,0,5,0,2,0,4] [] [] t25179 = true := by
  dsimp only [t25179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49520_ok,t49521_ok,t49522_ok,t49523_ok,t49524_ok]
  decide +kernel
def t25178 : CertTree := (.conflictDup 4 6 8 10)
theorem t25178_ok : checkTreeNode 11 72 8 [1,0,0,3,5,6,0,2,7,4] [] [] t25178 = true := by
  decide +kernel
def t25177 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t25177_ok : checkTreeNode 11 72 8 [1,0,0,3,5,6,7,2,0,4] [] [] t25177 = true := by
  decide +kernel
def t25176 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25176_ok : checkTreeNode 11 72 8 [1,0,7,3,5,6,0,2,0,4] [] [] t25176 = true := by
  decide +kernel
def t25175 : CertTree := (.conflictDup 0 2 3 5)
theorem t25175_ok : checkTreeNode 11 72 8 [1,7,0,3,5,6,0,2,0,4] [] [] t25175 = true := by
  decide +kernel
def t25174 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25174_ok : checkTreeNode 11 72 8 [1,0,0,3,5,6,0,2,0,4] [7] [] t25174 = true := by
  decide +kernel
def t25173 : CertTree := (.advance 3 5 t49519)
theorem t25173_ok : checkTreeNode 11 72 8 [1,6,0,3,5,0,0,2,0,4] [] [] t25173 = true := by
  dsimp only [t25173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49519_ok]
  decide +kernel
def t25172 : CertTree := (.branch false t49514 [(2,t49515),(4,t49516),(5,t49517),(6,t49518)])
theorem t25172_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,0,2,7,4] [] [] t25172 = true := by
  dsimp only [t25172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49514_ok,t49515_ok,t49516_ok,t49517_ok,t49518_ok]
  decide +kernel
def t25171 : CertTree := (.branch false t49509 [(2,t49510),(4,t49511),(5,t49512),(8,t49513)])
theorem t25171_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,7,2,0,4] [] [] t25171 = true := by
  dsimp only [t25171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49509_ok,t49510_ok,t49511_ok,t49512_ok,t49513_ok]
  decide +kernel
def t25170 : CertTree := (.branch false t49504 [(2,t49505),(4,t49506),(6,t49507),(8,t49508)])
theorem t25170_ok : checkTreeNode 11 72 8 [1,5,0,3,0,7,0,2,0,4] [] [] t25170 = true := by
  dsimp only [t25170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49504_ok,t49505_ok,t49506_ok,t49507_ok,t49508_ok]
  decide +kernel
def t25169 : CertTree := (.branch false t49499 [(2,t49500),(5,t49501),(6,t49502),(8,t49503)])
theorem t25169_ok : checkTreeNode 11 72 8 [1,5,0,3,7,0,0,2,0,4] [] [] t25169 = true := by
  dsimp only [t25169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49499_ok,t49500_ok,t49501_ok,t49502_ok,t49503_ok]
  decide +kernel
def t25168 : CertTree := (.dual 5 [(1,p 0x2a52504d13462902946)] [])
theorem t25168_ok : checkTreeNode 11 72 8 [1,5,7,3,0,0,0,2,0,4] [] [] t25168 = true := by
  decide +kernel
def t25167 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t25167_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,0,2,0,4] [7] [] t25167 = true := by
  decide +kernel
def t10171 : CertTree := (.dual 10000 [(833,p 0x113c529058e1882),(834,p 0xf34529048e1882),(833,p 0xf2c529048a1082),(833,p 0xf2c529038a1082)] [])
theorem t10171_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,6,2,5,4] [] [] t10171 = true := by
  decide +kernel
def t10170 : CertTree := (.advance 7 9 t25196)
theorem t10170_ok : checkTreeNode 11 72 7 [1,0,0,3,0,6,0,2,5,4] [] [] t10170 = true := by
  dsimp only [t10170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25196_ok]
  decide +kernel
def t10169 : CertTree := (.conflictDup 3 5 8 10)
theorem t10169_ok : checkTreeNode 11 72 7 [1,0,0,3,6,0,0,2,5,4] [] [] t10169 = true := by
  decide +kernel
def t10168 : CertTree := (.conflictDup 2 4 8 10)
theorem t10168_ok : checkTreeNode 11 72 7 [1,0,6,3,0,0,0,2,5,4] [] [] t10168 = true := by
  decide +kernel
def t10167 : CertTree := (.conflictDup 0 2 7 9)
theorem t10167_ok : checkTreeNode 11 72 7 [1,6,0,3,0,0,0,2,5,4] [] [] t10167 = true := by
  decide +kernel
def t10166 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t10166_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,0,2,5,4] [6] [] t10166 = true := by
  decide +kernel
def t10165 : CertTree := (.dual 10000 [(833,p 0x113c529058e1882),(834,p 0xf34529048e1882),(833,p 0xf2c529048a1082),(833,p 0xf2c529038a1082)] [])
theorem t10165_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,5,2,6,4] [] [] t10165 = true := by
  decide +kernel
def t10164 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t10164_ok : checkTreeNode 11 72 7 [1,0,0,3,0,6,5,2,0,4] [] [] t10164 = true := by
  decide +kernel
def t10163 : CertTree := (.advance 6 8 t25195)
theorem t10163_ok : checkTreeNode 11 72 7 [1,0,0,3,6,0,5,2,0,4] [] [] t10163 = true := by
  dsimp only [t10163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25195_ok]
  decide +kernel
def t10162 : CertTree := (.dual 10000 [(263,p 0xa94940a49caa241481ca3162882),(1316,p 0xa94940a49c89e294814a3122082)] [])
theorem t10162_ok : checkTreeNode 11 72 7 [1,0,6,3,0,0,5,2,0,4] [] [] t10162 = true := by
  decide +kernel
def t10161 : CertTree := (.conflictDup 0 2 6 8)
theorem t10161_ok : checkTreeNode 11 72 7 [1,6,0,3,0,0,5,2,0,4] [] [] t10161 = true := by
  decide +kernel
def t10160 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t10160_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,5,2,0,4] [6] [] t10160 = true := by
  decide +kernel
def t10159 : CertTree := (.branch false t25190 [(1,t25191),(2,t25192),(4,t25193),(6,t25194)])
theorem t10159_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,0,2,6,4] [] [] t10159 = true := by
  dsimp only [t10159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25190_ok,t25191_ok,t25192_ok,t25193_ok,t25194_ok]
  decide +kernel
def t10158 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t10158_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,6,2,0,4] [] [] t10158 = true := by
  decide +kernel
def t10157 : CertTree := (.branch false t25185 [(1,t25186),(2,t25187),(6,t25188),(8,t25189)])
theorem t10157_ok : checkTreeNode 11 72 7 [1,0,0,3,6,5,0,2,0,4] [] [] t10157 = true := by
  dsimp only [t10157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25185_ok,t25186_ok,t25187_ok,t25188_ok,t25189_ok]
  decide +kernel
def t10156 : CertTree := (.branch false t25180 [(1,t25181),(4,t25182),(6,t25183),(8,t25184)])
theorem t10156_ok : checkTreeNode 11 72 7 [1,0,6,3,0,5,0,2,0,4] [] [] t10156 = true := by
  dsimp only [t10156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25180_ok,t25181_ok,t25182_ok,t25183_ok,t25184_ok]
  decide +kernel
def t10155 : CertTree := (.advance 0 2 t25179)
theorem t10155_ok : checkTreeNode 11 72 7 [1,6,0,3,0,5,0,2,0,4] [] [] t10155 = true := by
  dsimp only [t10155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25179_ok]
  decide +kernel
def t10154 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t10154_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,0,2,0,4] [6] [] t10154 = true := by
  decide +kernel
def t10153 : CertTree := (.conflictDup 3 5 7 9)
theorem t10153_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,0,2,6,4] [] [] t10153 = true := by
  decide +kernel
def t10152 : CertTree := (.conflictDup 3 5 6 8)
theorem t10152_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,6,2,0,4] [] [] t10152 = true := by
  decide +kernel
def t10151 : CertTree := (.branch false t25174 [(1,t25175),(2,t25176),(6,t25177),(8,t25178)])
theorem t10151_ok : checkTreeNode 11 72 7 [1,0,0,3,5,6,0,2,0,4] [] [] t10151 = true := by
  dsimp only [t10151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25174_ok,t25175_ok,t25176_ok,t25177_ok,t25178_ok]
  decide +kernel
def t10150 : CertTree := (.dual 20 [(1,p 0xa949415448314398818c3162882),(1,p 0xa949415447314318818c3162882),(2,p 0x2a525044d18c50a1082)] [])
theorem t10150_ok : checkTreeNode 11 72 7 [1,0,6,3,5,0,0,2,0,4] [] [] t10150 = true := by
  decide +kernel
def t10149 : CertTree := (.advance 0 2 t25173)
theorem t10149_ok : checkTreeNode 11 72 7 [1,6,0,3,5,0,0,2,0,4] [] [] t10149 = true := by
  dsimp only [t10149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25173_ok]
  decide +kernel
def t10148 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t10148_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,0,2,0,4] [6] [] t10148 = true := by
  decide +kernel
def t10147 : CertTree := (.branch false t25167 [(2,t25168),(4,t25169),(5,t25170),(6,t25171),(8,t25172)])
theorem t10147_ok : checkTreeNode 11 72 7 [1,5,0,3,0,0,0,2,0,4] [] [] t10147 = true := by
  dsimp only [t10147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25167_ok,t25168_ok,t25169_ok,t25170_ok,t25171_ok,t25172_ok]
  decide +kernel
def t3175 : CertTree := (.branch false t10166 [(1,t10167),(2,t10168),(4,t10169),(5,t10170),(6,t10171)])
theorem t3175_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,0,2,5,4] [] [] t3175 = true := by
  dsimp only [t3175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10166_ok,t10167_ok,t10168_ok,t10169_ok,t10170_ok,t10171_ok]
  decide +kernel
def t3174 : CertTree := (.branch false t10160 [(1,t10161),(2,t10162),(4,t10163),(5,t10164),(8,t10165)])
theorem t3174_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,5,2,0,4] [] [] t3174 = true := by
  dsimp only [t3174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10160_ok,t10161_ok,t10162_ok,t10163_ok,t10164_ok,t10165_ok]
  decide +kernel
def t3173 : CertTree := (.branch false t10154 [(1,t10155),(2,t10156),(4,t10157),(6,t10158),(8,t10159)])
theorem t3173_ok : checkTreeNode 11 72 6 [1,0,0,3,0,5,0,2,0,4] [] [] t3173 = true := by
  dsimp only [t3173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10154_ok,t10155_ok,t10156_ok,t10157_ok,t10158_ok,t10159_ok]
  decide +kernel
def t3172 : CertTree := (.branch false t10148 [(1,t10149),(2,t10150),(5,t10151),(6,t10152),(8,t10153)])
theorem t3172_ok : checkTreeNode 11 72 6 [1,0,0,3,5,0,0,2,0,4] [] [] t3172 = true := by
  dsimp only [t3172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10148_ok,t10149_ok,t10150_ok,t10151_ok,t10152_ok,t10153_ok]
  decide +kernel
def t3171 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t3171_ok : checkTreeNode 11 72 6 [1,0,5,3,0,0,0,2,0,4] [] [] t3171 = true := by
  decide +kernel
def t3170 : CertTree := (.advance 0 2 t10147)
theorem t3170_ok : checkTreeNode 11 72 6 [1,5,0,3,0,0,0,2,0,4] [] [] t3170 = true := by
  dsimp only [t3170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10147_ok]
  decide +kernel
def t3169 : CertTree := (.dual 30 [(1,p 0x2a52505554472906962882),(2,p 0x2a52505513c62905922082),(2,p 0x2a52503cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t3169_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,0,2,0,4] [5] [] t3169 = true := by
  decide +kernel
def t693 : CertTree := (.dual 30 [(1,p 0xaaa525055520c51e6962882),(2,p 0xaaa52505511cc51a5922082),(2,p 0xaaa52503cf18c51638e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t693_ok : checkTreeNode 11 72 5 [1,0,0,0,3,0,0,2,0,0] [4] [] t693 = true := by
  decide +kernel
def t692 : CertTree := (.branch false t3169 [(1,t3170),(2,t3171),(4,t3172),(5,t3173),(6,t3174),(8,t3175)])
theorem t692_ok : checkTreeNode 11 72 5 [1,0,0,3,0,0,0,2,0,4] [] [] t692 = true := by
  dsimp only [t692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3169_ok,t3170_ok,t3171_ok,t3172_ok,t3173_ok,t3174_ok,t3175_ok]
  decide +kernel
end Pure11L72
