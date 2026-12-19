import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229899 : CertTree := (.conflictDup 2 4 6 9)
theorem t229899_ok : checkTreeNode 11 72 18 [1,4,17,10,2,6,7,9,11,3] [] [] t229899 = true := by
  decide +kernel
def t229898 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229898_ok : checkTreeNode 11 72 18 [1,4,0,10,2,6,7,9,11,3] [17] [] t229898 = true := by
  decide +kernel
def t228635 : CertTree := (.conflictDup 2 4 7 10)
theorem t228635_ok : checkTreeNode 11 72 17 [1,4,8,16,2,9,6,14,7,3] [] [] t228635 = true := by
  decide +kernel
def t228634 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t228634_ok : checkTreeNode 11 72 17 [1,4,8,0,2,9,6,14,7,3] [16] [] t228634 = true := by
  decide +kernel
def t228633 : CertTree := (.branch false t229898 [(2,t229899)])
theorem t228633_ok : checkTreeNode 11 72 17 [1,4,0,10,2,6,7,9,11,3] [] [] t228633 = true := by
  dsimp only [t228633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229898_ok,t229899_ok]
  decide +kernel
def t226128 : CertTree := (.branch false t228634 [(3,t228635)])
theorem t226128_ok : checkTreeNode 11 72 16 [1,4,8,0,2,9,6,14,7,3] [] [] t226128 = true := by
  dsimp only [t226128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228634_ok,t228635_ok]
  decide +kernel
def t226127 : CertTree := (.advance 6 8 t228633)
theorem t226127_ok : checkTreeNode 11 72 16 [1,4,0,10,2,6,7,9,11,3] [] [] t226127 = true := by
  dsimp only [t226127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228633_ok]
  decide +kernel
def t221016 : CertTree := (.advance 5 7 t226128)
theorem t221016_ok : checkTreeNode 11 72 15 [1,4,8,0,2,9,6,14,7,3] [] [] t221016 = true := by
  dsimp only [t221016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226128_ok]
  decide +kernel
def t221015 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t221015_ok : checkTreeNode 11 72 15 [1,4,8,14,2,9,6,0,7,3] [] [] t221015 = true := by
  decide +kernel
def t221014 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t221014_ok : checkTreeNode 11 72 15 [1,4,8,0,2,9,6,0,7,3] [14] [] t221014 = true := by
  decide +kernel
def t221013 : CertTree := (.conflictDup 0 5 7 10)
theorem t221013_ok : checkTreeNode 11 72 15 [1,4,8,9,2,0,6,14,7,3] [] [] t221013 = true := by
  decide +kernel
def t221012 : CertTree := (.conflictDup 0 4 4 7)
theorem t221012_ok : checkTreeNode 11 72 15 [1,4,8,9,2,14,6,0,7,3] [] [] t221012 = true := by
  decide +kernel
def t221011 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t221011_ok : checkTreeNode 11 72 15 [1,4,8,9,2,0,6,0,7,3] [14] [] t221011 = true := by
  decide +kernel
def t221010 : CertTree := (.conflictDup 3 7 7 10)
theorem t221010_ok : checkTreeNode 11 72 15 [1,4,0,10,2,7,6,14,8,3] [] [] t221010 = true := by
  decide +kernel
def t221009 : CertTree := (.conflictDup 0 3 3 6)
theorem t221009_ok : checkTreeNode 11 72 15 [1,4,14,10,2,7,6,0,8,3] [] [] t221009 = true := by
  decide +kernel
def t221008 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t221008_ok : checkTreeNode 11 72 15 [1,4,0,10,2,7,6,0,8,3] [14] [] t221008 = true := by
  decide +kernel
def t221007 : CertTree := (.advance 4 7 t226127)
theorem t221007_ok : checkTreeNode 11 72 15 [1,4,0,10,2,6,7,9,11,3] [] [] t221007 = true := by
  dsimp only [t221007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226127_ok]
  decide +kernel
def t221006 : CertTree := (.conflictDup 2 4 7 9)
theorem t221006_ok : checkTreeNode 11 72 15 [1,4,14,7,2,6,12,11,10,3] [] [] t221006 = true := by
  decide +kernel
def t221005 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221005_ok : checkTreeNode 11 72 15 [1,4,0,7,2,6,12,11,10,3] [14] [] t221005 = true := by
  decide +kernel
def t221004 : CertTree := (.conflictDup 1 4 7 10)
theorem t221004_ok : checkTreeNode 11 72 15 [1,4,14,7,2,6,11,12,10,3] [] [] t221004 = true := by
  decide +kernel
def t221003 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221003_ok : checkTreeNode 11 72 15 [1,4,0,7,2,6,11,12,10,3] [14] [] t221003 = true := by
  decide +kernel
def t221002 : CertTree := (.conflictDup 4 7 7 10)
theorem t221002_ok : checkTreeNode 11 72 15 [1,4,7,0,2,6,14,9,10,3] [] [] t221002 = true := by
  decide +kernel
def t221001 : CertTree := (.conflictDup 3 6 7 10)
theorem t221001_ok : checkTreeNode 11 72 15 [1,4,7,14,2,6,0,9,10,3] [] [] t221001 = true := by
  decide +kernel
def t221000 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t221000_ok : checkTreeNode 11 72 15 [1,4,7,0,2,6,0,9,10,3] [14] [] t221000 = true := by
  decide +kernel
def t220999 : CertTree := (.conflictDup 3 5 8 10)
theorem t220999_ok : checkTreeNode 11 72 15 [1,4,7,14,2,6,9,10,13,3] [] [] t220999 = true := by
  decide +kernel
def t220998 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220998_ok : checkTreeNode 11 72 15 [1,4,7,0,2,6,9,10,13,3] [14] [] t220998 = true := by
  decide +kernel
def t209220 : CertTree := (.conflictDup 4 6 7 9)
theorem t209220_ok : checkTreeNode 11 72 14 [1,4,0,9,2,13,6,8,7,3] [12] [] t209220 = true := by
  decide +kernel
def t209219 : CertTree := (.conflictDup 0 3 7 10)
theorem t209219_ok : checkTreeNode 11 72 14 [1,4,13,9,2,0,6,8,7,3] [12] [] t209219 = true := by
  decide +kernel
def t209218 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209218_ok : checkTreeNode 11 72 14 [1,4,0,9,2,0,6,8,7,3] [13,12] [] t209218 = true := by
  decide +kernel
def t209217 : CertTree := (.branch false t221014 [(3,t221015),(7,t221016)])
theorem t209217_ok : checkTreeNode 11 72 14 [1,4,8,0,2,9,6,0,7,3] [] [] t209217 = true := by
  dsimp only [t209217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221014_ok,t221015_ok,t221016_ok]
  decide +kernel
def t209216 : CertTree := (.branch false t221011 [(5,t221012),(7,t221013)])
theorem t209216_ok : checkTreeNode 11 72 14 [1,4,8,9,2,0,6,0,7,3] [] [] t209216 = true := by
  dsimp only [t209216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221011_ok,t221012_ok,t221013_ok]
  decide +kernel
def t209215 : CertTree := (.branch false t221008 [(2,t221009),(7,t221010)])
theorem t209215_ok : checkTreeNode 11 72 14 [1,4,0,10,2,7,6,0,8,3] [] [] t209215 = true := by
  dsimp only [t209215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221008_ok,t221009_ok,t221010_ok]
  decide +kernel
def t209214 : CertTree := (.conflictDup 3 6 6 8)
theorem t209214_ok : checkTreeNode 11 72 14 [1,4,0,7,2,10,6,13,8,3] [] [] t209214 = true := by
  decide +kernel
def t209213 : CertTree := (.conflictDup 0 3 4 7)
theorem t209213_ok : checkTreeNode 11 72 14 [1,4,13,7,2,10,6,0,8,3] [] [] t209213 = true := by
  decide +kernel
def t209212 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t209212_ok : checkTreeNode 11 72 14 [1,4,0,7,2,10,6,0,8,3] [13] [] t209212 = true := by
  decide +kernel
def t209211 : CertTree := (.conflictDup 4 7 8 10)
theorem t209211_ok : checkTreeNode 11 72 14 [1,4,7,0,2,8,6,9,13,3] [] [] t209211 = true := by
  decide +kernel
def t209210 : CertTree := (.conflictDup 3 5 6 8)
theorem t209210_ok : checkTreeNode 11 72 14 [1,4,7,13,2,8,6,9,0,3] [] [] t209210 = true := by
  decide +kernel
def t209209 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t209209_ok : checkTreeNode 11 72 14 [1,4,7,0,2,8,6,9,0,3] [13] [] t209209 = true := by
  decide +kernel
def t209208 : CertTree := (.conflictDup 5 7 7 9)
theorem t209208_ok : checkTreeNode 11 72 14 [1,4,0,9,2,6,13,12,7,3] [] [] t209208 = true := by
  decide +kernel
def t209207 : CertTree := (.conflictDup 2 4 7 10)
theorem t209207_ok : checkTreeNode 11 72 14 [1,4,13,9,2,6,0,12,7,3] [] [] t209207 = true := by
  decide +kernel
def t209206 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t209206_ok : checkTreeNode 11 72 14 [1,4,0,9,2,6,0,12,7,3] [13] [] t209206 = true := by
  decide +kernel
def t209205 : CertTree := (.conflictDup 4 7 7 9)
theorem t209205_ok : checkTreeNode 11 72 14 [1,4,0,9,2,6,12,13,7,3] [] [] t209205 = true := by
  decide +kernel
def t209204 : CertTree := (.conflictDup 0 3 5 7)
theorem t209204_ok : checkTreeNode 11 72 14 [1,4,13,9,2,6,12,0,7,3] [] [] t209204 = true := by
  decide +kernel
def t209203 : CertTree := (.dual 1 [] [])
theorem t209203_ok : checkTreeNode 11 72 14 [1,4,0,9,2,6,12,0,7,3] [13] [] t209203 = true := by
  decide +kernel
def t209202 : CertTree := (.advance 8 10 t221007)
theorem t209202_ok : checkTreeNode 11 72 14 [1,4,0,10,2,6,7,9,11,3] [] [] t209202 = true := by
  dsimp only [t209202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221007_ok]
  decide +kernel
def t209201 : CertTree := (.branch false t221005 [(2,t221006)])
theorem t209201_ok : checkTreeNode 11 72 14 [1,4,0,7,2,6,12,11,10,3] [] [] t209201 = true := by
  dsimp only [t209201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221005_ok,t221006_ok]
  decide +kernel
def t209200 : CertTree := (.branch false t221003 [(2,t221004)])
theorem t209200_ok : checkTreeNode 11 72 14 [1,4,0,7,2,6,11,12,10,3] [] [] t209200 = true := by
  dsimp only [t209200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221003_ok,t221004_ok]
  decide +kernel
def t209199 : CertTree := (.conflictDup 1 4 7 10)
theorem t209199_ok : checkTreeNode 11 72 14 [1,4,13,7,2,6,12,10,11,3] [] [] t209199 = true := by
  decide +kernel
def t209198 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209198_ok : checkTreeNode 11 72 14 [1,4,0,7,2,6,12,10,11,3] [13] [] t209198 = true := by
  decide +kernel
def t209197 : CertTree := (.conflictDup 1 5 7 10)
theorem t209197_ok : checkTreeNode 11 72 14 [1,4,13,7,2,6,10,12,11,3] [] [] t209197 = true := by
  decide +kernel
def t209196 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209196_ok : checkTreeNode 11 72 14 [1,4,0,7,2,6,10,12,11,3] [13] [] t209196 = true := by
  decide +kernel
def t209195 : CertTree := (.branch false t221000 [(3,t221001),(6,t221002)])
theorem t209195_ok : checkTreeNode 11 72 14 [1,4,7,0,2,6,0,9,10,3] [] [] t209195 = true := by
  dsimp only [t209195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221000_ok,t221001_ok,t221002_ok]
  decide +kernel
def t209194 : CertTree := (.conflictDup 5 7 8 10)
theorem t209194_ok : checkTreeNode 11 72 14 [1,4,7,0,2,6,10,9,13,3] [] [] t209194 = true := by
  decide +kernel
def t209193 : CertTree := (.conflictDup 0 4 5 8)
theorem t209193_ok : checkTreeNode 11 72 14 [1,4,7,13,2,6,10,9,0,3] [] [] t209193 = true := by
  decide +kernel
def t209192 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t209192_ok : checkTreeNode 11 72 14 [1,4,7,0,2,6,10,9,0,3] [13] [] t209192 = true := by
  decide +kernel
def t209191 : CertTree := (.branch false t220998 [(3,t220999)])
theorem t209191_ok : checkTreeNode 11 72 14 [1,4,7,0,2,6,9,10,13,3] [] [] t209191 = true := by
  dsimp only [t209191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220998_ok,t220999_ok]
  decide +kernel
def t209190 : CertTree := (.conflictDup 0 4 5 8)
theorem t209190_ok : checkTreeNode 11 72 14 [1,4,7,13,2,6,9,10,0,3] [] [] t209190 = true := by
  decide +kernel
def t209189 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t209189_ok : checkTreeNode 11 72 14 [1,4,7,0,2,6,9,10,0,3] [13] [] t209189 = true := by
  decide +kernel
def t186696 : CertTree := (.conflictDup 5 7 7 10)
theorem t186696_ok : checkTreeNode 11 72 13 [1,4,0,9,2,12,6,8,7,3] [] [] t186696 = true := by
  decide +kernel
def t186695 : CertTree := (.conflictDup 2 4 6 9)
theorem t186695_ok : checkTreeNode 11 72 13 [1,4,12,9,2,0,6,8,7,3] [] [] t186695 = true := by
  decide +kernel
def t186694 : CertTree := (.branch false t209218 [(2,t209219),(5,t209220)])
theorem t186694_ok : checkTreeNode 11 72 13 [1,4,0,9,2,0,6,8,7,3] [12] [] t186694 = true := by
  dsimp only [t186694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209218_ok,t209219_ok,t209220_ok]
  decide +kernel
def t186693 : CertTree := (.advance 0 3 t209217)
theorem t186693_ok : checkTreeNode 11 72 13 [1,4,8,0,2,9,6,0,7,3] [] [] t186693 = true := by
  dsimp only [t186693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209217_ok]
  decide +kernel
def t186692 : CertTree := (.advance 0 3 t209216)
theorem t186692_ok : checkTreeNode 11 72 13 [1,4,8,9,2,0,6,0,7,3] [] [] t186692 = true := by
  dsimp only [t186692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209216_ok]
  decide +kernel
def t186691 : CertTree := (.conflictDup 3 6 7 9)
theorem t186691_ok : checkTreeNode 11 72 13 [1,4,0,9,2,8,6,7,12,3] [] [] t186691 = true := by
  decide +kernel
def t186690 : CertTree := (.conflictDup 2 4 5 8)
theorem t186690_ok : checkTreeNode 11 72 13 [1,4,12,9,2,8,6,7,0,3] [] [] t186690 = true := by
  decide +kernel
def t186689 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186689_ok : checkTreeNode 11 72 13 [1,4,0,9,2,8,6,7,0,3] [12] [] t186689 = true := by
  decide +kernel
def t186688 : CertTree := (.conflictDup 5 7 8 10)
theorem t186688_ok : checkTreeNode 11 72 13 [1,4,0,8,2,9,6,7,12,3] [] [] t186688 = true := by
  decide +kernel
def t186687 : CertTree := (.conflictDup 2 5 5 8)
theorem t186687_ok : checkTreeNode 11 72 13 [1,4,12,8,2,9,6,7,0,3] [] [] t186687 = true := by
  decide +kernel
def t186686 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186686_ok : checkTreeNode 11 72 13 [1,4,0,8,2,9,6,7,0,3] [12] [] t186686 = true := by
  decide +kernel
def t186685 : CertTree := (.conflictDup 3 6 7 10)
theorem t186685_ok : checkTreeNode 11 72 13 [1,4,0,12,2,7,6,10,8,3] [] [] t186685 = true := by
  decide +kernel
def t186684 : CertTree := (.conflictDup 1 3 6 8)
theorem t186684_ok : checkTreeNode 11 72 13 [1,4,12,0,2,7,6,10,8,3] [] [] t186684 = true := by
  decide +kernel
def t186683 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t186683_ok : checkTreeNode 11 72 13 [1,4,0,0,2,7,6,10,8,3] [12] [] t186683 = true := by
  decide +kernel
def t186682 : CertTree := (.advance 5 7 t209215)
theorem t186682_ok : checkTreeNode 11 72 13 [1,4,0,10,2,7,6,0,8,3] [] [] t186682 = true := by
  dsimp only [t186682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209215_ok]
  decide +kernel
def t186681 : CertTree := (.conflictDup 3 7 7 9)
theorem t186681_ok : checkTreeNode 11 72 13 [1,4,0,8,2,7,6,12,11,3] [] [] t186681 = true := by
  decide +kernel
def t186680 : CertTree := (.conflictDup 0 3 3 6)
theorem t186680_ok : checkTreeNode 11 72 13 [1,4,12,8,2,7,6,0,11,3] [] [] t186680 = true := by
  decide +kernel
def t186679 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t186679_ok : checkTreeNode 11 72 13 [1,4,0,8,2,7,6,0,11,3] [12] [] t186679 = true := by
  decide +kernel
def t186678 : CertTree := (.conflictDup 3 6 7 10)
theorem t186678_ok : checkTreeNode 11 72 13 [1,4,0,7,2,12,6,10,8,3] [] [] t186678 = true := by
  decide +kernel
def t186677 : CertTree := (.conflictDup 2 5 7 10)
theorem t186677_ok : checkTreeNode 11 72 13 [1,4,12,7,2,0,6,10,8,3] [] [] t186677 = true := by
  decide +kernel
def t186676 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186676_ok : checkTreeNode 11 72 13 [1,4,0,7,2,0,6,10,8,3] [12] [] t186676 = true := by
  decide +kernel
def t186675 : CertTree := (.branch false t209212 [(2,t209213),(7,t209214)])
theorem t186675_ok : checkTreeNode 11 72 13 [1,4,0,7,2,10,6,0,8,3] [] [] t186675 = true := by
  dsimp only [t186675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209212_ok,t209213_ok,t209214_ok]
  decide +kernel
def t186674 : CertTree := (.conflictDup 1 5 7 10)
theorem t186674_ok : checkTreeNode 11 72 13 [1,4,10,7,2,0,6,12,8,3] [] [] t186674 = true := by
  decide +kernel
def t186673 : CertTree := (.conflictDup 1 3 4 6)
theorem t186673_ok : checkTreeNode 11 72 13 [1,4,10,7,2,12,6,0,8,3] [] [] t186673 = true := by
  decide +kernel
def t186672 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t186672_ok : checkTreeNode 11 72 13 [1,4,10,7,2,0,6,0,8,3] [12] [] t186672 = true := by
  decide +kernel
def t186671 : CertTree := (.branch false t209209 [(3,t209210),(8,t209211)])
theorem t186671_ok : checkTreeNode 11 72 13 [1,4,7,0,2,8,6,9,0,3] [] [] t186671 = true := by
  dsimp only [t186671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209209_ok,t209210_ok,t209211_ok]
  decide +kernel
def t186670 : CertTree := (.conflictDup 3 6 6 8)
theorem t186670_ok : checkTreeNode 11 72 13 [1,4,0,12,2,6,9,11,7,3] [] [] t186670 = true := by
  decide +kernel
def t186669 : CertTree := (.conflictDup 0 3 4 7)
theorem t186669_ok : checkTreeNode 11 72 13 [1,4,12,0,2,6,9,11,7,3] [] [] t186669 = true := by
  decide +kernel
def t186668 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t186668_ok : checkTreeNode 11 72 13 [1,4,0,0,2,6,9,11,7,3] [12] [] t186668 = true := by
  decide +kernel
def t186667 : CertTree := (.conflictDup 3 6 7 9)
theorem t186667_ok : checkTreeNode 11 72 13 [1,4,0,11,2,6,9,12,7,3] [] [] t186667 = true := by
  decide +kernel
def t186666 : CertTree := (.conflictDup 0 3 4 7)
theorem t186666_ok : checkTreeNode 11 72 13 [1,4,12,11,2,6,9,0,7,3] [] [] t186666 = true := by
  decide +kernel
def t186665 : CertTree := (.dual 5 [(1,p 0x2a420e1c318818c2),(1,p 0x21080e18c4)] [])
theorem t186665_ok : checkTreeNode 11 72 13 [1,4,0,11,2,6,9,0,7,3] [12] [] t186665 = true := by
  decide +kernel
def t186664 : CertTree := (.branch false t209206 [(2,t209207),(6,t209208)])
theorem t186664_ok : checkTreeNode 11 72 13 [1,4,0,9,2,6,0,12,7,3] [] [] t186664 = true := by
  dsimp only [t186664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209206_ok,t209207_ok,t209208_ok]
  decide +kernel
def t186663 : CertTree := (.branch false t209203 [(2,t209204),(7,t209205)])
theorem t186663_ok : checkTreeNode 11 72 13 [1,4,0,9,2,6,12,0,7,3] [] [] t186663 = true := by
  dsimp only [t186663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209203_ok,t209204_ok,t209205_ok]
  decide +kernel
def t186662 : CertTree := (.conflictDup 0 3 3 6)
theorem t186662_ok : checkTreeNode 11 72 13 [1,4,12,9,2,6,0,0,7,3] [] [] t186662 = true := by
  decide +kernel
def t186661 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t186661_ok : checkTreeNode 11 72 13 [1,4,0,9,2,6,0,0,7,3] [12] [] t186661 = true := by
  decide +kernel
def t186660 : CertTree := (.conflictDup 5 7 7 9)
theorem t186660_ok : checkTreeNode 11 72 13 [1,4,9,0,2,6,12,11,7,3] [] [] t186660 = true := by
  decide +kernel
def t186659 : CertTree := (.conflictDup 2 4 7 10)
theorem t186659_ok : checkTreeNode 11 72 13 [1,4,9,12,2,6,0,11,7,3] [] [] t186659 = true := by
  decide +kernel
def t186658 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t186658_ok : checkTreeNode 11 72 13 [1,4,9,0,2,6,0,11,7,3] [12] [] t186658 = true := by
  decide +kernel
def t186657 : CertTree := (.conflictDup 4 7 7 9)
theorem t186657_ok : checkTreeNode 11 72 13 [1,4,9,0,2,6,11,12,7,3] [] [] t186657 = true := by
  decide +kernel
def t186656 : CertTree := (.conflictDup 0 3 3 5)
theorem t186656_ok : checkTreeNode 11 72 13 [1,4,9,12,2,6,11,0,7,3] [] [] t186656 = true := by
  decide +kernel
def t186655 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t186655_ok : checkTreeNode 11 72 13 [1,4,9,0,2,6,11,0,7,3] [12] [] t186655 = true := by
  decide +kernel
def t186654 : CertTree := (.advance 5 7 t209202)
theorem t186654_ok : checkTreeNode 11 72 13 [1,4,0,10,2,6,7,9,11,3] [] [] t186654 = true := by
  dsimp only [t186654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209202_ok]
  decide +kernel
def t186653 : CertTree := (.advance 8 10 t209201)
theorem t186653_ok : checkTreeNode 11 72 13 [1,4,0,7,2,6,12,11,10,3] [] [] t186653 = true := by
  dsimp only [t186653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209201_ok]
  decide +kernel
def t186652 : CertTree := (.conflictDup 0 4 7 10)
theorem t186652_ok : checkTreeNode 11 72 13 [1,4,12,7,2,6,0,11,10,3] [] [] t186652 = true := by
  decide +kernel
def t186651 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t186651_ok : checkTreeNode 11 72 13 [1,4,0,7,2,6,0,11,10,3] [12] [] t186651 = true := by
  decide +kernel
def t186650 : CertTree := (.advance 8 10 t209200)
theorem t186650_ok : checkTreeNode 11 72 13 [1,4,0,7,2,6,11,12,10,3] [] [] t186650 = true := by
  dsimp only [t186650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209200_ok]
  decide +kernel
def t186649 : CertTree := (.conflictDup 0 3 5 7)
theorem t186649_ok : checkTreeNode 11 72 13 [1,4,12,7,2,6,11,0,10,3] [] [] t186649 = true := by
  decide +kernel
def t186648 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t186648_ok : checkTreeNode 11 72 13 [1,4,0,7,2,6,11,0,10,3] [12] [] t186648 = true := by
  decide +kernel
def t186647 : CertTree := (.branch false t209198 [(2,t209199)])
theorem t186647_ok : checkTreeNode 11 72 13 [1,4,0,7,2,6,12,10,11,3] [] [] t186647 = true := by
  dsimp only [t186647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209198_ok,t209199_ok]
  decide +kernel
def t186646 : CertTree := (.conflictDup 0 4 7 10)
theorem t186646_ok : checkTreeNode 11 72 13 [1,4,12,7,2,6,0,10,11,3] [] [] t186646 = true := by
  decide +kernel
def t186645 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t186645_ok : checkTreeNode 11 72 13 [1,4,0,7,2,6,0,10,11,3] [12] [] t186645 = true := by
  decide +kernel
def t186644 : CertTree := (.conflictDup 3 6 8 10)
theorem t186644_ok : checkTreeNode 11 72 13 [1,4,0,7,2,6,11,10,12,3] [] [] t186644 = true := by
  decide +kernel
def t186643 : CertTree := (.conflictDup 2 5 6 8)
theorem t186643_ok : checkTreeNode 11 72 13 [1,4,12,7,2,6,11,10,0,3] [] [] t186643 = true := by
  decide +kernel
def t186642 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186642_ok : checkTreeNode 11 72 13 [1,4,0,7,2,6,11,10,0,3] [12] [] t186642 = true := by
  decide +kernel
def t186641 : CertTree := (.branch false t209196 [(2,t209197)])
theorem t186641_ok : checkTreeNode 11 72 13 [1,4,0,7,2,6,10,12,11,3] [] [] t186641 = true := by
  dsimp only [t186641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209196_ok,t209197_ok]
  decide +kernel
def t186640 : CertTree := (.conflictDup 1 3 5 7)
theorem t186640_ok : checkTreeNode 11 72 13 [1,4,12,7,2,6,10,0,11,3] [] [] t186640 = true := by
  decide +kernel
def t186639 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t186639_ok : checkTreeNode 11 72 13 [1,4,0,7,2,6,10,0,11,3] [12] [] t186639 = true := by
  decide +kernel
def t186638 : CertTree := (.conflictDup 3 6 8 10)
theorem t186638_ok : checkTreeNode 11 72 13 [1,4,0,7,2,6,10,11,12,3] [] [] t186638 = true := by
  decide +kernel
def t186637 : CertTree := (.conflictDup 2 5 6 8)
theorem t186637_ok : checkTreeNode 11 72 13 [1,4,12,7,2,6,10,11,0,3] [] [] t186637 = true := by
  decide +kernel
def t186636 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186636_ok : checkTreeNode 11 72 13 [1,4,0,7,2,6,10,11,0,3] [12] [] t186636 = true := by
  decide +kernel
def t186635 : CertTree := (.advance 8 10 t209195)
theorem t186635_ok : checkTreeNode 11 72 13 [1,4,7,0,2,6,0,9,10,3] [] [] t186635 = true := by
  dsimp only [t186635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209195_ok]
  decide +kernel
def t186634 : CertTree := (.branch false t209192 [(3,t209193),(8,t209194)])
theorem t186634_ok : checkTreeNode 11 72 13 [1,4,7,0,2,6,10,9,0,3] [] [] t186634 = true := by
  dsimp only [t186634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209192_ok,t209193_ok,t209194_ok]
  decide +kernel
def t186633 : CertTree := (.branch false t209189 [(3,t209190),(8,t209191)])
theorem t186633_ok : checkTreeNode 11 72 13 [1,4,7,0,2,6,9,10,0,3] [] [] t186633 = true := by
  dsimp only [t186633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209189_ok,t209190_ok,t209191_ok]
  decide +kernel
def t155436 : CertTree := (.branch false t186694 [(2,t186695),(5,t186696)])
theorem t155436_ok : checkTreeNode 11 72 12 [1,4,0,9,2,0,6,8,7,3] [] [] t155436 = true := by
  dsimp only [t155436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186694_ok,t186695_ok,t186696_ok]
  decide +kernel
def t155435 : CertTree := (.conflictDup 4 7 7 10)
theorem t155435_ok : checkTreeNode 11 72 12 [1,4,8,0,2,11,6,9,7,3] [] [] t155435 = true := by
  decide +kernel
def t155434 : CertTree := (.conflictDup 2 4 7 10)
theorem t155434_ok : checkTreeNode 11 72 12 [1,4,8,11,2,0,6,9,7,3] [] [] t155434 = true := by
  decide +kernel
def t155433 : CertTree := (.dual 10 [(2,p 0x1e398a2c520c2104),(1,p 0x1a318a)] [])
theorem t155433_ok : checkTreeNode 11 72 12 [1,4,8,0,2,0,6,9,7,3] [11] [] t155433 = true := by
  decide +kernel
def t155432 : CertTree := (.advance 1 3 t186693)
theorem t155432_ok : checkTreeNode 11 72 12 [1,4,8,0,2,9,6,0,7,3] [] [] t155432 = true := by
  dsimp only [t155432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186693_ok]
  decide +kernel
def t155431 : CertTree := (.advance 1 3 t186692)
theorem t155431_ok : checkTreeNode 11 72 12 [1,4,8,9,2,0,6,0,7,3] [] [] t155431 = true := by
  dsimp only [t155431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186692_ok]
  decide +kernel
def t155430 : CertTree := (.branch false t186689 [(2,t186690),(8,t186691)])
theorem t155430_ok : checkTreeNode 11 72 12 [1,4,0,9,2,8,6,7,0,3] [] [] t155430 = true := by
  dsimp only [t155430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186689_ok,t186690_ok,t186691_ok]
  decide +kernel
def t155429 : CertTree := (.conflictDup 4 7 7 10)
theorem t155429_ok : checkTreeNode 11 72 12 [1,4,0,8,2,11,6,7,9,3] [] [] t155429 = true := by
  decide +kernel
def t155428 : CertTree := (.conflictDup 2 4 7 10)
theorem t155428_ok : checkTreeNode 11 72 12 [1,4,11,8,2,0,6,7,9,3] [] [] t155428 = true := by
  decide +kernel
def t155427 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t155427_ok : checkTreeNode 11 72 12 [1,4,0,8,2,0,6,7,9,3] [11] [] t155427 = true := by
  decide +kernel
def t155426 : CertTree := (.branch false t186686 [(2,t186687),(8,t186688)])
theorem t155426_ok : checkTreeNode 11 72 12 [1,4,0,8,2,9,6,7,0,3] [] [] t155426 = true := by
  dsimp only [t155426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186686_ok,t186687_ok,t186688_ok]
  decide +kernel
def t155425 : CertTree := (.branch false t186683 [(2,t186684),(3,t186685)])
theorem t155425_ok : checkTreeNode 11 72 12 [1,4,0,0,2,7,6,10,8,3] [] [] t155425 = true := by
  dsimp only [t155425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186683_ok,t186684_ok,t186685_ok]
  decide +kernel
def t155424 : CertTree := (.advance 3 5 t186682)
theorem t155424_ok : checkTreeNode 11 72 12 [1,4,0,10,2,7,6,0,8,3] [] [] t155424 = true := by
  dsimp only [t155424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186682_ok]
  decide +kernel
def t155423 : CertTree := (.conflictDup 6 8 8 10)
theorem t155423_ok : checkTreeNode 11 72 12 [1,4,0,10,2,7,6,8,11,3] [] [] t155423 = true := by
  decide +kernel
def t155422 : CertTree := (.conflictDup 2 4 5 8)
theorem t155422_ok : checkTreeNode 11 72 12 [1,4,11,10,2,7,6,8,0,3] [] [] t155422 = true := by
  decide +kernel
def t155421 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155421_ok : checkTreeNode 11 72 12 [1,4,0,10,2,7,6,8,0,3] [11] [] t155421 = true := by
  decide +kernel
def t155420 : CertTree := (.branch false t186679 [(2,t186680),(7,t186681)])
theorem t155420_ok : checkTreeNode 11 72 12 [1,4,0,8,2,7,6,0,11,3] [] [] t155420 = true := by
  dsimp only [t155420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186679_ok,t186680_ok,t186681_ok]
  decide +kernel
def t155419 : CertTree := (.conflictDup 3 6 6 8)
theorem t155419_ok : checkTreeNode 11 72 12 [1,4,0,8,2,7,6,11,0,3] [] [] t155419 = true := by
  decide +kernel
def t155418 : CertTree := (.conflictDup 1 3 4 7)
theorem t155418_ok : checkTreeNode 11 72 12 [1,4,11,8,2,7,6,0,0,3] [] [] t155418 = true := by
  decide +kernel
def t155417 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t155417_ok : checkTreeNode 11 72 12 [1,4,0,8,2,7,6,0,0,3] [11] [] t155417 = true := by
  decide +kernel
def t155416 : CertTree := (.branch false t186676 [(2,t186677),(5,t186678)])
theorem t155416_ok : checkTreeNode 11 72 12 [1,4,0,7,2,0,6,10,8,3] [] [] t155416 = true := by
  dsimp only [t155416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186676_ok,t186677_ok,t186678_ok]
  decide +kernel
def t155415 : CertTree := (.advance 4 6 t186675)
theorem t155415_ok : checkTreeNode 11 72 12 [1,4,0,7,2,10,6,0,8,3] [] [] t155415 = true := by
  dsimp only [t155415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186675_ok]
  decide +kernel
def t155414 : CertTree := (.branch false t186672 [(5,t186673),(7,t186674)])
theorem t155414_ok : checkTreeNode 11 72 12 [1,4,10,7,2,0,6,0,8,3] [] [] t155414 = true := by
  dsimp only [t155414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186672_ok,t186673_ok,t186674_ok]
  decide +kernel
def t155413 : CertTree := (.conflictDup 4 6 8 10)
theorem t155413_ok : checkTreeNode 11 72 12 [1,4,0,7,2,11,6,8,10,3] [] [] t155413 = true := by
  decide +kernel
def t155412 : CertTree := (.conflictDup 2 4 7 9)
theorem t155412_ok : checkTreeNode 11 72 12 [1,4,11,7,2,0,6,8,10,3] [] [] t155412 = true := by
  decide +kernel
def t155411 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t155411_ok : checkTreeNode 11 72 12 [1,4,0,7,2,0,6,8,10,3] [11] [] t155411 = true := by
  decide +kernel
def t155410 : CertTree := (.conflictDup 6 8 8 10)
theorem t155410_ok : checkTreeNode 11 72 12 [1,4,0,7,2,10,6,8,11,3] [] [] t155410 = true := by
  decide +kernel
def t155409 : CertTree := (.conflictDup 1 5 5 8)
theorem t155409_ok : checkTreeNode 11 72 12 [1,4,11,7,2,10,6,8,0,3] [] [] t155409 = true := by
  decide +kernel
def t155408 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155408_ok : checkTreeNode 11 72 12 [1,4,0,7,2,10,6,8,0,3] [11] [] t155408 = true := by
  decide +kernel
def t155407 : CertTree := (.conflictDup 5 7 8 10)
theorem t155407_ok : checkTreeNode 11 72 12 [1,4,0,7,2,8,6,0,11,3] [] [] t155407 = true := by
  decide +kernel
def t155406 : CertTree := (.conflictDup 3 6 6 8)
theorem t155406_ok : checkTreeNode 11 72 12 [1,4,0,7,2,8,6,11,0,3] [] [] t155406 = true := by
  decide +kernel
def t155405 : CertTree := (.conflictDup 0 3 4 7)
theorem t155405_ok : checkTreeNode 11 72 12 [1,4,11,7,2,8,6,0,0,3] [] [] t155405 = true := by
  decide +kernel
def t155404 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t155404_ok : checkTreeNode 11 72 12 [1,4,0,7,2,8,6,0,0,3] [11] [] t155404 = true := by
  decide +kernel
def t155403 : CertTree := (.advance 0 3 t186671)
theorem t155403_ok : checkTreeNode 11 72 12 [1,4,7,0,2,8,6,9,0,3] [] [] t155403 = true := by
  dsimp only [t155403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186671_ok]
  decide +kernel
def t155402 : CertTree := (.conflictDup 4 7 7 10)
theorem t155402_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,11,9,7,3] [] [] t155402 = true := by
  decide +kernel
def t155401 : CertTree := (.conflictDup 3 6 7 10)
theorem t155401_ok : checkTreeNode 11 72 12 [1,4,0,11,2,6,0,9,7,3] [] [] t155401 = true := by
  decide +kernel
def t155400 : CertTree := (.conflictDup 0 3 7 9)
theorem t155400_ok : checkTreeNode 11 72 12 [1,4,11,0,2,6,0,9,7,3] [] [] t155400 = true := by
  decide +kernel
def t155399 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t155399_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,0,9,7,3] [11] [] t155399 = true := by
  decide +kernel
def t155398 : CertTree := (.branch false t186668 [(2,t186669),(3,t186670)])
theorem t155398_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,9,11,7,3] [] [] t155398 = true := by
  dsimp only [t155398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186668_ok,t186669_ok,t186670_ok]
  decide +kernel
def t155397 : CertTree := (.branch false t186665 [(2,t186666),(7,t186667)])
theorem t155397_ok : checkTreeNode 11 72 12 [1,4,0,11,2,6,9,0,7,3] [] [] t155397 = true := by
  dsimp only [t155397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186665_ok,t186666_ok,t186667_ok]
  decide +kernel
def t155396 : CertTree := (.conflictDup 1 3 5 7)
theorem t155396_ok : checkTreeNode 11 72 12 [1,4,11,0,2,6,9,0,7,3] [] [] t155396 = true := by
  decide +kernel
def t155395 : CertTree := (.dual 10005 [(556,p 0x2a520e290614828f34618830c2),(555,p 0x14840d1c318818c2),(556,p 0x14840b1c318818c2)] [])
theorem t155395_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,9,0,7,3] [11] [] t155395 = true := by
  decide +kernel
def t155394 : CertTree := (.branch false t186661 [(2,t186662),(6,t186663),(7,t186664)])
theorem t155394_ok : checkTreeNode 11 72 12 [1,4,0,9,2,6,0,0,7,3] [] [] t155394 = true := by
  dsimp only [t155394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186661_ok,t186662_ok,t186663_ok,t186664_ok]
  decide +kernel
def t155393 : CertTree := (.branch false t186658 [(3,t186659),(6,t186660)])
theorem t155393_ok : checkTreeNode 11 72 12 [1,4,9,0,2,6,0,11,7,3] [] [] t155393 = true := by
  dsimp only [t155393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186658_ok,t186659_ok,t186660_ok]
  decide +kernel
def t155392 : CertTree := (.branch false t186655 [(3,t186656),(7,t186657)])
theorem t155392_ok : checkTreeNode 11 72 12 [1,4,9,0,2,6,11,0,7,3] [] [] t155392 = true := by
  dsimp only [t155392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186655_ok,t186656_ok,t186657_ok]
  decide +kernel
def t155391 : CertTree := (.conflictDup 1 3 3 5)
theorem t155391_ok : checkTreeNode 11 72 12 [1,4,9,11,2,6,0,0,7,3] [] [] t155391 = true := by
  decide +kernel
def t155390 : CertTree := (.dual 10000 [(909,p 0x2a88e730739468c41862082902),(6364,p 0x2239ce)] [])
theorem t155390_ok : checkTreeNode 11 72 12 [1,4,9,0,2,6,0,0,7,3] [11] [] t155390 = true := by
  decide +kernel
def t155389 : CertTree := (.conflictDup 4 7 7 10)
theorem t155389_ok : checkTreeNode 11 72 12 [1,4,10,0,2,6,11,7,9,3] [] [] t155389 = true := by
  decide +kernel
def t155388 : CertTree := (.conflictDup 3 6 7 10)
theorem t155388_ok : checkTreeNode 11 72 12 [1,4,10,11,2,6,0,7,9,3] [] [] t155388 = true := by
  decide +kernel
def t155387 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t155387_ok : checkTreeNode 11 72 12 [1,4,10,0,2,6,0,7,9,3] [11] [] t155387 = true := by
  decide +kernel
def t155386 : CertTree := (.conflictDup 3 6 7 9)
theorem t155386_ok : checkTreeNode 11 72 12 [1,4,0,10,2,6,9,7,11,3] [] [] t155386 = true := by
  decide +kernel
def t155385 : CertTree := (.conflictDup 0 3 6 8)
theorem t155385_ok : checkTreeNode 11 72 12 [1,4,11,10,2,6,9,7,0,3] [] [] t155385 = true := by
  decide +kernel
def t155384 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155384_ok : checkTreeNode 11 72 12 [1,4,0,10,2,6,9,7,0,3] [11] [] t155384 = true := by
  decide +kernel
def t155383 : CertTree := (.conflictDup 0 3 8 10)
theorem t155383_ok : checkTreeNode 11 72 12 [1,4,9,0,2,6,10,7,11,3] [] [] t155383 = true := by
  decide +kernel
def t155382 : CertTree := (.conflictDup 0 4 4 8)
theorem t155382_ok : checkTreeNode 11 72 12 [1,4,9,11,2,6,10,7,0,3] [] [] t155382 = true := by
  decide +kernel
def t155381 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t155381_ok : checkTreeNode 11 72 12 [1,4,9,0,2,6,10,7,0,3] [11] [] t155381 = true := by
  decide +kernel
def t155380 : CertTree := (.conflictDup 3 6 7 9)
theorem t155380_ok : checkTreeNode 11 72 12 [1,4,0,11,2,6,7,10,9,3] [] [] t155380 = true := by
  decide +kernel
def t155379 : CertTree := (.conflictDup 1 3 4 7)
theorem t155379_ok : checkTreeNode 11 72 12 [1,4,11,0,2,6,7,10,9,3] [] [] t155379 = true := by
  decide +kernel
def t155378 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t155378_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,7,10,9,3] [11] [] t155378 = true := by
  decide +kernel
def t155377 : CertTree := (.advance 3 5 t186654)
theorem t155377_ok : checkTreeNode 11 72 12 [1,4,0,10,2,6,7,9,11,3] [] [] t155377 = true := by
  dsimp only [t155377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186654_ok]
  decide +kernel
def t155376 : CertTree := (.conflictDup 0 3 6 8)
theorem t155376_ok : checkTreeNode 11 72 12 [1,4,11,10,2,6,7,9,0,3] [] [] t155376 = true := by
  decide +kernel
def t155375 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155375_ok : checkTreeNode 11 72 12 [1,4,0,10,2,6,7,9,0,3] [11] [] t155375 = true := by
  decide +kernel
def t155374 : CertTree := (.branch false t186651 [(2,t186652),(6,t186653)])
theorem t155374_ok : checkTreeNode 11 72 12 [1,4,0,7,2,6,0,11,10,3] [] [] t155374 = true := by
  dsimp only [t155374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186651_ok,t186652_ok,t186653_ok]
  decide +kernel
def t155373 : CertTree := (.branch false t186648 [(2,t186649),(7,t186650)])
theorem t155373_ok : checkTreeNode 11 72 12 [1,4,0,7,2,6,11,0,10,3] [] [] t155373 = true := by
  dsimp only [t155373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186648_ok,t186649_ok,t186650_ok]
  decide +kernel
def t155372 : CertTree := (.conflictDup 1 3 3 6)
theorem t155372_ok : checkTreeNode 11 72 12 [1,4,11,7,2,6,0,0,10,3] [] [] t155372 = true := by
  decide +kernel
def t155371 : CertTree := (.dual 10003 [(1429,p 0xaa239cc2c418820c2),(4285,p 0x2239ce)] [])
theorem t155371_ok : checkTreeNode 11 72 12 [1,4,0,7,2,6,0,0,10,3] [11] [] t155371 = true := by
  decide +kernel
def t155370 : CertTree := (.branch false t186645 [(2,t186646),(6,t186647)])
theorem t155370_ok : checkTreeNode 11 72 12 [1,4,0,7,2,6,0,10,11,3] [] [] t155370 = true := by
  dsimp only [t155370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186645_ok,t186646_ok,t186647_ok]
  decide +kernel
def t155369 : CertTree := (.branch false t186642 [(2,t186643),(8,t186644)])
theorem t155369_ok : checkTreeNode 11 72 12 [1,4,0,7,2,6,11,10,0,3] [] [] t155369 = true := by
  dsimp only [t155369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186642_ok,t186643_ok,t186644_ok]
  decide +kernel
def t155368 : CertTree := (.conflictDup 1 3 3 6)
theorem t155368_ok : checkTreeNode 11 72 12 [1,4,11,7,2,6,0,10,0,3] [] [] t155368 = true := by
  decide +kernel
def t155367 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t155367_ok : checkTreeNode 11 72 12 [1,4,0,7,2,6,0,10,0,3] [11] [] t155367 = true := by
  decide +kernel
def t155366 : CertTree := (.branch false t186639 [(2,t186640),(7,t186641)])
theorem t155366_ok : checkTreeNode 11 72 12 [1,4,0,7,2,6,10,0,11,3] [] [] t155366 = true := by
  dsimp only [t155366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186639_ok,t186640_ok,t186641_ok]
  decide +kernel
def t155365 : CertTree := (.branch false t186636 [(2,t186637),(8,t186638)])
theorem t155365_ok : checkTreeNode 11 72 12 [1,4,0,7,2,6,10,11,0,3] [] [] t155365 = true := by
  dsimp only [t155365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186636_ok,t186637_ok,t186638_ok]
  decide +kernel
def t155364 : CertTree := (.conflictDup 0 3 5 7)
theorem t155364_ok : checkTreeNode 11 72 12 [1,4,11,7,2,6,10,0,0,3] [] [] t155364 = true := by
  decide +kernel
def t155363 : CertTree := (.dual 15 [(1,p 0x555290714830a41442083c718838c2)] [])
theorem t155363_ok : checkTreeNode 11 72 12 [1,4,0,7,2,6,10,0,0,3] [11] [] t155363 = true := by
  decide +kernel
def t155362 : CertTree := (.advance 0 3 t186635)
theorem t155362_ok : checkTreeNode 11 72 12 [1,4,7,0,2,6,0,9,10,3] [] [] t155362 = true := by
  dsimp only [t155362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186635_ok]
  decide +kernel
def t155361 : CertTree := (.advance 0 3 t186634)
theorem t155361_ok : checkTreeNode 11 72 12 [1,4,7,0,2,6,10,9,0,3] [] [] t155361 = true := by
  dsimp only [t155361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186634_ok]
  decide +kernel
def t155360 : CertTree := (.advance 0 3 t186633)
theorem t155360_ok : checkTreeNode 11 72 12 [1,4,7,0,2,6,9,10,0,3] [] [] t155360 = true := by
  dsimp only [t155360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186633_ok]
  decide +kernel
def t117957 : CertTree := (.advance 3 5 t155436)
theorem t117957_ok : checkTreeNode 11 72 11 [1,4,0,9,2,0,6,8,7,3] [] [] t117957 = true := by
  dsimp only [t117957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155436_ok]
  decide +kernel
def t117956 : CertTree := (.branch false t155433 [(3,t155434),(5,t155435)])
theorem t117956_ok : checkTreeNode 11 72 11 [1,4,8,0,2,0,6,9,7,3] [] [] t117956 = true := by
  dsimp only [t117956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155433_ok,t155434_ok,t155435_ok]
  decide +kernel
def t117955 : CertTree := (.advance 4 6 t155432)
theorem t117955_ok : checkTreeNode 11 72 11 [1,4,8,0,2,9,6,0,7,3] [] [] t117955 = true := by
  dsimp only [t117955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155432_ok]
  decide +kernel
def t117954 : CertTree := (.advance 3 5 t155431)
theorem t117954_ok : checkTreeNode 11 72 11 [1,4,8,9,2,0,6,0,7,3] [] [] t117954 = true := by
  dsimp only [t117954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155431_ok]
  decide +kernel
def t117953 : CertTree := (.advance 3 5 t155430)
theorem t117953_ok : checkTreeNode 11 72 11 [1,4,0,9,2,8,6,7,0,3] [] [] t117953 = true := by
  dsimp only [t117953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155430_ok]
  decide +kernel
def t117952 : CertTree := (.branch false t155427 [(2,t155428),(5,t155429)])
theorem t117952_ok : checkTreeNode 11 72 11 [1,4,0,8,2,0,6,7,9,3] [] [] t117952 = true := by
  dsimp only [t117952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155427_ok,t155428_ok,t155429_ok]
  decide +kernel
def t117951 : CertTree := (.advance 4 6 t155426)
theorem t117951_ok : checkTreeNode 11 72 11 [1,4,0,8,2,9,6,7,0,3] [] [] t117951 = true := by
  dsimp only [t117951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155426_ok]
  decide +kernel
def t117950 : CertTree := (.advance 8 10 t155425)
theorem t117950_ok : checkTreeNode 11 72 11 [1,4,0,0,2,7,6,10,8,3] [] [] t117950 = true := by
  dsimp only [t117950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155425_ok]
  decide +kernel
def t117949 : CertTree := (.advance 8 10 t155424)
theorem t117949_ok : checkTreeNode 11 72 11 [1,4,0,10,2,7,6,0,8,3] [] [] t117949 = true := by
  dsimp only [t117949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155424_ok]
  decide +kernel
def t117948 : CertTree := (.conflictDup 0 3 4 7)
theorem t117948_ok : checkTreeNode 11 72 11 [1,4,10,0,2,7,6,0,8,3] [] [] t117948 = true := by
  decide +kernel
def t117947 : CertTree := (.dual 4 [(1,p 0x14840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t117947_ok : checkTreeNode 11 72 11 [1,4,0,0,2,7,6,0,8,3] [10] [] t117947 = true := by
  decide +kernel
def t117946 : CertTree := (.conflictDup 5 7 8 10)
theorem t117946_ok : checkTreeNode 11 72 11 [1,4,0,0,2,7,6,8,10,3] [] [] t117946 = true := by
  decide +kernel
def t117945 : CertTree := (.branch false t155421 [(2,t155422),(8,t155423)])
theorem t117945_ok : checkTreeNode 11 72 11 [1,4,0,10,2,7,6,8,0,3] [] [] t117945 = true := by
  dsimp only [t117945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155421_ok,t155422_ok,t155423_ok]
  decide +kernel
def t117944 : CertTree := (.conflictDup 1 3 6 8)
theorem t117944_ok : checkTreeNode 11 72 11 [1,4,10,0,2,7,6,8,0,3] [] [] t117944 = true := by
  decide +kernel
def t117943 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t117943_ok : checkTreeNode 11 72 11 [1,4,0,0,2,7,6,8,0,3] [10] [] t117943 = true := by
  decide +kernel
def t117942 : CertTree := (.branch false t155417 [(2,t155418),(7,t155419),(8,t155420)])
theorem t117942_ok : checkTreeNode 11 72 11 [1,4,0,8,2,7,6,0,0,3] [] [] t117942 = true := by
  dsimp only [t117942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155417_ok,t155418_ok,t155419_ok,t155420_ok]
  decide +kernel
def t117941 : CertTree := (.advance 8 10 t155416)
theorem t117941_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,6,10,8,3] [] [] t117941 = true := by
  dsimp only [t117941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155416_ok]
  decide +kernel
def t117940 : CertTree := (.advance 8 10 t155415)
theorem t117940_ok : checkTreeNode 11 72 11 [1,4,0,7,2,10,6,0,8,3] [] [] t117940 = true := by
  dsimp only [t117940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155415_ok]
  decide +kernel
def t117939 : CertTree := (.advance 8 10 t155414)
theorem t117939_ok : checkTreeNode 11 72 11 [1,4,10,7,2,0,6,0,8,3] [] [] t117939 = true := by
  dsimp only [t117939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155414_ok]
  decide +kernel
def t117938 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t117938_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,6,0,8,3] [10] [] t117938 = true := by
  decide +kernel
def t117937 : CertTree := (.branch false t155411 [(2,t155412),(5,t155413)])
theorem t117937_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,6,8,10,3] [] [] t117937 = true := by
  dsimp only [t117937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155411_ok,t155412_ok,t155413_ok]
  decide +kernel
def t117936 : CertTree := (.branch false t155408 [(2,t155409),(8,t155410)])
theorem t117936_ok : checkTreeNode 11 72 11 [1,4,0,7,2,10,6,8,0,3] [] [] t117936 = true := by
  dsimp only [t117936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155408_ok,t155409_ok,t155410_ok]
  decide +kernel
def t117935 : CertTree := (.conflictDup 1 3 6 8)
theorem t117935_ok : checkTreeNode 11 72 11 [1,4,10,7,2,0,6,8,0,3] [] [] t117935 = true := by
  decide +kernel
def t117934 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e4c731439882c518820c2),(666,p 0x54a4a0524e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t117934_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,6,8,0,3] [10] [] t117934 = true := by
  decide +kernel
def t117933 : CertTree := (.branch false t155404 [(2,t155405),(7,t155406),(8,t155407)])
theorem t117933_ok : checkTreeNode 11 72 11 [1,4,0,7,2,8,6,0,0,3] [] [] t117933 = true := by
  dsimp only [t117933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155404_ok,t155405_ok,t155406_ok,t155407_ok]
  decide +kernel
def t117932 : CertTree := (.advance 1 3 t155403)
theorem t117932_ok : checkTreeNode 11 72 11 [1,4,7,0,2,8,6,9,0,3] [] [] t117932 = true := by
  dsimp only [t117932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155403_ok]
  decide +kernel
def t117931 : CertTree := (.branch false t155399 [(2,t155400),(3,t155401),(6,t155402)])
theorem t117931_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,0,9,7,3] [] [] t117931 = true := by
  dsimp only [t117931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155399_ok,t155400_ok,t155401_ok,t155402_ok]
  decide +kernel
def t117930 : CertTree := (.branch false t155395 [(2,t155396),(3,t155397),(7,t155398)])
theorem t117930_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,9,0,7,3] [] [] t117930 = true := by
  dsimp only [t117930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155395_ok,t155396_ok,t155397_ok,t155398_ok]
  decide +kernel
def t117929 : CertTree := (.advance 3 5 t155394)
theorem t117929_ok : checkTreeNode 11 72 11 [1,4,0,9,2,6,0,0,7,3] [] [] t117929 = true := by
  dsimp only [t117929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155394_ok]
  decide +kernel
def t117928 : CertTree := (.branch false t155390 [(3,t155391),(6,t155392),(7,t155393)])
theorem t117928_ok : checkTreeNode 11 72 11 [1,4,9,0,2,6,0,0,7,3] [] [] t117928 = true := by
  dsimp only [t117928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155390_ok,t155391_ok,t155392_ok,t155393_ok]
  decide +kernel
def t117927 : CertTree := (.conflictDup 5 7 7 9)
theorem t117927_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,10,7,9,3] [] [] t117927 = true := by
  decide +kernel
def t117926 : CertTree := (.conflictDup 3 5 8 10)
theorem t117926_ok : checkTreeNode 11 72 11 [1,4,0,10,2,6,0,7,9,3] [] [] t117926 = true := by
  decide +kernel
def t117925 : CertTree := (.branch false t155387 [(3,t155388),(6,t155389)])
theorem t117925_ok : checkTreeNode 11 72 11 [1,4,10,0,2,6,0,7,9,3] [] [] t117925 = true := by
  dsimp only [t117925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155387_ok,t155388_ok,t155389_ok]
  decide +kernel
def t117924 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t117924_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,0,7,9,3] [10] [] t117924 = true := by
  decide +kernel
def t117923 : CertTree := (.conflictDup 4 7 7 9)
theorem t117923_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,9,7,10,3] [] [] t117923 = true := by
  decide +kernel
def t117922 : CertTree := (.branch false t155384 [(2,t155385),(8,t155386)])
theorem t117922_ok : checkTreeNode 11 72 11 [1,4,0,10,2,6,9,7,0,3] [] [] t117922 = true := by
  dsimp only [t117922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155384_ok,t155385_ok,t155386_ok]
  decide +kernel
def t117921 : CertTree := (.conflictDup 0 3 5 7)
theorem t117921_ok : checkTreeNode 11 72 11 [1,4,10,0,2,6,9,7,0,3] [] [] t117921 = true := by
  decide +kernel
def t117920 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t117920_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,9,7,0,3] [10] [] t117920 = true := by
  decide +kernel
def t117919 : CertTree := (.conflictDup 3 6 7 9)
theorem t117919_ok : checkTreeNode 11 72 11 [1,4,0,9,2,6,0,7,10,3] [] [] t117919 = true := by
  decide +kernel
def t117918 : CertTree := (.conflictDup 3 6 6 8)
theorem t117918_ok : checkTreeNode 11 72 11 [1,4,0,9,2,6,10,7,0,3] [] [] t117918 = true := by
  decide +kernel
def t117917 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8),(3,p 0x4a52)] [])
theorem t117917_ok : checkTreeNode 11 72 11 [1,4,10,9,2,6,0,7,0,3] [] [] t117917 = true := by
  decide +kernel
def t117916 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t117916_ok : checkTreeNode 11 72 11 [1,4,0,9,2,6,0,7,0,3] [10] [] t117916 = true := by
  decide +kernel
def t117915 : CertTree := (.conflictDup 1 3 8 10)
theorem t117915_ok : checkTreeNode 11 72 11 [1,4,9,0,2,6,0,7,10,3] [] [] t117915 = true := by
  decide +kernel
def t117914 : CertTree := (.branch false t155381 [(3,t155382),(8,t155383)])
theorem t117914_ok : checkTreeNode 11 72 11 [1,4,9,0,2,6,10,7,0,3] [] [] t117914 = true := by
  dsimp only [t117914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155381_ok,t155382_ok,t155383_ok]
  decide +kernel
def t117913 : CertTree := (.dual 10002 [(1667,p 0x2a525044839841ca),(1666,p 0x5252)] [])
theorem t117913_ok : checkTreeNode 11 72 11 [1,4,9,10,2,6,0,7,0,3] [] [] t117913 = true := by
  decide +kernel
def t117912 : CertTree := (.dual 9999 [(833,p 0x54a4a0990730839468c41852082902),(1667,p 0x14948739c2108),(2500,p 0x94a439ce)] [])
theorem t117912_ok : checkTreeNode 11 72 11 [1,4,9,0,2,6,0,7,0,3] [10] [] t117912 = true := by
  decide +kernel
def t117911 : CertTree := (.branch false t155378 [(2,t155379),(3,t155380)])
theorem t117911_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,7,10,9,3] [] [] t117911 = true := by
  dsimp only [t117911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155378_ok,t155379_ok,t155380_ok]
  decide +kernel
def t117910 : CertTree := (.conflictDup 3 5 8 10)
theorem t117910_ok : checkTreeNode 11 72 11 [1,4,0,10,2,6,7,0,9,3] [] [] t117910 = true := by
  decide +kernel
def t117909 : CertTree := (.conflictDup 0 3 4 7)
theorem t117909_ok : checkTreeNode 11 72 11 [1,4,10,0,2,6,7,0,9,3] [] [] t117909 = true := by
  decide +kernel
def t117908 : CertTree := (.dual 4 [(1,p 0x14840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t117908_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,7,0,9,3] [10] [] t117908 = true := by
  decide +kernel
def t117907 : CertTree := (.conflictDup 5 7 8 10)
theorem t117907_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,7,9,10,3] [] [] t117907 = true := by
  decide +kernel
def t117906 : CertTree := (.branch false t155375 [(2,t155376),(8,t155377)])
theorem t117906_ok : checkTreeNode 11 72 11 [1,4,0,10,2,6,7,9,0,3] [] [] t117906 = true := by
  dsimp only [t117906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155375_ok,t155376_ok,t155377_ok]
  decide +kernel
def t117905 : CertTree := (.conflictDup 0 3 4 7)
theorem t117905_ok : checkTreeNode 11 72 11 [1,4,10,0,2,6,7,9,0,3] [] [] t117905 = true := by
  decide +kernel
def t117904 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t117904_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,7,9,0,3] [10] [] t117904 = true := by
  decide +kernel
def t117903 : CertTree := (.conflictDup 5 7 8 10)
theorem t117903_ok : checkTreeNode 11 72 11 [1,4,0,9,2,6,7,0,10,3] [] [] t117903 = true := by
  decide +kernel
def t117902 : CertTree := (.conflictDup 3 6 6 8)
theorem t117902_ok : checkTreeNode 11 72 11 [1,4,0,9,2,6,7,10,0,3] [] [] t117902 = true := by
  decide +kernel
def t117901 : CertTree := (.conflictDup 0 3 4 7)
theorem t117901_ok : checkTreeNode 11 72 11 [1,4,10,9,2,6,7,0,0,3] [] [] t117901 = true := by
  decide +kernel
def t117900 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t117900_ok : checkTreeNode 11 72 11 [1,4,0,9,2,6,7,0,0,3] [10] [] t117900 = true := by
  decide +kernel
def t117899 : CertTree := (.branch false t155371 [(2,t155372),(6,t155373),(7,t155374)])
theorem t117899_ok : checkTreeNode 11 72 11 [1,4,0,7,2,6,0,0,10,3] [] [] t117899 = true := by
  dsimp only [t117899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155371_ok,t155372_ok,t155373_ok,t155374_ok]
  decide +kernel
def t117898 : CertTree := (.branch false t155367 [(2,t155368),(6,t155369),(8,t155370)])
theorem t117898_ok : checkTreeNode 11 72 11 [1,4,0,7,2,6,0,10,0,3] [] [] t117898 = true := by
  dsimp only [t117898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155367_ok,t155368_ok,t155369_ok,t155370_ok]
  decide +kernel
def t117897 : CertTree := (.branch false t155363 [(2,t155364),(7,t155365),(8,t155366)])
theorem t117897_ok : checkTreeNode 11 72 11 [1,4,0,7,2,6,10,0,0,3] [] [] t117897 = true := by
  dsimp only [t117897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155363_ok,t155364_ok,t155365_ok,t155366_ok]
  decide +kernel
def t117896 : CertTree := (.conflictDup 0 3 3 6)
theorem t117896_ok : checkTreeNode 11 72 11 [1,4,10,7,2,6,0,0,0,3] [] [] t117896 = true := by
  decide +kernel
def t117895 : CertTree := (.dual 9998 [(571,p 0xaaaa94730a39439c834618830c2),(858,p 0x5553c739839ca1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t117895_ok : checkTreeNode 11 72 11 [1,4,0,7,2,6,0,0,0,3] [10] [] t117895 = true := by
  decide +kernel
def t117894 : CertTree := (.advance 1 3 t155362)
theorem t117894_ok : checkTreeNode 11 72 11 [1,4,7,0,2,6,0,9,10,3] [] [] t117894 = true := by
  dsimp only [t117894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155362_ok]
  decide +kernel
def t117893 : CertTree := (.advance 1 3 t155361)
theorem t117893_ok : checkTreeNode 11 72 11 [1,4,7,0,2,6,10,9,0,3] [] [] t117893 = true := by
  dsimp only [t117893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155361_ok]
  decide +kernel
def t117892 : CertTree := (.conflictDup 0 3 3 5)
theorem t117892_ok : checkTreeNode 11 72 11 [1,4,7,10,2,6,0,9,0,3] [] [] t117892 = true := by
  decide +kernel
def t117891 : CertTree := (.dual 9 [(1,p 0x54a4a0990730739468a41852082902),(3,p 0x94a439ce)] [])
theorem t117891_ok : checkTreeNode 11 72 11 [1,4,7,0,2,6,0,9,0,3] [10] [] t117891 = true := by
  decide +kernel
def t117890 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t117890_ok : checkTreeNode 11 72 11 [1,4,7,0,2,6,9,0,10,3] [] [] t117890 = true := by
  decide +kernel
def t117889 : CertTree := (.advance 1 3 t155360)
theorem t117889_ok : checkTreeNode 11 72 11 [1,4,7,0,2,6,9,10,0,3] [] [] t117889 = true := by
  dsimp only [t117889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155360_ok]
  decide +kernel
def t117888 : CertTree := (.conflictDup 2 4 4 7)
theorem t117888_ok : checkTreeNode 11 72 11 [1,4,7,10,2,6,9,0,0,3] [] [] t117888 = true := by
  decide +kernel
def t117887 : CertTree := (.dual 9 [(1,p 0x555250710830841468a41852082902),(2,p 0x264210)] [])
theorem t117887_ok : checkTreeNode 11 72 11 [1,4,7,0,2,6,9,0,0,3] [10] [] t117887 = true := by
  decide +kernel
def t79438 : CertTree := (.conflictDup 5 7 7 9)
theorem t79438_ok : checkTreeNode 11 72 10 [1,4,0,0,2,9,6,8,7,3] [] [] t79438 = true := by
  decide +kernel
def t79437 : CertTree := (.advance 8 10 t117957)
theorem t79437_ok : checkTreeNode 11 72 10 [1,4,0,9,2,0,6,8,7,3] [] [] t79437 = true := by
  dsimp only [t79437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117957_ok]
  decide +kernel
def t79436 : CertTree := (.conflictDup 0 3 6 8)
theorem t79436_ok : checkTreeNode 11 72 10 [1,4,9,0,2,0,6,8,7,3] [] [] t79436 = true := by
  decide +kernel
def t79435 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t79435_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,6,8,7,3] [9] [] t79435 = true := by
  decide +kernel
def t79434 : CertTree := (.advance 8 10 t117956)
theorem t79434_ok : checkTreeNode 11 72 10 [1,4,8,0,2,0,6,9,7,3] [] [] t79434 = true := by
  dsimp only [t79434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117956_ok]
  decide +kernel
def t79433 : CertTree := (.advance 8 10 t117955)
theorem t79433_ok : checkTreeNode 11 72 10 [1,4,8,0,2,9,6,0,7,3] [] [] t79433 = true := by
  dsimp only [t79433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117955_ok]
  decide +kernel
def t79432 : CertTree := (.advance 8 10 t117954)
theorem t79432_ok : checkTreeNode 11 72 10 [1,4,8,9,2,0,6,0,7,3] [] [] t79432 = true := by
  dsimp only [t79432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117954_ok]
  decide +kernel
def t79431 : CertTree := (.dual 40 [(3,p 0x2a520e44831478a41852082902),(2,p 0xa92838f1cc5162106),(2,p 0x26420e3c73142908)] [])
theorem t79431_ok : checkTreeNode 11 72 10 [1,4,8,0,2,0,6,0,7,3] [9] [] t79431 = true := by
  decide +kernel
def t79430 : CertTree := (.conflictDup 4 6 8 10)
theorem t79430_ok : checkTreeNode 11 72 10 [1,4,0,0,2,9,6,7,8,3] [] [] t79430 = true := by
  decide +kernel
def t79429 : CertTree := (.conflictDup 3 5 8 10)
theorem t79429_ok : checkTreeNode 11 72 10 [1,4,0,9,2,0,6,7,8,3] [] [] t79429 = true := by
  decide +kernel
def t79428 : CertTree := (.conflictDup 1 3 6 8)
theorem t79428_ok : checkTreeNode 11 72 10 [1,4,9,0,2,0,6,7,8,3] [] [] t79428 = true := by
  decide +kernel
def t79427 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t79427_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,6,7,8,3] [9] [] t79427 = true := by
  decide +kernel
def t79426 : CertTree := (.conflictDup 4 7 7 9)
theorem t79426_ok : checkTreeNode 11 72 10 [1,4,0,0,2,8,6,7,9,3] [] [] t79426 = true := by
  decide +kernel
def t79425 : CertTree := (.advance 4 6 t117953)
theorem t79425_ok : checkTreeNode 11 72 10 [1,4,0,9,2,8,6,7,0,3] [] [] t79425 = true := by
  dsimp only [t79425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117953_ok]
  decide +kernel
def t79424 : CertTree := (.conflictDup 1 3 6 8)
theorem t79424_ok : checkTreeNode 11 72 10 [1,4,9,0,2,8,6,7,0,3] [] [] t79424 = true := by
  decide +kernel
def t79423 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t79423_ok : checkTreeNode 11 72 10 [1,4,0,0,2,8,6,7,0,3] [9] [] t79423 = true := by
  decide +kernel
def t79422 : CertTree := (.advance 3 5 t117952)
theorem t79422_ok : checkTreeNode 11 72 10 [1,4,0,8,2,0,6,7,9,3] [] [] t79422 = true := by
  dsimp only [t79422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117952_ok]
  decide +kernel
def t79421 : CertTree := (.advance 3 5 t117951)
theorem t79421_ok : checkTreeNode 11 72 10 [1,4,0,8,2,9,6,7,0,3] [] [] t79421 = true := by
  dsimp only [t79421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117951_ok]
  decide +kernel
def t79420 : CertTree := (.conflictDup 1 3 6 8)
theorem t79420_ok : checkTreeNode 11 72 10 [1,4,9,8,2,0,6,7,0,3] [] [] t79420 = true := by
  decide +kernel
def t79419 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t79419_ok : checkTreeNode 11 72 10 [1,4,0,8,2,0,6,7,0,3] [9] [] t79419 = true := by
  decide +kernel
def t79418 : CertTree := (.branch false t117947 [(2,t117948),(3,t117949),(7,t117950)])
theorem t79418_ok : checkTreeNode 11 72 10 [1,4,0,0,2,7,6,0,8,3] [] [] t79418 = true := by
  dsimp only [t79418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117947_ok,t117948_ok,t117949_ok,t117950_ok]
  decide +kernel
def t79417 : CertTree := (.branch false t117943 [(2,t117944),(3,t117945),(8,t117946)])
theorem t79417_ok : checkTreeNode 11 72 10 [1,4,0,0,2,7,6,8,0,3] [] [] t79417 = true := by
  dsimp only [t79417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117943_ok,t117944_ok,t117945_ok,t117946_ok]
  decide +kernel
def t79416 : CertTree := (.advance 3 5 t117942)
theorem t79416_ok : checkTreeNode 11 72 10 [1,4,0,8,2,7,6,0,0,3] [] [] t79416 = true := by
  dsimp only [t79416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117942_ok]
  decide +kernel
def t79415 : CertTree := (.branch false t117938 [(2,t117939),(5,t117940),(7,t117941)])
theorem t79415_ok : checkTreeNode 11 72 10 [1,4,0,7,2,0,6,0,8,3] [] [] t79415 = true := by
  dsimp only [t79415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117938_ok,t117939_ok,t117940_ok,t117941_ok]
  decide +kernel
def t79414 : CertTree := (.branch false t117934 [(2,t117935),(5,t117936),(8,t117937)])
theorem t79414_ok : checkTreeNode 11 72 10 [1,4,0,7,2,0,6,8,0,3] [] [] t79414 = true := by
  dsimp only [t79414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117934_ok,t117935_ok,t117936_ok,t117937_ok]
  decide +kernel
def t79413 : CertTree := (.advance 4 6 t117933)
theorem t79413_ok : checkTreeNode 11 72 10 [1,4,0,7,2,8,6,0,0,3] [] [] t79413 = true := by
  dsimp only [t79413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117933_ok]
  decide +kernel
def t79412 : CertTree := (.conflictDup 0 3 8 10)
theorem t79412_ok : checkTreeNode 11 72 10 [1,4,7,0,2,0,6,8,9,3] [] [] t79412 = true := by
  decide +kernel
def t79411 : CertTree := (.conflictDup 1 3 4 6)
theorem t79411_ok : checkTreeNode 11 72 10 [1,4,7,0,2,9,6,8,0,3] [] [] t79411 = true := by
  decide +kernel
def t79410 : CertTree := (.conflictDup 1 3 3 5)
theorem t79410_ok : checkTreeNode 11 72 10 [1,4,7,9,2,0,6,8,0,3] [] [] t79410 = true := by
  decide +kernel
def t79409 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79409_ok : checkTreeNode 11 72 10 [1,4,7,0,2,0,6,8,0,3] [9] [] t79409 = true := by
  decide +kernel
def t79408 : CertTree := (.conflictDup 0 3 8 10)
theorem t79408_ok : checkTreeNode 11 72 10 [1,4,7,0,2,8,6,0,9,3] [] [] t79408 = true := by
  decide +kernel
def t79407 : CertTree := (.advance 4 6 t117932)
theorem t79407_ok : checkTreeNode 11 72 10 [1,4,7,0,2,8,6,9,0,3] [] [] t79407 = true := by
  dsimp only [t79407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117932_ok]
  decide +kernel
def t79406 : CertTree := (.conflictDup 2 4 4 7)
theorem t79406_ok : checkTreeNode 11 72 10 [1,4,7,9,2,8,6,0,0,3] [] [] t79406 = true := by
  decide +kernel
def t79405 : CertTree := (.dual 9999 [(588,p 0x555290712830941478c41862083102),(1177,p 0x5484202908),(2941,p 0x264210)] [])
theorem t79405_ok : checkTreeNode 11 72 10 [1,4,7,0,2,8,6,0,0,3] [9] [] t79405 = true := by
  decide +kernel
def t79404 : CertTree := (.advance 8 10 t117931)
theorem t79404_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,0,9,7,3] [] [] t79404 = true := by
  dsimp only [t79404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117931_ok]
  decide +kernel
def t79403 : CertTree := (.advance 8 10 t117930)
theorem t79403_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,9,0,7,3] [] [] t79403 = true := by
  dsimp only [t79403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117930_ok]
  decide +kernel
def t79402 : CertTree := (.advance 8 10 t117929)
theorem t79402_ok : checkTreeNode 11 72 10 [1,4,0,9,2,6,0,0,7,3] [] [] t79402 = true := by
  dsimp only [t79402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117929_ok]
  decide +kernel
def t79401 : CertTree := (.advance 8 10 t117928)
theorem t79401_ok : checkTreeNode 11 72 10 [1,4,9,0,2,6,0,0,7,3] [] [] t79401 = true := by
  dsimp only [t79401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117928_ok]
  decide +kernel
def t79400 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t79400_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,0,0,7,3] [9] [] t79400 = true := by
  decide +kernel
def t79399 : CertTree := (.branch false t117924 [(2,t117925),(3,t117926),(6,t117927)])
theorem t79399_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,0,7,9,3] [] [] t79399 = true := by
  dsimp only [t79399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117924_ok,t117925_ok,t117926_ok,t117927_ok]
  decide +kernel
def t79398 : CertTree := (.branch false t117920 [(2,t117921),(3,t117922),(8,t117923)])
theorem t79398_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,9,7,0,3] [] [] t79398 = true := by
  dsimp only [t79398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117920_ok,t117921_ok,t117922_ok,t117923_ok]
  decide +kernel
def t79397 : CertTree := (.branch false t117916 [(2,t117917),(6,t117918),(8,t117919)])
theorem t79397_ok : checkTreeNode 11 72 10 [1,4,0,9,2,6,0,7,0,3] [] [] t79397 = true := by
  dsimp only [t79397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117916_ok,t117917_ok,t117918_ok,t117919_ok]
  decide +kernel
def t79396 : CertTree := (.branch false t117912 [(3,t117913),(6,t117914),(8,t117915)])
theorem t79396_ok : checkTreeNode 11 72 10 [1,4,9,0,2,6,0,7,0,3] [] [] t79396 = true := by
  dsimp only [t79396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117912_ok,t117913_ok,t117914_ok,t117915_ok]
  decide +kernel
def t79395 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t79395_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,0,7,0,3] [9] [] t79395 = true := by
  decide +kernel
def t79394 : CertTree := (.branch false t117908 [(2,t117909),(3,t117910),(7,t117911)])
theorem t79394_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,7,0,9,3] [] [] t79394 = true := by
  dsimp only [t79394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117908_ok,t117909_ok,t117910_ok,t117911_ok]
  decide +kernel
def t79393 : CertTree := (.branch false t117904 [(2,t117905),(3,t117906),(8,t117907)])
theorem t79393_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,7,9,0,3] [] [] t79393 = true := by
  dsimp only [t79393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117904_ok,t117905_ok,t117906_ok,t117907_ok]
  decide +kernel
def t79392 : CertTree := (.branch false t117900 [(2,t117901),(7,t117902),(8,t117903)])
theorem t79392_ok : checkTreeNode 11 72 10 [1,4,0,9,2,6,7,0,0,3] [] [] t79392 = true := by
  dsimp only [t79392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117900_ok,t117901_ok,t117902_ok,t117903_ok]
  decide +kernel
def t79391 : CertTree := (.conflictDup 1 3 5 7)
theorem t79391_ok : checkTreeNode 11 72 10 [1,4,9,0,2,6,7,0,0,3] [] [] t79391 = true := by
  decide +kernel
def t79390 : CertTree := (.dual 9998 [(571,p 0xaaa520e290614828f34618830c2),(858,p 0xa94840d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t79390_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,7,0,0,3] [9] [] t79390 = true := by
  decide +kernel
def t79389 : CertTree := (.branch false t117895 [(2,t117896),(6,t117897),(7,t117898),(8,t117899)])
theorem t79389_ok : checkTreeNode 11 72 10 [1,4,0,7,2,6,0,0,0,3] [] [] t79389 = true := by
  dsimp only [t79389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117895_ok,t117896_ok,t117897_ok,t117898_ok,t117899_ok]
  decide +kernel
def t79388 : CertTree := (.conflictDup 0 3 8 10)
theorem t79388_ok : checkTreeNode 11 72 10 [1,4,7,0,2,6,0,0,9,3] [] [] t79388 = true := by
  decide +kernel
def t79387 : CertTree := (.branch false t117891 [(3,t117892),(6,t117893),(8,t117894)])
theorem t79387_ok : checkTreeNode 11 72 10 [1,4,7,0,2,6,0,9,0,3] [] [] t79387 = true := by
  dsimp only [t79387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117891_ok,t117892_ok,t117893_ok,t117894_ok]
  decide +kernel
def t79386 : CertTree := (.branch false t117887 [(3,t117888),(7,t117889),(8,t117890)])
theorem t79386_ok : checkTreeNode 11 72 10 [1,4,7,0,2,6,9,0,0,3] [] [] t79386 = true := by
  dsimp only [t79386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117887_ok,t117888_ok,t117889_ok,t117890_ok]
  decide +kernel
def t79385 : CertTree := (.conflictDup 1 3 3 5)
theorem t79385_ok : checkTreeNode 11 72 10 [1,4,7,9,2,6,0,0,0,3] [] [] t79385 = true := by
  decide +kernel
def t79384 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t79384_ok : checkTreeNode 11 72 10 [1,4,7,0,2,6,0,0,0,3] [9] [] t79384 = true := by
  decide +kernel
def t45958 : CertTree := (.branch false t79435 [(2,t79436),(3,t79437),(5,t79438)])
theorem t45958_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,6,8,7,3] [] [] t45958 = true := by
  dsimp only [t45958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79435_ok,t79436_ok,t79437_ok,t79438_ok]
  decide +kernel
def t45957 : CertTree := (.conflictDup 4 6 8 10)
theorem t45957_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,6,0,7,3] [] [] t45957 = true := by
  decide +kernel
def t45956 : CertTree := (.conflictDup 3 5 8 10)
theorem t45956_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,6,0,7,3] [] [] t45956 = true := by
  decide +kernel
def t45955 : CertTree := (.branch false t79431 [(3,t79432),(5,t79433),(7,t79434)])
theorem t45955_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,6,0,7,3] [] [] t45955 = true := by
  dsimp only [t45955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79431_ok,t79432_ok,t79433_ok,t79434_ok]
  decide +kernel
def t45954 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(417,p 0x54941c78e628b1c318818c2),(417,p 0x4c841c78e628b1c318818c2)] [])
theorem t45954_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,6,0,7,3] [8] [] t45954 = true := by
  decide +kernel
def t45953 : CertTree := (.branch false t79427 [(2,t79428),(3,t79429),(5,t79430)])
theorem t45953_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,6,7,8,3] [] [] t45953 = true := by
  dsimp only [t45953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79427_ok,t79428_ok,t79429_ok,t79430_ok]
  decide +kernel
def t45952 : CertTree := (.branch false t79423 [(2,t79424),(3,t79425),(8,t79426)])
theorem t45952_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,6,7,0,3] [] [] t45952 = true := by
  dsimp only [t45952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79423_ok,t79424_ok,t79425_ok,t79426_ok]
  decide +kernel
def t45951 : CertTree := (.branch false t79419 [(2,t79420),(5,t79421),(8,t79422)])
theorem t45951_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,6,7,0,3] [] [] t45951 = true := by
  dsimp only [t45951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79419_ok,t79420_ok,t79421_ok,t79422_ok]
  decide +kernel
def t45950 : CertTree := (.conflictDup 0 3 6 8)
theorem t45950_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,6,7,0,3] [] [] t45950 = true := by
  decide +kernel
def t45949 : CertTree := (.dual 9998 [(256,p 0xa94940a49c992628f2c518820c2),(1026,p 0xa94940a49c88e628d2c418820c2),(256,p 0xa94940a49c88e628b1c318818c2),(257,p 0x4a52)] [])
theorem t45949_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,6,7,0,3] [8] [] t45949 = true := by
  decide +kernel
def t45948 : CertTree := (.advance 4 6 t79418)
theorem t45948_ok : checkTreeNode 11 72 9 [1,4,0,0,2,7,6,0,8,3] [] [] t45948 = true := by
  dsimp only [t45948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79418_ok]
  decide +kernel
def t45947 : CertTree := (.advance 4 6 t79417)
theorem t45947_ok : checkTreeNode 11 72 9 [1,4,0,0,2,7,6,8,0,3] [] [] t45947 = true := by
  dsimp only [t45947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79417_ok]
  decide +kernel
def t45946 : CertTree := (.advance 4 6 t79416)
theorem t45946_ok : checkTreeNode 11 72 9 [1,4,0,8,2,7,6,0,0,3] [] [] t45946 = true := by
  dsimp only [t45946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79416_ok]
  decide +kernel
def t45945 : CertTree := (.conflictDup 0 3 5 7)
theorem t45945_ok : checkTreeNode 11 72 9 [1,4,8,0,2,7,6,0,0,3] [] [] t45945 = true := by
  decide +kernel
def t45944 : CertTree := (.dual 9999 [(833,p 0xaaa520e250610828f2c518828c2),(834,p 0x2a890838b1c318818c2)] [])
theorem t45944_ok : checkTreeNode 11 72 9 [1,4,0,0,2,7,6,0,0,3] [8] [] t45944 = true := by
  decide +kernel
def t45943 : CertTree := (.advance 3 5 t79415)
theorem t45943_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,6,0,8,3] [] [] t45943 = true := by
  dsimp only [t45943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79415_ok]
  decide +kernel
def t45942 : CertTree := (.advance 3 5 t79414)
theorem t45942_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,6,8,0,3] [] [] t45942 = true := by
  dsimp only [t45942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79414_ok]
  decide +kernel
def t45941 : CertTree := (.advance 3 5 t79413)
theorem t45941_ok : checkTreeNode 11 72 9 [1,4,0,7,2,8,6,0,0,3] [] [] t45941 = true := by
  dsimp only [t45941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79413_ok]
  decide +kernel
def t45940 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t45940_ok : checkTreeNode 11 72 9 [1,4,8,7,2,0,6,0,0,3] [] [] t45940 = true := by
  decide +kernel
def t45939 : CertTree := (.dual 9 [(1,p 0xaaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t45939_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,6,0,0,3] [8] [] t45939 = true := by
  decide +kernel
def t45938 : CertTree := (.conflictDup 1 3 8 10)
theorem t45938_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,6,0,8,3] [] [] t45938 = true := by
  decide +kernel
def t45937 : CertTree := (.branch false t79409 [(3,t79410),(5,t79411),(8,t79412)])
theorem t45937_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,6,8,0,3] [] [] t45937 = true := by
  dsimp only [t45937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79409_ok,t79410_ok,t79411_ok,t79412_ok]
  decide +kernel
def t45936 : CertTree := (.branch false t79405 [(3,t79406),(7,t79407),(8,t79408)])
theorem t45936_ok : checkTreeNode 11 72 9 [1,4,7,0,2,8,6,0,0,3] [] [] t45936 = true := by
  dsimp only [t45936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79405_ok,t79406_ok,t79407_ok,t79408_ok]
  decide +kernel
def t45935 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t45935_ok : checkTreeNode 11 72 9 [1,4,7,8,2,0,6,0,0,3] [] [] t45935 = true := by
  decide +kernel
def t45934 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t45934_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,6,0,0,3] [8] [] t45934 = true := by
  decide +kernel
def t45933 : CertTree := (.branch false t79400 [(2,t79401),(3,t79402),(6,t79403),(7,t79404)])
theorem t45933_ok : checkTreeNode 11 72 9 [1,4,0,0,2,6,0,0,7,3] [] [] t45933 = true := by
  dsimp only [t45933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79400_ok,t79401_ok,t79402_ok,t79403_ok,t79404_ok]
  decide +kernel
def t45932 : CertTree := (.branch false t79395 [(2,t79396),(3,t79397),(6,t79398),(8,t79399)])
theorem t45932_ok : checkTreeNode 11 72 9 [1,4,0,0,2,6,0,7,0,3] [] [] t45932 = true := by
  dsimp only [t45932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79395_ok,t79396_ok,t79397_ok,t79398_ok,t79399_ok]
  decide +kernel
def t45931 : CertTree := (.branch false t79390 [(2,t79391),(3,t79392),(7,t79393),(8,t79394)])
theorem t45931_ok : checkTreeNode 11 72 9 [1,4,0,0,2,6,7,0,0,3] [] [] t45931 = true := by
  dsimp only [t45931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79390_ok,t79391_ok,t79392_ok,t79393_ok,t79394_ok]
  decide +kernel
def t45930 : CertTree := (.advance 3 5 t79389)
theorem t45930_ok : checkTreeNode 11 72 9 [1,4,0,7,2,6,0,0,0,3] [] [] t45930 = true := by
  dsimp only [t45930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79389_ok]
  decide +kernel
def t45929 : CertTree := (.branch false t79384 [(3,t79385),(6,t79386),(7,t79387),(8,t79388)])
theorem t45929_ok : checkTreeNode 11 72 9 [1,4,7,0,2,6,0,0,0,3] [] [] t45929 = true := by
  dsimp only [t45929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79384_ok,t79385_ok,t79386_ok,t79387_ok,t79388_ok]
  decide +kernel
def t22784 : CertTree := (.branch false t45954 [(2,t45955),(3,t45956),(5,t45957),(7,t45958)])
theorem t22784_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,6,0,7,3] [] [] t22784 = true := by
  dsimp only [t22784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45954_ok,t45955_ok,t45956_ok,t45957_ok,t45958_ok]
  decide +kernel
def t22783 : CertTree := (.branch false t45949 [(2,t45950),(3,t45951),(5,t45952),(8,t45953)])
theorem t22783_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,6,7,0,3] [] [] t22783 = true := by
  dsimp only [t22783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45949_ok,t45950_ok,t45951_ok,t45952_ok,t45953_ok]
  decide +kernel
def t22782 : CertTree := (.branch false t45944 [(2,t45945),(3,t45946),(7,t45947),(8,t45948)])
theorem t22782_ok : checkTreeNode 11 72 8 [1,4,0,0,2,7,6,0,0,3] [] [] t22782 = true := by
  dsimp only [t22782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45944_ok,t45945_ok,t45946_ok,t45947_ok,t45948_ok]
  decide +kernel
def t22781 : CertTree := (.branch false t45939 [(2,t45940),(5,t45941),(7,t45942),(8,t45943)])
theorem t22781_ok : checkTreeNode 11 72 8 [1,4,0,7,2,0,6,0,0,3] [] [] t22781 = true := by
  dsimp only [t22781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45939_ok,t45940_ok,t45941_ok,t45942_ok,t45943_ok]
  decide +kernel
def t22780 : CertTree := (.branch false t45934 [(3,t45935),(5,t45936),(7,t45937),(8,t45938)])
theorem t22780_ok : checkTreeNode 11 72 8 [1,4,7,0,2,0,6,0,0,3] [] [] t22780 = true := by
  dsimp only [t22780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45934_ok,t45935_ok,t45936_ok,t45937_ok,t45938_ok]
  decide +kernel
def t22779 : CertTree := (.dual 10000 [(143,p 0x1554a41c990628f34518828c2),(286,p 0x1554a41c890628f34518828c2),(142,p 0x1554a41c890628f2c418820c2),(429,p 0x1554a41c88e628d2c418820c2),(571,p 0x1554841c78e628b1c318818c2)] [])
theorem t22779_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,6,0,0,3] [7] [] t22779 = true := by
  decide +kernel
def t22778 : CertTree := (.advance 4 6 t45933)
theorem t22778_ok : checkTreeNode 11 72 8 [1,4,0,0,2,6,0,0,7,3] [] [] t22778 = true := by
  dsimp only [t22778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45933_ok]
  decide +kernel
def t22777 : CertTree := (.advance 4 6 t45932)
theorem t22777_ok : checkTreeNode 11 72 8 [1,4,0,0,2,6,0,7,0,3] [] [] t22777 = true := by
  dsimp only [t22777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45932_ok]
  decide +kernel
def t22776 : CertTree := (.advance 4 6 t45931)
theorem t22776_ok : checkTreeNode 11 72 8 [1,4,0,0,2,6,7,0,0,3] [] [] t22776 = true := by
  dsimp only [t22776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45931_ok]
  decide +kernel
def t22775 : CertTree := (.advance 4 6 t45930)
theorem t22775_ok : checkTreeNode 11 72 8 [1,4,0,7,2,6,0,0,0,3] [] [] t22775 = true := by
  dsimp only [t22775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45930_ok]
  decide +kernel
def t22774 : CertTree := (.advance 4 6 t45929)
theorem t22774_ok : checkTreeNode 11 72 8 [1,4,7,0,2,6,0,0,0,3] [] [] t22774 = true := by
  dsimp only [t22774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45929_ok]
  decide +kernel
def t22773 : CertTree := (.dual 9999 [(256,p 0x1555524e610728f34618830c2),(1539,p 0x155511ce60e728d1c318818c2),(513,p 0xaa678e730d1c318818c2),(256,p 0x2a88e738b1c318818c2)] [])
theorem t22773_ok : checkTreeNode 11 72 8 [1,4,0,0,2,6,0,0,0,3] [7] [] t22773 = true := by
  decide +kernel
def t8776 : CertTree := (.branch false t22779 [(2,t22780),(3,t22781),(5,t22782),(7,t22783),(8,t22784)])
theorem t8776_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,6,0,0,3] [] [] t8776 = true := by
  dsimp only [t8776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22779_ok,t22780_ok,t22781_ok,t22782_ok,t22783_ok,t22784_ok]
  decide +kernel
def t8775 : CertTree := (.branch false t22773 [(2,t22774),(3,t22775),(6,t22776),(7,t22777),(8,t22778)])
theorem t8775_ok : checkTreeNode 11 72 7 [1,4,0,0,2,6,0,0,0,3] [] [] t8775 = true := by
  dsimp only [t8775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22773_ok,t22774_ok,t22775_ok,t22776_ok,t22777_ok,t22778_ok]
  decide +kernel
end Pure11L72
