import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230560 : CertTree := (.conflictDup 3 7 7 10)
theorem t230560_ok : checkTreeNode 11 72 20 [1,6,10,12,2,9,4,19,5,3] [18] [] t230560 = true := by
  decide +kernel
def t230559 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230559_ok : checkTreeNode 11 72 20 [1,6,10,12,2,9,4,0,5,3] [19,18] [] t230559 = true := by
  decide +kernel
def t230370 : CertTree := (.conflictDup 3 6 7 9)
theorem t230370_ok : checkTreeNode 11 72 19 [1,6,10,12,2,9,4,18,5,3] [] [] t230370 = true := by
  decide +kernel
def t230369 : CertTree := (.branch false t230559 [(7,t230560)])
theorem t230369_ok : checkTreeNode 11 72 19 [1,6,10,12,2,9,4,0,5,3] [18] [] t230369 = true := by
  dsimp only [t230369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230559_ok,t230560_ok]
  decide +kernel
def t229908 : CertTree := (.branch false t230369 [(7,t230370)])
theorem t229908_ok : checkTreeNode 11 72 18 [1,6,10,12,2,9,4,0,5,3] [] [] t229908 = true := by
  dsimp only [t229908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230369_ok,t230370_ok]
  decide +kernel
def t229907 : CertTree := (.conflictDup 3 7 7 10)
theorem t229907_ok : checkTreeNode 11 72 18 [1,6,13,9,2,10,4,17,5,3] [15] [] t229907 = true := by
  decide +kernel
def t229906 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229906_ok : checkTreeNode 11 72 18 [1,6,13,9,2,10,4,0,5,3] [17,15] [] t229906 = true := by
  decide +kernel
def t228662 : CertTree := (.conflictDup 1 3 7 10)
theorem t228662_ok : checkTreeNode 11 72 17 [1,6,16,10,2,9,4,14,5,3] [] [] t228662 = true := by
  decide +kernel
def t228661 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t228661_ok : checkTreeNode 11 72 17 [1,6,0,10,2,9,4,14,5,3] [16] [] t228661 = true := by
  decide +kernel
def t228660 : CertTree := (.advance 0 3 t229908)
theorem t228660_ok : checkTreeNode 11 72 17 [1,6,10,12,2,9,4,0,5,3] [] [] t228660 = true := by
  dsimp only [t228660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229908_ok]
  decide +kernel
def t228659 : CertTree := (.branch false t229906 [(7,t229907)])
theorem t228659_ok : checkTreeNode 11 72 17 [1,6,13,9,2,10,4,0,5,3] [15] [] t228659 = true := by
  dsimp only [t228659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229906_ok,t229907_ok]
  decide +kernel
def t226156 : CertTree := (.branch false t228661 [(2,t228662)])
theorem t226156_ok : checkTreeNode 11 72 16 [1,6,0,10,2,9,4,14,5,3] [] [] t226156 = true := by
  dsimp only [t226156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228661_ok,t228662_ok]
  decide +kernel
def t226155 : CertTree := (.advance 1 3 t228660)
theorem t226155_ok : checkTreeNode 11 72 16 [1,6,10,12,2,9,4,0,5,3] [] [] t226155 = true := by
  dsimp only [t226155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228660_ok]
  decide +kernel
def t226154 : CertTree := (.conflictDup 0 3 7 9)
theorem t226154_ok : checkTreeNode 11 72 16 [1,6,13,9,2,10,4,15,5,3] [] [] t226154 = true := by
  decide +kernel
def t226153 : CertTree := (.advance 4 7 t228659)
theorem t226153_ok : checkTreeNode 11 72 16 [1,6,13,9,2,10,4,0,5,3] [15] [] t226153 = true := by
  dsimp only [t226153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228659_ok]
  decide +kernel
def t221054 : CertTree := (.advance 4 7 t226156)
theorem t221054_ok : checkTreeNode 11 72 15 [1,6,0,10,2,9,4,14,5,3] [] [] t221054 = true := by
  dsimp only [t221054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226156_ok]
  decide +kernel
def t221053 : CertTree := (.conflictDup 0 3 3 6)
theorem t221053_ok : checkTreeNode 11 72 15 [1,6,14,10,2,9,4,0,5,3] [] [] t221053 = true := by
  decide +kernel
def t221052 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t221052_ok : checkTreeNode 11 72 15 [1,6,0,10,2,9,4,0,5,3] [14] [] t221052 = true := by
  decide +kernel
def t221051 : CertTree := (.advance 4 7 t226155)
theorem t221051_ok : checkTreeNode 11 72 15 [1,6,10,12,2,9,4,0,5,3] [] [] t221051 = true := by
  dsimp only [t221051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226155_ok]
  decide +kernel
def t221050 : CertTree := (.branch false t226153 [(7,t226154)])
theorem t221050_ok : checkTreeNode 11 72 15 [1,6,13,9,2,10,4,0,5,3] [] [] t221050 = true := by
  dsimp only [t221050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226153_ok,t226154_ok]
  decide +kernel
def t221049 : CertTree := (.conflictDup 4 6 7 10)
theorem t221049_ok : checkTreeNode 11 72 15 [1,6,0,10,2,14,4,5,8,3] [] [] t221049 = true := by
  decide +kernel
def t221048 : CertTree := (.conflictDup 1 3 6 10)
theorem t221048_ok : checkTreeNode 11 72 15 [1,6,14,10,2,0,4,5,8,3] [] [] t221048 = true := by
  decide +kernel
def t221047 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t221047_ok : checkTreeNode 11 72 15 [1,6,0,10,2,0,4,5,8,3] [14] [] t221047 = true := by
  decide +kernel
def t209320 : CertTree := (.branch false t221052 [(2,t221053),(7,t221054)])
theorem t209320_ok : checkTreeNode 11 72 14 [1,6,0,10,2,9,4,0,5,3] [] [] t209320 = true := by
  dsimp only [t209320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221052_ok,t221053_ok,t221054_ok]
  decide +kernel
def t209319 : CertTree := (.advance 3 5 t221051)
theorem t209319_ok : checkTreeNode 11 72 14 [1,6,10,12,2,9,4,0,5,3] [] [] t209319 = true := by
  dsimp only [t209319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221051_ok]
  decide +kernel
def t209318 : CertTree := (.conflictDup 3 6 7 10)
theorem t209318_ok : checkTreeNode 11 72 14 [1,6,0,9,2,10,4,13,5,3] [] [] t209318 = true := by
  decide +kernel
def t209317 : CertTree := (.advance 5 7 t221050)
theorem t209317_ok : checkTreeNode 11 72 14 [1,6,13,9,2,10,4,0,5,3] [] [] t209317 = true := by
  dsimp only [t209317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221050_ok]
  decide +kernel
def t209316 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t209316_ok : checkTreeNode 11 72 14 [1,6,0,9,2,10,4,0,5,3] [13] [] t209316 = true := by
  decide +kernel
def t209315 : CertTree := (.branch false t221047 [(2,t221048),(5,t221049)])
theorem t209315_ok : checkTreeNode 11 72 14 [1,6,0,10,2,0,4,5,8,3] [] [] t209315 = true := by
  dsimp only [t209315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221047_ok,t221048_ok,t221049_ok]
  decide +kernel
def t209314 : CertTree := (.conflictDup 5 7 7 10)
theorem t209314_ok : checkTreeNode 11 72 14 [1,10,0,5,2,13,4,8,6,3] [] [] t209314 = true := by
  decide +kernel
def t209313 : CertTree := (.conflictDup 2 4 6 9)
theorem t209313_ok : checkTreeNode 11 72 14 [1,10,13,5,2,0,4,8,6,3] [] [] t209313 = true := by
  decide +kernel
def t209312 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t209312_ok : checkTreeNode 11 72 14 [1,10,0,5,2,0,4,8,6,3] [13] [] t209312 = true := by
  decide +kernel
def t186862 : CertTree := (.advance 5 7 t209320)
theorem t186862_ok : checkTreeNode 11 72 13 [1,6,0,10,2,9,4,0,5,3] [] [] t186862 = true := by
  dsimp only [t186862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209320_ok]
  decide +kernel
def t186861 : CertTree := (.conflictDup 0 3 7 9)
theorem t186861_ok : checkTreeNode 11 72 13 [1,6,10,0,2,9,4,12,5,3] [] [] t186861 = true := by
  decide +kernel
def t186860 : CertTree := (.advance 5 7 t209319)
theorem t186860_ok : checkTreeNode 11 72 13 [1,6,10,12,2,9,4,0,5,3] [] [] t186860 = true := by
  dsimp only [t186860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209319_ok]
  decide +kernel
def t186859 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t186859_ok : checkTreeNode 11 72 13 [1,6,10,0,2,9,4,0,5,3] [12] [] t186859 = true := by
  decide +kernel
def t186858 : CertTree := (.conflictDup 4 7 7 10)
theorem t186858_ok : checkTreeNode 11 72 13 [1,6,0,9,2,12,4,10,5,3] [] [] t186858 = true := by
  decide +kernel
def t186857 : CertTree := (.conflictDup 1 3 7 10)
theorem t186857_ok : checkTreeNode 11 72 13 [1,6,12,9,2,0,4,10,5,3] [] [] t186857 = true := by
  decide +kernel
def t186856 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t186856_ok : checkTreeNode 11 72 13 [1,6,0,9,2,0,4,10,5,3] [12] [] t186856 = true := by
  decide +kernel
def t186855 : CertTree := (.branch false t209316 [(2,t209317),(7,t209318)])
theorem t186855_ok : checkTreeNode 11 72 13 [1,6,0,9,2,10,4,0,5,3] [] [] t186855 = true := by
  dsimp only [t186855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209316_ok,t209317_ok,t209318_ok]
  decide +kernel
def t186854 : CertTree := (.conflictDup 0 3 7 9)
theorem t186854_ok : checkTreeNode 11 72 13 [1,6,10,9,2,0,4,12,5,3] [] [] t186854 = true := by
  decide +kernel
def t186853 : CertTree := (.conflictDup 1 3 5 7)
theorem t186853_ok : checkTreeNode 11 72 13 [1,6,10,9,2,12,4,0,5,3] [] [] t186853 = true := by
  decide +kernel
def t186852 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186852_ok : checkTreeNode 11 72 13 [1,6,10,9,2,0,4,0,5,3] [12] [] t186852 = true := by
  decide +kernel
def t186851 : CertTree := (.advance 7 9 t209315)
theorem t186851_ok : checkTreeNode 11 72 13 [1,6,0,10,2,0,4,5,8,3] [] [] t186851 = true := by
  dsimp only [t186851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209315_ok]
  decide +kernel
def t186850 : CertTree := (.conflictDup 4 6 8 10)
theorem t186850_ok : checkTreeNode 11 72 13 [1,6,0,8,2,12,4,5,11,3] [] [] t186850 = true := by
  decide +kernel
def t186849 : CertTree := (.conflictDup 0 3 7 10)
theorem t186849_ok : checkTreeNode 11 72 13 [1,6,12,8,2,0,4,5,11,3] [] [] t186849 = true := by
  decide +kernel
def t186848 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186848_ok : checkTreeNode 11 72 13 [1,6,0,8,2,0,4,5,11,3] [12] [] t186848 = true := by
  decide +kernel
def t186847 : CertTree := (.conflictDup 5 7 8 10)
theorem t186847_ok : checkTreeNode 11 72 13 [1,6,0,8,2,11,4,5,12,3] [] [] t186847 = true := by
  decide +kernel
def t186846 : CertTree := (.conflictDup 2 4 5 8)
theorem t186846_ok : checkTreeNode 11 72 13 [1,6,12,8,2,11,4,5,0,3] [] [] t186846 = true := by
  decide +kernel
def t186845 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186845_ok : checkTreeNode 11 72 13 [1,6,0,8,2,11,4,5,0,3] [12] [] t186845 = true := by
  decide +kernel
def t186844 : CertTree := (.conflictDup 1 3 7 9)
theorem t186844_ok : checkTreeNode 11 72 13 [1,6,11,8,2,0,4,5,12,3] [] [] t186844 = true := by
  decide +kernel
def t186843 : CertTree := (.conflictDup 2 5 5 8)
theorem t186843_ok : checkTreeNode 11 72 13 [1,6,11,8,2,12,4,5,0,3] [] [] t186843 = true := by
  decide +kernel
def t186842 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t186842_ok : checkTreeNode 11 72 13 [1,6,11,8,2,0,4,5,0,3] [12] [] t186842 = true := by
  decide +kernel
def t186841 : CertTree := (.branch false t209312 [(2,t209313),(5,t209314)])
theorem t186841_ok : checkTreeNode 11 72 13 [1,10,0,5,2,0,4,8,6,3] [] [] t186841 = true := by
  dsimp only [t186841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209312_ok,t209313_ok,t209314_ok]
  decide +kernel
def t186840 : CertTree := (.conflictDup 4 6 8 10)
theorem t186840_ok : checkTreeNode 11 72 13 [1,8,0,5,2,12,4,6,11,3] [] [] t186840 = true := by
  decide +kernel
def t186839 : CertTree := (.conflictDup 1 3 7 10)
theorem t186839_ok : checkTreeNode 11 72 13 [1,8,12,5,2,0,4,6,11,3] [] [] t186839 = true := by
  decide +kernel
def t186838 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186838_ok : checkTreeNode 11 72 13 [1,8,0,5,2,0,4,6,11,3] [12] [] t186838 = true := by
  decide +kernel
def t155675 : CertTree := (.conflictDup 4 7 7 10)
theorem t155675_ok : checkTreeNode 11 72 12 [1,6,0,10,2,11,4,9,5,3] [] [] t155675 = true := by
  decide +kernel
def t155674 : CertTree := (.conflictDup 1 3 7 10)
theorem t155674_ok : checkTreeNode 11 72 12 [1,6,11,10,2,0,4,9,5,3] [] [] t155674 = true := by
  decide +kernel
def t155673 : CertTree := (.dual 9 [(1,p 0x3c731431882c318818c2),(1,p 0xf1cc51618c4)] [])
theorem t155673_ok : checkTreeNode 11 72 12 [1,6,0,10,2,0,4,9,5,3] [11] [] t155673 = true := by
  decide +kernel
def t155672 : CertTree := (.advance 3 5 t186862)
theorem t155672_ok : checkTreeNode 11 72 12 [1,6,0,10,2,9,4,0,5,3] [] [] t155672 = true := by
  dsimp only [t155672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186862_ok]
  decide +kernel
def t155671 : CertTree := (.branch false t186859 [(3,t186860),(7,t186861)])
theorem t155671_ok : checkTreeNode 11 72 12 [1,6,10,0,2,9,4,0,5,3] [] [] t155671 = true := by
  dsimp only [t155671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186859_ok,t186860_ok,t186861_ok]
  decide +kernel
def t155670 : CertTree := (.branch false t186856 [(2,t186857),(5,t186858)])
theorem t155670_ok : checkTreeNode 11 72 12 [1,6,0,9,2,0,4,10,5,3] [] [] t155670 = true := by
  dsimp only [t155670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186856_ok,t186857_ok,t186858_ok]
  decide +kernel
def t155669 : CertTree := (.advance 4 6 t186855)
theorem t155669_ok : checkTreeNode 11 72 12 [1,6,0,9,2,10,4,0,5,3] [] [] t155669 = true := by
  dsimp only [t155669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186855_ok]
  decide +kernel
def t155668 : CertTree := (.branch false t186852 [(5,t186853),(7,t186854)])
theorem t155668_ok : checkTreeNode 11 72 12 [1,6,10,9,2,0,4,0,5,3] [] [] t155668 = true := by
  dsimp only [t155668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186852_ok,t186853_ok,t186854_ok]
  decide +kernel
def t155667 : CertTree := (.conflictDup 2 4 7 10)
theorem t155667_ok : checkTreeNode 11 72 12 [1,6,9,10,2,0,4,11,5,3] [] [] t155667 = true := by
  decide +kernel
def t155666 : CertTree := (.conflictDup 1 3 5 7)
theorem t155666_ok : checkTreeNode 11 72 12 [1,6,9,10,2,11,4,0,5,3] [] [] t155666 = true := by
  decide +kernel
def t155665 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t155665_ok : checkTreeNode 11 72 12 [1,6,9,10,2,0,4,0,5,3] [11] [] t155665 = true := by
  decide +kernel
def t155664 : CertTree := (.conflictDup 0 3 7 9)
theorem t155664_ok : checkTreeNode 11 72 12 [1,6,9,0,2,0,4,11,5,3] [10] [] t155664 = true := by
  decide +kernel
def t155663 : CertTree := (.conflictDup 1 3 5 7)
theorem t155663_ok : checkTreeNode 11 72 12 [1,6,9,0,2,11,4,0,5,3] [10] [] t155663 = true := by
  decide +kernel
def t155662 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t155662_ok : checkTreeNode 11 72 12 [1,6,9,11,2,0,4,0,5,3] [10] [] t155662 = true := by
  decide +kernel
def t155661 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t155661_ok : checkTreeNode 11 72 12 [1,6,9,0,2,0,4,0,5,3] [11,10] [] t155661 = true := by
  decide +kernel
def t155660 : CertTree := (.conflictDup 1 3 7 9)
theorem t155660_ok : checkTreeNode 11 72 12 [1,6,10,0,2,0,4,11,5,3] [9] [] t155660 = true := by
  decide +kernel
def t155659 : CertTree := (.conflictDup 0 3 4 7)
theorem t155659_ok : checkTreeNode 11 72 12 [1,6,10,0,2,11,4,0,5,3] [9] [] t155659 = true := by
  decide +kernel
def t155658 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t155658_ok : checkTreeNode 11 72 12 [1,6,10,11,2,0,4,0,5,3] [9] [] t155658 = true := by
  decide +kernel
def t155657 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t155657_ok : checkTreeNode 11 72 12 [1,6,10,0,2,0,4,0,5,3] [11,9] [] t155657 = true := by
  decide +kernel
def t155656 : CertTree := (.conflictDup 5 7 7 10)
theorem t155656_ok : checkTreeNode 11 72 12 [1,0,0,6,2,11,4,5,7,3] [] [] t155656 = true := by
  decide +kernel
def t155655 : CertTree := (.conflictDup 2 5 6 10)
theorem t155655_ok : checkTreeNode 11 72 12 [1,0,11,6,2,0,4,5,7,3] [] [] t155655 = true := by
  decide +kernel
def t155654 : CertTree := (.conflictDup 0 2 7 9)
theorem t155654_ok : checkTreeNode 11 72 12 [1,11,0,6,2,0,4,5,7,3] [] [] t155654 = true := by
  decide +kernel
def t155653 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t155653_ok : checkTreeNode 11 72 12 [1,0,0,6,2,0,4,5,7,3] [11] [] t155653 = true := by
  decide +kernel
def t155652 : CertTree := (.advance 3 5 t186851)
theorem t155652_ok : checkTreeNode 11 72 12 [1,6,0,10,2,0,4,5,8,3] [] [] t155652 = true := by
  dsimp only [t155652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186851_ok]
  decide +kernel
def t155651 : CertTree := (.branch false t186848 [(2,t186849),(5,t186850)])
theorem t155651_ok : checkTreeNode 11 72 12 [1,6,0,8,2,0,4,5,11,3] [] [] t155651 = true := by
  dsimp only [t155651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186848_ok,t186849_ok,t186850_ok]
  decide +kernel
def t155650 : CertTree := (.branch false t186845 [(2,t186846),(8,t186847)])
theorem t155650_ok : checkTreeNode 11 72 12 [1,6,0,8,2,11,4,5,0,3] [] [] t155650 = true := by
  dsimp only [t155650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186845_ok,t186846_ok,t186847_ok]
  decide +kernel
def t155649 : CertTree := (.branch false t186842 [(5,t186843),(8,t186844)])
theorem t155649_ok : checkTreeNode 11 72 12 [1,6,11,8,2,0,4,5,0,3] [] [] t155649 = true := by
  dsimp only [t155649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186842_ok,t186843_ok,t186844_ok]
  decide +kernel
def t155648 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t155648_ok : checkTreeNode 11 72 12 [1,6,0,8,2,0,4,5,0,3] [11] [] t155648 = true := by
  decide +kernel
def t155647 : CertTree := (.conflictDup 1 3 8 10)
theorem t155647_ok : checkTreeNode 11 72 12 [1,6,8,10,2,0,4,5,11,3] [] [] t155647 = true := by
  decide +kernel
def t155646 : CertTree := (.conflictDup 2 5 5 8)
theorem t155646_ok : checkTreeNode 11 72 12 [1,6,8,10,2,11,4,5,0,3] [] [] t155646 = true := by
  decide +kernel
def t155645 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t155645_ok : checkTreeNode 11 72 12 [1,6,8,10,2,0,4,5,0,3] [11] [] t155645 = true := by
  decide +kernel
def t155644 : CertTree := (.advance 6 8 t186841)
theorem t155644_ok : checkTreeNode 11 72 12 [1,10,0,5,2,0,4,8,6,3] [] [] t155644 = true := by
  dsimp only [t155644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186841_ok]
  decide +kernel
def t155643 : CertTree := (.conflictDup 2 5 5 7)
theorem t155643_ok : checkTreeNode 11 72 12 [1,0,8,5,2,11,4,10,6,3] [] [] t155643 = true := by
  decide +kernel
def t155642 : CertTree := (.conflictDup 1 3 7 10)
theorem t155642_ok : checkTreeNode 11 72 12 [1,11,8,5,2,0,4,10,6,3] [] [] t155642 = true := by
  decide +kernel
def t155641 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t155641_ok : checkTreeNode 11 72 12 [1,0,8,5,2,0,4,10,6,3] [11] [] t155641 = true := by
  decide +kernel
def t155640 : CertTree := (.branch false t186838 [(2,t186839),(5,t186840)])
theorem t155640_ok : checkTreeNode 11 72 12 [1,8,0,5,2,0,4,6,11,3] [] [] t155640 = true := by
  dsimp only [t155640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186838_ok,t186839_ok,t186840_ok]
  decide +kernel
def t155639 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t155639_ok : checkTreeNode 11 72 12 [1,8,0,5,2,11,4,6,0,3] [] [] t155639 = true := by
  decide +kernel
def t155638 : CertTree := (.dual 8 [(1,p 0x54a4a0524e4483143988)] [])
theorem t155638_ok : checkTreeNode 11 72 12 [1,8,11,5,2,0,4,6,0,3] [] [] t155638 = true := by
  decide +kernel
def t155637 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t155637_ok : checkTreeNode 11 72 12 [1,8,0,5,2,0,4,6,0,3] [11] [] t155637 = true := by
  decide +kernel
def t118246 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t118246_ok : checkTreeNode 11 72 11 [1,0,6,0,2,7,4,10,5,3] [] [] t118246 = true := by
  decide +kernel
def t118245 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a21041a3082),(1154,p 0xa1082)] [])
theorem t118245_ok : checkTreeNode 11 72 11 [1,0,6,10,2,7,4,0,5,3] [] [] t118245 = true := by
  decide +kernel
def t118244 : CertTree := (.conflictDup 0 2 5 7)
theorem t118244_ok : checkTreeNode 11 72 11 [1,10,6,0,2,7,4,0,5,3] [] [] t118244 = true := by
  decide +kernel
def t118243 : CertTree := (.dual 9997 [(625,p 0x2a520e290614828f1c831a2882),(208,p 0x2a520e290614828f1883161882)] [])
theorem t118243_ok : checkTreeNode 11 72 11 [1,0,6,0,2,7,4,0,5,3] [10] [] t118243 = true := by
  decide +kernel
def t118242 : CertTree := (.conflictDup 2 5 7 9)
theorem t118242_ok : checkTreeNode 11 72 11 [1,0,6,7,2,0,4,10,5,3] [] [] t118242 = true := by
  decide +kernel
def t118241 : CertTree := (.dual 8 [(1,p 0x54a41c420c2105162882)] [])
theorem t118241_ok : checkTreeNode 11 72 11 [1,0,6,7,2,10,4,0,5,3] [] [] t118241 = true := by
  decide +kernel
def t118240 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t118240_ok : checkTreeNode 11 72 11 [1,10,6,7,2,0,4,0,5,3] [] [] t118240 = true := by
  decide +kernel
def t118239 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t118239_ok : checkTreeNode 11 72 11 [1,0,6,7,2,0,4,0,5,3] [10] [] t118239 = true := by
  decide +kernel
def t118238 : CertTree := (.conflictDup 5 7 7 9)
theorem t118238_ok : checkTreeNode 11 72 11 [1,6,0,0,2,10,4,9,5,3] [] [] t118238 = true := by
  decide +kernel
def t118237 : CertTree := (.branch false t155673 [(2,t155674),(5,t155675)])
theorem t118237_ok : checkTreeNode 11 72 11 [1,6,0,10,2,0,4,9,5,3] [] [] t118237 = true := by
  dsimp only [t118237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155673_ok,t155674_ok,t155675_ok]
  decide +kernel
def t118236 : CertTree := (.conflictDup 0 3 7 10)
theorem t118236_ok : checkTreeNode 11 72 11 [1,6,10,0,2,0,4,9,5,3] [] [] t118236 = true := by
  decide +kernel
def t118235 : CertTree := (.dual 10001 [(1429,p 0x78e628d2c318818c2),(1428,p 0x34631458e18c4)] [])
theorem t118235_ok : checkTreeNode 11 72 11 [1,6,0,0,2,0,4,9,5,3] [10] [] t118235 = true := by
  decide +kernel
def t118234 : CertTree := (.conflictDup 4 7 7 9)
theorem t118234_ok : checkTreeNode 11 72 11 [1,6,0,0,2,9,4,10,5,3] [] [] t118234 = true := by
  decide +kernel
def t118233 : CertTree := (.advance 4 6 t155672)
theorem t118233_ok : checkTreeNode 11 72 11 [1,6,0,10,2,9,4,0,5,3] [] [] t118233 = true := by
  dsimp only [t118233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155672_ok]
  decide +kernel
def t118232 : CertTree := (.advance 4 6 t155671)
theorem t118232_ok : checkTreeNode 11 72 11 [1,6,10,0,2,9,4,0,5,3] [] [] t118232 = true := by
  dsimp only [t118232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155671_ok]
  decide +kernel
def t118231 : CertTree := (.dual 4 [(1,p 0x14840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t118231_ok : checkTreeNode 11 72 11 [1,6,0,0,2,9,4,0,5,3] [10] [] t118231 = true := by
  decide +kernel
def t118230 : CertTree := (.advance 3 5 t155670)
theorem t118230_ok : checkTreeNode 11 72 11 [1,6,0,9,2,0,4,10,5,3] [] [] t118230 = true := by
  dsimp only [t118230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155670_ok]
  decide +kernel
def t118229 : CertTree := (.advance 3 5 t155669)
theorem t118229_ok : checkTreeNode 11 72 11 [1,6,0,9,2,10,4,0,5,3] [] [] t118229 = true := by
  dsimp only [t118229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155669_ok]
  decide +kernel
def t118228 : CertTree := (.advance 3 5 t155668)
theorem t118228_ok : checkTreeNode 11 72 11 [1,6,10,9,2,0,4,0,5,3] [] [] t118228 = true := by
  dsimp only [t118228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155668_ok]
  decide +kernel
def t118227 : CertTree := (.dual 9 [(1,p 0x2a520e4c831439882c518828c2)] [])
theorem t118227_ok : checkTreeNode 11 72 11 [1,6,0,9,2,0,4,0,5,3] [10] [] t118227 = true := by
  decide +kernel
def t118226 : CertTree := (.conflictDup 1 3 7 9)
theorem t118226_ok : checkTreeNode 11 72 11 [1,6,9,0,2,0,4,10,5,3] [] [] t118226 = true := by
  decide +kernel
def t118225 : CertTree := (.conflictDup 0 3 4 7)
theorem t118225_ok : checkTreeNode 11 72 11 [1,6,9,0,2,10,4,0,5,3] [] [] t118225 = true := by
  decide +kernel
def t118224 : CertTree := (.branch false t155665 [(5,t155666),(7,t155667)])
theorem t118224_ok : checkTreeNode 11 72 11 [1,6,9,10,2,0,4,0,5,3] [] [] t118224 = true := by
  dsimp only [t118224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155665_ok,t155666_ok,t155667_ok]
  decide +kernel
def t118223 : CertTree := (.branch false t155661 [(3,t155662),(5,t155663),(7,t155664)])
theorem t118223_ok : checkTreeNode 11 72 11 [1,6,9,0,2,0,4,0,5,3] [10] [] t118223 = true := by
  dsimp only [t118223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155661_ok,t155662_ok,t155663_ok,t155664_ok]
  decide +kernel
def t118222 : CertTree := (.dual 10001 [(1429,p 0x78e628d2c318818c2),(1428,p 0x34631458e18c4)] [])
theorem t118222_ok : checkTreeNode 11 72 11 [1,6,0,0,2,0,4,10,5,3] [9] [] t118222 = true := by
  decide +kernel
def t118221 : CertTree := (.dual 10001 [(1667,p 0x54841c58e18c4),(3333,p 0x842058e18c4)] [])
theorem t118221_ok : checkTreeNode 11 72 11 [1,6,0,0,2,10,4,0,5,3] [9] [] t118221 = true := by
  decide +kernel
def t118220 : CertTree := (.dual 9 [(1,p 0x2a520e4c831439882c518828c2)] [])
theorem t118220_ok : checkTreeNode 11 72 11 [1,6,0,10,2,0,4,0,5,3] [9] [] t118220 = true := by
  decide +kernel
def t118219 : CertTree := (.branch false t155657 [(3,t155658),(5,t155659),(7,t155660)])
theorem t118219_ok : checkTreeNode 11 72 11 [1,6,10,0,2,0,4,0,5,3] [9] [] t118219 = true := by
  dsimp only [t118219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155657_ok,t155658_ok,t155659_ok,t155660_ok]
  decide +kernel
def t118218 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t118218_ok : checkTreeNode 11 72 11 [1,6,0,0,2,0,4,0,5,3] [10,9] [] t118218 = true := by
  decide +kernel
def t118217 : CertTree := (.branch false t155653 [(1,t155654),(2,t155655),(5,t155656)])
theorem t118217_ok : checkTreeNode 11 72 11 [1,0,0,6,2,0,4,5,7,3] [] [] t118217 = true := by
  dsimp only [t118217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155653_ok,t155654_ok,t155655_ok,t155656_ok]
  decide +kernel
def t118216 : CertTree := (.conflictDup 1 3 8 10)
theorem t118216_ok : checkTreeNode 11 72 11 [1,7,6,0,2,0,4,5,10,3] [] [] t118216 = true := by
  decide +kernel
def t118215 : CertTree := (.conflictDup 0 3 5 7)
theorem t118215_ok : checkTreeNode 11 72 11 [1,7,6,0,2,10,4,5,0,3] [] [] t118215 = true := by
  decide +kernel
def t118214 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t118214_ok : checkTreeNode 11 72 11 [1,7,6,10,2,0,4,5,0,3] [] [] t118214 = true := by
  decide +kernel
def t118213 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t118213_ok : checkTreeNode 11 72 11 [1,7,6,0,2,0,4,5,0,3] [10] [] t118213 = true := by
  decide +kernel
def t118212 : CertTree := (.conflictDup 4 7 7 10)
theorem t118212_ok : checkTreeNode 11 72 11 [1,6,0,0,2,10,4,5,8,3] [] [] t118212 = true := by
  decide +kernel
def t118211 : CertTree := (.advance 8 10 t155652)
theorem t118211_ok : checkTreeNode 11 72 11 [1,6,0,10,2,0,4,5,8,3] [] [] t118211 = true := by
  dsimp only [t118211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155652_ok]
  decide +kernel
def t118210 : CertTree := (.conflictDup 1 3 7 10)
theorem t118210_ok : checkTreeNode 11 72 11 [1,6,10,0,2,0,4,5,8,3] [] [] t118210 = true := by
  decide +kernel
def t118209 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t118209_ok : checkTreeNode 11 72 11 [1,6,0,0,2,0,4,5,8,3] [10] [] t118209 = true := by
  decide +kernel
def t118208 : CertTree := (.branch false t155648 [(2,t155649),(5,t155650),(8,t155651)])
theorem t118208_ok : checkTreeNode 11 72 11 [1,6,0,8,2,0,4,5,0,3] [] [] t118208 = true := by
  dsimp only [t118208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155648_ok,t155649_ok,t155650_ok,t155651_ok]
  decide +kernel
def t118207 : CertTree := (.conflictDup 0 3 7 9)
theorem t118207_ok : checkTreeNode 11 72 11 [1,6,8,0,2,0,4,5,10,3] [] [] t118207 = true := by
  decide +kernel
def t118206 : CertTree := (.conflictDup 1 3 5 7)
theorem t118206_ok : checkTreeNode 11 72 11 [1,6,8,0,2,10,4,5,0,3] [] [] t118206 = true := by
  decide +kernel
def t118205 : CertTree := (.branch false t155645 [(5,t155646),(8,t155647)])
theorem t118205_ok : checkTreeNode 11 72 11 [1,6,8,10,2,0,4,5,0,3] [] [] t118205 = true := by
  dsimp only [t118205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155645_ok,t155646_ok,t155647_ok]
  decide +kernel
def t118204 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t118204_ok : checkTreeNode 11 72 11 [1,6,8,0,2,0,4,5,0,3] [10] [] t118204 = true := by
  decide +kernel
def t118203 : CertTree := (.conflictDup 3 6 7 10)
theorem t118203_ok : checkTreeNode 11 72 11 [1,0,0,5,2,10,4,8,6,3] [] [] t118203 = true := by
  decide +kernel
def t118202 : CertTree := (.conflictDup 2 5 7 10)
theorem t118202_ok : checkTreeNode 11 72 11 [1,0,10,5,2,0,4,8,6,3] [] [] t118202 = true := by
  decide +kernel
def t118201 : CertTree := (.advance 0 2 t155644)
theorem t118201_ok : checkTreeNode 11 72 11 [1,10,0,5,2,0,4,8,6,3] [] [] t118201 = true := by
  dsimp only [t118201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155644_ok]
  decide +kernel
def t118200 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t118200_ok : checkTreeNode 11 72 11 [1,0,0,5,2,0,4,8,6,3] [10] [] t118200 = true := by
  decide +kernel
def t118199 : CertTree := (.branch false t155641 [(1,t155642),(5,t155643)])
theorem t118199_ok : checkTreeNode 11 72 11 [1,0,8,5,2,0,4,10,6,3] [] [] t118199 = true := by
  dsimp only [t118199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155641_ok,t155642_ok,t155643_ok]
  decide +kernel
def t118198 : CertTree := (.dual 16 [(1,p 0xa94838a418520a21041a3082),(3,p 0x21080a1082)] [])
theorem t118198_ok : checkTreeNode 11 72 11 [1,0,8,5,2,10,4,0,6,3] [] [] t118198 = true := by
  decide +kernel
def t118197 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t118197_ok : checkTreeNode 11 72 11 [1,10,8,5,2,0,4,0,6,3] [] [] t118197 = true := by
  decide +kernel
def t118196 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t118196_ok : checkTreeNode 11 72 11 [1,0,8,5,2,0,4,0,6,3] [10] [] t118196 = true := by
  decide +kernel
def t118195 : CertTree := (.branch false t155637 [(2,t155638),(5,t155639),(8,t155640)])
theorem t118195_ok : checkTreeNode 11 72 11 [1,8,0,5,2,0,4,6,0,3] [] [] t118195 = true := by
  dsimp only [t118195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155637_ok,t155638_ok,t155639_ok,t155640_ok]
  decide +kernel
def t79699 : CertTree := (.branch false t118243 [(1,t118244),(3,t118245),(7,t118246)])
theorem t79699_ok : checkTreeNode 11 72 10 [1,0,6,0,2,7,4,0,5,3] [] [] t79699 = true := by
  dsimp only [t79699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118243_ok,t118244_ok,t118245_ok,t118246_ok]
  decide +kernel
def t79698 : CertTree := (.branch false t118239 [(1,t118240),(5,t118241),(7,t118242)])
theorem t79698_ok : checkTreeNode 11 72 10 [1,0,6,7,2,0,4,0,5,3] [] [] t79698 = true := by
  dsimp only [t79698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118239_ok,t118240_ok,t118241_ok,t118242_ok]
  decide +kernel
def t79697 : CertTree := (.branch false t118235 [(2,t118236),(3,t118237),(5,t118238)])
theorem t79697_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,4,9,5,3] [] [] t79697 = true := by
  dsimp only [t79697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118235_ok,t118236_ok,t118237_ok,t118238_ok]
  decide +kernel
def t79696 : CertTree := (.branch false t118231 [(2,t118232),(3,t118233),(7,t118234)])
theorem t79696_ok : checkTreeNode 11 72 10 [1,6,0,0,2,9,4,0,5,3] [] [] t79696 = true := by
  dsimp only [t79696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118231_ok,t118232_ok,t118233_ok,t118234_ok]
  decide +kernel
def t79695 : CertTree := (.branch false t118227 [(2,t118228),(5,t118229),(7,t118230)])
theorem t79695_ok : checkTreeNode 11 72 10 [1,6,0,9,2,0,4,0,5,3] [] [] t79695 = true := by
  dsimp only [t79695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118227_ok,t118228_ok,t118229_ok,t118230_ok]
  decide +kernel
def t79694 : CertTree := (.branch false t118223 [(3,t118224),(5,t118225),(7,t118226)])
theorem t79694_ok : checkTreeNode 11 72 10 [1,6,9,0,2,0,4,0,5,3] [] [] t79694 = true := by
  dsimp only [t79694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118223_ok,t118224_ok,t118225_ok,t118226_ok]
  decide +kernel
def t79693 : CertTree := (.branch false t118218 [(2,t118219),(3,t118220),(5,t118221),(7,t118222)])
theorem t79693_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,4,0,5,3] [9] [] t79693 = true := by
  dsimp only [t79693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118218_ok,t118219_ok,t118220_ok,t118221_ok,t118222_ok]
  decide +kernel
def t79692 : CertTree := (.advance 8 10 t118217)
theorem t79692_ok : checkTreeNode 11 72 10 [1,0,0,6,2,0,4,5,7,3] [] [] t79692 = true := by
  dsimp only [t79692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118217_ok]
  decide +kernel
def t79691 : CertTree := (.branch false t118213 [(3,t118214),(5,t118215),(8,t118216)])
theorem t79691_ok : checkTreeNode 11 72 10 [1,7,6,0,2,0,4,5,0,3] [] [] t79691 = true := by
  dsimp only [t79691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118213_ok,t118214_ok,t118215_ok,t118216_ok]
  decide +kernel
def t79690 : CertTree := (.branch false t118209 [(2,t118210),(3,t118211),(5,t118212)])
theorem t79690_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,4,5,8,3] [] [] t79690 = true := by
  dsimp only [t79690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118209_ok,t118210_ok,t118211_ok,t118212_ok]
  decide +kernel
def t79689 : CertTree := (.advance 3 5 t118208)
theorem t79689_ok : checkTreeNode 11 72 10 [1,6,0,8,2,0,4,5,0,3] [] [] t79689 = true := by
  dsimp only [t79689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118208_ok]
  decide +kernel
def t79688 : CertTree := (.branch false t118204 [(3,t118205),(5,t118206),(8,t118207)])
theorem t79688_ok : checkTreeNode 11 72 10 [1,6,8,0,2,0,4,5,0,3] [] [] t79688 = true := by
  dsimp only [t79688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118204_ok,t118205_ok,t118206_ok,t118207_ok]
  decide +kernel
def t79687 : CertTree := (.branch false t118200 [(1,t118201),(2,t118202),(5,t118203)])
theorem t79687_ok : checkTreeNode 11 72 10 [1,0,0,5,2,0,4,8,6,3] [] [] t79687 = true := by
  dsimp only [t79687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118200_ok,t118201_ok,t118202_ok,t118203_ok]
  decide +kernel
def t79686 : CertTree := (.branch false t118196 [(1,t118197),(5,t118198),(7,t118199)])
theorem t79686_ok : checkTreeNode 11 72 10 [1,0,8,5,2,0,4,0,6,3] [] [] t79686 = true := by
  dsimp only [t79686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118196_ok,t118197_ok,t118198_ok,t118199_ok]
  decide +kernel
def t79685 : CertTree := (.conflictDup 4 6 8 10)
theorem t79685_ok : checkTreeNode 11 72 10 [1,0,0,5,2,9,4,6,8,3] [] [] t79685 = true := by
  decide +kernel
def t79684 : CertTree := (.conflictDup 2 4 7 9)
theorem t79684_ok : checkTreeNode 11 72 10 [1,0,9,5,2,0,4,6,8,3] [] [] t79684 = true := by
  decide +kernel
def t79683 : CertTree := (.conflictDup 0 2 6 8)
theorem t79683_ok : checkTreeNode 11 72 10 [1,9,0,5,2,0,4,6,8,3] [] [] t79683 = true := by
  decide +kernel
def t79682 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t79682_ok : checkTreeNode 11 72 10 [1,0,0,5,2,0,4,6,8,3] [9] [] t79682 = true := by
  decide +kernel
def t79681 : CertTree := (.conflictDup 2 5 7 9)
theorem t79681_ok : checkTreeNode 11 72 10 [1,0,8,5,2,0,4,6,9,3] [] [] t79681 = true := by
  decide +kernel
def t79680 : CertTree := (.conflictDup 2 4 5 7)
theorem t79680_ok : checkTreeNode 11 72 10 [1,0,8,5,2,9,4,6,0,3] [] [] t79680 = true := by
  decide +kernel
def t79679 : CertTree := (.conflictDup 0 2 6 8)
theorem t79679_ok : checkTreeNode 11 72 10 [1,9,8,5,2,0,4,6,0,3] [] [] t79679 = true := by
  decide +kernel
def t79678 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t79678_ok : checkTreeNode 11 72 10 [1,0,8,5,2,0,4,6,0,3] [9] [] t79678 = true := by
  decide +kernel
def t79677 : CertTree := (.advance 6 8 t118195)
theorem t79677_ok : checkTreeNode 11 72 10 [1,8,0,5,2,0,4,6,0,3] [] [] t79677 = true := by
  dsimp only [t79677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118195_ok]
  decide +kernel
def t46192 : CertTree := (.advance 4 6 t79699)
theorem t46192_ok : checkTreeNode 11 72 9 [1,0,6,0,2,7,4,0,5,3] [] [] t46192 = true := by
  dsimp only [t46192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79699_ok]
  decide +kernel
def t46191 : CertTree := (.advance 3 5 t79698)
theorem t46191_ok : checkTreeNode 11 72 9 [1,0,6,7,2,0,4,0,5,3] [] [] t46191 = true := by
  dsimp only [t46191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79698_ok]
  decide +kernel
def t46190 : CertTree := (.branch false t79693 [(2,t79694),(3,t79695),(5,t79696),(7,t79697)])
theorem t46190_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,4,0,5,3] [] [] t46190 = true := by
  dsimp only [t46190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79693_ok,t79694_ok,t79695_ok,t79696_ok,t79697_ok]
  decide +kernel
def t46189 : CertTree := (.advance 6 8 t79692)
theorem t46189_ok : checkTreeNode 11 72 9 [1,0,0,6,2,0,4,5,7,3] [] [] t46189 = true := by
  dsimp only [t46189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79692_ok]
  decide +kernel
def t46188 : CertTree := (.advance 6 8 t79691)
theorem t46188_ok : checkTreeNode 11 72 9 [1,7,6,0,2,0,4,5,0,3] [] [] t46188 = true := by
  dsimp only [t46188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79691_ok]
  decide +kernel
def t46187 : CertTree := (.advance 6 8 t79690)
theorem t46187_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,4,5,8,3] [] [] t46187 = true := by
  dsimp only [t46187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79690_ok]
  decide +kernel
def t46186 : CertTree := (.dual 16 [(1,p 0x54a4a0524e292614929134518828c2),(2,p 0xa92940b1c318818c2)] [])
theorem t46186_ok : checkTreeNode 11 72 9 [1,6,0,0,2,8,4,5,0,3] [] [] t46186 = true := by
  decide +kernel
def t46185 : CertTree := (.advance 6 8 t79689)
theorem t46185_ok : checkTreeNode 11 72 9 [1,6,0,8,2,0,4,5,0,3] [] [] t46185 = true := by
  dsimp only [t46185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79689_ok]
  decide +kernel
def t46184 : CertTree := (.advance 6 8 t79688)
theorem t46184_ok : checkTreeNode 11 72 9 [1,6,8,0,2,0,4,5,0,3] [] [] t46184 = true := by
  dsimp only [t46184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79688_ok]
  decide +kernel
def t46183 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t46183_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,4,5,0,3] [8] [] t46183 = true := by
  decide +kernel
def t46182 : CertTree := (.conflictDup 4 7 8 10)
theorem t46182_ok : checkTreeNode 11 72 9 [1,0,6,0,2,5,4,0,8,3] [] [] t46182 = true := by
  decide +kernel
def t46181 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t46181_ok : checkTreeNode 11 72 9 [1,0,6,0,2,5,4,8,0,3] [] [] t46181 = true := by
  decide +kernel
def t46180 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t46180_ok : checkTreeNode 11 72 9 [1,0,6,8,2,5,4,0,0,3] [] [] t46180 = true := by
  decide +kernel
def t46179 : CertTree := (.conflictDup 0 2 5 7)
theorem t46179_ok : checkTreeNode 11 72 9 [1,8,6,0,2,5,4,0,0,3] [] [] t46179 = true := by
  decide +kernel
def t46178 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t46178_ok : checkTreeNode 11 72 9 [1,0,6,0,2,5,4,0,0,3] [8] [] t46178 = true := by
  decide +kernel
def t46177 : CertTree := (.advance 8 10 t79687)
theorem t46177_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,4,8,6,3] [] [] t46177 = true := by
  dsimp only [t46177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79687_ok]
  decide +kernel
def t46176 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t46176_ok : checkTreeNode 11 72 9 [1,0,0,5,2,8,4,0,6,3] [] [] t46176 = true := by
  decide +kernel
def t46175 : CertTree := (.advance 8 10 t79686)
theorem t46175_ok : checkTreeNode 11 72 9 [1,0,8,5,2,0,4,0,6,3] [] [] t46175 = true := by
  dsimp only [t46175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79686_ok]
  decide +kernel
def t46174 : CertTree := (.conflictDup 0 2 8 10)
theorem t46174_ok : checkTreeNode 11 72 9 [1,8,0,5,2,0,4,0,6,3] [] [] t46174 = true := by
  decide +kernel
def t46173 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t46173_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,4,0,6,3] [8] [] t46173 = true := by
  decide +kernel
def t46172 : CertTree := (.branch false t79682 [(1,t79683),(2,t79684),(5,t79685)])
theorem t46172_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,4,6,8,3] [] [] t46172 = true := by
  dsimp only [t46172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79682_ok,t79683_ok,t79684_ok,t79685_ok]
  decide +kernel
def t46171 : CertTree := (.conflictDup 4 6 6 8)
theorem t46171_ok : checkTreeNode 11 72 9 [1,0,0,5,2,8,4,6,0,3] [] [] t46171 = true := by
  decide +kernel
def t46170 : CertTree := (.branch false t79678 [(1,t79679),(5,t79680),(8,t79681)])
theorem t46170_ok : checkTreeNode 11 72 9 [1,0,8,5,2,0,4,6,0,3] [] [] t46170 = true := by
  dsimp only [t46170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79678_ok,t79679_ok,t79680_ok,t79681_ok]
  decide +kernel
def t46169 : CertTree := (.advance 0 2 t79677)
theorem t46169_ok : checkTreeNode 11 72 9 [1,8,0,5,2,0,4,6,0,3] [] [] t46169 = true := by
  dsimp only [t46169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79677_ok]
  decide +kernel
def t46168 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t46168_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,4,6,0,3] [8] [] t46168 = true := by
  decide +kernel
def t22941 : CertTree := (.conflictDup 5 7 7 9)
theorem t22941_ok : checkTreeNode 11 72 8 [1,0,0,0,2,7,4,6,5,3] [] [] t22941 = true := by
  decide +kernel
def t22940 : CertTree := (.dual 4 [(1,p 0x3c731458a1082),(1,p 0x38a1082)] [])
theorem t22940_ok : checkTreeNode 11 72 8 [1,0,0,7,2,0,4,6,5,3] [] [] t22940 = true := by
  decide +kernel
def t22939 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22939_ok : checkTreeNode 11 72 8 [1,0,7,0,2,0,4,6,5,3] [] [] t22939 = true := by
  decide +kernel
def t22938 : CertTree := (.conflictDup 0 2 8 10)
theorem t22938_ok : checkTreeNode 11 72 8 [1,7,0,0,2,0,4,6,5,3] [] [] t22938 = true := by
  decide +kernel
def t22937 : CertTree := (.dual 30 [(1,p 0x1520c51e6962882),(2,p 0x111cc51a5922082),(2,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t22937_ok : checkTreeNode 11 72 8 [1,0,0,0,2,0,4,6,5,3] [7] [] t22937 = true := by
  decide +kernel
def t22936 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22936_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,4,7,5,3] [] [] t22936 = true := by
  decide +kernel
def t22935 : CertTree := (.advance 8 10 t46192)
theorem t22935_ok : checkTreeNode 11 72 8 [1,0,6,0,2,7,4,0,5,3] [] [] t22935 = true := by
  dsimp only [t22935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46192_ok]
  decide +kernel
def t22934 : CertTree := (.advance 8 10 t46191)
theorem t22934_ok : checkTreeNode 11 72 8 [1,0,6,7,2,0,4,0,5,3] [] [] t22934 = true := by
  dsimp only [t22934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46191_ok]
  decide +kernel
def t22933 : CertTree := (.conflictDup 0 2 8 10)
theorem t22933_ok : checkTreeNode 11 72 8 [1,7,6,0,2,0,4,0,5,3] [] [] t22933 = true := by
  decide +kernel
def t22932 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t22932_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,4,0,5,3] [7] [] t22932 = true := by
  decide +kernel
def t22931 : CertTree := (.advance 8 10 t46190)
theorem t22931_ok : checkTreeNode 11 72 8 [1,6,0,0,2,0,4,0,5,3] [] [] t22931 = true := by
  dsimp only [t22931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46190_ok]
  decide +kernel
def t22930 : CertTree := (.advance 3 5 t46189)
theorem t22930_ok : checkTreeNode 11 72 8 [1,0,0,6,2,0,4,5,7,3] [] [] t22930 = true := by
  dsimp only [t22930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46189_ok]
  decide +kernel
def t22929 : CertTree := (.conflictDup 4 6 6 8)
theorem t22929_ok : checkTreeNode 11 72 8 [1,0,0,6,2,7,4,5,0,3] [] [] t22929 = true := by
  decide +kernel
def t22928 : CertTree := (.dual 8 [(1,p 0x2a5250292722418a1cc4162882),(2,p 0x4a52)] [])
theorem t22928_ok : checkTreeNode 11 72 8 [1,0,7,6,2,0,4,5,0,3] [] [] t22928 = true := by
  decide +kernel
def t22927 : CertTree := (.conflictDup 0 2 3 5)
theorem t22927_ok : checkTreeNode 11 72 8 [1,7,0,6,2,0,4,5,0,3] [] [] t22927 = true := by
  decide +kernel
def t22926 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t22926_ok : checkTreeNode 11 72 8 [1,0,0,6,2,0,4,5,0,3] [7] [] t22926 = true := by
  decide +kernel
def t22925 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22925_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,4,5,7,3] [] [] t22925 = true := by
  decide +kernel
def t22924 : CertTree := (.conflictDup 4 6 6 8)
theorem t22924_ok : checkTreeNode 11 72 8 [1,0,6,0,2,7,4,5,0,3] [] [] t22924 = true := by
  decide +kernel
def t22923 : CertTree := (.conflictDup 3 5 6 8)
theorem t22923_ok : checkTreeNode 11 72 8 [1,0,6,7,2,0,4,5,0,3] [] [] t22923 = true := by
  decide +kernel
def t22922 : CertTree := (.advance 0 2 t46188)
theorem t22922_ok : checkTreeNode 11 72 8 [1,7,6,0,2,0,4,5,0,3] [] [] t22922 = true := by
  dsimp only [t22922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46188_ok]
  decide +kernel
def t22921 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22921_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,4,5,0,3] [7] [] t22921 = true := by
  decide +kernel
def t22920 : CertTree := (.branch false t46183 [(2,t46184),(3,t46185),(5,t46186),(8,t46187)])
theorem t22920_ok : checkTreeNode 11 72 8 [1,6,0,0,2,0,4,5,0,3] [] [] t22920 = true := by
  dsimp only [t22920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46183_ok,t46184_ok,t46185_ok,t46186_ok,t46187_ok]
  decide +kernel
def t22919 : CertTree := (.branch false t46178 [(1,t46179),(3,t46180),(7,t46181),(8,t46182)])
theorem t22919_ok : checkTreeNode 11 72 8 [1,0,6,0,2,5,4,0,0,3] [] [] t22919 = true := by
  dsimp only [t22919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46178_ok,t46179_ok,t46180_ok,t46181_ok,t46182_ok]
  decide +kernel
def t22918 : CertTree := (.branch false t46173 [(1,t46174),(2,t46175),(5,t46176),(7,t46177)])
theorem t22918_ok : checkTreeNode 11 72 8 [1,0,0,5,2,0,4,0,6,3] [] [] t22918 = true := by
  dsimp only [t22918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46173_ok,t46174_ok,t46175_ok,t46176_ok,t46177_ok]
  decide +kernel
def t22917 : CertTree := (.branch false t46168 [(1,t46169),(2,t46170),(5,t46171),(8,t46172)])
theorem t22917_ok : checkTreeNode 11 72 8 [1,0,0,5,2,0,4,6,0,3] [] [] t22917 = true := by
  dsimp only [t22917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46168_ok,t46169_ok,t46170_ok,t46171_ok,t46172_ok]
  decide +kernel
def t8840 : CertTree := (.branch false t22937 [(1,t22938),(2,t22939),(3,t22940),(5,t22941)])
theorem t8840_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,4,6,5,3] [] [] t8840 = true := by
  dsimp only [t8840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22937_ok,t22938_ok,t22939_ok,t22940_ok,t22941_ok]
  decide +kernel
def t8839 : CertTree := (.conflictDup 4 6 8 10)
theorem t8839_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,4,0,5,3] [] [] t8839 = true := by
  decide +kernel
def t8838 : CertTree := (.conflictDup 3 5 8 10)
theorem t8838_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,4,0,5,3] [] [] t8838 = true := by
  decide +kernel
def t8837 : CertTree := (.branch false t22932 [(1,t22933),(3,t22934),(5,t22935),(7,t22936)])
theorem t8837_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,4,0,5,3] [] [] t8837 = true := by
  dsimp only [t8837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22932_ok,t22933_ok,t22934_ok,t22935_ok,t22936_ok]
  decide +kernel
def t8836 : CertTree := (.advance 0 2 t22931)
theorem t8836_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,4,0,5,3] [] [] t8836 = true := by
  dsimp only [t8836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22931_ok]
  decide +kernel
def t8835 : CertTree := (.dual 10000 [(333,p 0xa94839520c51e6962882),(1334,p 0xa92838f1cc51658e1882),(1000,p 0x318c10840a1082)] [])
theorem t8835_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,4,0,5,3] [6] [] t8835 = true := by
  decide +kernel
def t8834 : CertTree := (.conflictDup 6 8 8 10)
theorem t8834_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,4,5,6,3] [] [] t8834 = true := by
  decide +kernel
def t8833 : CertTree := (.dual 9996 [(581,p 0xa94940a49c524c29252279a3082),(407,p 0x1529281a38e1882),(59,p 0x29291238a1082),(1162,p 0xa4a438a1082),(58,p 0x29290a1082)] [])
theorem t8833_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,4,5,0,3] [] [] t8833 = true := by
  decide +kernel
def t8832 : CertTree := (.branch false t22926 [(1,t22927),(2,t22928),(5,t22929),(8,t22930)])
theorem t8832_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,4,5,0,3] [] [] t8832 = true := by
  dsimp only [t8832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22926_ok,t22927_ok,t22928_ok,t22929_ok,t22930_ok]
  decide +kernel
def t8831 : CertTree := (.branch false t22921 [(1,t22922),(3,t22923),(5,t22924),(8,t22925)])
theorem t8831_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,4,5,0,3] [] [] t8831 = true := by
  dsimp only [t8831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22921_ok,t22922_ok,t22923_ok,t22924_ok,t22925_ok]
  decide +kernel
def t8830 : CertTree := (.advance 0 2 t22920)
theorem t8830_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,4,5,0,3] [] [] t8830 = true := by
  dsimp only [t8830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22920_ok]
  decide +kernel
def t8829 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t8829_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,4,5,0,3] [6] [] t8829 = true := by
  decide +kernel
def t8828 : CertTree := (.conflictDup 5 7 8 10)
theorem t8828_ok : checkTreeNode 11 72 7 [1,0,0,0,2,5,4,0,6,3] [] [] t8828 = true := by
  decide +kernel
def t8827 : CertTree := (.dual 9996 [(581,p 0xa94940a49c524c29252279a3082),(407,p 0x1529281a38e1882),(59,p 0x29291238a1082),(1162,p 0xa4a438a1082),(58,p 0x29290a1082)] [])
theorem t8827_ok : checkTreeNode 11 72 7 [1,0,0,0,2,5,4,6,0,3] [] [] t8827 = true := by
  decide +kernel
def t8826 : CertTree := (.dual 9996 [(581,p 0xaaa520e290614828841079a3082),(407,p 0x555210710830841438e1882),(1221,p 0xa4a438a1082),(58,p 0x29290a1082)] [])
theorem t8826_ok : checkTreeNode 11 72 7 [1,0,0,6,2,5,4,0,0,3] [] [] t8826 = true := by
  decide +kernel
def t8825 : CertTree := (.advance 4 6 t22919)
theorem t8825_ok : checkTreeNode 11 72 7 [1,0,6,0,2,5,4,0,0,3] [] [] t8825 = true := by
  dsimp only [t8825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22919_ok]
  decide +kernel
def t8824 : CertTree := (.conflictDup 0 2 4 6)
theorem t8824_ok : checkTreeNode 11 72 7 [1,6,0,0,2,5,4,0,0,3] [] [] t8824 = true := by
  decide +kernel
def t8823 : CertTree := (.dual 30 [(1,p 0x1554a41c520c21051e6962882),(2,p 0xaaa520e21061a5922082),(2,p 0x1529081638e1882),(1,p 0x525210840a1082)] [])
theorem t8823_ok : checkTreeNode 11 72 7 [1,0,0,0,2,5,4,0,0,3] [6] [] t8823 = true := by
  decide +kernel
def t8822 : CertTree := (.advance 3 5 t22918)
theorem t8822_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,4,0,6,3] [] [] t8822 = true := by
  dsimp only [t8822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22918_ok]
  decide +kernel
def t8821 : CertTree := (.advance 3 5 t22917)
theorem t8821_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,4,6,0,3] [] [] t8821 = true := by
  dsimp only [t8821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22917_ok]
  decide +kernel
def t8820 : CertTree := (.dual 9996 [(581,p 0xaaa520e290614828841079a3082),(407,p 0x555210710830841438e1882),(1221,p 0xa4a438a1082),(58,p 0x29290a1082)] [])
theorem t8820_ok : checkTreeNode 11 72 7 [1,0,0,5,2,6,4,0,0,3] [] [] t8820 = true := by
  decide +kernel
def t8819 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t8819_ok : checkTreeNode 11 72 7 [1,0,6,5,2,0,4,0,0,3] [] [] t8819 = true := by
  decide +kernel
def t8818 : CertTree := (.conflictDup 0 2 3 5)
theorem t8818_ok : checkTreeNode 11 72 7 [1,6,0,5,2,0,4,0,0,3] [] [] t8818 = true := by
  decide +kernel
def t8817 : CertTree := (.dual 10002 [(154,p 0x1554a41ca94628a3107962882),(923,p 0x1554a41c89062873105962882),(154,p 0x55121070a1082),(1077,p 0x94a41084)] [])
theorem t8817_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,4,0,0,3] [6] [] t8817 = true := by
  decide +kernel
def t2670 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e6962882),(2,p 0x2a52505511cc51a5922082),(2,p 0x2a52503cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t2670_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,0,4,0,3] [5] [] t2670 = true := by
  decide +kernel
def t2669 : CertTree := (.branch false t8835 [(1,t8836),(2,t8837),(3,t8838),(5,t8839),(7,t8840)])
theorem t2669_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,4,0,5,3] [] [] t2669 = true := by
  dsimp only [t2669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8835_ok,t8836_ok,t8837_ok,t8838_ok,t8839_ok,t8840_ok]
  decide +kernel
def t2668 : CertTree := (.branch false t8829 [(1,t8830),(2,t8831),(3,t8832),(5,t8833),(8,t8834)])
theorem t2668_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,4,5,0,3] [] [] t2668 = true := by
  dsimp only [t2668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8829_ok,t8830_ok,t8831_ok,t8832_ok,t8833_ok,t8834_ok]
  decide +kernel
def t2667 : CertTree := (.branch false t8823 [(1,t8824),(2,t8825),(3,t8826),(7,t8827),(8,t8828)])
theorem t2667_ok : checkTreeNode 11 72 6 [1,0,0,0,2,5,4,0,0,3] [] [] t2667 = true := by
  dsimp only [t2667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8823_ok,t8824_ok,t8825_ok,t8826_ok,t8827_ok,t8828_ok]
  decide +kernel
def t2666 : CertTree := (.branch false t8817 [(1,t8818),(2,t8819),(5,t8820),(7,t8821),(8,t8822)])
theorem t2666_ok : checkTreeNode 11 72 6 [1,0,0,5,2,0,4,0,0,3] [] [] t2666 = true := by
  dsimp only [t2666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8817_ok,t8818_ok,t8819_ok,t8820_ok,t8821_ok,t8822_ok]
  decide +kernel
end Pure11L72
