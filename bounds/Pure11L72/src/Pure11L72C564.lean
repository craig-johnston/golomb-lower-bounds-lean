import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t216344 : CertTree := (.conflictDup 3 6 6 10)
theorem t216344_ok : checkTreeNode 11 72 14 [3,1,0,5,7,13,9,2,8,6] [] [] t216344 = true := by
  decide +kernel
def t216343 : CertTree := (.conflictDup 1 3 8 10)
theorem t216343_ok : checkTreeNode 11 72 14 [3,1,13,5,7,0,9,2,8,6] [] [] t216343 = true := by
  decide +kernel
def t216342 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216342_ok : checkTreeNode 11 72 14 [3,1,0,5,7,0,9,2,8,6] [13] [] t216342 = true := by
  decide +kernel
def t216341 : CertTree := (.conflictDup 3 6 6 10)
theorem t216341_ok : checkTreeNode 11 72 14 [3,1,0,5,7,13,8,2,9,6] [] [] t216341 = true := by
  decide +kernel
def t216340 : CertTree := (.conflictDup 0 3 7 10)
theorem t216340_ok : checkTreeNode 11 72 14 [3,1,13,5,7,0,8,2,9,6] [] [] t216340 = true := by
  decide +kernel
def t216339 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216339_ok : checkTreeNode 11 72 14 [3,1,0,5,7,0,8,2,9,6] [13] [] t216339 = true := by
  decide +kernel
def t200109 : CertTree := (.branch false t216342 [(2,t216343),(5,t216344)])
theorem t200109_ok : checkTreeNode 11 72 13 [3,1,0,5,7,0,9,2,8,6] [] [] t200109 = true := by
  dsimp only [t200109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216342_ok,t216343_ok,t216344_ok]
  decide +kernel
def t200108 : CertTree := (.branch false t216339 [(2,t216340),(5,t216341)])
theorem t200108_ok : checkTreeNode 11 72 13 [3,1,0,5,7,0,8,2,9,6] [] [] t200108 = true := by
  dsimp only [t200108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216339_ok,t216340_ok,t216341_ok]
  decide +kernel
def t200107 : CertTree := (.conflictDup 3 6 6 9)
theorem t200107_ok : checkTreeNode 11 72 13 [3,1,0,5,6,10,12,2,7,8] [] [] t200107 = true := by
  decide +kernel
def t200106 : CertTree := (.conflictDup 2 4 7 10)
theorem t200106_ok : checkTreeNode 11 72 13 [3,1,12,5,6,10,0,2,7,8] [] [] t200106 = true := by
  decide +kernel
def t200105 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200105_ok : checkTreeNode 11 72 13 [3,1,0,5,6,10,0,2,7,8] [12] [] t200105 = true := by
  decide +kernel
def t173002 : CertTree := (.conflictDup 4 6 6 9)
theorem t173002_ok : checkTreeNode 11 72 12 [3,1,0,5,11,8,10,2,7,6] [] [] t173002 = true := by
  decide +kernel
def t173001 : CertTree := (.conflictDup 0 3 7 10)
theorem t173001_ok : checkTreeNode 11 72 12 [3,1,11,5,0,8,10,2,7,6] [] [] t173001 = true := by
  decide +kernel
def t173000 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173000_ok : checkTreeNode 11 72 12 [3,1,0,5,0,8,10,2,7,6] [11] [] t173000 = true := by
  decide +kernel
def t172999 : CertTree := (.conflictDup 5 7 7 10)
theorem t172999_ok : checkTreeNode 11 72 12 [3,1,0,5,8,11,7,2,10,6] [] [] t172999 = true := by
  decide +kernel
def t172998 : CertTree := (.conflictDup 2 4 8 10)
theorem t172998_ok : checkTreeNode 11 72 12 [3,1,11,5,8,0,7,2,10,6] [] [] t172998 = true := by
  decide +kernel
def t172997 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172997_ok : checkTreeNode 11 72 12 [3,1,0,5,8,0,7,2,10,6] [11] [] t172997 = true := by
  decide +kernel
def t172996 : CertTree := (.advance 3 5 t200109)
theorem t172996_ok : checkTreeNode 11 72 12 [3,1,0,5,7,0,9,2,8,6] [] [] t172996 = true := by
  dsimp only [t172996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200109_ok]
  decide +kernel
def t172995 : CertTree := (.advance 3 5 t200108)
theorem t172995_ok : checkTreeNode 11 72 12 [3,1,0,5,7,0,8,2,9,6] [] [] t172995 = true := by
  dsimp only [t172995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200108_ok]
  decide +kernel
def t172994 : CertTree := (.conflictDup 3 6 6 10)
theorem t172994_ok : checkTreeNode 11 72 12 [3,1,0,5,9,11,10,2,6,7] [] [] t172994 = true := by
  decide +kernel
def t172993 : CertTree := (.conflictDup 0 3 7 10)
theorem t172993_ok : checkTreeNode 11 72 12 [3,1,11,5,9,0,10,2,6,7] [] [] t172993 = true := by
  decide +kernel
def t172992 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172992_ok : checkTreeNode 11 72 12 [3,1,0,5,9,0,10,2,6,7] [11] [] t172992 = true := by
  decide +kernel
def t172991 : CertTree := (.conflictDup 6 8 8 10)
theorem t172991_ok : checkTreeNode 11 72 12 [3,1,0,5,9,10,11,2,6,7] [] [] t172991 = true := by
  decide +kernel
def t172990 : CertTree := (.conflictDup 0 3 7 10)
theorem t172990_ok : checkTreeNode 11 72 12 [3,1,11,5,9,10,0,2,6,7] [] [] t172990 = true := by
  decide +kernel
def t172989 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172989_ok : checkTreeNode 11 72 12 [3,1,0,5,9,10,0,2,6,7] [11] [] t172989 = true := by
  decide +kernel
def t172988 : CertTree := (.branch false t200105 [(2,t200106),(6,t200107)])
theorem t172988_ok : checkTreeNode 11 72 12 [3,1,0,5,6,10,0,2,7,8] [] [] t172988 = true := by
  dsimp only [t172988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200105_ok,t200106_ok,t200107_ok]
  decide +kernel
def t138001 : CertTree := (.branch false t173000 [(2,t173001),(4,t173002)])
theorem t138001_ok : checkTreeNode 11 72 11 [3,1,0,5,0,8,10,2,7,6] [] [] t138001 = true := by
  dsimp only [t138001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173000_ok,t173001_ok,t173002_ok]
  decide +kernel
def t138000 : CertTree := (.conflictDup 3 5 7 10)
theorem t138000_ok : checkTreeNode 11 72 11 [3,1,0,5,10,8,0,2,7,6] [] [] t138000 = true := by
  decide +kernel
def t137999 : CertTree := (.conflictDup 2 4 7 10)
theorem t137999_ok : checkTreeNode 11 72 11 [3,1,10,5,0,8,0,2,7,6] [] [] t137999 = true := by
  decide +kernel
def t137998 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137998_ok : checkTreeNode 11 72 11 [3,1,0,5,0,8,0,2,7,6] [10] [] t137998 = true := by
  decide +kernel
def t137997 : CertTree := (.branch false t172997 [(2,t172998),(5,t172999)])
theorem t137997_ok : checkTreeNode 11 72 11 [3,1,0,5,8,0,7,2,10,6] [] [] t137997 = true := by
  dsimp only [t137997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172997_ok,t172998_ok,t172999_ok]
  decide +kernel
def t137996 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t137996_ok : checkTreeNode 11 72 11 [3,1,0,5,8,10,7,2,0,6] [] [] t137996 = true := by
  decide +kernel
def t137995 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t137995_ok : checkTreeNode 11 72 11 [3,1,10,5,8,0,7,2,0,6] [] [] t137995 = true := by
  decide +kernel
def t137994 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t137994_ok : checkTreeNode 11 72 11 [3,1,0,5,8,0,7,2,0,6] [10] [] t137994 = true := by
  decide +kernel
def t137993 : CertTree := (.advance 6 8 t172996)
theorem t137993_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,9,2,8,6] [] [] t137993 = true := by
  dsimp only [t137993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172996_ok]
  decide +kernel
def t137992 : CertTree := (.advance 7 9 t172995)
theorem t137992_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,8,2,9,6] [] [] t137992 = true := by
  dsimp only [t137992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172995_ok]
  decide +kernel
def t137991 : CertTree := (.dual 16 [(1,p 0x1e314824418820c2),(2,p 0x1a314824418818c2)] [])
theorem t137991_ok : checkTreeNode 11 72 11 [3,1,0,5,0,9,10,2,6,7] [] [] t137991 = true := by
  decide +kernel
def t137990 : CertTree := (.conflictDup 3 5 7 10)
theorem t137990_ok : checkTreeNode 11 72 11 [3,1,0,5,10,9,0,2,6,7] [] [] t137990 = true := by
  decide +kernel
def t137989 : CertTree := (.conflictDup 2 4 7 10)
theorem t137989_ok : checkTreeNode 11 72 11 [3,1,10,5,0,9,0,2,6,7] [] [] t137989 = true := by
  decide +kernel
def t137988 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137988_ok : checkTreeNode 11 72 11 [3,1,0,5,0,9,0,2,6,7] [10] [] t137988 = true := by
  decide +kernel
def t137987 : CertTree := (.branch false t172992 [(2,t172993),(5,t172994)])
theorem t137987_ok : checkTreeNode 11 72 11 [3,1,0,5,9,0,10,2,6,7] [] [] t137987 = true := by
  dsimp only [t137987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172992_ok,t172993_ok,t172994_ok]
  decide +kernel
def t137986 : CertTree := (.branch false t172989 [(2,t172990),(6,t172991)])
theorem t137986_ok : checkTreeNode 11 72 11 [3,1,0,5,9,10,0,2,6,7] [] [] t137986 = true := by
  dsimp only [t137986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172989_ok,t172990_ok,t172991_ok]
  decide +kernel
def t137985 : CertTree := (.conflictDup 2 4 7 10)
theorem t137985_ok : checkTreeNode 11 72 11 [3,1,10,5,9,0,0,2,6,7] [] [] t137985 = true := by
  decide +kernel
def t137984 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137984_ok : checkTreeNode 11 72 11 [3,1,0,5,9,0,0,2,6,7] [10] [] t137984 = true := by
  decide +kernel
def t137983 : CertTree := (.conflictDup 5 7 8 10)
theorem t137983_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,10,2,9,7] [] [] t137983 = true := by
  decide +kernel
def t137982 : CertTree := (.conflictDup 1 4 8 10)
theorem t137982_ok : checkTreeNode 11 72 11 [3,1,10,5,8,6,0,2,9,7] [] [] t137982 = true := by
  decide +kernel
def t137981 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137981_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,0,2,9,7] [10] [] t137981 = true := by
  decide +kernel
def t137980 : CertTree := (.dual 16 [(1,p 0x1e314824418820c2),(2,p 0x1a314824418818c2)] [])
theorem t137980_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,10,2,7,8] [] [] t137980 = true := by
  decide +kernel
def t137979 : CertTree := (.conflictDup 3 5 8 10)
theorem t137979_ok : checkTreeNode 11 72 11 [3,1,0,5,10,6,0,2,7,8] [] [] t137979 = true := by
  decide +kernel
def t137978 : CertTree := (.conflictDup 2 4 8 10)
theorem t137978_ok : checkTreeNode 11 72 11 [3,1,10,5,0,6,0,2,7,8] [] [] t137978 = true := by
  decide +kernel
def t137977 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137977_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,0,2,7,8] [10] [] t137977 = true := by
  decide +kernel
def t137976 : CertTree := (.dual 9 [(1,p 0x4c831431882c518828c2),(1,p 0x318c)] [])
theorem t137976_ok : checkTreeNode 11 72 11 [3,1,0,5,6,0,10,2,7,8] [] [] t137976 = true := by
  decide +kernel
def t137975 : CertTree := (.advance 3 5 t172988)
theorem t137975_ok : checkTreeNode 11 72 11 [3,1,0,5,6,10,0,2,7,8] [] [] t137975 = true := by
  dsimp only [t137975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172988_ok]
  decide +kernel
def t137974 : CertTree := (.conflictDup 2 4 8 10)
theorem t137974_ok : checkTreeNode 11 72 11 [3,1,10,5,6,0,0,2,7,8] [] [] t137974 = true := by
  decide +kernel
def t137973 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137973_ok : checkTreeNode 11 72 11 [3,1,0,5,6,0,0,2,7,8] [10] [] t137973 = true := by
  decide +kernel
def t99123 : CertTree := (.branch false t137998 [(2,t137999),(4,t138000),(6,t138001)])
theorem t99123_ok : checkTreeNode 11 72 10 [3,1,0,5,0,8,0,2,7,6] [] [] t99123 = true := by
  dsimp only [t99123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137998_ok,t137999_ok,t138000_ok,t138001_ok]
  decide +kernel
def t99122 : CertTree := (.branch false t137994 [(2,t137995),(5,t137996),(8,t137997)])
theorem t99122_ok : checkTreeNode 11 72 10 [3,1,0,5,8,0,7,2,0,6] [] [] t99122 = true := by
  dsimp only [t99122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137994_ok,t137995_ok,t137996_ok,t137997_ok]
  decide +kernel
def t99121 : CertTree := (.conflictDup 5 7 7 10)
theorem t99121_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,9,2,8,6] [] [] t99121 = true := by
  decide +kernel
def t99120 : CertTree := (.conflictDup 3 5 8 10)
theorem t99120_ok : checkTreeNode 11 72 10 [3,1,0,5,9,7,0,2,8,6] [] [] t99120 = true := by
  decide +kernel
def t99119 : CertTree := (.conflictDup 2 4 8 10)
theorem t99119_ok : checkTreeNode 11 72 10 [3,1,9,5,0,7,0,2,8,6] [] [] t99119 = true := by
  decide +kernel
def t99118 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99118_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,0,2,8,6] [9] [] t99118 = true := by
  decide +kernel
def t99117 : CertTree := (.conflictDup 4 6 8 10)
theorem t99117_ok : checkTreeNode 11 72 10 [3,1,0,5,8,7,0,2,9,6] [] [] t99117 = true := by
  decide +kernel
def t99116 : CertTree := (.dual 10001 [(263,p 0xa94940a49c4a4c2c518820c2),(790,p 0xa94940a49c4a4c24418820c2),(526,p 0x54a4a04a4e24418820c2)] [])
theorem t99116_ok : checkTreeNode 11 72 10 [3,1,0,5,8,7,9,2,0,6] [] [] t99116 = true := by
  decide +kernel
def t99115 : CertTree := (.conflictDup 1 4 4 6)
theorem t99115_ok : checkTreeNode 11 72 10 [3,1,9,5,8,7,0,2,0,6] [] [] t99115 = true := by
  decide +kernel
def t99114 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99114_ok : checkTreeNode 11 72 10 [3,1,0,5,8,7,0,2,0,6] [9] [] t99114 = true := by
  decide +kernel
def t99113 : CertTree := (.advance 7 9 t137993)
theorem t99113_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,9,2,8,6] [] [] t99113 = true := by
  dsimp only [t99113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137993_ok]
  decide +kernel
def t99112 : CertTree := (.conflictDup 4 6 7 10)
theorem t99112_ok : checkTreeNode 11 72 10 [3,1,0,5,7,9,0,2,8,6] [] [] t99112 = true := by
  decide +kernel
def t99111 : CertTree := (.conflictDup 2 4 8 10)
theorem t99111_ok : checkTreeNode 11 72 10 [3,1,9,5,7,0,0,2,8,6] [] [] t99111 = true := by
  decide +kernel
def t99110 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t99110_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,0,2,8,6] [9] [] t99110 = true := by
  decide +kernel
def t99109 : CertTree := (.advance 6 8 t137992)
theorem t99109_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,8,2,9,6] [] [] t99109 = true := by
  dsimp only [t99109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137992_ok]
  decide +kernel
def t99108 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t99108_ok : checkTreeNode 11 72 10 [3,1,0,5,7,9,8,2,0,6] [] [] t99108 = true := by
  decide +kernel
def t99107 : CertTree := (.conflictDup 1 3 6 8)
theorem t99107_ok : checkTreeNode 11 72 10 [3,1,9,5,7,0,8,2,0,6] [] [] t99107 = true := by
  decide +kernel
def t99106 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t99106_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,8,2,0,6] [9] [] t99106 = true := by
  decide +kernel
def t99105 : CertTree := (.conflictDup 4 6 8 10)
theorem t99105_ok : checkTreeNode 11 72 10 [3,1,0,5,7,8,0,2,9,6] [] [] t99105 = true := by
  decide +kernel
def t99104 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t99104_ok : checkTreeNode 11 72 10 [3,1,0,5,7,8,9,2,0,6] [] [] t99104 = true := by
  decide +kernel
def t99103 : CertTree := (.conflictDup 1 4 4 6)
theorem t99103_ok : checkTreeNode 11 72 10 [3,1,9,5,7,8,0,2,0,6] [] [] t99103 = true := by
  decide +kernel
def t99102 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99102_ok : checkTreeNode 11 72 10 [3,1,0,5,7,8,0,2,0,6] [9] [] t99102 = true := by
  decide +kernel
def t99101 : CertTree := (.dual 10002 [(1667,p 0x89a294824418820c2),(3333,p 0x1a294a)] [])
theorem t99101_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,9,2,6,7] [] [] t99101 = true := by
  decide +kernel
def t99100 : CertTree := (.branch false t137988 [(2,t137989),(4,t137990),(6,t137991)])
theorem t99100_ok : checkTreeNode 11 72 10 [3,1,0,5,0,9,0,2,6,7] [] [] t99100 = true := by
  dsimp only [t99100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137988_ok,t137989_ok,t137990_ok,t137991_ok]
  decide +kernel
def t99099 : CertTree := (.branch false t137984 [(2,t137985),(5,t137986),(6,t137987)])
theorem t99099_ok : checkTreeNode 11 72 10 [3,1,0,5,9,0,0,2,6,7] [] [] t99099 = true := by
  dsimp only [t99099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137984_ok,t137985_ok,t137986_ok,t137987_ok]
  decide +kernel
def t99098 : CertTree := (.conflictDup 0 3 8 10)
theorem t99098_ok : checkTreeNode 11 72 10 [3,1,9,5,0,0,0,2,6,7] [] [] t99098 = true := by
  decide +kernel
def t99097 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t99097_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,0,2,6,7] [9] [] t99097 = true := by
  decide +kernel
def t99096 : CertTree := (.conflictDup 5 7 8 10)
theorem t99096_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,9,2,8,7] [] [] t99096 = true := by
  decide +kernel
def t99095 : CertTree := (.conflictDup 4 6 8 10)
theorem t99095_ok : checkTreeNode 11 72 10 [3,1,0,5,9,6,0,2,8,7] [] [] t99095 = true := by
  decide +kernel
def t99094 : CertTree := (.conflictDup 1 4 8 10)
theorem t99094_ok : checkTreeNode 11 72 10 [3,1,9,5,0,6,0,2,8,7] [] [] t99094 = true := by
  decide +kernel
def t99093 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99093_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,0,2,8,7] [9] [] t99093 = true := by
  decide +kernel
def t99092 : CertTree := (.branch false t137981 [(2,t137982),(6,t137983)])
theorem t99092_ok : checkTreeNode 11 72 10 [3,1,0,5,8,6,0,2,9,7] [] [] t99092 = true := by
  dsimp only [t99092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137981_ok,t137982_ok,t137983_ok]
  decide +kernel
def t99091 : CertTree := (.dual 11 [(1,p 0xa94940a49c4a4c2c518820c2),(1,p 0x5494a04a4e1c318818c2)] [])
theorem t99091_ok : checkTreeNode 11 72 10 [3,1,0,5,8,6,9,2,0,7] [] [] t99091 = true := by
  decide +kernel
def t99090 : CertTree := (.conflictDup 2 4 4 6)
theorem t99090_ok : checkTreeNode 11 72 10 [3,1,9,5,8,6,0,2,0,7] [] [] t99090 = true := by
  decide +kernel
def t99089 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99089_ok : checkTreeNode 11 72 10 [3,1,0,5,8,6,0,2,0,7] [9] [] t99089 = true := by
  decide +kernel
def t99088 : CertTree := (.branch false t137977 [(2,t137978),(4,t137979),(6,t137980)])
theorem t99088_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,0,2,7,8] [] [] t99088 = true := by
  dsimp only [t99088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137977_ok,t137978_ok,t137979_ok,t137980_ok]
  decide +kernel
def t99087 : CertTree := (.conflictDup 3 5 6 8)
theorem t99087_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,9,2,8,7] [] [] t99087 = true := by
  decide +kernel
def t99086 : CertTree := (.conflictDup 4 6 8 10)
theorem t99086_ok : checkTreeNode 11 72 10 [3,1,0,5,6,9,0,2,8,7] [] [] t99086 = true := by
  decide +kernel
def t99085 : CertTree := (.conflictDup 1 4 8 10)
theorem t99085_ok : checkTreeNode 11 72 10 [3,1,9,5,6,0,0,2,8,7] [] [] t99085 = true := by
  decide +kernel
def t99084 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t99084_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,0,2,8,7] [9] [] t99084 = true := by
  decide +kernel
def t99083 : CertTree := (.conflictDup 3 5 7 9)
theorem t99083_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,0,2,9,7] [] [] t99083 = true := by
  decide +kernel
def t99082 : CertTree := (.conflictDup 3 5 6 8)
theorem t99082_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,9,2,0,7] [] [] t99082 = true := by
  decide +kernel
def t99081 : CertTree := (.conflictDup 2 4 4 6)
theorem t99081_ok : checkTreeNode 11 72 10 [3,1,9,5,6,8,0,2,0,7] [] [] t99081 = true := by
  decide +kernel
def t99080 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99080_ok : checkTreeNode 11 72 10 [3,1,0,5,6,8,0,2,0,7] [9] [] t99080 = true := by
  decide +kernel
def t99079 : CertTree := (.branch false t137973 [(2,t137974),(5,t137975),(6,t137976)])
theorem t99079_ok : checkTreeNode 11 72 10 [3,1,0,5,6,0,0,2,7,8] [] [] t99079 = true := by
  dsimp only [t99079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137973_ok,t137974_ok,t137975_ok,t137976_ok]
  decide +kernel
def t61020 : CertTree := (.dual 10002 [(1667,p 0x89a294824418820c2),(3333,p 0x1a294a),(1667,p 0x294a)] [])
theorem t61020_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,8,2,7,6] [] [] t61020 = true := by
  decide +kernel
def t61019 : CertTree := (.advance 7 9 t99123)
theorem t61019_ok : checkTreeNode 11 72 9 [3,1,0,5,0,8,0,2,7,6] [] [] t61019 = true := by
  dsimp only [t61019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99123_ok]
  decide +kernel
def t61018 : CertTree := (.conflictDup 3 5 8 10)
theorem t61018_ok : checkTreeNode 11 72 9 [3,1,0,5,8,0,0,2,7,6] [] [] t61018 = true := by
  decide +kernel
def t61017 : CertTree := (.conflictDup 2 4 8 10)
theorem t61017_ok : checkTreeNode 11 72 9 [3,1,8,5,0,0,0,2,7,6] [] [] t61017 = true := by
  decide +kernel
def t61016 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t61016_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,0,2,7,6] [8] [] t61016 = true := by
  decide +kernel
def t61015 : CertTree := (.dual 10002 [(1667,p 0x89a294824418820c2),(3333,p 0x1a294a),(1667,p 0x294a)] [])
theorem t61015_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,7,2,8,6] [] [] t61015 = true := by
  decide +kernel
def t61014 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61014_ok : checkTreeNode 11 72 9 [3,1,0,5,0,8,7,2,0,6] [] [] t61014 = true := by
  decide +kernel
def t61013 : CertTree := (.advance 6 8 t99122)
theorem t61013_ok : checkTreeNode 11 72 9 [3,1,0,5,8,0,7,2,0,6] [] [] t61013 = true := by
  dsimp only [t61013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99122_ok]
  decide +kernel
def t61012 : CertTree := (.conflictDup 1 3 6 8)
theorem t61012_ok : checkTreeNode 11 72 9 [3,1,8,5,0,0,7,2,0,6] [] [] t61012 = true := by
  decide +kernel
def t61011 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t61011_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,7,2,0,6] [8] [] t61011 = true := by
  decide +kernel
def t61010 : CertTree := (.branch false t99118 [(2,t99119),(4,t99120),(6,t99121)])
theorem t61010_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,0,2,8,6] [] [] t61010 = true := by
  dsimp only [t61010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99118_ok,t99119_ok,t99120_ok,t99121_ok]
  decide +kernel
def t61009 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61009_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,8,2,0,6] [] [] t61009 = true := by
  decide +kernel
def t61008 : CertTree := (.branch false t99114 [(2,t99115),(6,t99116),(8,t99117)])
theorem t61008_ok : checkTreeNode 11 72 9 [3,1,0,5,8,7,0,2,0,6] [] [] t61008 = true := by
  dsimp only [t61008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99114_ok,t99115_ok,t99116_ok,t99117_ok]
  decide +kernel
def t61007 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t61007_ok : checkTreeNode 11 72 9 [3,1,8,5,0,7,0,2,0,6] [] [] t61007 = true := by
  decide +kernel
def t61006 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61006_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,0,2,0,6] [8] [] t61006 = true := by
  decide +kernel
def t61005 : CertTree := (.branch false t99110 [(2,t99111),(5,t99112),(6,t99113)])
theorem t61005_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,0,2,8,6] [] [] t61005 = true := by
  dsimp only [t61005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99110_ok,t99111_ok,t99112_ok,t99113_ok]
  decide +kernel
def t61004 : CertTree := (.branch false t99106 [(2,t99107),(5,t99108),(8,t99109)])
theorem t61004_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,8,2,0,6] [] [] t61004 = true := by
  dsimp only [t61004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99106_ok,t99107_ok,t99108_ok,t99109_ok]
  decide +kernel
def t61003 : CertTree := (.branch false t99102 [(2,t99103),(6,t99104),(8,t99105)])
theorem t61003_ok : checkTreeNode 11 72 9 [3,1,0,5,7,8,0,2,0,6] [] [] t61003 = true := by
  dsimp only [t61003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99102_ok,t99103_ok,t99104_ok,t99105_ok]
  decide +kernel
def t61002 : CertTree := (.conflictDup 0 3 3 5)
theorem t61002_ok : checkTreeNode 11 72 9 [3,1,8,5,7,0,0,2,0,6] [] [] t61002 = true := by
  decide +kernel
def t61001 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61001_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,0,2,0,6] [8] [] t61001 = true := by
  decide +kernel
def t61000 : CertTree := (.branch false t99097 [(2,t99098),(4,t99099),(5,t99100),(6,t99101)])
theorem t61000_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,0,2,6,7] [] [] t61000 = true := by
  dsimp only [t61000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99097_ok,t99098_ok,t99099_ok,t99100_ok,t99101_ok]
  decide +kernel
def t60999 : CertTree := (.branch false t99093 [(2,t99094),(4,t99095),(6,t99096)])
theorem t60999_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,0,2,8,7] [] [] t60999 = true := by
  dsimp only [t60999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99093_ok,t99094_ok,t99095_ok,t99096_ok]
  decide +kernel
def t60998 : CertTree := (.dual 20 [(1,p 0x54a4a0524e25262239482c518820c2),(1,p 0x54a4a0524e252622394824418820c2),(1,p 0x2a525029271e294824418820c2)] [])
theorem t60998_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,8,2,0,7] [] [] t60998 = true := by
  decide +kernel
def t60997 : CertTree := (.branch false t99089 [(2,t99090),(6,t99091),(8,t99092)])
theorem t60997_ok : checkTreeNode 11 72 9 [3,1,0,5,8,6,0,2,0,7] [] [] t60997 = true := by
  dsimp only [t60997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99089_ok,t99090_ok,t99091_ok,t99092_ok]
  decide +kernel
def t60996 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60996_ok : checkTreeNode 11 72 9 [3,1,8,5,0,6,0,2,0,7] [] [] t60996 = true := by
  decide +kernel
def t60995 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60995_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,0,2,0,7] [8] [] t60995 = true := by
  decide +kernel
def t60994 : CertTree := (.advance 7 9 t99088)
theorem t60994_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,0,2,7,8] [] [] t60994 = true := by
  dsimp only [t60994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99088_ok]
  decide +kernel
def t60993 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t60993_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,8,2,7,0] [] [] t60993 = true := by
  decide +kernel
def t60992 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t60992_ok : checkTreeNode 11 72 9 [3,1,0,5,8,6,0,2,7,0] [] [] t60992 = true := by
  decide +kernel
def t60991 : CertTree := (.conflictDup 1 3 7 9)
theorem t60991_ok : checkTreeNode 11 72 9 [3,1,8,5,0,6,0,2,7,0] [] [] t60991 = true := by
  decide +kernel
def t60990 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t60990_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,0,2,7,0] [8] [] t60990 = true := by
  decide +kernel
def t60989 : CertTree := (.branch false t99084 [(2,t99085),(5,t99086),(6,t99087)])
theorem t60989_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,0,2,8,7] [] [] t60989 = true := by
  dsimp only [t60989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99084_ok,t99085_ok,t99086_ok,t99087_ok]
  decide +kernel
def t60988 : CertTree := (.dual 10000 [(278,p 0x54a4a0524e54931441882c518828c2),(833,p 0x54a4a0524e44831439882c518828c2),(2500,p 0x4a52)] [])
theorem t60988_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,8,2,0,7] [] [] t60988 = true := by
  decide +kernel
def t60987 : CertTree := (.branch false t99080 [(2,t99081),(6,t99082),(8,t99083)])
theorem t60987_ok : checkTreeNode 11 72 9 [3,1,0,5,6,8,0,2,0,7] [] [] t60987 = true := by
  dsimp only [t60987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99080_ok,t99081_ok,t99082_ok,t99083_ok]
  decide +kernel
def t60986 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t60986_ok : checkTreeNode 11 72 9 [3,1,8,5,6,0,0,2,0,7] [] [] t60986 = true := by
  decide +kernel
def t60985 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t60985_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,0,2,0,7] [8] [] t60985 = true := by
  decide +kernel
def t60984 : CertTree := (.advance 7 9 t99079)
theorem t60984_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,0,2,7,8] [] [] t60984 = true := by
  dsimp only [t60984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99079_ok]
  decide +kernel
def t60983 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t60983_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,8,2,7,0] [] [] t60983 = true := by
  decide +kernel
def t60982 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t60982_ok : checkTreeNode 11 72 9 [3,1,0,5,6,8,0,2,7,0] [] [] t60982 = true := by
  decide +kernel
def t60981 : CertTree := (.conflictDup 1 3 7 9)
theorem t60981_ok : checkTreeNode 11 72 9 [3,1,8,5,6,0,0,2,7,0] [] [] t60981 = true := by
  decide +kernel
def t60980 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t60980_ok : checkTreeNode 11 72 9 [3,1,0,5,6,0,0,2,7,0] [8] [] t60980 = true := by
  decide +kernel
def t31151 : CertTree := (.branch false t61016 [(2,t61017),(4,t61018),(5,t61019),(6,t61020)])
theorem t31151_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,0,2,7,6] [] [] t31151 = true := by
  dsimp only [t31151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61016_ok,t61017_ok,t61018_ok,t61019_ok,t61020_ok]
  decide +kernel
def t31150 : CertTree := (.branch false t61011 [(2,t61012),(4,t61013),(5,t61014),(8,t61015)])
theorem t31150_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,7,2,0,6] [] [] t31150 = true := by
  dsimp only [t31150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61011_ok,t61012_ok,t61013_ok,t61014_ok,t61015_ok]
  decide +kernel
def t31149 : CertTree := (.branch false t61006 [(2,t61007),(4,t61008),(6,t61009),(8,t61010)])
theorem t31149_ok : checkTreeNode 11 72 8 [3,1,0,5,0,7,0,2,0,6] [] [] t31149 = true := by
  dsimp only [t31149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61006_ok,t61007_ok,t61008_ok,t61009_ok,t61010_ok]
  decide +kernel
def t31148 : CertTree := (.branch false t61001 [(2,t61002),(5,t61003),(6,t61004),(8,t61005)])
theorem t31148_ok : checkTreeNode 11 72 8 [3,1,0,5,7,0,0,2,0,6] [] [] t31148 = true := by
  dsimp only [t31148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61001_ok,t61002_ok,t61003_ok,t61004_ok,t61005_ok]
  decide +kernel
def t31147 : CertTree := (.dual 16 [(2,p 0x2a52505513c62902946),(1,p 0x1529282269a2948)] [])
theorem t31147_ok : checkTreeNode 11 72 8 [3,1,7,5,0,0,0,2,0,6] [] [] t31147 = true := by
  decide +kernel
def t31146 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t31146_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,0,2,0,6] [7] [] t31146 = true := by
  decide +kernel
def t31145 : CertTree := (.advance 7 9 t61000)
theorem t31145_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,0,2,6,7] [] [] t31145 = true := by
  dsimp only [t31145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61000_ok]
  decide +kernel
def t31144 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t31144_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,7,2,6,0] [] [] t31144 = true := by
  decide +kernel
def t31143 : CertTree := (.dual 10002 [(714,p 0x15294914a41524e62231482c518820c2),(715,p 0x15294914a41320e61a314824418820c2),(1428,p 0xa528294a),(3572,p 0x5294)] [])
theorem t31143_ok : checkTreeNode 11 72 8 [3,1,0,5,0,7,0,2,6,0] [] [] t31143 = true := by
  decide +kernel
def t31142 : CertTree := (.dual 10000 [(667,p 0x15294914a4154c831439882c518828c2),(666,p 0x15294914a413446314318824418820c2),(667,p 0xa528318c),(4667,p 0x5294)] [])
theorem t31142_ok : checkTreeNode 11 72 8 [3,1,0,5,7,0,0,2,6,0] [] [] t31142 = true := by
  decide +kernel
def t31141 : CertTree := (.conflictDup 1 3 7 9)
theorem t31141_ok : checkTreeNode 11 72 8 [3,1,7,5,0,0,0,2,6,0] [] [] t31141 = true := by
  decide +kernel
def t31140 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t31140_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,0,2,6,0] [7] [] t31140 = true := by
  decide +kernel
def t31139 : CertTree := (.branch false t60995 [(2,t60996),(4,t60997),(6,t60998),(8,t60999)])
theorem t31139_ok : checkTreeNode 11 72 8 [3,1,0,5,0,6,0,2,0,7] [] [] t31139 = true := by
  dsimp only [t31139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60995_ok,t60996_ok,t60997_ok,t60998_ok,t60999_ok]
  decide +kernel
def t31138 : CertTree := (.branch false t60990 [(2,t60991),(4,t60992),(6,t60993),(9,t60994)])
theorem t31138_ok : checkTreeNode 11 72 8 [3,1,0,5,0,6,0,2,7,0] [] [] t31138 = true := by
  dsimp only [t31138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60990_ok,t60991_ok,t60992_ok,t60993_ok,t60994_ok]
  decide +kernel
def t31137 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t31137_ok : checkTreeNode 11 72 8 [3,1,0,5,0,6,7,2,0,0] [] [] t31137 = true := by
  decide +kernel
def t31136 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t31136_ok : checkTreeNode 11 72 8 [3,1,0,5,7,6,0,2,0,0] [] [] t31136 = true := by
  decide +kernel
def t31135 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t31135_ok : checkTreeNode 11 72 8 [3,1,7,5,0,6,0,2,0,0] [] [] t31135 = true := by
  decide +kernel
def t31134 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t31134_ok : checkTreeNode 11 72 8 [3,1,0,5,0,6,0,2,0,0] [7] [] t31134 = true := by
  decide +kernel
def t31133 : CertTree := (.branch false t60985 [(2,t60986),(5,t60987),(6,t60988),(8,t60989)])
theorem t31133_ok : checkTreeNode 11 72 8 [3,1,0,5,6,0,0,2,0,7] [] [] t31133 = true := by
  dsimp only [t31133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60985_ok,t60986_ok,t60987_ok,t60988_ok,t60989_ok]
  decide +kernel
def t31132 : CertTree := (.branch false t60980 [(2,t60981),(5,t60982),(6,t60983),(9,t60984)])
theorem t31132_ok : checkTreeNode 11 72 8 [3,1,0,5,6,0,0,2,7,0] [] [] t31132 = true := by
  dsimp only [t31132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60980_ok,t60981_ok,t60982_ok,t60983_ok,t60984_ok]
  decide +kernel
def t31131 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t31131_ok : checkTreeNode 11 72 8 [3,1,0,5,6,0,7,2,0,0] [] [] t31131 = true := by
  decide +kernel
def t31130 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t31130_ok : checkTreeNode 11 72 8 [3,1,0,5,6,7,0,2,0,0] [] [] t31130 = true := by
  decide +kernel
def t31129 : CertTree := (.conflictDup 0 3 3 5)
theorem t31129_ok : checkTreeNode 11 72 8 [3,1,7,5,6,0,0,2,0,0] [] [] t31129 = true := by
  decide +kernel
def t31128 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t31128_ok : checkTreeNode 11 72 8 [3,1,0,5,6,0,0,2,0,0] [7] [] t31128 = true := by
  decide +kernel
def t13044 : CertTree := (.branch false t31146 [(2,t31147),(4,t31148),(5,t31149),(6,t31150),(8,t31151)])
theorem t13044_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,0,2,0,6] [] [] t13044 = true := by
  dsimp only [t13044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31146_ok,t31147_ok,t31148_ok,t31149_ok,t31150_ok,t31151_ok]
  decide +kernel
def t13043 : CertTree := (.branch false t31140 [(2,t31141),(4,t31142),(5,t31143),(6,t31144),(9,t31145)])
theorem t13043_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,0,2,6,0] [] [] t13043 = true := by
  dsimp only [t13043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31140_ok,t31141_ok,t31142_ok,t31143_ok,t31144_ok,t31145_ok]
  decide +kernel
def t13042 : CertTree := (.dual 10001 [(667,p 0x2aa94940a49c9a241482c518828c2),(666,p 0x2aa94940a49c89a314824418820c2),(1334,p 0x2a4a52)] [])
theorem t13042_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,6,2,0,0] [] [] t13042 = true := by
  decide +kernel
def t13041 : CertTree := (.branch false t31134 [(2,t31135),(4,t31136),(6,t31137),(8,t31138),(9,t31139)])
theorem t13041_ok : checkTreeNode 11 72 7 [3,1,0,5,0,6,0,2,0,0] [] [] t13041 = true := by
  dsimp only [t13041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31134_ok,t31135_ok,t31136_ok,t31137_ok,t31138_ok,t31139_ok]
  decide +kernel
def t13040 : CertTree := (.branch false t31128 [(2,t31129),(5,t31130),(6,t31131),(8,t31132),(9,t31133)])
theorem t13040_ok : checkTreeNode 11 72 7 [3,1,0,5,6,0,0,2,0,0] [] [] t13040 = true := by
  dsimp only [t13040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31128_ok,t31129_ok,t31130_ok,t31131_ok,t31132_ok,t31133_ok]
  decide +kernel
def t13039 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t13039_ok : checkTreeNode 11 72 7 [3,1,6,5,0,0,0,2,0,0] [] [] t13039 = true := by
  decide +kernel
def t13038 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t13038_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,0,2,0,0] [6] [] t13038 = true := by
  decide +kernel
def t4192 : CertTree := (.branch false t13038 [(2,t13039),(4,t13040),(5,t13041),(6,t13042),(8,t13043),(9,t13044)])
theorem t4192_ok : checkTreeNode 11 72 6 [3,1,0,5,0,0,0,2,0,0] [] [] t4192 = true := by
  dsimp only [t4192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13038_ok,t13039_ok,t13040_ok,t13041_ok,t13042_ok,t13043_ok,t13044_ok]
  decide +kernel
end Pure11L72
