import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t215401 : CertTree := (.conflictDup 1 3 8 10)
theorem t215401_ok : checkTreeNode 11 72 14 [2,1,13,7,5,4,11,10,8,6] [] [] t215401 = true := by
  decide +kernel
def t215400 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215400_ok : checkTreeNode 11 72 14 [2,1,0,7,5,4,11,10,8,6] [13] [] t215400 = true := by
  decide +kernel
def t197973 : CertTree := (.conflictDup 1 3 8 10)
theorem t197973_ok : checkTreeNode 11 72 13 [2,1,12,11,5,4,10,8,7,6] [] [] t197973 = true := by
  decide +kernel
def t197972 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t197972_ok : checkTreeNode 11 72 13 [2,1,0,11,5,4,10,8,7,6] [12] [] t197972 = true := by
  decide +kernel
def t197971 : CertTree := (.conflictDup 4 7 7 10)
theorem t197971_ok : checkTreeNode 11 72 13 [2,1,10,0,5,4,12,7,8,6] [] [] t197971 = true := by
  decide +kernel
def t197970 : CertTree := (.conflictDup 3 6 7 10)
theorem t197970_ok : checkTreeNode 11 72 13 [2,1,10,12,5,4,0,7,8,6] [] [] t197970 = true := by
  decide +kernel
def t197969 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t197969_ok : checkTreeNode 11 72 13 [2,1,10,0,5,4,0,7,8,6] [12] [] t197969 = true := by
  decide +kernel
def t197968 : CertTree := (.conflictDup 3 5 6 8)
theorem t197968_ok : checkTreeNode 11 72 13 [2,1,0,12,5,4,7,10,8,6] [] [] t197968 = true := by
  decide +kernel
def t197967 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t197967_ok : checkTreeNode 11 72 13 [2,1,12,0,5,4,7,10,8,6] [] [] t197967 = true := by
  decide +kernel
def t197966 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t197966_ok : checkTreeNode 11 72 13 [2,1,0,0,5,4,7,10,8,6] [12] [] t197966 = true := by
  decide +kernel
def t197965 : CertTree := (.conflictDup 3 7 7 10)
theorem t197965_ok : checkTreeNode 11 72 13 [2,1,0,10,5,4,7,12,8,6] [] [] t197965 = true := by
  decide +kernel
def t197964 : CertTree := (.conflictDup 0 3 3 5)
theorem t197964_ok : checkTreeNode 11 72 13 [2,1,12,10,5,4,7,0,8,6] [] [] t197964 = true := by
  decide +kernel
def t197963 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197963_ok : checkTreeNode 11 72 13 [2,1,0,10,5,4,7,0,8,6] [12] [] t197963 = true := by
  decide +kernel
def t197962 : CertTree := (.branch false t215400 [(2,t215401)])
theorem t197962_ok : checkTreeNode 11 72 13 [2,1,0,7,5,4,11,10,8,6] [] [] t197962 = true := by
  dsimp only [t197962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215400_ok,t215401_ok]
  decide +kernel
def t197961 : CertTree := (.conflictDup 4 7 7 10)
theorem t197961_ok : checkTreeNode 11 72 13 [2,1,10,0,5,4,12,6,8,7] [] [] t197961 = true := by
  decide +kernel
def t197960 : CertTree := (.conflictDup 3 6 7 10)
theorem t197960_ok : checkTreeNode 11 72 13 [2,1,10,12,5,4,0,6,8,7] [] [] t197960 = true := by
  decide +kernel
def t197959 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t197959_ok : checkTreeNode 11 72 13 [2,1,10,0,5,4,0,6,8,7] [12] [] t197959 = true := by
  decide +kernel
def t170025 : CertTree := (.branch false t197972 [(2,t197973)])
theorem t170025_ok : checkTreeNode 11 72 12 [2,1,0,11,5,4,10,8,7,6] [] [] t170025 = true := by
  dsimp only [t170025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197972_ok,t197973_ok]
  decide +kernel
def t170024 : CertTree := (.conflictDup 0 3 5 7)
theorem t170024_ok : checkTreeNode 11 72 12 [2,1,11,0,5,4,10,8,7,6] [] [] t170024 = true := by
  decide +kernel
def t170023 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170023_ok : checkTreeNode 11 72 12 [2,1,0,0,5,4,10,8,7,6] [11] [] t170023 = true := by
  decide +kernel
def t170022 : CertTree := (.conflictDup 3 6 6 8)
theorem t170022_ok : checkTreeNode 11 72 12 [2,1,0,10,5,4,8,11,7,6] [] [] t170022 = true := by
  decide +kernel
def t170021 : CertTree := (.conflictDup 1 3 5 7)
theorem t170021_ok : checkTreeNode 11 72 12 [2,1,11,10,5,4,8,0,7,6] [] [] t170021 = true := by
  decide +kernel
def t170020 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170020_ok : checkTreeNode 11 72 12 [2,1,0,10,5,4,8,0,7,6] [11] [] t170020 = true := by
  decide +kernel
def t170019 : CertTree := (.branch false t197969 [(3,t197970),(6,t197971)])
theorem t170019_ok : checkTreeNode 11 72 12 [2,1,10,0,5,4,0,7,8,6] [] [] t170019 = true := by
  dsimp only [t170019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197969_ok,t197970_ok,t197971_ok]
  decide +kernel
def t170018 : CertTree := (.branch false t197966 [(2,t197967),(3,t197968)])
theorem t170018_ok : checkTreeNode 11 72 12 [2,1,0,0,5,4,7,10,8,6] [] [] t170018 = true := by
  dsimp only [t170018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197966_ok,t197967_ok,t197968_ok]
  decide +kernel
def t170017 : CertTree := (.branch false t197963 [(2,t197964),(7,t197965)])
theorem t170017_ok : checkTreeNode 11 72 12 [2,1,0,10,5,4,7,0,8,6] [] [] t170017 = true := by
  dsimp only [t170017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197963_ok,t197964_ok,t197965_ok]
  decide +kernel
def t170016 : CertTree := (.advance 3 5 t197962)
theorem t170016_ok : checkTreeNode 11 72 12 [2,1,0,7,5,4,11,10,8,6] [] [] t170016 = true := by
  dsimp only [t170016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197962_ok]
  decide +kernel
def t170015 : CertTree := (.conflictDup 0 3 8 10)
theorem t170015_ok : checkTreeNode 11 72 12 [2,1,11,7,5,4,0,10,8,6] [] [] t170015 = true := by
  decide +kernel
def t170014 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170014_ok : checkTreeNode 11 72 12 [2,1,0,7,5,4,0,10,8,6] [11] [] t170014 = true := by
  decide +kernel
def t170013 : CertTree := (.conflictDup 3 6 6 8)
theorem t170013_ok : checkTreeNode 11 72 12 [2,1,0,10,5,4,11,8,6,7] [] [] t170013 = true := by
  decide +kernel
def t170012 : CertTree := (.conflictDup 2 4 7 10)
theorem t170012_ok : checkTreeNode 11 72 12 [2,1,11,10,5,4,0,8,6,7] [] [] t170012 = true := by
  decide +kernel
def t170011 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170011_ok : checkTreeNode 11 72 12 [2,1,0,10,5,4,0,8,6,7] [11] [] t170011 = true := by
  decide +kernel
def t170010 : CertTree := (.conflictDup 3 5 7 9)
theorem t170010_ok : checkTreeNode 11 72 12 [2,1,0,11,5,4,8,10,6,7] [] [] t170010 = true := by
  decide +kernel
def t170009 : CertTree := (.conflictDup 1 3 5 7)
theorem t170009_ok : checkTreeNode 11 72 12 [2,1,11,0,5,4,8,10,6,7] [] [] t170009 = true := by
  decide +kernel
def t170008 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170008_ok : checkTreeNode 11 72 12 [2,1,0,0,5,4,8,10,6,7] [11] [] t170008 = true := by
  decide +kernel
def t170007 : CertTree := (.conflictDup 4 7 7 9)
theorem t170007_ok : checkTreeNode 11 72 12 [2,1,0,10,5,4,8,11,6,7] [] [] t170007 = true := by
  decide +kernel
def t170006 : CertTree := (.conflictDup 1 3 5 7)
theorem t170006_ok : checkTreeNode 11 72 12 [2,1,11,10,5,4,8,0,6,7] [] [] t170006 = true := by
  decide +kernel
def t170005 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170005_ok : checkTreeNode 11 72 12 [2,1,0,10,5,4,8,0,6,7] [11] [] t170005 = true := by
  decide +kernel
def t170004 : CertTree := (.conflictDup 3 5 5 7)
theorem t170004_ok : checkTreeNode 11 72 12 [2,1,0,10,5,4,11,7,6,8] [] [] t170004 = true := by
  decide +kernel
def t170003 : CertTree := (.conflictDup 0 3 8 10)
theorem t170003_ok : checkTreeNode 11 72 12 [2,1,11,10,5,4,0,7,6,8] [] [] t170003 = true := by
  decide +kernel
def t170002 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170002_ok : checkTreeNode 11 72 12 [2,1,0,10,5,4,0,7,6,8] [11] [] t170002 = true := by
  decide +kernel
def t170001 : CertTree := (.branch false t197959 [(3,t197960),(6,t197961)])
theorem t170001_ok : checkTreeNode 11 72 12 [2,1,10,0,5,4,0,6,8,7] [] [] t170001 = true := by
  dsimp only [t170001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197959_ok,t197960_ok,t197961_ok]
  decide +kernel
def t133586 : CertTree := (.branch false t170023 [(2,t170024),(3,t170025)])
theorem t133586_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,10,8,7,6] [] [] t133586 = true := by
  dsimp only [t133586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170023_ok,t170024_ok,t170025_ok]
  decide +kernel
def t133585 : CertTree := (.conflictDup 3 5 7 9)
theorem t133585_ok : checkTreeNode 11 72 11 [2,1,0,10,5,4,0,8,7,6] [] [] t133585 = true := by
  decide +kernel
def t133584 : CertTree := (.conflictDup 0 3 8 10)
theorem t133584_ok : checkTreeNode 11 72 11 [2,1,10,0,5,4,0,8,7,6] [] [] t133584 = true := by
  decide +kernel
def t133583 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133583_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,0,8,7,6] [10] [] t133583 = true := by
  decide +kernel
def t133582 : CertTree := (.conflictDup 4 7 7 9)
theorem t133582_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,8,10,7,6] [] [] t133582 = true := by
  decide +kernel
def t133581 : CertTree := (.branch false t170020 [(2,t170021),(7,t170022)])
theorem t133581_ok : checkTreeNode 11 72 11 [2,1,0,10,5,4,8,0,7,6] [] [] t133581 = true := by
  dsimp only [t133581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170020_ok,t170021_ok,t170022_ok]
  decide +kernel
def t133580 : CertTree := (.conflictDup 0 3 8 10)
theorem t133580_ok : checkTreeNode 11 72 11 [2,1,10,0,5,4,8,0,7,6] [] [] t133580 = true := by
  decide +kernel
def t133579 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t133579_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,8,0,7,6] [10] [] t133579 = true := by
  decide +kernel
def t133578 : CertTree := (.conflictDup 5 7 8 10)
theorem t133578_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,10,7,8,6] [] [] t133578 = true := by
  decide +kernel
def t133577 : CertTree := (.conflictDup 3 5 7 9)
theorem t133577_ok : checkTreeNode 11 72 11 [2,1,0,10,5,4,0,7,8,6] [] [] t133577 = true := by
  decide +kernel
def t133576 : CertTree := (.advance 1 3 t170019)
theorem t133576_ok : checkTreeNode 11 72 11 [2,1,10,0,5,4,0,7,8,6] [] [] t133576 = true := by
  dsimp only [t133576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170019_ok]
  decide +kernel
def t133575 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133575_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,0,7,8,6] [10] [] t133575 = true := by
  decide +kernel
def t133574 : CertTree := (.conflictDup 4 7 7 9)
theorem t133574_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,8,7,10,6] [] [] t133574 = true := by
  decide +kernel
def t133573 : CertTree := (.conflictDup 3 5 6 8)
theorem t133573_ok : checkTreeNode 11 72 11 [2,1,0,10,5,4,8,7,0,6] [] [] t133573 = true := by
  decide +kernel
def t133572 : CertTree := (.dual 20 [(1,p 0x2a5250292714930a49488e41862083102),(5,p 0xa4a42108)] [])
theorem t133572_ok : checkTreeNode 11 72 11 [2,1,10,0,5,4,8,7,0,6] [] [] t133572 = true := by
  decide +kernel
def t133571 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t133571_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,8,7,0,6] [10] [] t133571 = true := by
  decide +kernel
def t133570 : CertTree := (.conflictDup 3 6 7 9)
theorem t133570_ok : checkTreeNode 11 72 11 [2,1,0,8,5,4,0,7,10,6] [] [] t133570 = true := by
  decide +kernel
def t133569 : CertTree := (.conflictDup 3 6 6 8)
theorem t133569_ok : checkTreeNode 11 72 11 [2,1,0,8,5,4,10,7,0,6] [] [] t133569 = true := by
  decide +kernel
def t133568 : CertTree := (.conflictDup 0 3 3 5)
theorem t133568_ok : checkTreeNode 11 72 11 [2,1,10,8,5,4,0,7,0,6] [] [] t133568 = true := by
  decide +kernel
def t133567 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t133567_ok : checkTreeNode 11 72 11 [2,1,0,8,5,4,0,7,0,6] [10] [] t133567 = true := by
  decide +kernel
def t133566 : CertTree := (.advance 5 7 t170018)
theorem t133566_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,7,10,8,6] [] [] t133566 = true := by
  dsimp only [t133566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170018_ok]
  decide +kernel
def t133565 : CertTree := (.advance 5 7 t170017)
theorem t133565_ok : checkTreeNode 11 72 11 [2,1,0,10,5,4,7,0,8,6] [] [] t133565 = true := by
  dsimp only [t133565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170017_ok]
  decide +kernel
def t133564 : CertTree := (.conflictDup 1 3 5 7)
theorem t133564_ok : checkTreeNode 11 72 11 [2,1,10,0,5,4,7,0,8,6] [] [] t133564 = true := by
  decide +kernel
def t133563 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t133563_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,7,0,8,6] [10] [] t133563 = true := by
  decide +kernel
def t133562 : CertTree := (.branch false t170014 [(2,t170015),(6,t170016)])
theorem t133562_ok : checkTreeNode 11 72 11 [2,1,0,7,5,4,0,10,8,6] [] [] t133562 = true := by
  dsimp only [t133562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170014_ok,t170015_ok,t170016_ok]
  decide +kernel
def t133561 : CertTree := (.conflictDup 5 7 8 10)
theorem t133561_ok : checkTreeNode 11 72 11 [2,1,0,7,5,4,10,0,8,6] [] [] t133561 = true := by
  decide +kernel
def t133560 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t133560_ok : checkTreeNode 11 72 11 [2,1,10,7,5,4,0,0,8,6] [] [] t133560 = true := by
  decide +kernel
def t133559 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133559_ok : checkTreeNode 11 72 11 [2,1,0,7,5,4,0,0,8,6] [10] [] t133559 = true := by
  decide +kernel
def t133558 : CertTree := (.conflictDup 5 7 7 9)
theorem t133558_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,10,8,6,7] [] [] t133558 = true := by
  decide +kernel
def t133557 : CertTree := (.branch false t170011 [(2,t170012),(6,t170013)])
theorem t133557_ok : checkTreeNode 11 72 11 [2,1,0,10,5,4,0,8,6,7] [] [] t133557 = true := by
  dsimp only [t133557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170011_ok,t170012_ok,t170013_ok]
  decide +kernel
def t133556 : CertTree := (.conflictDup 0 3 8 10)
theorem t133556_ok : checkTreeNode 11 72 11 [2,1,10,0,5,4,0,8,6,7] [] [] t133556 = true := by
  decide +kernel
def t133555 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133555_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,0,8,6,7] [10] [] t133555 = true := by
  decide +kernel
def t133554 : CertTree := (.branch false t170008 [(2,t170009),(3,t170010)])
theorem t133554_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,8,10,6,7] [] [] t133554 = true := by
  dsimp only [t133554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170008_ok,t170009_ok,t170010_ok]
  decide +kernel
def t133553 : CertTree := (.branch false t170005 [(2,t170006),(7,t170007)])
theorem t133553_ok : checkTreeNode 11 72 11 [2,1,0,10,5,4,8,0,6,7] [] [] t133553 = true := by
  dsimp only [t133553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170005_ok,t170006_ok,t170007_ok]
  decide +kernel
def t133552 : CertTree := (.conflictDup 0 3 8 10)
theorem t133552_ok : checkTreeNode 11 72 11 [2,1,10,0,5,4,8,0,6,7] [] [] t133552 = true := by
  decide +kernel
def t133551 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t133551_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,8,0,6,7] [10] [] t133551 = true := by
  decide +kernel
def t133550 : CertTree := (.conflictDup 5 7 8 10)
theorem t133550_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,10,7,6,8] [] [] t133550 = true := by
  decide +kernel
def t133549 : CertTree := (.branch false t170002 [(2,t170003),(6,t170004)])
theorem t133549_ok : checkTreeNode 11 72 11 [2,1,0,10,5,4,0,7,6,8] [] [] t133549 = true := by
  dsimp only [t133549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170002_ok,t170003_ok,t170004_ok]
  decide +kernel
def t133548 : CertTree := (.conflictDup 0 3 7 9)
theorem t133548_ok : checkTreeNode 11 72 11 [2,1,10,0,5,4,0,7,6,8] [] [] t133548 = true := by
  decide +kernel
def t133547 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133547_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,0,7,6,8] [10] [] t133547 = true := by
  decide +kernel
def t133546 : CertTree := (.conflictDup 4 7 7 9)
theorem t133546_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,7,10,6,8] [] [] t133546 = true := by
  decide +kernel
def t133545 : CertTree := (.dual 12 [(1,p 0x152907148309414420834618830c2)] [])
theorem t133545_ok : checkTreeNode 11 72 11 [2,1,0,10,5,4,7,0,6,8] [] [] t133545 = true := by
  decide +kernel
def t133544 : CertTree := (.conflictDup 1 3 5 7)
theorem t133544_ok : checkTreeNode 11 72 11 [2,1,10,0,5,4,7,0,6,8] [] [] t133544 = true := by
  decide +kernel
def t133543 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t133543_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,7,0,6,8] [10] [] t133543 = true := by
  decide +kernel
def t133542 : CertTree := (.conflictDup 5 7 7 9)
theorem t133542_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,10,6,8,7] [] [] t133542 = true := by
  decide +kernel
def t133541 : CertTree := (.conflictDup 3 5 8 10)
theorem t133541_ok : checkTreeNode 11 72 11 [2,1,0,10,5,4,0,6,8,7] [] [] t133541 = true := by
  decide +kernel
def t133540 : CertTree := (.advance 1 3 t170001)
theorem t133540_ok : checkTreeNode 11 72 11 [2,1,10,0,5,4,0,6,8,7] [] [] t133540 = true := by
  dsimp only [t133540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170001_ok]
  decide +kernel
def t133539 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133539_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,0,6,8,7] [10] [] t133539 = true := by
  decide +kernel
def t133538 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t133538_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,10,6,7,8] [] [] t133538 = true := by
  decide +kernel
def t133537 : CertTree := (.conflictDup 3 5 8 10)
theorem t133537_ok : checkTreeNode 11 72 11 [2,1,0,10,5,4,0,6,7,8] [] [] t133537 = true := by
  decide +kernel
def t133536 : CertTree := (.conflictDup 0 3 7 9)
theorem t133536_ok : checkTreeNode 11 72 11 [2,1,10,0,5,4,0,6,7,8] [] [] t133536 = true := by
  decide +kernel
def t133535 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133535_ok : checkTreeNode 11 72 11 [2,1,0,0,5,4,0,6,7,8] [10] [] t133535 = true := by
  decide +kernel
def t94044 : CertTree := (.branch false t133583 [(2,t133584),(3,t133585),(6,t133586)])
theorem t94044_ok : checkTreeNode 11 72 10 [2,1,0,0,5,4,0,8,7,6] [] [] t94044 = true := by
  dsimp only [t94044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133583_ok,t133584_ok,t133585_ok,t133586_ok]
  decide +kernel
def t94043 : CertTree := (.branch false t133579 [(2,t133580),(3,t133581),(7,t133582)])
theorem t94043_ok : checkTreeNode 11 72 10 [2,1,0,0,5,4,8,0,7,6] [] [] t94043 = true := by
  dsimp only [t94043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133579_ok,t133580_ok,t133581_ok,t133582_ok]
  decide +kernel
def t94042 : CertTree := (.branch false t133575 [(2,t133576),(3,t133577),(6,t133578)])
theorem t94042_ok : checkTreeNode 11 72 10 [2,1,0,0,5,4,0,7,8,6] [] [] t94042 = true := by
  dsimp only [t94042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133575_ok,t133576_ok,t133577_ok,t133578_ok]
  decide +kernel
def t94041 : CertTree := (.branch false t133571 [(2,t133572),(3,t133573),(8,t133574)])
theorem t94041_ok : checkTreeNode 11 72 10 [2,1,0,0,5,4,8,7,0,6] [] [] t94041 = true := by
  dsimp only [t94041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133571_ok,t133572_ok,t133573_ok,t133574_ok]
  decide +kernel
def t94040 : CertTree := (.branch false t133567 [(2,t133568),(6,t133569),(8,t133570)])
theorem t94040_ok : checkTreeNode 11 72 10 [2,1,0,8,5,4,0,7,0,6] [] [] t94040 = true := by
  dsimp only [t94040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133567_ok,t133568_ok,t133569_ok,t133570_ok]
  decide +kernel
def t94039 : CertTree := (.branch false t133563 [(2,t133564),(3,t133565),(7,t133566)])
theorem t94039_ok : checkTreeNode 11 72 10 [2,1,0,0,5,4,7,0,8,6] [] [] t94039 = true := by
  dsimp only [t94039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133563_ok,t133564_ok,t133565_ok,t133566_ok]
  decide +kernel
def t94038 : CertTree := (.branch false t133559 [(2,t133560),(6,t133561),(7,t133562)])
theorem t94038_ok : checkTreeNode 11 72 10 [2,1,0,7,5,4,0,0,8,6] [] [] t94038 = true := by
  dsimp only [t94038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133559_ok,t133560_ok,t133561_ok,t133562_ok]
  decide +kernel
def t94037 : CertTree := (.branch false t133555 [(2,t133556),(3,t133557),(6,t133558)])
theorem t94037_ok : checkTreeNode 11 72 10 [2,1,0,0,5,4,0,8,6,7] [] [] t94037 = true := by
  dsimp only [t94037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133555_ok,t133556_ok,t133557_ok,t133558_ok]
  decide +kernel
def t94036 : CertTree := (.branch false t133551 [(2,t133552),(3,t133553),(7,t133554)])
theorem t94036_ok : checkTreeNode 11 72 10 [2,1,0,0,5,4,8,0,6,7] [] [] t94036 = true := by
  dsimp only [t94036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133551_ok,t133552_ok,t133553_ok,t133554_ok]
  decide +kernel
def t94035 : CertTree := (.branch false t133547 [(2,t133548),(3,t133549),(6,t133550)])
theorem t94035_ok : checkTreeNode 11 72 10 [2,1,0,0,5,4,0,7,6,8] [] [] t94035 = true := by
  dsimp only [t94035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133547_ok,t133548_ok,t133549_ok,t133550_ok]
  decide +kernel
def t94034 : CertTree := (.branch false t133543 [(2,t133544),(3,t133545),(7,t133546)])
theorem t94034_ok : checkTreeNode 11 72 10 [2,1,0,0,5,4,7,0,6,8] [] [] t94034 = true := by
  dsimp only [t94034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133543_ok,t133544_ok,t133545_ok,t133546_ok]
  decide +kernel
def t94033 : CertTree := (.branch false t133539 [(2,t133540),(3,t133541),(6,t133542)])
theorem t94033_ok : checkTreeNode 11 72 10 [2,1,0,0,5,4,0,6,8,7] [] [] t94033 = true := by
  dsimp only [t94033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133539_ok,t133540_ok,t133541_ok,t133542_ok]
  decide +kernel
def t94032 : CertTree := (.branch false t133535 [(2,t133536),(3,t133537),(6,t133538)])
theorem t94032_ok : checkTreeNode 11 72 10 [2,1,0,0,5,4,0,6,7,8] [] [] t94032 = true := by
  dsimp only [t94032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133535_ok,t133536_ok,t133537_ok,t133538_ok]
  decide +kernel
def t57094 : CertTree := (.advance 4 6 t94044)
theorem t57094_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,0,8,7,6] [] [] t57094 = true := by
  dsimp only [t57094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94044_ok]
  decide +kernel
def t57093 : CertTree := (.advance 4 6 t94043)
theorem t57093_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,8,0,7,6] [] [] t57093 = true := by
  dsimp only [t57093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94043_ok]
  decide +kernel
def t57092 : CertTree := (.conflictDup 3 5 8 10)
theorem t57092_ok : checkTreeNode 11 72 9 [2,1,0,8,5,4,0,0,7,6] [] [] t57092 = true := by
  decide +kernel
def t57091 : CertTree := (.conflictDup 1 3 4 6)
theorem t57091_ok : checkTreeNode 11 72 9 [2,1,8,0,5,4,0,0,7,6] [] [] t57091 = true := by
  decide +kernel
def t57090 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t57090_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,0,0,7,6] [8] [] t57090 = true := by
  decide +kernel
def t57089 : CertTree := (.advance 4 6 t94042)
theorem t57089_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,0,7,8,6] [] [] t57089 = true := by
  dsimp only [t57089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94042_ok]
  decide +kernel
def t57088 : CertTree := (.advance 4 6 t94041)
theorem t57088_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,8,7,0,6] [] [] t57088 = true := by
  dsimp only [t57088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94041_ok]
  decide +kernel
def t57087 : CertTree := (.advance 4 6 t94040)
theorem t57087_ok : checkTreeNode 11 72 9 [2,1,0,8,5,4,0,7,0,6] [] [] t57087 = true := by
  dsimp only [t57087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94040_ok]
  decide +kernel
def t57086 : CertTree := (.conflictDup 1 3 4 6)
theorem t57086_ok : checkTreeNode 11 72 9 [2,1,8,0,5,4,0,7,0,6] [] [] t57086 = true := by
  decide +kernel
def t57085 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t57085_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,0,7,0,6] [8] [] t57085 = true := by
  decide +kernel
def t57084 : CertTree := (.advance 4 6 t94039)
theorem t57084_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,7,0,8,6] [] [] t57084 = true := by
  dsimp only [t57084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94039_ok]
  decide +kernel
def t57083 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t57083_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,7,8,0,6] [] [] t57083 = true := by
  decide +kernel
def t57082 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t57082_ok : checkTreeNode 11 72 9 [2,1,0,8,5,4,7,0,0,6] [] [] t57082 = true := by
  decide +kernel
def t57081 : CertTree := (.conflictDup 0 3 5 7)
theorem t57081_ok : checkTreeNode 11 72 9 [2,1,8,0,5,4,7,0,0,6] [] [] t57081 = true := by
  decide +kernel
def t57080 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t57080_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,7,0,0,6] [8] [] t57080 = true := by
  decide +kernel
def t57079 : CertTree := (.advance 4 6 t94038)
theorem t57079_ok : checkTreeNode 11 72 9 [2,1,0,7,5,4,0,0,8,6] [] [] t57079 = true := by
  dsimp only [t57079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94038_ok]
  decide +kernel
def t57078 : CertTree := (.dual 9999 [(417,p 0x54a4a0a94730939441c834618830c2),(416,p 0x54a4a0a92730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t57078_ok : checkTreeNode 11 72 9 [2,1,0,7,5,4,0,8,0,6] [] [] t57078 = true := by
  decide +kernel
def t57077 : CertTree := (.conflictDup 3 5 5 7)
theorem t57077_ok : checkTreeNode 11 72 9 [2,1,0,7,5,4,8,0,0,6] [] [] t57077 = true := by
  decide +kernel
def t57076 : CertTree := (.conflictDup 1 3 4 6)
theorem t57076_ok : checkTreeNode 11 72 9 [2,1,8,7,5,4,0,0,0,6] [] [] t57076 = true := by
  decide +kernel
def t57075 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t57075_ok : checkTreeNode 11 72 9 [2,1,0,7,5,4,0,0,0,6] [8] [] t57075 = true := by
  decide +kernel
def t57074 : CertTree := (.advance 4 6 t94037)
theorem t57074_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,0,8,6,7] [] [] t57074 = true := by
  dsimp only [t57074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94037_ok]
  decide +kernel
def t57073 : CertTree := (.advance 4 6 t94036)
theorem t57073_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,8,0,6,7] [] [] t57073 = true := by
  dsimp only [t57073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94036_ok]
  decide +kernel
def t57072 : CertTree := (.conflictDup 3 5 8 10)
theorem t57072_ok : checkTreeNode 11 72 9 [2,1,0,8,5,4,0,0,6,7] [] [] t57072 = true := by
  decide +kernel
def t57071 : CertTree := (.conflictDup 1 3 4 6)
theorem t57071_ok : checkTreeNode 11 72 9 [2,1,8,0,5,4,0,0,6,7] [] [] t57071 = true := by
  decide +kernel
def t57070 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t57070_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,0,0,6,7] [8] [] t57070 = true := by
  decide +kernel
def t57069 : CertTree := (.advance 4 6 t94035)
theorem t57069_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,0,7,6,8] [] [] t57069 = true := by
  dsimp only [t57069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94035_ok]
  decide +kernel
def t57068 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57068_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,8,7,6,0] [] [] t57068 = true := by
  decide +kernel
def t57067 : CertTree := (.conflictDup 3 5 7 9)
theorem t57067_ok : checkTreeNode 11 72 9 [2,1,0,8,5,4,0,7,6,0] [] [] t57067 = true := by
  decide +kernel
def t57066 : CertTree := (.conflictDup 1 3 4 6)
theorem t57066_ok : checkTreeNode 11 72 9 [2,1,8,0,5,4,0,7,6,0] [] [] t57066 = true := by
  decide +kernel
def t57065 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t57065_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,0,7,6,0] [8] [] t57065 = true := by
  decide +kernel
def t57064 : CertTree := (.advance 4 6 t94034)
theorem t57064_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,7,0,6,8] [] [] t57064 = true := by
  dsimp only [t57064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94034_ok]
  decide +kernel
def t57063 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57063_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,7,8,6,0] [] [] t57063 = true := by
  decide +kernel
def t57062 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57062_ok : checkTreeNode 11 72 9 [2,1,0,8,5,4,7,0,6,0] [] [] t57062 = true := by
  decide +kernel
def t57061 : CertTree := (.conflictDup 0 3 5 7)
theorem t57061_ok : checkTreeNode 11 72 9 [2,1,8,0,5,4,7,0,6,0] [] [] t57061 = true := by
  decide +kernel
def t57060 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57060_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,7,0,6,0] [8] [] t57060 = true := by
  decide +kernel
def t57059 : CertTree := (.advance 4 6 t94033)
theorem t57059_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,0,6,8,7] [] [] t57059 = true := by
  dsimp only [t57059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94033_ok]
  decide +kernel
def t57058 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa94940b1c318818c2)] [])
theorem t57058_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,8,6,0,7] [] [] t57058 = true := by
  decide +kernel
def t57057 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t57057_ok : checkTreeNode 11 72 9 [2,1,0,8,5,4,0,6,0,7] [] [] t57057 = true := by
  decide +kernel
def t57056 : CertTree := (.conflictDup 1 3 4 6)
theorem t57056_ok : checkTreeNode 11 72 9 [2,1,8,0,5,4,0,6,0,7] [] [] t57056 = true := by
  decide +kernel
def t57055 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t57055_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,0,6,0,7] [8] [] t57055 = true := by
  decide +kernel
def t57054 : CertTree := (.advance 4 6 t94032)
theorem t57054_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,0,6,7,8] [] [] t57054 = true := by
  dsimp only [t57054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94032_ok]
  decide +kernel
def t57053 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57053_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,8,6,7,0] [] [] t57053 = true := by
  decide +kernel
def t57052 : CertTree := (.conflictDup 3 5 7 9)
theorem t57052_ok : checkTreeNode 11 72 9 [2,1,0,8,5,4,0,6,7,0] [] [] t57052 = true := by
  decide +kernel
def t57051 : CertTree := (.conflictDup 1 3 4 6)
theorem t57051_ok : checkTreeNode 11 72 9 [2,1,8,0,5,4,0,6,7,0] [] [] t57051 = true := by
  decide +kernel
def t57050 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t57050_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,0,6,7,0] [8] [] t57050 = true := by
  decide +kernel
def t57049 : CertTree := (.conflictDup 4 7 8 10)
theorem t57049_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,6,0,8,7] [] [] t57049 = true := by
  decide +kernel
def t57048 : CertTree := (.dual 10002 [(741,p 0x54a4a0524e252612928f2c518828c2),(370,p 0x15292812938d1c318818c2),(741,p 0xa92940b1c318818c2)] [])
theorem t57048_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,6,8,0,7] [] [] t57048 = true := by
  decide +kernel
def t57047 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t57047_ok : checkTreeNode 11 72 9 [2,1,0,8,5,4,6,0,0,7] [] [] t57047 = true := by
  decide +kernel
def t57046 : CertTree := (.conflictDup 1 3 4 6)
theorem t57046_ok : checkTreeNode 11 72 9 [2,1,8,0,5,4,6,0,0,7] [] [] t57046 = true := by
  decide +kernel
def t57045 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t57045_ok : checkTreeNode 11 72 9 [2,1,0,0,5,4,6,0,0,7] [8] [] t57045 = true := by
  decide +kernel
def t29327 : CertTree := (.branch false t57090 [(2,t57091),(3,t57092),(6,t57093),(7,t57094)])
theorem t29327_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,0,0,7,6] [] [] t29327 = true := by
  dsimp only [t29327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57090_ok,t57091_ok,t57092_ok,t57093_ok,t57094_ok]
  decide +kernel
def t29326 : CertTree := (.branch false t57085 [(2,t57086),(3,t57087),(6,t57088),(8,t57089)])
theorem t29326_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,0,7,0,6] [] [] t29326 = true := by
  dsimp only [t29326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57085_ok,t57086_ok,t57087_ok,t57088_ok,t57089_ok]
  decide +kernel
def t29325 : CertTree := (.branch false t57080 [(2,t57081),(3,t57082),(7,t57083),(8,t57084)])
theorem t29325_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,7,0,0,6] [] [] t29325 = true := by
  dsimp only [t29325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57080_ok,t57081_ok,t57082_ok,t57083_ok,t57084_ok]
  decide +kernel
def t29324 : CertTree := (.branch false t57075 [(2,t57076),(6,t57077),(7,t57078),(8,t57079)])
theorem t29324_ok : checkTreeNode 11 72 8 [2,1,0,7,5,4,0,0,0,6] [] [] t29324 = true := by
  dsimp only [t29324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57075_ok,t57076_ok,t57077_ok,t57078_ok,t57079_ok]
  decide +kernel
def t29323 : CertTree := (.dual 9999 [(833,p 0xaaa88e730739468c41862083102),(6667,p 0x9a239ce)] [])
theorem t29323_ok : checkTreeNode 11 72 8 [2,1,7,0,5,4,0,0,0,6] [] [] t29323 = true := by
  decide +kernel
def t29322 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t29322_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,0,0,0,6] [7] [] t29322 = true := by
  decide +kernel
def t29321 : CertTree := (.branch false t57070 [(2,t57071),(3,t57072),(6,t57073),(7,t57074)])
theorem t29321_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,0,0,6,7] [] [] t29321 = true := by
  dsimp only [t29321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57070_ok,t57071_ok,t57072_ok,t57073_ok,t57074_ok]
  decide +kernel
def t29320 : CertTree := (.branch false t57065 [(2,t57066),(3,t57067),(6,t57068),(9,t57069)])
theorem t29320_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,0,7,6,0] [] [] t29320 = true := by
  dsimp only [t29320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57065_ok,t57066_ok,t57067_ok,t57068_ok,t57069_ok]
  decide +kernel
def t29319 : CertTree := (.branch false t57060 [(2,t57061),(3,t57062),(7,t57063),(9,t57064)])
theorem t29319_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,7,0,6,0] [] [] t29319 = true := by
  dsimp only [t29319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57060_ok,t57061_ok,t57062_ok,t57063_ok,t57064_ok]
  decide +kernel
def t29318 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t29318_ok : checkTreeNode 11 72 8 [2,1,0,7,5,4,0,0,6,0] [] [] t29318 = true := by
  decide +kernel
def t29317 : CertTree := (.dual 10002 [(244,p 0x1529492a992730739478c41862083102),(732,p 0x2a52924cf1ce61a2106),(2683,p 0xa94a4933c73982108),(731,p 0x2a52924c739c2108),(488,p 0xa94a48739c2108)] [])
theorem t29317_ok : checkTreeNode 11 72 8 [2,1,7,0,5,4,0,0,6,0] [] [] t29317 = true := by
  decide +kernel
def t29316 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t29316_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,0,0,6,0] [7] [] t29316 = true := by
  decide +kernel
def t29315 : CertTree := (.branch false t57055 [(2,t57056),(3,t57057),(6,t57058),(8,t57059)])
theorem t29315_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,0,6,0,7] [] [] t29315 = true := by
  dsimp only [t29315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57055_ok,t57056_ok,t57057_ok,t57058_ok,t57059_ok]
  decide +kernel
def t29314 : CertTree := (.branch false t57050 [(2,t57051),(3,t57052),(6,t57053),(9,t57054)])
theorem t29314_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,0,6,7,0] [] [] t29314 = true := by
  dsimp only [t29314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57050_ok,t57051_ok,t57052_ok,t57053_ok,t57054_ok]
  decide +kernel
def t29313 : CertTree := (.dual 9998 [(571,p 0x1554a4a0524e292614928f34618830c2),(858,p 0x2aa94940d1c318818c2),(285,p 0x1529290e18c4),(286,p 0x2a4a52),(2857,p 0x5294)] [])
theorem t29313_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,7,6,0,0] [] [] t29313 = true := by
  decide +kernel
def t29312 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29312_ok : checkTreeNode 11 72 8 [2,1,0,7,5,4,0,6,0,0] [] [] t29312 = true := by
  decide +kernel
def t29311 : CertTree := (.dual 9996 [(714,p 0x1554a4a0a94730a39478e41862083102),(715,p 0xaaa4a50),(3571,p 0x5294)] [])
theorem t29311_ok : checkTreeNode 11 72 8 [2,1,7,0,5,4,0,6,0,0] [] [] t29311 = true := by
  decide +kernel
def t29310 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t29310_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,0,6,0,0] [7] [] t29310 = true := by
  decide +kernel
def t29309 : CertTree := (.branch false t57045 [(2,t57046),(3,t57047),(7,t57048),(8,t57049)])
theorem t29309_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,6,0,0,7] [] [] t29309 = true := by
  dsimp only [t29309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57045_ok,t57046_ok,t57047_ok,t57048_ok,t57049_ok]
  decide +kernel
def t29308 : CertTree := (.dual 9997 [(175,p 0x1529492a520e29061482913c718838c2),(351,p 0x1529492a520e290614829134618830c2),(1053,p 0x54a524990838b1c318818c2)] [])
theorem t29308_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,6,0,7,0] [] [] t29308 = true := by
  decide +kernel
def t29307 : CertTree := (.dual 9998 [(571,p 0x1554a4a0524e292614928f34618830c2),(858,p 0x2aa94940d1c318818c2),(285,p 0x1529290e18c4),(286,p 0x2a4a52),(2857,p 0x5294)] [])
theorem t29307_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,6,7,0,0] [] [] t29307 = true := by
  decide +kernel
def t29306 : CertTree := (.dual 10002 [(370,p 0x155552907128308414420834618830c2),(618,p 0x55554a41c420c2c518828c2),(308,p 0xaaa4a10),(741,p 0xaaa4210),(617,p 0xaa64210),(679,p 0x2a4a52)] [])
theorem t29306_ok : checkTreeNode 11 72 8 [2,1,0,7,5,4,6,0,0,0] [] [] t29306 = true := by
  decide +kernel
def t29305 : CertTree := (.conflictDup 0 3 5 7)
theorem t29305_ok : checkTreeNode 11 72 8 [2,1,7,0,5,4,6,0,0,0] [] [] t29305 = true := by
  decide +kernel
def t29304 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f34518828c2),(2,p 0x15555290710830d2c418820c2),(2,p 0x2aa94840b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t29304_ok : checkTreeNode 11 72 8 [2,1,0,0,5,4,6,0,0,0] [7] [] t29304 = true := by
  decide +kernel
def t12185 : CertTree := (.branch false t29322 [(2,t29323),(3,t29324),(6,t29325),(7,t29326),(8,t29327)])
theorem t12185_ok : checkTreeNode 11 72 7 [2,1,0,0,5,4,0,0,0,6] [] [] t12185 = true := by
  dsimp only [t12185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29322_ok,t29323_ok,t29324_ok,t29325_ok,t29326_ok,t29327_ok]
  decide +kernel
def t12184 : CertTree := (.branch false t29316 [(2,t29317),(3,t29318),(6,t29319),(7,t29320),(9,t29321)])
theorem t12184_ok : checkTreeNode 11 72 7 [2,1,0,0,5,4,0,0,6,0] [] [] t12184 = true := by
  dsimp only [t12184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29316_ok,t29317_ok,t29318_ok,t29319_ok,t29320_ok,t29321_ok]
  decide +kernel
def t12183 : CertTree := (.branch false t29310 [(2,t29311),(3,t29312),(6,t29313),(8,t29314),(9,t29315)])
theorem t12183_ok : checkTreeNode 11 72 7 [2,1,0,0,5,4,0,6,0,0] [] [] t12183 = true := by
  dsimp only [t12183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29310_ok,t29311_ok,t29312_ok,t29313_ok,t29314_ok,t29315_ok]
  decide +kernel
def t12182 : CertTree := (.branch false t29304 [(2,t29305),(3,t29306),(7,t29307),(8,t29308),(9,t29309)])
theorem t12182_ok : checkTreeNode 11 72 7 [2,1,0,0,5,4,6,0,0,0] [] [] t12182 = true := by
  dsimp only [t12182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29304_ok,t29305_ok,t29306_ok,t29307_ok,t29308_ok,t29309_ok]
  decide +kernel
def t12181 : CertTree := (.dual 9997 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2aaa239ce),(833,p 0xaa64210),(833,p 0x2a4a52)] [])
theorem t12181_ok : checkTreeNode 11 72 7 [2,1,0,6,5,4,0,0,0,0] [] [] t12181 = true := by
  decide +kernel
def t12180 : CertTree := (.conflictDup 0 3 4 6)
theorem t12180_ok : checkTreeNode 11 72 7 [2,1,6,0,5,4,0,0,0,0] [] [] t12180 = true := by
  decide +kernel
def t12179 : CertTree := (.dual 30 [(1,p 0x55555528e610728f34518828c2),(2,p 0x55555520e60e728d2c418820c2),(2,p 0x2aaaa78e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t12179_ok : checkTreeNode 11 72 7 [2,1,0,0,5,4,0,0,0,0] [6] [] t12179 = true := by
  decide +kernel
def t3821 : CertTree := (.branch false t12179 [(2,t12180),(3,t12181),(6,t12182),(7,t12183),(8,t12184),(9,t12185)])
theorem t3821_ok : checkTreeNode 11 72 6 [2,1,0,0,5,4,0,0,0,0] [] [] t3821 = true := by
  dsimp only [t3821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12179_ok,t12180_ok,t12181_ok,t12182_ok,t12183_ok,t12184_ok,t12185_ok]
  decide +kernel
end Pure11L72
