import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224035 : CertTree := (.conflictDup 4 6 6 9)
theorem t224035_ok : checkTreeNode 11 72 15 [5,1,0,2,7,14,10,3,8,4] [] [] t224035 = true := by
  decide +kernel
def t224034 : CertTree := (.conflictDup 1 3 7 10)
theorem t224034_ok : checkTreeNode 11 72 15 [5,1,14,2,7,0,10,3,8,4] [] [] t224034 = true := by
  decide +kernel
def t224033 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224033_ok : checkTreeNode 11 72 15 [5,1,0,2,7,0,10,3,8,4] [14] [] t224033 = true := by
  decide +kernel
def t224032 : CertTree := (.conflictDup 1 3 7 10)
theorem t224032_ok : checkTreeNode 11 72 15 [5,1,14,2,7,10,13,3,8,4] [] [] t224032 = true := by
  decide +kernel
def t224031 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224031_ok : checkTreeNode 11 72 15 [5,1,0,2,7,10,13,3,8,4] [14] [] t224031 = true := by
  decide +kernel
def t224030 : CertTree := (.conflictDup 2 4 7 10)
theorem t224030_ok : checkTreeNode 11 72 15 [4,1,14,2,9,8,12,3,7,6] [] [] t224030 = true := by
  decide +kernel
def t224029 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224029_ok : checkTreeNode 11 72 15 [4,1,0,2,9,8,12,3,7,6] [14] [] t224029 = true := by
  decide +kernel
def t215702 : CertTree := (.branch false t224033 [(2,t224034),(5,t224035)])
theorem t215702_ok : checkTreeNode 11 72 14 [5,1,0,2,7,0,10,3,8,4] [] [] t215702 = true := by
  dsimp only [t215702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224033_ok,t224034_ok,t224035_ok]
  decide +kernel
def t215701 : CertTree := (.branch false t224031 [(2,t224032)])
theorem t215701_ok : checkTreeNode 11 72 14 [5,1,0,2,7,10,13,3,8,4] [] [] t215701 = true := by
  dsimp only [t215701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224031_ok,t224032_ok]
  decide +kernel
def t215700 : CertTree := (.conflictDup 2 4 7 10)
theorem t215700_ok : checkTreeNode 11 72 14 [5,1,13,2,7,10,0,3,8,4] [] [] t215700 = true := by
  decide +kernel
def t215699 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t215699_ok : checkTreeNode 11 72 14 [5,1,0,2,7,10,0,3,8,4] [13] [] t215699 = true := by
  decide +kernel
def t215698 : CertTree := (.branch false t224029 [(2,t224030)])
theorem t215698_ok : checkTreeNode 11 72 14 [4,1,0,2,9,8,12,3,7,6] [] [] t215698 = true := by
  dsimp only [t215698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224029_ok,t224030_ok]
  decide +kernel
def t198903 : CertTree := (.advance 6 8 t215702)
theorem t198903_ok : checkTreeNode 11 72 13 [5,1,0,2,7,0,10,3,8,4] [] [] t198903 = true := by
  dsimp only [t198903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215702_ok]
  decide +kernel
def t198902 : CertTree := (.branch false t215699 [(2,t215700),(6,t215701)])
theorem t198902_ok : checkTreeNode 11 72 13 [5,1,0,2,7,10,0,3,8,4] [] [] t198902 = true := by
  dsimp only [t198902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215699_ok,t215700_ok,t215701_ok]
  decide +kernel
def t198901 : CertTree := (.advance 8 10 t215698)
theorem t198901_ok : checkTreeNode 11 72 13 [4,1,0,2,9,8,12,3,7,6] [] [] t198901 = true := by
  dsimp only [t198901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215698_ok]
  decide +kernel
def t198900 : CertTree := (.conflictDup 1 3 8 10)
theorem t198900_ok : checkTreeNode 11 72 13 [4,1,12,2,9,8,0,3,7,6] [] [] t198900 = true := by
  decide +kernel
def t198899 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198899_ok : checkTreeNode 11 72 13 [4,1,0,2,9,8,0,3,7,6] [12] [] t198899 = true := by
  decide +kernel
def t198898 : CertTree := (.conflictDup 3 6 6 9)
theorem t198898_ok : checkTreeNode 11 72 13 [4,1,0,2,7,12,10,3,8,6] [] [] t198898 = true := by
  decide +kernel
def t198897 : CertTree := (.conflictDup 2 4 8 10)
theorem t198897_ok : checkTreeNode 11 72 13 [4,1,12,2,7,0,10,3,8,6] [] [] t198897 = true := by
  decide +kernel
def t198896 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198896_ok : checkTreeNode 11 72 13 [4,1,0,2,7,0,10,3,8,6] [12] [] t198896 = true := by
  decide +kernel
def t198895 : CertTree := (.conflictDup 3 6 6 9)
theorem t198895_ok : checkTreeNode 11 72 13 [4,1,0,2,8,11,12,3,6,7] [] [] t198895 = true := by
  decide +kernel
def t198894 : CertTree := (.conflictDup 1 3 8 10)
theorem t198894_ok : checkTreeNode 11 72 13 [4,1,12,2,8,11,0,3,6,7] [] [] t198894 = true := by
  decide +kernel
def t198893 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198893_ok : checkTreeNode 11 72 13 [4,1,0,2,8,11,0,3,6,7] [12] [] t198893 = true := by
  decide +kernel
def t171456 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t171456_ok : checkTreeNode 11 72 12 [7,1,0,2,0,5,11,3,6,4] [] [] t171456 = true := by
  decide +kernel
def t171455 : CertTree := (.conflictDup 3 5 7 10)
theorem t171455_ok : checkTreeNode 11 72 12 [7,1,0,2,11,5,0,3,6,4] [] [] t171455 = true := by
  decide +kernel
def t171454 : CertTree := (.conflictDup 2 4 7 10)
theorem t171454_ok : checkTreeNode 11 72 12 [7,1,11,2,0,5,0,3,6,4] [] [] t171454 = true := by
  decide +kernel
def t171453 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t171453_ok : checkTreeNode 11 72 12 [7,1,0,2,0,5,0,3,6,4] [11] [] t171453 = true := by
  decide +kernel
def t171452 : CertTree := (.dual 8 [(1,p 0x2c518820c2)] [])
theorem t171452_ok : checkTreeNode 11 72 12 [5,1,0,2,8,7,11,3,9,4] [] [] t171452 = true := by
  decide +kernel
def t171451 : CertTree := (.conflictDup 2 4 8 10)
theorem t171451_ok : checkTreeNode 11 72 12 [5,1,11,2,8,7,0,3,9,4] [] [] t171451 = true := by
  decide +kernel
def t171450 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171450_ok : checkTreeNode 11 72 12 [5,1,0,2,8,7,0,3,9,4] [11] [] t171450 = true := by
  decide +kernel
def t171449 : CertTree := (.advance 8 10 t198903)
theorem t171449_ok : checkTreeNode 11 72 12 [5,1,0,2,7,0,10,3,8,4] [] [] t171449 = true := by
  dsimp only [t171449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198903_ok]
  decide +kernel
def t171448 : CertTree := (.advance 8 10 t198902)
theorem t171448_ok : checkTreeNode 11 72 12 [5,1,0,2,7,10,0,3,8,4] [] [] t171448 = true := by
  dsimp only [t171448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198902_ok]
  decide +kernel
def t171447 : CertTree := (.branch false t198899 [(2,t198900),(6,t198901)])
theorem t171447_ok : checkTreeNode 11 72 12 [4,1,0,2,9,8,0,3,7,6] [] [] t171447 = true := by
  dsimp only [t171447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198899_ok,t198900_ok,t198901_ok]
  decide +kernel
def t171446 : CertTree := (.branch false t198896 [(2,t198897),(5,t198898)])
theorem t171446_ok : checkTreeNode 11 72 12 [4,1,0,2,7,0,10,3,8,6] [] [] t171446 = true := by
  dsimp only [t171446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198896_ok,t198897_ok,t198898_ok]
  decide +kernel
def t171445 : CertTree := (.conflictDup 3 6 6 9)
theorem t171445_ok : checkTreeNode 11 72 12 [4,1,0,2,10,8,11,3,6,7] [] [] t171445 = true := by
  decide +kernel
def t171444 : CertTree := (.conflictDup 2 4 8 10)
theorem t171444_ok : checkTreeNode 11 72 12 [4,1,11,2,10,8,0,3,6,7] [] [] t171444 = true := by
  decide +kernel
def t171443 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171443_ok : checkTreeNode 11 72 12 [4,1,0,2,10,8,0,3,6,7] [11] [] t171443 = true := by
  decide +kernel
def t171442 : CertTree := (.dual 8 [(1,p 0x44631431882c518820c2)] [])
theorem t171442_ok : checkTreeNode 11 72 12 [4,1,0,2,8,0,11,3,6,7] [] [] t171442 = true := by
  decide +kernel
def t171441 : CertTree := (.branch false t198893 [(2,t198894),(6,t198895)])
theorem t171441_ok : checkTreeNode 11 72 12 [4,1,0,2,8,11,0,3,6,7] [] [] t171441 = true := by
  dsimp only [t171441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198893_ok,t198894_ok,t198895_ok]
  decide +kernel
def t171440 : CertTree := (.conflictDup 2 4 8 10)
theorem t171440_ok : checkTreeNode 11 72 12 [4,1,11,2,8,0,0,3,6,7] [] [] t171440 = true := by
  decide +kernel
def t171439 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t171439_ok : checkTreeNode 11 72 12 [4,1,0,2,8,0,0,3,6,7] [11] [] t171439 = true := by
  decide +kernel
def t136000 : CertTree := (.branch false t171453 [(2,t171454),(4,t171455),(6,t171456)])
theorem t136000_ok : checkTreeNode 11 72 11 [7,1,0,2,0,5,0,3,6,4] [] [] t136000 = true := by
  dsimp only [t136000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171453_ok,t171454_ok,t171455_ok,t171456_ok]
  decide +kernel
def t135999 : CertTree := (.branch false t171450 [(2,t171451),(6,t171452)])
theorem t135999_ok : checkTreeNode 11 72 11 [5,1,0,2,8,7,0,3,9,4] [] [] t135999 = true := by
  dsimp only [t135999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171450_ok,t171451_ok,t171452_ok]
  decide +kernel
def t135998 : CertTree := (.advance 7 9 t171449)
theorem t135998_ok : checkTreeNode 11 72 11 [5,1,0,2,7,0,10,3,8,4] [] [] t135998 = true := by
  dsimp only [t135998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171449_ok]
  decide +kernel
def t135997 : CertTree := (.advance 7 9 t171448)
theorem t135997_ok : checkTreeNode 11 72 11 [5,1,0,2,7,10,0,3,8,4] [] [] t135997 = true := by
  dsimp only [t135997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171448_ok]
  decide +kernel
def t135996 : CertTree := (.conflictDup 2 4 8 10)
theorem t135996_ok : checkTreeNode 11 72 11 [5,1,10,2,7,0,0,3,8,4] [] [] t135996 = true := by
  decide +kernel
def t135995 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135995_ok : checkTreeNode 11 72 11 [5,1,0,2,7,0,0,3,8,4] [10] [] t135995 = true := by
  decide +kernel
def t135994 : CertTree := (.conflictDup 3 6 7 10)
theorem t135994_ok : checkTreeNode 11 72 11 [5,1,0,2,7,8,0,3,10,4] [] [] t135994 = true := by
  decide +kernel
def t135993 : CertTree := (.dual 11 [(1,p 0xa94940a49c4a4c34618828c2)] [])
theorem t135993_ok : checkTreeNode 11 72 11 [5,1,0,2,7,8,10,3,0,4] [] [] t135993 = true := by
  decide +kernel
def t135992 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t135992_ok : checkTreeNode 11 72 11 [5,1,10,2,7,8,0,3,0,4] [] [] t135992 = true := by
  decide +kernel
def t135991 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t135991_ok : checkTreeNode 11 72 11 [5,1,0,2,7,8,0,3,0,4] [10] [] t135991 = true := by
  decide +kernel
def t135990 : CertTree := (.advance 3 5 t171447)
theorem t135990_ok : checkTreeNode 11 72 11 [4,1,0,2,9,8,0,3,7,6] [] [] t135990 = true := by
  dsimp only [t135990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171447_ok]
  decide +kernel
def t135989 : CertTree := (.advance 7 9 t171446)
theorem t135989_ok : checkTreeNode 11 72 11 [4,1,0,2,7,0,10,3,8,6] [] [] t135989 = true := by
  dsimp only [t135989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171446_ok]
  decide +kernel
def t135988 : CertTree := (.conflictDup 4 6 7 10)
theorem t135988_ok : checkTreeNode 11 72 11 [4,1,0,2,7,10,0,3,8,6] [] [] t135988 = true := by
  decide +kernel
def t135987 : CertTree := (.conflictDup 0 4 7 10)
theorem t135987_ok : checkTreeNode 11 72 11 [4,1,10,2,7,0,0,3,8,6] [] [] t135987 = true := by
  decide +kernel
def t135986 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135986_ok : checkTreeNode 11 72 11 [4,1,0,2,7,0,0,3,8,6] [10] [] t135986 = true := by
  decide +kernel
def t135985 : CertTree := (.conflictDup 6 8 8 10)
theorem t135985_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,10,3,6,7] [] [] t135985 = true := by
  decide +kernel
def t135984 : CertTree := (.branch false t171443 [(2,t171444),(6,t171445)])
theorem t135984_ok : checkTreeNode 11 72 11 [4,1,0,2,10,8,0,3,6,7] [] [] t135984 = true := by
  dsimp only [t135984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171443_ok,t171444_ok,t171445_ok]
  decide +kernel
def t135983 : CertTree := (.conflictDup 1 4 8 10)
theorem t135983_ok : checkTreeNode 11 72 11 [4,1,10,2,0,8,0,3,6,7] [] [] t135983 = true := by
  decide +kernel
def t135982 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135982_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,0,3,6,7] [10] [] t135982 = true := by
  decide +kernel
def t135981 : CertTree := (.branch false t171439 [(2,t171440),(5,t171441),(6,t171442)])
theorem t135981_ok : checkTreeNode 11 72 11 [4,1,0,2,8,0,0,3,6,7] [] [] t135981 = true := by
  dsimp only [t135981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171439_ok,t171440_ok,t171441_ok,t171442_ok]
  decide +kernel
def t97175 : CertTree := (.advance 8 10 t136000)
theorem t97175_ok : checkTreeNode 11 72 10 [7,1,0,2,0,5,0,3,6,4] [] [] t97175 = true := by
  dsimp only [t97175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136000_ok]
  decide +kernel
def t97174 : CertTree := (.conflictDup 6 8 8 10)
theorem t97174_ok : checkTreeNode 11 72 10 [6,1,0,2,0,5,9,3,8,4] [] [] t97174 = true := by
  decide +kernel
def t97173 : CertTree := (.conflictDup 3 5 7 9)
theorem t97173_ok : checkTreeNode 11 72 10 [6,1,0,2,9,5,0,3,8,4] [] [] t97173 = true := by
  decide +kernel
def t97172 : CertTree := (.conflictDup 1 4 8 10)
theorem t97172_ok : checkTreeNode 11 72 10 [6,1,9,2,0,5,0,3,8,4] [] [] t97172 = true := by
  decide +kernel
def t97171 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97171_ok : checkTreeNode 11 72 10 [6,1,0,2,0,5,0,3,8,4] [9] [] t97171 = true := by
  decide +kernel
def t97170 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t97170_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,9,3,7,4] [] [] t97170 = true := by
  decide +kernel
def t97169 : CertTree := (.conflictDup 3 5 8 10)
theorem t97169_ok : checkTreeNode 11 72 10 [5,1,0,2,9,8,0,3,7,4] [] [] t97169 = true := by
  decide +kernel
def t97168 : CertTree := (.conflictDup 2 4 8 10)
theorem t97168_ok : checkTreeNode 11 72 10 [5,1,9,2,0,8,0,3,7,4] [] [] t97168 = true := by
  decide +kernel
def t97167 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97167_ok : checkTreeNode 11 72 10 [5,1,0,2,0,8,0,3,7,4] [9] [] t97167 = true := by
  decide +kernel
def t97166 : CertTree := (.conflictDup 6 8 8 10)
theorem t97166_ok : checkTreeNode 11 72 10 [5,1,0,2,0,7,9,3,8,4] [] [] t97166 = true := by
  decide +kernel
def t97165 : CertTree := (.conflictDup 3 5 7 9)
theorem t97165_ok : checkTreeNode 11 72 10 [5,1,0,2,9,7,0,3,8,4] [] [] t97165 = true := by
  decide +kernel
def t97164 : CertTree := (.conflictDup 1 4 8 10)
theorem t97164_ok : checkTreeNode 11 72 10 [5,1,9,2,0,7,0,3,8,4] [] [] t97164 = true := by
  decide +kernel
def t97163 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97163_ok : checkTreeNode 11 72 10 [5,1,0,2,0,7,0,3,8,4] [9] [] t97163 = true := by
  decide +kernel
def t97162 : CertTree := (.advance 3 5 t135999)
theorem t97162_ok : checkTreeNode 11 72 10 [5,1,0,2,8,7,0,3,9,4] [] [] t97162 = true := by
  dsimp only [t97162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135999_ok]
  decide +kernel
def t97161 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t97161_ok : checkTreeNode 11 72 10 [5,1,0,2,8,7,9,3,0,4] [] [] t97161 = true := by
  decide +kernel
def t97160 : CertTree := (.conflictDup 0 3 4 6)
theorem t97160_ok : checkTreeNode 11 72 10 [5,1,9,2,8,7,0,3,0,4] [] [] t97160 = true := by
  decide +kernel
def t97159 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t97159_ok : checkTreeNode 11 72 10 [5,1,0,2,8,7,0,3,0,4] [9] [] t97159 = true := by
  decide +kernel
def t97158 : CertTree := (.branch false t135995 [(2,t135996),(5,t135997),(6,t135998)])
theorem t97158_ok : checkTreeNode 11 72 10 [5,1,0,2,7,0,0,3,8,4] [] [] t97158 = true := by
  dsimp only [t97158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135995_ok,t135996_ok,t135997_ok,t135998_ok]
  decide +kernel
def t97157 : CertTree := (.branch false t135991 [(2,t135992),(6,t135993),(8,t135994)])
theorem t97157_ok : checkTreeNode 11 72 10 [5,1,0,2,7,8,0,3,0,4] [] [] t97157 = true := by
  dsimp only [t97157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135991_ok,t135992_ok,t135993_ok,t135994_ok]
  decide +kernel
def t97156 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t97156_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,9,3,7,6] [] [] t97156 = true := by
  decide +kernel
def t97155 : CertTree := (.advance 7 9 t135990)
theorem t97155_ok : checkTreeNode 11 72 10 [4,1,0,2,9,8,0,3,7,6] [] [] t97155 = true := by
  dsimp only [t97155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135990_ok]
  decide +kernel
def t97154 : CertTree := (.conflictDup 0 4 7 10)
theorem t97154_ok : checkTreeNode 11 72 10 [4,1,9,2,0,8,0,3,7,6] [] [] t97154 = true := by
  decide +kernel
def t97153 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97153_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,0,3,7,6] [9] [] t97153 = true := by
  decide +kernel
def t97152 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t97152_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,9,3,8,6] [] [] t97152 = true := by
  decide +kernel
def t97151 : CertTree := (.conflictDup 3 5 7 9)
theorem t97151_ok : checkTreeNode 11 72 10 [4,1,0,2,9,7,0,3,8,6] [] [] t97151 = true := by
  decide +kernel
def t97150 : CertTree := (.conflictDup 0 3 8 10)
theorem t97150_ok : checkTreeNode 11 72 10 [4,1,9,2,0,7,0,3,8,6] [] [] t97150 = true := by
  decide +kernel
def t97149 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97149_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,0,3,8,6] [9] [] t97149 = true := by
  decide +kernel
def t97148 : CertTree := (.branch false t135986 [(2,t135987),(5,t135988),(6,t135989)])
theorem t97148_ok : checkTreeNode 11 72 10 [4,1,0,2,7,0,0,3,8,6] [] [] t97148 = true := by
  dsimp only [t97148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135986_ok,t135987_ok,t135988_ok,t135989_ok]
  decide +kernel
def t97147 : CertTree := (.branch false t135982 [(2,t135983),(4,t135984),(6,t135985)])
theorem t97147_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,0,3,6,7] [] [] t97147 = true := by
  dsimp only [t97147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135982_ok,t135983_ok,t135984_ok,t135985_ok]
  decide +kernel
def t97146 : CertTree := (.advance 3 5 t135981)
theorem t97146_ok : checkTreeNode 11 72 10 [4,1,0,2,8,0,0,3,6,7] [] [] t97146 = true := by
  dsimp only [t97146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135981_ok]
  decide +kernel
def t59489 : CertTree := (.advance 7 9 t97175)
theorem t59489_ok : checkTreeNode 11 72 9 [7,1,0,2,0,5,0,3,6,4] [] [] t59489 = true := by
  dsimp only [t59489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97175_ok]
  decide +kernel
def t59488 : CertTree := (.branch false t97171 [(2,t97172),(4,t97173),(6,t97174)])
theorem t59488_ok : checkTreeNode 11 72 9 [6,1,0,2,0,5,0,3,8,4] [] [] t59488 = true := by
  dsimp only [t59488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97171_ok,t97172_ok,t97173_ok,t97174_ok]
  decide +kernel
def t59487 : CertTree := (.dual 50 [(3,p 0x54a4a0524e29262241482c518820c2),(2,p 0x54a4a0524e25261e31482c418820c2),(2,p 0x2a525029271a314824418820c2)] [])
theorem t59487_ok : checkTreeNode 11 72 9 [6,1,0,2,0,5,8,3,0,4] [] [] t59487 = true := by
  decide +kernel
def t59486 : CertTree := (.dual 23 [(1,p 0x54a4a0a94730839441c834618830c2),(1,p 0x54a4a0a92730839441c834618828c2)] [])
theorem t59486_ok : checkTreeNode 11 72 9 [6,1,0,2,8,5,0,3,0,4] [] [] t59486 = true := by
  decide +kernel
def t59485 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t59485_ok : checkTreeNode 11 72 9 [6,1,8,2,0,5,0,3,0,4] [] [] t59485 = true := by
  decide +kernel
def t59484 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59484_ok : checkTreeNode 11 72 9 [6,1,0,2,0,5,0,3,0,4] [8] [] t59484 = true := by
  decide +kernel
def t59483 : CertTree := (.conflictDup 6 8 8 10)
theorem t59483_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,8,3,7,4] [] [] t59483 = true := by
  decide +kernel
def t59482 : CertTree := (.branch false t97167 [(2,t97168),(4,t97169),(6,t97170)])
theorem t59482_ok : checkTreeNode 11 72 9 [5,1,0,2,0,8,0,3,7,4] [] [] t59482 = true := by
  dsimp only [t59482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97167_ok,t97168_ok,t97169_ok,t97170_ok]
  decide +kernel
def t59481 : CertTree := (.conflictDup 3 5 7 9)
theorem t59481_ok : checkTreeNode 11 72 9 [5,1,0,2,8,0,0,3,7,4] [] [] t59481 = true := by
  decide +kernel
def t59480 : CertTree := (.conflictDup 1 4 8 10)
theorem t59480_ok : checkTreeNode 11 72 9 [5,1,8,2,0,0,0,3,7,4] [] [] t59480 = true := by
  decide +kernel
def t59479 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59479_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,0,3,7,4] [8] [] t59479 = true := by
  decide +kernel
def t59478 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x6962948)] [])
theorem t59478_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,7,3,8,4] [] [] t59478 = true := by
  decide +kernel
def t59477 : CertTree := (.dual 50 [(3,p 0x54a4a0524e29262241482c518820c2),(2,p 0x54a4a0524e25261e31482c418820c2),(2,p 0x2a525029271a314824418820c2)] [])
theorem t59477_ok : checkTreeNode 11 72 9 [5,1,0,2,0,8,7,3,0,4] [] [] t59477 = true := by
  decide +kernel
def t59476 : CertTree := (.conflictDup 3 5 6 8)
theorem t59476_ok : checkTreeNode 11 72 9 [5,1,0,2,8,0,7,3,0,4] [] [] t59476 = true := by
  decide +kernel
def t59475 : CertTree := (.conflictDup 2 4 6 8)
theorem t59475_ok : checkTreeNode 11 72 9 [5,1,8,2,0,0,7,3,0,4] [] [] t59475 = true := by
  decide +kernel
def t59474 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59474_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,7,3,0,4] [8] [] t59474 = true := by
  decide +kernel
def t59473 : CertTree := (.branch false t97163 [(2,t97164),(4,t97165),(6,t97166)])
theorem t59473_ok : checkTreeNode 11 72 9 [5,1,0,2,0,7,0,3,8,4] [] [] t59473 = true := by
  dsimp only [t59473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97163_ok,t97164_ok,t97165_ok,t97166_ok]
  decide +kernel
def t59472 : CertTree := (.dual 50 [(3,p 0x54a4a0524e29262241482c518820c2),(2,p 0x54a4a0524e25261e31482c418820c2),(2,p 0x2a525029271a314824418820c2)] [])
theorem t59472_ok : checkTreeNode 11 72 9 [5,1,0,2,0,7,8,3,0,4] [] [] t59472 = true := by
  decide +kernel
def t59471 : CertTree := (.branch false t97159 [(2,t97160),(6,t97161),(8,t97162)])
theorem t59471_ok : checkTreeNode 11 72 9 [5,1,0,2,8,7,0,3,0,4] [] [] t59471 = true := by
  dsimp only [t59471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97159_ok,t97160_ok,t97161_ok,t97162_ok]
  decide +kernel
def t59470 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t59470_ok : checkTreeNode 11 72 9 [5,1,8,2,0,7,0,3,0,4] [] [] t59470 = true := by
  decide +kernel
def t59469 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59469_ok : checkTreeNode 11 72 9 [5,1,0,2,0,7,0,3,0,4] [8] [] t59469 = true := by
  decide +kernel
def t59468 : CertTree := (.advance 3 5 t97158)
theorem t59468_ok : checkTreeNode 11 72 9 [5,1,0,2,7,0,0,3,8,4] [] [] t59468 = true := by
  dsimp only [t59468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97158_ok]
  decide +kernel
def t59467 : CertTree := (.dual 10000 [(889,p 0x54a4a0524e4c831441882c518828c2),(222,p 0x54a4a0524e44631431882c518828c2),(2445,p 0x4a52)] [])
theorem t59467_ok : checkTreeNode 11 72 9 [5,1,0,2,7,0,8,3,0,4] [] [] t59467 = true := by
  decide +kernel
def t59466 : CertTree := (.advance 3 5 t97157)
theorem t59466_ok : checkTreeNode 11 72 9 [5,1,0,2,7,8,0,3,0,4] [] [] t59466 = true := by
  dsimp only [t59466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97157_ok]
  decide +kernel
def t59465 : CertTree := (.conflictDup 1 3 3 5)
theorem t59465_ok : checkTreeNode 11 72 9 [5,1,8,2,7,0,0,3,0,4] [] [] t59465 = true := by
  decide +kernel
def t59464 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t59464_ok : checkTreeNode 11 72 9 [5,1,0,2,7,0,0,3,0,4] [8] [] t59464 = true := by
  decide +kernel
def t59463 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x6962948)] [])
theorem t59463_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,8,3,7,6] [] [] t59463 = true := by
  decide +kernel
def t59462 : CertTree := (.branch false t97153 [(2,t97154),(4,t97155),(6,t97156)])
theorem t59462_ok : checkTreeNode 11 72 9 [4,1,0,2,0,8,0,3,7,6] [] [] t59462 = true := by
  dsimp only [t59462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97153_ok,t97154_ok,t97155_ok,t97156_ok]
  decide +kernel
def t59461 : CertTree := (.conflictDup 3 5 7 9)
theorem t59461_ok : checkTreeNode 11 72 9 [4,1,0,2,8,0,0,3,7,6] [] [] t59461 = true := by
  decide +kernel
def t59460 : CertTree := (.conflictDup 0 3 8 10)
theorem t59460_ok : checkTreeNode 11 72 9 [4,1,8,2,0,0,0,3,7,6] [] [] t59460 = true := by
  decide +kernel
def t59459 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59459_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,0,3,7,6] [8] [] t59459 = true := by
  decide +kernel
def t59458 : CertTree := (.branch false t97149 [(2,t97150),(4,t97151),(6,t97152)])
theorem t59458_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,0,3,8,6] [] [] t59458 = true := by
  dsimp only [t59458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97149_ok,t97150_ok,t97151_ok,t97152_ok]
  decide +kernel
def t59457 : CertTree := (.dual 10000 [(189,p 0x54a4a0524e292622414834618828c2),(943,p 0x54a4a0524e25261e394824418820c2),(377,p 0x2a525025271e314824418820c2)] [])
theorem t59457_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,8,3,0,6] [] [] t59457 = true := by
  decide +kernel
def t59456 : CertTree := (.dual 23 [(1,p 0x54a4a0a94730839441c834618830c2),(1,p 0x54a4a0a92730839441c834618828c2)] [])
theorem t59456_ok : checkTreeNode 11 72 9 [4,1,0,2,8,7,0,3,0,6] [] [] t59456 = true := by
  decide +kernel
def t59455 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t59455_ok : checkTreeNode 11 72 9 [4,1,8,2,0,7,0,3,0,6] [] [] t59455 = true := by
  decide +kernel
def t59454 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59454_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,0,3,0,6] [8] [] t59454 = true := by
  decide +kernel
def t59453 : CertTree := (.advance 3 5 t97148)
theorem t59453_ok : checkTreeNode 11 72 9 [4,1,0,2,7,0,0,3,8,6] [] [] t59453 = true := by
  dsimp only [t59453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97148_ok]
  decide +kernel
def t59452 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2),(2,p 0x4a52)] [])
theorem t59452_ok : checkTreeNode 11 72 9 [4,1,0,2,7,0,8,3,0,6] [] [] t59452 = true := by
  decide +kernel
def t59451 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t59451_ok : checkTreeNode 11 72 9 [4,1,0,2,7,8,0,3,0,6] [] [] t59451 = true := by
  decide +kernel
def t59450 : CertTree := (.conflictDup 1 3 3 5)
theorem t59450_ok : checkTreeNode 11 72 9 [4,1,8,2,7,0,0,3,0,6] [] [] t59450 = true := by
  decide +kernel
def t59449 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t59449_ok : checkTreeNode 11 72 9 [4,1,0,2,7,0,0,3,0,6] [8] [] t59449 = true := by
  decide +kernel
def t59448 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x6962948)] [])
theorem t59448_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,8,3,6,7] [] [] t59448 = true := by
  decide +kernel
def t59447 : CertTree := (.advance 7 9 t97147)
theorem t59447_ok : checkTreeNode 11 72 9 [4,1,0,2,0,8,0,3,6,7] [] [] t59447 = true := by
  dsimp only [t59447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97147_ok]
  decide +kernel
def t59446 : CertTree := (.advance 7 9 t97146)
theorem t59446_ok : checkTreeNode 11 72 9 [4,1,0,2,8,0,0,3,6,7] [] [] t59446 = true := by
  dsimp only [t59446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97146_ok]
  decide +kernel
def t59445 : CertTree := (.conflictDup 0 3 8 10)
theorem t59445_ok : checkTreeNode 11 72 9 [4,1,8,2,0,0,0,3,6,7] [] [] t59445 = true := by
  decide +kernel
def t59444 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59444_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,0,3,6,7] [8] [] t59444 = true := by
  decide +kernel
def t30275 : CertTree := (.conflictDup 6 8 8 10)
theorem t30275_ok : checkTreeNode 11 72 8 [0,1,0,2,0,5,7,3,6,4] [] [] t30275 = true := by
  decide +kernel
def t30274 : CertTree := (.conflictDup 3 5 7 9)
theorem t30274_ok : checkTreeNode 11 72 8 [0,1,0,2,7,5,0,3,6,4] [] [] t30274 = true := by
  decide +kernel
def t30273 : CertTree := (.conflictDup 1 4 8 10)
theorem t30273_ok : checkTreeNode 11 72 8 [0,1,7,2,0,5,0,3,6,4] [] [] t30273 = true := by
  decide +kernel
def t30272 : CertTree := (.advance 0 2 t59489)
theorem t30272_ok : checkTreeNode 11 72 8 [7,1,0,2,0,5,0,3,6,4] [] [] t30272 = true := by
  dsimp only [t30272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59489_ok]
  decide +kernel
def t30271 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30271_ok : checkTreeNode 11 72 8 [0,1,0,2,0,5,0,3,6,4] [7] [] t30271 = true := by
  decide +kernel
def t30270 : CertTree := (.branch false t59484 [(2,t59485),(4,t59486),(6,t59487),(8,t59488)])
theorem t30270_ok : checkTreeNode 11 72 8 [6,1,0,2,0,5,0,3,0,4] [] [] t30270 = true := by
  dsimp only [t30270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59484_ok,t59485_ok,t59486_ok,t59487_ok,t59488_ok]
  decide +kernel
def t30269 : CertTree := (.branch false t59479 [(2,t59480),(4,t59481),(5,t59482),(6,t59483)])
theorem t30269_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,0,3,7,4] [] [] t30269 = true := by
  dsimp only [t30269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59479_ok,t59480_ok,t59481_ok,t59482_ok,t59483_ok]
  decide +kernel
def t30268 : CertTree := (.branch false t59474 [(2,t59475),(4,t59476),(5,t59477),(8,t59478)])
theorem t30268_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,7,3,0,4] [] [] t30268 = true := by
  dsimp only [t30268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59474_ok,t59475_ok,t59476_ok,t59477_ok,t59478_ok]
  decide +kernel
def t30267 : CertTree := (.branch false t59469 [(2,t59470),(4,t59471),(6,t59472),(8,t59473)])
theorem t30267_ok : checkTreeNode 11 72 8 [5,1,0,2,0,7,0,3,0,4] [] [] t30267 = true := by
  dsimp only [t30267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59469_ok,t59470_ok,t59471_ok,t59472_ok,t59473_ok]
  decide +kernel
def t30266 : CertTree := (.branch false t59464 [(2,t59465),(5,t59466),(6,t59467),(8,t59468)])
theorem t30266_ok : checkTreeNode 11 72 8 [5,1,0,2,7,0,0,3,0,4] [] [] t30266 = true := by
  dsimp only [t30266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59464_ok,t59465_ok,t59466_ok,t59467_ok,t59468_ok]
  decide +kernel
def t30265 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t30265_ok : checkTreeNode 11 72 8 [5,1,7,2,0,0,0,3,0,4] [] [] t30265 = true := by
  decide +kernel
def t30264 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t30264_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,0,3,0,4] [7] [] t30264 = true := by
  decide +kernel
def t30263 : CertTree := (.branch false t59459 [(2,t59460),(4,t59461),(5,t59462),(6,t59463)])
theorem t30263_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,0,3,7,6] [] [] t30263 = true := by
  dsimp only [t30263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59459_ok,t59460_ok,t59461_ok,t59462_ok,t59463_ok]
  decide +kernel
def t30262 : CertTree := (.dual 5001 [(263,p 0xa94940a49c9a241482c518828c2),(439,p 0xa94940a49c89a314824418820c2),(175,p 0x5494a06962948)] [])
theorem t30262_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,7,3,0,6] [] [] t30262 = true := by
  decide +kernel
def t30261 : CertTree := (.branch false t59454 [(2,t59455),(4,t59456),(6,t59457),(8,t59458)])
theorem t30261_ok : checkTreeNode 11 72 8 [4,1,0,2,0,7,0,3,0,6] [] [] t30261 = true := by
  dsimp only [t30261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59454_ok,t59455_ok,t59456_ok,t59457_ok,t59458_ok]
  decide +kernel
def t30260 : CertTree := (.branch false t59449 [(2,t59450),(5,t59451),(6,t59452),(8,t59453)])
theorem t30260_ok : checkTreeNode 11 72 8 [4,1,0,2,7,0,0,3,0,6] [] [] t30260 = true := by
  dsimp only [t30260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59449_ok,t59450_ok,t59451_ok,t59452_ok,t59453_ok]
  decide +kernel
def t30259 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t30259_ok : checkTreeNode 11 72 8 [4,1,7,2,0,0,0,3,0,6] [] [] t30259 = true := by
  decide +kernel
def t30258 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t30258_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,0,3,0,6] [7] [] t30258 = true := by
  decide +kernel
def t30257 : CertTree := (.branch false t59444 [(2,t59445),(4,t59446),(5,t59447),(6,t59448)])
theorem t30257_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,0,3,6,7] [] [] t30257 = true := by
  dsimp only [t30257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59444_ok,t59445_ok,t59446_ok,t59447_ok,t59448_ok]
  decide +kernel
def t30256 : CertTree := (.dual 8 [(1,p 0x15294914a40a51c99e39482c518820c2)] [])
theorem t30256_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,7,3,6,0] [] [] t30256 = true := by
  decide +kernel
def t30255 : CertTree := (.dual 17 [(1,p 0x15294914a41528e622414834618828c2),(1,p 0x15294914a41320e61a314824418820c2)] [])
theorem t30255_ok : checkTreeNode 11 72 8 [4,1,0,2,0,7,0,3,6,0] [] [] t30255 = true := by
  decide +kernel
def t30254 : CertTree := (.conflictDup 3 5 7 9)
theorem t30254_ok : checkTreeNode 11 72 8 [4,1,0,2,7,0,0,3,6,0] [] [] t30254 = true := by
  decide +kernel
def t30253 : CertTree := (.conflictDup 2 4 7 9)
theorem t30253_ok : checkTreeNode 11 72 8 [4,1,7,2,0,0,0,3,6,0] [] [] t30253 = true := by
  decide +kernel
def t30252 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t30252_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,0,3,6,0] [7] [] t30252 = true := by
  decide +kernel
def t12458 : CertTree := (.branch false t30271 [(0,t30272),(2,t30273),(4,t30274),(6,t30275)])
theorem t12458_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,0,3,6,4] [] [] t12458 = true := by
  dsimp only [t12458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30271_ok,t30272_ok,t30273_ok,t30274_ok,t30275_ok]
  decide +kernel
def t12457 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c44729068a310b),(1053,p 0x54a4a0524e3c62905883109),(789,p 0x29290a5285),(2895,p 0x3)] [])
theorem t12457_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,6,3,0,4] [] [] t12457 = true := by
  decide +kernel
def t12456 : CertTree := (.dual 10002 [(370,p 0xa94941524e610728839068c310d),(618,p 0xa94941520e60e728739058a310b),(308,p 0x1525280e7385),(679,p 0x29290e7385),(62,p 0x149485),(1296,p 0x129485)] [])
theorem t12456_ok : checkTreeNode 11 72 7 [0,1,0,2,6,5,0,3,0,4] [] [] t12456 = true := by
  decide +kernel
def t12455 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12455_ok : checkTreeNode 11 72 7 [0,1,6,2,0,5,0,3,0,4] [] [] t12455 = true := by
  decide +kernel
def t12454 : CertTree := (.advance 0 2 t30270)
theorem t12454_ok : checkTreeNode 11 72 7 [6,1,0,2,0,5,0,3,0,4] [] [] t12454 = true := by
  dsimp only [t12454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30270_ok]
  decide +kernel
def t12453 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12453_ok : checkTreeNode 11 72 7 [0,1,0,2,0,5,0,3,0,4] [6] [] t12453 = true := by
  decide +kernel
def t12452 : CertTree := (.branch false t30264 [(2,t30265),(4,t30266),(5,t30267),(6,t30268),(8,t30269)])
theorem t12452_ok : checkTreeNode 11 72 7 [5,1,0,2,0,0,0,3,0,4] [] [] t12452 = true := by
  dsimp only [t12452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30264_ok,t30265_ok,t30266_ok,t30267_ok,t30268_ok,t30269_ok]
  decide +kernel
def t12451 : CertTree := (.branch false t30258 [(2,t30259),(4,t30260),(5,t30261),(6,t30262),(8,t30263)])
theorem t12451_ok : checkTreeNode 11 72 7 [4,1,0,2,0,0,0,3,0,6] [] [] t12451 = true := by
  dsimp only [t12451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30258_ok,t30259_ok,t30260_ok,t30261_ok,t30262_ok,t30263_ok]
  decide +kernel
def t12450 : CertTree := (.branch false t30252 [(2,t30253),(4,t30254),(5,t30255),(6,t30256),(9,t30257)])
theorem t12450_ok : checkTreeNode 11 72 7 [4,1,0,2,0,0,0,3,6,0] [] [] t12450 = true := by
  dsimp only [t12450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30252_ok,t30253_ok,t30254_ok,t30255_ok,t30256_ok,t30257_ok]
  decide +kernel
def t12449 : CertTree := (.dual 10001 [(667,p 0x2aa94940a49c9a241482c518828c2),(666,p 0x2aa94940a49c89a314824418820c2),(1334,p 0x2a4a52)] [])
theorem t12449_ok : checkTreeNode 11 72 7 [4,1,0,2,0,0,6,3,0,0] [] [] t12449 = true := by
  decide +kernel
def t12448 : CertTree := (.dual 9997 [(588,p 0x2aa94941528e622414834618828c2),(588,p 0x2aa94941320e61a314824418820c2),(2353,p 0x2a4a52)] [])
theorem t12448_ok : checkTreeNode 11 72 7 [4,1,0,2,0,6,0,3,0,0] [] [] t12448 = true := by
  decide +kernel
def t12447 : CertTree := (.dual 9999 [(370,p 0x2aa9494154c831441882c518828c2),(741,p 0x2aa94941544731439882c518828c2),(1111,p 0x5494a4318c),(1852,p 0x2a4a52)] [])
theorem t12447_ok : checkTreeNode 11 72 7 [4,1,0,2,6,0,0,3,0,0] [] [] t12447 = true := by
  decide +kernel
def t12446 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t12446_ok : checkTreeNode 11 72 7 [4,1,6,2,0,0,0,3,0,0] [] [] t12446 = true := by
  decide +kernel
def t12445 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t12445_ok : checkTreeNode 11 72 7 [4,1,0,2,0,0,0,3,0,0] [6] [] t12445 = true := by
  decide +kernel
def t3895 : CertTree := (.dual 10002 [(1667,p 0x5513462904883109),(1666,p 0x1a58a5205)] [])
theorem t3895_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,0,3,5,4] [] [] t3895 = true := by
  decide +kernel
def t3894 : CertTree := (.dual 10001 [(253,p 0x15292814939544829058a3109),(380,p 0x15292814939344829058a3109),(633,p 0x1529281493913462905883109),(253,p 0x54a4a0524e34b14a4083185),(1266,p 0x3)] [])
theorem t3894_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,5,3,0,4] [] [] t3894 = true := by
  decide +kernel
def t3893 : CertTree := (.branch false t12453 [(0,t12454),(2,t12455),(4,t12456),(6,t12457),(8,t12458)])
theorem t3893_ok : checkTreeNode 11 72 6 [0,1,0,2,0,5,0,3,0,4] [] [] t3893 = true := by
  dsimp only [t3893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12453_ok,t12454_ok,t12455_ok,t12456_ok,t12457_ok,t12458_ok]
  decide +kernel
def t3892 : CertTree := (.dual 10002 [(426,p 0x1529282a990628831068c310b),(212,p 0x1529282a990628831058a310b),(426,p 0x1529282a88e628631058a3109),(213,p 0x1525280c6305),(2340,p 0x129485)] [])
theorem t3892_ok : checkTreeNode 11 72 6 [0,1,0,2,5,0,0,3,0,4] [] [] t3892 = true := by
  decide +kernel
def t3891 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t3891_ok : checkTreeNode 11 72 6 [0,1,5,2,0,0,0,3,0,4] [] [] t3891 = true := by
  decide +kernel
def t3890 : CertTree := (.advance 0 2 t12452)
theorem t3890_ok : checkTreeNode 11 72 6 [5,1,0,2,0,0,0,3,0,4] [] [] t3890 = true := by
  dsimp only [t3890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12452_ok]
  decide +kernel
def t3889 : CertTree := (.dual 30 [(1,p 0x2a525055544729068a310b),(2,p 0x2a52505513c62905883109),(2,p 0x2a52503cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t3889_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,0,3,0,4] [5] [] t3889 = true := by
  decide +kernel
def t3888 : CertTree := (.branch false t12445 [(2,t12446),(4,t12447),(5,t12448),(6,t12449),(8,t12450),(9,t12451)])
theorem t3888_ok : checkTreeNode 11 72 6 [4,1,0,2,0,0,0,3,0,0] [] [] t3888 = true := by
  dsimp only [t3888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12445_ok,t12446_ok,t12447_ok,t12448_ok,t12449_ok,t12450_ok,t12451_ok]
  decide +kernel
def t880 : CertTree := (.branch false t3889 [(0,t3890),(2,t3891),(4,t3892),(5,t3893),(6,t3894),(8,t3895)])
theorem t880_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,0,3,0,4] [] [] t880 = true := by
  dsimp only [t880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3889_ok,t3890_ok,t3891_ok,t3892_ok,t3893_ok,t3894_ok,t3895_ok]
  decide +kernel
def t879 : CertTree := (.dual 10002 [(1667,p 0x54a52452904d13462904883109),(833,p 0xa94a48a52089a58a5205),(833,p 0x1529491a58a5205)] [])
theorem t879_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,0,3,4,0] [] [] t879 = true := by
  decide +kernel
def t878 : CertTree := (.dual 10001 [(263,p 0x555292814939544729068a310b),(1053,p 0x55529281493913c62905883109),(789,p 0x54a4a468a5285),(2895,p 0x14a503)] [])
theorem t878_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,4,3,0,0] [] [] t878 = true := by
  decide +kernel
def t877 : CertTree := (.dual 16 [(1,p 0x55529282a51cc44829068c3109),(1,p 0x55529282241cc3462904883109),(4,p 0xa929485)] [])
theorem t877_ok : checkTreeNode 11 72 5 [0,1,0,2,0,4,0,3,0,0] [] [] t877 = true := by
  decide +kernel
def t876 : CertTree := (.dual 10002 [(370,p 0x55529282a990628831068c310d),(618,p 0x55529282a88e628731058a310b),(61,p 0xaaa4a503cd18c50c6205),(247,p 0x155494a078c6305),(432,p 0x54a4a478c6305),(247,p 0x1529290e7385),(62,p 0xa949485),(1296,p 0xa929485)] [])
theorem t876_ok : checkTreeNode 11 72 5 [0,1,0,2,4,0,0,3,0,0] [] [] t876 = true := by
  decide +kernel
def t875 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394818a30a510b),(2,p 0x2aa94941544f18a40a5189),(2,p 0x1554a4a079e68a5207),(1,p 0x1529291e68a5285),(9,p 0x14a503)] [])
theorem t875_ok : checkTreeNode 11 72 5 [0,1,4,2,0,0,0,3,0,0] [] [] t875 = true := by
  decide +kernel
def t874 : CertTree := (.advance 0 2 t3888)
theorem t874_ok : checkTreeNode 11 72 5 [4,1,0,2,0,0,0,3,0,0] [] [] t874 = true := by
  dsimp only [t874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3888_ok]
  decide +kernel
def t873 : CertTree := (.dual 30 [(1,p 0xaaa525055544729068a310b),(2,p 0xaaa52505513c62905883109),(2,p 0xaaa52503cf3452903863107),(1,p 0x1529291e68a5285),(9,p 0x14a503)] [])
theorem t873_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,0,3,0,0] [4] [] t873 = true := by
  decide +kernel
def t144 : CertTree := (.dual 9999 [(571,p 0xaaaaaa51cc28e51e68c310d),(858,p 0xaaaa9e39cc1ce51a3863107),(285,p 0x155484203863105),(286,p 0x2a9908405),(2857,p 0x14a503)] [])
theorem t144_ok : checkTreeNode 11 72 4 [0,1,0,0,2,3,0,0,0,0] [] [] t144 = true := by
  decide +kernel
def t143 : CertTree := (.dual 10002 [(370,p 0xaaaaaa990628831068c310d),(618,p 0xaaaaaa88e628731058a310b),(61,p 0x155533cd18c50c6205),(247,p 0x2aaa678c6305),(432,p 0x2aaa278c6305),(247,p 0xaaa88e7385),(62,p 0x2aa908405),(617,p 0x2a9908405),(679,p 0xa929485)] [])
theorem t143_ok : checkTreeNode 11 72 4 [0,1,0,3,2,0,0,0,0,0] [] [] t143 = true := by
  decide +kernel
def t142 : CertTree := (.dual 10001 [(345,p 0xaaaaaa890628d18830c410b),(1034,p 0xaaaaa678e628b14830a4107),(1380,p 0xaaa89e68c6287),(1034,p 0x14a503)] [])
theorem t142_ok : checkTreeNode 11 72 4 [0,1,3,0,2,0,0,0,0,0] [] [] t142 = true := by
  decide +kernel
def t140 : CertTree := (.dual 30 [(1,p 0x1555555520c51e68a310b),(2,p 0x155555511cc51a5883109),(2,p 0x155553cf18c5163863107),(1,p 0xa94948f18c6084205),(9,p 0x14a503)] [])
theorem t140_ok : checkTreeNode 11 72 4 [0,1,0,0,2,0,0,0,0,0] [3] [] t140 = true := by
  decide +kernel
def t137 : CertTree := (.branch false t873 [(0,t874),(2,t875),(4,t876),(5,t877),(6,t878),(8,t879),(9,t880)])
theorem t137_ok : checkTreeNode 11 72 4 [0,1,0,2,0,0,0,3,0,0] [] [] t137 = true := by
  dsimp only [t137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t873_ok,t874_ok,t875_ok,t876_ok,t877_ok,t878_ok,t879_ok,t880_ok]
  decide +kernel
end Pure11L72
