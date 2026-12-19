import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227891 : CertTree := (.conflictDup 3 6 6 9)
theorem t227891_ok : checkTreeNode 11 72 16 [4,1,13,8,11,6,15,3,7,2] [] [] t227891 = true := by
  decide +kernel
def t227890 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t227890_ok : checkTreeNode 11 72 16 [4,1,13,8,11,6,0,3,7,2] [15] [] t227890 = true := by
  decide +kernel
def t224691 : CertTree := (.branch false t227890 [(6,t227891)])
theorem t224691_ok : checkTreeNode 11 72 15 [4,1,13,8,11,6,0,3,7,2] [] [] t224691 = true := by
  dsimp only [t224691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227890_ok,t227891_ok]
  decide +kernel
def t224690 : CertTree := (.conflictDup 4 6 6 9)
theorem t224690_ok : checkTreeNode 11 72 15 [4,1,0,7,14,6,9,3,8,2] [] [] t224690 = true := by
  decide +kernel
def t224689 : CertTree := (.conflictDup 1 4 6 10)
theorem t224689_ok : checkTreeNode 11 72 15 [4,1,14,7,0,6,9,3,8,2] [] [] t224689 = true := by
  decide +kernel
def t224688 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t224688_ok : checkTreeNode 11 72 15 [4,1,0,7,0,6,9,3,8,2] [14] [] t224688 = true := by
  decide +kernel
def t224687 : CertTree := (.conflictDup 3 5 6 9)
theorem t224687_ok : checkTreeNode 11 72 15 [4,1,0,6,14,7,9,3,8,2] [] [] t224687 = true := by
  decide +kernel
def t224686 : CertTree := (.conflictDup 2 4 6 9)
theorem t224686_ok : checkTreeNode 11 72 15 [4,1,14,6,0,7,9,3,8,2] [] [] t224686 = true := by
  decide +kernel
def t224685 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t224685_ok : checkTreeNode 11 72 15 [4,1,0,6,0,7,9,3,8,2] [14] [] t224685 = true := by
  decide +kernel
def t217458 : CertTree := (.conflictDup 3 6 6 10)
theorem t217458_ok : checkTreeNode 11 72 14 [4,1,0,11,8,6,13,3,7,2] [] [] t217458 = true := by
  decide +kernel
def t217457 : CertTree := (.conflictDup 1 3 4 6)
theorem t217457_ok : checkTreeNode 11 72 14 [4,1,13,11,8,6,0,3,7,2] [] [] t217457 = true := by
  decide +kernel
def t217456 : CertTree := (.dual 4 [(1,p 0x2241cc1c318818c2)] [])
theorem t217456_ok : checkTreeNode 11 72 14 [4,1,0,11,8,6,0,3,7,2] [13] [] t217456 = true := by
  decide +kernel
def t217455 : CertTree := (.conflictDup 3 5 6 9)
theorem t217455_ok : checkTreeNode 11 72 14 [4,1,0,8,13,6,11,3,7,2] [] [] t217455 = true := by
  decide +kernel
def t217454 : CertTree := (.conflictDup 2 4 6 9)
theorem t217454_ok : checkTreeNode 11 72 14 [4,1,13,8,0,6,11,3,7,2] [] [] t217454 = true := by
  decide +kernel
def t217453 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t217453_ok : checkTreeNode 11 72 14 [4,1,0,8,0,6,11,3,7,2] [13] [] t217453 = true := by
  decide +kernel
def t217452 : CertTree := (.conflictDup 3 6 6 10)
theorem t217452_ok : checkTreeNode 11 72 14 [4,1,0,8,11,6,13,3,7,2] [] [] t217452 = true := by
  decide +kernel
def t217451 : CertTree := (.advance 1 3 t224691)
theorem t217451_ok : checkTreeNode 11 72 14 [4,1,13,8,11,6,0,3,7,2] [] [] t217451 = true := by
  dsimp only [t217451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224691_ok]
  decide +kernel
def t217450 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t217450_ok : checkTreeNode 11 72 14 [4,1,0,8,11,6,0,3,7,2] [13] [] t217450 = true := by
  decide +kernel
def t217449 : CertTree := (.branch false t224688 [(2,t224689),(4,t224690)])
theorem t217449_ok : checkTreeNode 11 72 14 [4,1,0,7,0,6,9,3,8,2] [] [] t217449 = true := by
  dsimp only [t217449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224688_ok,t224689_ok,t224690_ok]
  decide +kernel
def t217448 : CertTree := (.conflictDup 3 6 6 10)
theorem t217448_ok : checkTreeNode 11 72 14 [4,1,0,11,6,8,13,3,7,2] [] [] t217448 = true := by
  decide +kernel
def t217447 : CertTree := (.conflictDup 1 3 4 6)
theorem t217447_ok : checkTreeNode 11 72 14 [4,1,13,11,6,8,0,3,7,2] [] [] t217447 = true := by
  decide +kernel
def t217446 : CertTree := (.dual 4 [(1,p 0x2241cc1c318818c2)] [])
theorem t217446_ok : checkTreeNode 11 72 14 [4,1,0,11,6,8,0,3,7,2] [13] [] t217446 = true := by
  decide +kernel
def t217445 : CertTree := (.conflictDup 3 6 6 10)
theorem t217445_ok : checkTreeNode 11 72 14 [4,1,0,8,6,11,13,3,7,2] [] [] t217445 = true := by
  decide +kernel
def t217444 : CertTree := (.conflictDup 1 3 3 5)
theorem t217444_ok : checkTreeNode 11 72 14 [4,1,13,8,6,11,0,3,7,2] [] [] t217444 = true := by
  decide +kernel
def t217443 : CertTree := (.dual 2 [(1,p 0x21070e18c4)] [])
theorem t217443_ok : checkTreeNode 11 72 14 [4,1,0,8,6,11,0,3,7,2] [13] [] t217443 = true := by
  decide +kernel
def t217442 : CertTree := (.conflictDup 4 6 6 9)
theorem t217442_ok : checkTreeNode 11 72 14 [4,1,0,6,13,8,11,3,7,2] [] [] t217442 = true := by
  decide +kernel
def t217441 : CertTree := (.conflictDup 1 3 6 8)
theorem t217441_ok : checkTreeNode 11 72 14 [4,1,13,6,0,8,11,3,7,2] [] [] t217441 = true := by
  decide +kernel
def t217440 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t217440_ok : checkTreeNode 11 72 14 [4,1,0,6,0,8,11,3,7,2] [13] [] t217440 = true := by
  decide +kernel
def t217439 : CertTree := (.conflictDup 3 6 6 10)
theorem t217439_ok : checkTreeNode 11 72 14 [4,1,0,6,11,8,13,3,7,2] [] [] t217439 = true := by
  decide +kernel
def t217438 : CertTree := (.conflictDup 2 4 4 6)
theorem t217438_ok : checkTreeNode 11 72 14 [4,1,13,6,11,8,0,3,7,2] [] [] t217438 = true := by
  decide +kernel
def t217437 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t217437_ok : checkTreeNode 11 72 14 [4,1,0,6,11,8,0,3,7,2] [13] [] t217437 = true := by
  decide +kernel
def t217436 : CertTree := (.conflictDup 3 6 6 10)
theorem t217436_ok : checkTreeNode 11 72 14 [4,1,0,6,8,11,13,3,7,2] [] [] t217436 = true := by
  decide +kernel
def t217435 : CertTree := (.conflictDup 2 4 4 6)
theorem t217435_ok : checkTreeNode 11 72 14 [4,1,13,6,8,11,0,3,7,2] [] [] t217435 = true := by
  decide +kernel
def t217434 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t217434_ok : checkTreeNode 11 72 14 [4,1,0,6,8,11,0,3,7,2] [13] [] t217434 = true := by
  decide +kernel
def t217433 : CertTree := (.conflictDup 4 6 6 10)
theorem t217433_ok : checkTreeNode 11 72 14 [4,1,0,6,13,8,7,3,9,2] [] [] t217433 = true := by
  decide +kernel
def t217432 : CertTree := (.conflictDup 1 3 7 10)
theorem t217432_ok : checkTreeNode 11 72 14 [4,1,13,6,0,8,7,3,9,2] [] [] t217432 = true := by
  decide +kernel
def t217431 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t217431_ok : checkTreeNode 11 72 14 [4,1,0,6,0,8,7,3,9,2] [13] [] t217431 = true := by
  decide +kernel
def t217430 : CertTree := (.branch false t224685 [(2,t224686),(4,t224687)])
theorem t217430_ok : checkTreeNode 11 72 14 [4,1,0,6,0,7,9,3,8,2] [] [] t217430 = true := by
  dsimp only [t217430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224685_ok,t224686_ok,t224687_ok]
  decide +kernel
def t202774 : CertTree := (.branch false t217456 [(2,t217457),(6,t217458)])
theorem t202774_ok : checkTreeNode 11 72 13 [4,1,0,11,8,6,0,3,7,2] [] [] t202774 = true := by
  dsimp only [t202774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217456_ok,t217457_ok,t217458_ok]
  decide +kernel
def t202773 : CertTree := (.branch false t217453 [(2,t217454),(4,t217455)])
theorem t202773_ok : checkTreeNode 11 72 13 [4,1,0,8,0,6,11,3,7,2] [] [] t202773 = true := by
  dsimp only [t202773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217453_ok,t217454_ok,t217455_ok]
  decide +kernel
def t202772 : CertTree := (.branch false t217450 [(2,t217451),(6,t217452)])
theorem t202772_ok : checkTreeNode 11 72 13 [4,1,0,8,11,6,0,3,7,2] [] [] t202772 = true := by
  dsimp only [t202772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217450_ok,t217451_ok,t217452_ok]
  decide +kernel
def t202771 : CertTree := (.advance 7 10 t217449)
theorem t202771_ok : checkTreeNode 11 72 13 [4,1,0,7,0,6,9,3,8,2] [] [] t202771 = true := by
  dsimp only [t202771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217449_ok]
  decide +kernel
def t202770 : CertTree := (.conflictDup 4 6 6 8)
theorem t202770_ok : checkTreeNode 11 72 13 [4,1,0,7,9,6,12,3,8,2] [] [] t202770 = true := by
  decide +kernel
def t202769 : CertTree := (.conflictDup 1 3 7 10)
theorem t202769_ok : checkTreeNode 11 72 13 [4,1,12,7,9,6,0,3,8,2] [] [] t202769 = true := by
  decide +kernel
def t202768 : CertTree := (.dual 10000 [(455,p 0x2a49cc24418820c2),(227,p 0x2641cc24418820c2),(454,p 0x2641cc24418818c2),(1591,p 0x20e70e18c4),(228,p 0x1ce70e18c4)] [])
theorem t202768_ok : checkTreeNode 11 72 13 [4,1,0,7,9,6,0,3,8,2] [12] [] t202768 = true := by
  decide +kernel
def t202767 : CertTree := (.branch false t217446 [(2,t217447),(6,t217448)])
theorem t202767_ok : checkTreeNode 11 72 13 [4,1,0,11,6,8,0,3,7,2] [] [] t202767 = true := by
  dsimp only [t202767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217446_ok,t217447_ok,t217448_ok]
  decide +kernel
def t202766 : CertTree := (.branch false t217443 [(2,t217444),(6,t217445)])
theorem t202766_ok : checkTreeNode 11 72 13 [4,1,0,8,6,11,0,3,7,2] [] [] t202766 = true := by
  dsimp only [t202766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217443_ok,t217444_ok,t217445_ok]
  decide +kernel
def t202765 : CertTree := (.conflictDup 4 6 7 10)
theorem t202765_ok : checkTreeNode 11 72 13 [4,1,8,0,6,11,7,3,12,2] [] [] t202765 = true := by
  decide +kernel
def t202764 : CertTree := (.conflictDup 1 4 5 8)
theorem t202764_ok : checkTreeNode 11 72 13 [4,1,8,12,6,11,7,3,0,2] [] [] t202764 = true := by
  decide +kernel
def t202763 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202763_ok : checkTreeNode 11 72 13 [4,1,8,0,6,11,7,3,0,2] [12] [] t202763 = true := by
  decide +kernel
def t202762 : CertTree := (.conflictDup 3 5 7 10)
theorem t202762_ok : checkTreeNode 11 72 13 [4,1,8,11,6,0,7,3,12,2] [] [] t202762 = true := by
  decide +kernel
def t202761 : CertTree := (.conflictDup 2 4 5 7)
theorem t202761_ok : checkTreeNode 11 72 13 [4,1,8,11,6,12,7,3,0,2] [] [] t202761 = true := by
  decide +kernel
def t202760 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t202760_ok : checkTreeNode 11 72 13 [4,1,8,11,6,0,7,3,0,2] [12] [] t202760 = true := by
  decide +kernel
def t202759 : CertTree := (.conflictDup 0 3 8 10)
theorem t202759_ok : checkTreeNode 11 72 13 [4,1,9,0,6,7,8,3,12,2] [] [] t202759 = true := by
  decide +kernel
def t202758 : CertTree := (.conflictDup 3 5 5 8)
theorem t202758_ok : checkTreeNode 11 72 13 [4,1,9,12,6,7,8,3,0,2] [] [] t202758 = true := by
  decide +kernel
def t202757 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202757_ok : checkTreeNode 11 72 13 [4,1,9,0,6,7,8,3,0,2] [12] [] t202757 = true := by
  decide +kernel
def t202756 : CertTree := (.branch false t217440 [(2,t217441),(4,t217442)])
theorem t202756_ok : checkTreeNode 11 72 13 [4,1,0,6,0,8,11,3,7,2] [] [] t202756 = true := by
  dsimp only [t202756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217440_ok,t217441_ok,t217442_ok]
  decide +kernel
def t202755 : CertTree := (.branch false t217437 [(2,t217438),(6,t217439)])
theorem t202755_ok : checkTreeNode 11 72 13 [4,1,0,6,11,8,0,3,7,2] [] [] t202755 = true := by
  dsimp only [t202755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217437_ok,t217438_ok,t217439_ok]
  decide +kernel
def t202754 : CertTree := (.branch false t217434 [(2,t217435),(6,t217436)])
theorem t202754_ok : checkTreeNode 11 72 13 [4,1,0,6,8,11,0,3,7,2] [] [] t202754 = true := by
  dsimp only [t202754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217434_ok,t217435_ok,t217436_ok]
  decide +kernel
def t202753 : CertTree := (.branch false t217431 [(2,t217432),(4,t217433)])
theorem t202753_ok : checkTreeNode 11 72 13 [4,1,0,6,0,8,7,3,9,2] [] [] t202753 = true := by
  dsimp only [t202753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217431_ok,t217432_ok,t217433_ok]
  decide +kernel
def t202752 : CertTree := (.advance 7 10 t217430)
theorem t202752_ok : checkTreeNode 11 72 13 [4,1,0,6,0,7,9,3,8,2] [] [] t202752 = true := by
  dsimp only [t202752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217430_ok]
  decide +kernel
def t202751 : CertTree := (.conflictDup 3 5 6 8)
theorem t202751_ok : checkTreeNode 11 72 13 [4,1,0,6,9,7,12,3,8,2] [] [] t202751 = true := by
  decide +kernel
def t202750 : CertTree := (.conflictDup 1 3 7 10)
theorem t202750_ok : checkTreeNode 11 72 13 [4,1,12,6,9,7,0,3,8,2] [] [] t202750 = true := by
  decide +kernel
def t202749 : CertTree := (.dual 10000 [(455,p 0x2a49cc24418820c2),(227,p 0x2641cc24418820c2),(454,p 0x2641cc24418818c2),(1591,p 0x20e70e18c4),(228,p 0x1ce70e18c4)] [])
theorem t202749_ok : checkTreeNode 11 72 13 [4,1,0,6,9,7,0,3,8,2] [12] [] t202749 = true := by
  decide +kernel
def t176517 : CertTree := (.conflictDup 4 6 6 8)
theorem t176517_ok : checkTreeNode 11 72 12 [4,1,0,0,8,6,11,3,7,2] [] [] t176517 = true := by
  decide +kernel
def t176516 : CertTree := (.advance 7 10 t202774)
theorem t176516_ok : checkTreeNode 11 72 12 [4,1,0,11,8,6,0,3,7,2] [] [] t176516 = true := by
  dsimp only [t176516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202774_ok]
  decide +kernel
def t176515 : CertTree := (.conflictDup 1 3 7 10)
theorem t176515_ok : checkTreeNode 11 72 12 [4,1,11,0,8,6,0,3,7,2] [] [] t176515 = true := by
  decide +kernel
def t176514 : CertTree := (.dual 10000 [(455,p 0xa92730d24418820c2),(227,p 0x990730d24418820c2),(454,p 0x990730d24418818c2),(1591,p 0x839c58e18c4),(228,p 0x739c48e18c4),(227,p 0x2108)] [])
theorem t176514_ok : checkTreeNode 11 72 12 [4,1,0,0,8,6,0,3,7,2] [11] [] t176514 = true := by
  decide +kernel
def t176513 : CertTree := (.advance 7 10 t202773)
theorem t176513_ok : checkTreeNode 11 72 12 [4,1,0,8,0,6,11,3,7,2] [] [] t176513 = true := by
  dsimp only [t176513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202773_ok]
  decide +kernel
def t176512 : CertTree := (.advance 7 10 t202772)
theorem t176512_ok : checkTreeNode 11 72 12 [4,1,0,8,11,6,0,3,7,2] [] [] t176512 = true := by
  dsimp only [t176512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202772_ok]
  decide +kernel
def t176511 : CertTree := (.conflictDup 1 3 7 10)
theorem t176511_ok : checkTreeNode 11 72 12 [4,1,11,8,0,6,0,3,7,2] [] [] t176511 = true := by
  decide +kernel
def t176510 : CertTree := (.dual 10000 [(455,p 0x1524e61a314824418820c2),(227,p 0x1320e61a314824418820c2),(454,p 0x1320e61a314824418818c2),(1591,p 0x10738d14a40e18c4),(228,p 0x39ce18a50e18c4),(227,p 0x294a)] [])
theorem t176510_ok : checkTreeNode 11 72 12 [4,1,0,8,0,6,0,3,7,2] [11] [] t176510 = true := by
  decide +kernel
def t176509 : CertTree := (.conflictDup 5 7 8 10)
theorem t176509_ok : checkTreeNode 11 72 12 [4,1,0,9,8,6,7,3,11,2] [] [] t176509 = true := by
  decide +kernel
def t176508 : CertTree := (.conflictDup 0 3 5 8)
theorem t176508_ok : checkTreeNode 11 72 12 [4,1,11,9,8,6,7,3,0,2] [] [] t176508 = true := by
  decide +kernel
def t176507 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176507_ok : checkTreeNode 11 72 12 [4,1,0,9,8,6,7,3,0,2] [11] [] t176507 = true := by
  decide +kernel
def t176506 : CertTree := (.conflictDup 5 7 8 10)
theorem t176506_ok : checkTreeNode 11 72 12 [4,1,0,8,9,6,7,3,11,2] [] [] t176506 = true := by
  decide +kernel
def t176505 : CertTree := (.conflictDup 0 3 5 8)
theorem t176505_ok : checkTreeNode 11 72 12 [4,1,11,8,9,6,7,3,0,2] [] [] t176505 = true := by
  decide +kernel
def t176504 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176504_ok : checkTreeNode 11 72 12 [4,1,0,8,9,6,7,3,0,2] [11] [] t176504 = true := by
  decide +kernel
def t176503 : CertTree := (.advance 6 8 t202771)
theorem t176503_ok : checkTreeNode 11 72 12 [4,1,0,7,0,6,9,3,8,2] [] [] t176503 = true := by
  dsimp only [t176503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202771_ok]
  decide +kernel
def t176502 : CertTree := (.branch false t202768 [(2,t202769),(6,t202770)])
theorem t176502_ok : checkTreeNode 11 72 12 [4,1,0,7,9,6,0,3,8,2] [] [] t176502 = true := by
  dsimp only [t176502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202768_ok,t202769_ok,t202770_ok]
  decide +kernel
def t176501 : CertTree := (.conflictDup 6 8 8 10)
theorem t176501_ok : checkTreeNode 11 72 12 [4,1,7,0,9,6,10,3,11,2] [] [] t176501 = true := by
  decide +kernel
def t176500 : CertTree := (.conflictDup 1 4 5 8)
theorem t176500_ok : checkTreeNode 11 72 12 [4,1,7,11,9,6,10,3,0,2] [] [] t176500 = true := by
  decide +kernel
def t176499 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t176499_ok : checkTreeNode 11 72 12 [4,1,7,0,9,6,10,3,0,2] [11] [] t176499 = true := by
  decide +kernel
def t176498 : CertTree := (.dual 5 [(1,p 0x2239cc),(2,p 0x39ce)] [])
theorem t176498_ok : checkTreeNode 11 72 12 [4,1,7,10,9,6,0,3,11,2] [] [] t176498 = true := by
  decide +kernel
def t176497 : CertTree := (.conflictDup 2 4 5 7)
theorem t176497_ok : checkTreeNode 11 72 12 [4,1,7,10,9,6,11,3,0,2] [] [] t176497 = true := by
  decide +kernel
def t176496 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t176496_ok : checkTreeNode 11 72 12 [4,1,7,10,9,6,0,3,0,2] [11] [] t176496 = true := by
  decide +kernel
def t176495 : CertTree := (.conflictDup 4 6 6 8)
theorem t176495_ok : checkTreeNode 11 72 12 [4,1,0,0,6,8,11,3,7,2] [] [] t176495 = true := by
  decide +kernel
def t176494 : CertTree := (.advance 7 10 t202767)
theorem t176494_ok : checkTreeNode 11 72 12 [4,1,0,11,6,8,0,3,7,2] [] [] t176494 = true := by
  dsimp only [t176494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202767_ok]
  decide +kernel
def t176493 : CertTree := (.conflictDup 1 3 7 10)
theorem t176493_ok : checkTreeNode 11 72 12 [4,1,11,0,6,8,0,3,7,2] [] [] t176493 = true := by
  decide +kernel
def t176492 : CertTree := (.dual 10000 [(455,p 0xa92730d24418820c2),(227,p 0x990730d24418820c2),(454,p 0x990730d24418818c2),(1591,p 0x839c58e18c4),(228,p 0x739c48e18c4),(227,p 0x2108)] [])
theorem t176492_ok : checkTreeNode 11 72 12 [4,1,0,0,6,8,0,3,7,2] [11] [] t176492 = true := by
  decide +kernel
def t176491 : CertTree := (.conflictDup 3 5 6 8)
theorem t176491_ok : checkTreeNode 11 72 12 [4,1,0,8,6,0,11,3,7,2] [] [] t176491 = true := by
  decide +kernel
def t176490 : CertTree := (.advance 7 10 t202766)
theorem t176490_ok : checkTreeNode 11 72 12 [4,1,0,8,6,11,0,3,7,2] [] [] t176490 = true := by
  dsimp only [t176490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202766_ok]
  decide +kernel
def t176489 : CertTree := (.conflictDup 1 3 7 10)
theorem t176489_ok : checkTreeNode 11 72 12 [4,1,11,8,6,0,0,3,7,2] [] [] t176489 = true := by
  decide +kernel
def t176488 : CertTree := (.dual 10000 [(3333,p 0x22318c1c318818c2),(3334,p 0x1e318c)] [])
theorem t176488_ok : checkTreeNode 11 72 12 [4,1,0,8,6,0,0,3,7,2] [11] [] t176488 = true := by
  decide +kernel
def t176487 : CertTree := (.conflictDup 5 7 7 10)
theorem t176487_ok : checkTreeNode 11 72 12 [4,1,0,8,6,9,7,3,11,2] [] [] t176487 = true := by
  decide +kernel
def t176486 : CertTree := (.conflictDup 2 4 5 8)
theorem t176486_ok : checkTreeNode 11 72 12 [4,1,11,8,6,9,7,3,0,2] [] [] t176486 = true := by
  decide +kernel
def t176485 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176485_ok : checkTreeNode 11 72 12 [4,1,0,8,6,9,7,3,0,2] [11] [] t176485 = true := by
  decide +kernel
def t176484 : CertTree := (.conflictDup 0 3 8 10)
theorem t176484_ok : checkTreeNode 11 72 12 [4,1,8,0,6,0,7,3,11,2] [] [] t176484 = true := by
  decide +kernel
def t176483 : CertTree := (.branch false t202763 [(3,t202764),(8,t202765)])
theorem t176483_ok : checkTreeNode 11 72 12 [4,1,8,0,6,11,7,3,0,2] [] [] t176483 = true := by
  dsimp only [t176483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202763_ok,t202764_ok,t202765_ok]
  decide +kernel
def t176482 : CertTree := (.branch false t202760 [(5,t202761),(8,t202762)])
theorem t176482_ok : checkTreeNode 11 72 12 [4,1,8,11,6,0,7,3,0,2] [] [] t176482 = true := by
  dsimp only [t176482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202760_ok,t202761_ok,t202762_ok]
  decide +kernel
def t176481 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t176481_ok : checkTreeNode 11 72 12 [4,1,8,0,6,0,7,3,0,2] [11] [] t176481 = true := by
  decide +kernel
def t176480 : CertTree := (.branch false t202757 [(3,t202758),(8,t202759)])
theorem t176480_ok : checkTreeNode 11 72 12 [4,1,9,0,6,7,8,3,0,2] [] [] t176480 = true := by
  dsimp only [t176480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202757_ok,t202758_ok,t202759_ok]
  decide +kernel
def t176479 : CertTree := (.conflictDup 6 8 8 10)
theorem t176479_ok : checkTreeNode 11 72 12 [4,1,7,0,6,9,10,3,11,2] [] [] t176479 = true := by
  decide +kernel
def t176478 : CertTree := (.conflictDup 1 4 5 7)
theorem t176478_ok : checkTreeNode 11 72 12 [4,1,7,11,6,9,10,3,0,2] [] [] t176478 = true := by
  decide +kernel
def t176477 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t176477_ok : checkTreeNode 11 72 12 [4,1,7,0,6,9,10,3,0,2] [11] [] t176477 = true := by
  decide +kernel
def t176476 : CertTree := (.advance 7 10 t202756)
theorem t176476_ok : checkTreeNode 11 72 12 [4,1,0,6,0,8,11,3,7,2] [] [] t176476 = true := by
  dsimp only [t176476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202756_ok]
  decide +kernel
def t176475 : CertTree := (.advance 7 10 t202755)
theorem t176475_ok : checkTreeNode 11 72 12 [4,1,0,6,11,8,0,3,7,2] [] [] t176475 = true := by
  dsimp only [t176475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202755_ok]
  decide +kernel
def t176474 : CertTree := (.conflictDup 1 3 7 10)
theorem t176474_ok : checkTreeNode 11 72 12 [4,1,11,6,0,8,0,3,7,2] [] [] t176474 = true := by
  decide +kernel
def t176473 : CertTree := (.dual 10000 [(455,p 0x1524e61a314824418820c2),(227,p 0x1320e61a314824418820c2),(454,p 0x1320e61a314824418818c2),(1591,p 0x10738d14a40e18c4),(228,p 0x39ce18a50e18c4),(227,p 0x294a)] [])
theorem t176473_ok : checkTreeNode 11 72 12 [4,1,0,6,0,8,0,3,7,2] [11] [] t176473 = true := by
  decide +kernel
def t176472 : CertTree := (.conflictDup 3 5 6 8)
theorem t176472_ok : checkTreeNode 11 72 12 [4,1,0,6,8,0,11,3,7,2] [] [] t176472 = true := by
  decide +kernel
def t176471 : CertTree := (.advance 7 10 t202754)
theorem t176471_ok : checkTreeNode 11 72 12 [4,1,0,6,8,11,0,3,7,2] [] [] t176471 = true := by
  dsimp only [t176471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202754_ok]
  decide +kernel
def t176470 : CertTree := (.conflictDup 1 3 7 10)
theorem t176470_ok : checkTreeNode 11 72 12 [4,1,11,6,8,0,0,3,7,2] [] [] t176470 = true := by
  decide +kernel
def t176469 : CertTree := (.dual 10000 [(3333,p 0x22318c1c318818c2),(3334,p 0x1e318c)] [])
theorem t176469_ok : checkTreeNode 11 72 12 [4,1,0,6,8,0,0,3,7,2] [11] [] t176469 = true := by
  decide +kernel
def t176468 : CertTree := (.advance 7 9 t202753)
theorem t176468_ok : checkTreeNode 11 72 12 [4,1,0,6,0,8,7,3,9,2] [] [] t176468 = true := by
  dsimp only [t176468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202753_ok]
  decide +kernel
def t176467 : CertTree := (.conflictDup 5 7 7 10)
theorem t176467_ok : checkTreeNode 11 72 12 [4,1,0,6,8,9,7,3,11,2] [] [] t176467 = true := by
  decide +kernel
def t176466 : CertTree := (.conflictDup 0 3 5 7)
theorem t176466_ok : checkTreeNode 11 72 12 [4,1,11,6,8,9,7,3,0,2] [] [] t176466 = true := by
  decide +kernel
def t176465 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176465_ok : checkTreeNode 11 72 12 [4,1,0,6,8,9,7,3,0,2] [11] [] t176465 = true := by
  decide +kernel
def t176464 : CertTree := (.advance 6 8 t202752)
theorem t176464_ok : checkTreeNode 11 72 12 [4,1,0,6,0,7,9,3,8,2] [] [] t176464 = true := by
  dsimp only [t176464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202752_ok]
  decide +kernel
def t176463 : CertTree := (.branch false t202749 [(2,t202750),(6,t202751)])
theorem t176463_ok : checkTreeNode 11 72 12 [4,1,0,6,9,7,0,3,8,2] [] [] t176463 = true := by
  dsimp only [t176463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202749_ok,t202750_ok,t202751_ok]
  decide +kernel
def t142075 : CertTree := (.branch false t176514 [(2,t176515),(3,t176516),(6,t176517)])
theorem t142075_ok : checkTreeNode 11 72 11 [4,1,0,0,8,6,0,3,7,2] [] [] t142075 = true := by
  dsimp only [t142075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176514_ok,t176515_ok,t176516_ok,t176517_ok]
  decide +kernel
def t142074 : CertTree := (.branch false t176510 [(2,t176511),(4,t176512),(6,t176513)])
theorem t142074_ok : checkTreeNode 11 72 11 [4,1,0,8,0,6,0,3,7,2] [] [] t142074 = true := by
  dsimp only [t142074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176510_ok,t176511_ok,t176512_ok,t176513_ok]
  decide +kernel
def t142073 : CertTree := (.branch false t176507 [(2,t176508),(8,t176509)])
theorem t142073_ok : checkTreeNode 11 72 11 [4,1,0,9,8,6,7,3,0,2] [] [] t142073 = true := by
  dsimp only [t142073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176507_ok,t176508_ok,t176509_ok]
  decide +kernel
def t142072 : CertTree := (.branch false t176504 [(2,t176505),(8,t176506)])
theorem t142072_ok : checkTreeNode 11 72 11 [4,1,0,8,9,6,7,3,0,2] [] [] t142072 = true := by
  dsimp only [t142072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176504_ok,t176505_ok,t176506_ok]
  decide +kernel
def t142071 : CertTree := (.conflictDup 4 6 7 9)
theorem t142071_ok : checkTreeNode 11 72 11 [4,1,0,9,7,6,8,3,10,2] [] [] t142071 = true := by
  decide +kernel
def t142070 : CertTree := (.conflictDup 1 3 6 8)
theorem t142070_ok : checkTreeNode 11 72 11 [4,1,10,9,7,6,8,3,0,2] [] [] t142070 = true := by
  decide +kernel
def t142069 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t142069_ok : checkTreeNode 11 72 11 [4,1,0,9,7,6,8,3,0,2] [10] [] t142069 = true := by
  decide +kernel
def t142068 : CertTree := (.conflictDup 4 6 6 8)
theorem t142068_ok : checkTreeNode 11 72 11 [4,1,0,8,7,6,10,3,9,2] [] [] t142068 = true := by
  decide +kernel
def t142067 : CertTree := (.conflictDup 1 3 8 10)
theorem t142067_ok : checkTreeNode 11 72 11 [4,1,10,8,7,6,0,3,9,2] [] [] t142067 = true := by
  decide +kernel
def t142066 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t142066_ok : checkTreeNode 11 72 11 [4,1,0,8,7,6,0,3,9,2] [10] [] t142066 = true := by
  decide +kernel
def t142065 : CertTree := (.advance 7 9 t176503)
theorem t142065_ok : checkTreeNode 11 72 11 [4,1,0,7,0,6,9,3,8,2] [] [] t142065 = true := by
  dsimp only [t142065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176503_ok]
  decide +kernel
def t142064 : CertTree := (.advance 7 9 t176502)
theorem t142064_ok : checkTreeNode 11 72 11 [4,1,0,7,9,6,0,3,8,2] [] [] t142064 = true := by
  dsimp only [t142064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176502_ok]
  decide +kernel
def t142063 : CertTree := (.conflictDup 4 6 7 10)
theorem t142063_ok : checkTreeNode 11 72 11 [4,1,0,7,9,6,8,3,10,2] [] [] t142063 = true := by
  decide +kernel
def t142062 : CertTree := (.conflictDup 1 3 6 8)
theorem t142062_ok : checkTreeNode 11 72 11 [4,1,10,7,9,6,8,3,0,2] [] [] t142062 = true := by
  decide +kernel
def t142061 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t142061_ok : checkTreeNode 11 72 11 [4,1,0,7,9,6,8,3,0,2] [10] [] t142061 = true := by
  decide +kernel
def t142060 : CertTree := (.conflictDup 0 3 8 10)
theorem t142060_ok : checkTreeNode 11 72 11 [4,1,7,0,9,6,0,3,10,2] [] [] t142060 = true := by
  decide +kernel
def t142059 : CertTree := (.branch false t176499 [(3,t176500),(8,t176501)])
theorem t142059_ok : checkTreeNode 11 72 11 [4,1,7,0,9,6,10,3,0,2] [] [] t142059 = true := by
  dsimp only [t142059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176499_ok,t176500_ok,t176501_ok]
  decide +kernel
def t142058 : CertTree := (.branch false t176496 [(6,t176497),(8,t176498)])
theorem t142058_ok : checkTreeNode 11 72 11 [4,1,7,10,9,6,0,3,0,2] [] [] t142058 = true := by
  dsimp only [t142058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176496_ok,t176497_ok,t176498_ok]
  decide +kernel
def t142057 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t142057_ok : checkTreeNode 11 72 11 [4,1,7,0,9,6,0,3,0,2] [10] [] t142057 = true := by
  decide +kernel
def t142056 : CertTree := (.conflictDup 0 3 8 10)
theorem t142056_ok : checkTreeNode 11 72 11 [4,1,7,9,0,6,0,3,10,2] [] [] t142056 = true := by
  decide +kernel
def t142055 : CertTree := (.conflictDup 2 4 5 7)
theorem t142055_ok : checkTreeNode 11 72 11 [4,1,7,9,0,6,10,3,0,2] [] [] t142055 = true := by
  decide +kernel
def t142054 : CertTree := (.conflictDup 2 4 4 6)
theorem t142054_ok : checkTreeNode 11 72 11 [4,1,7,9,10,6,0,3,0,2] [] [] t142054 = true := by
  decide +kernel
def t142053 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t142053_ok : checkTreeNode 11 72 11 [4,1,7,9,0,6,0,3,0,2] [10] [] t142053 = true := by
  decide +kernel
def t142052 : CertTree := (.branch false t176492 [(2,t176493),(3,t176494),(6,t176495)])
theorem t142052_ok : checkTreeNode 11 72 11 [4,1,0,0,6,8,0,3,7,2] [] [] t142052 = true := by
  dsimp only [t142052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176492_ok,t176493_ok,t176494_ok,t176495_ok]
  decide +kernel
def t142051 : CertTree := (.branch false t176488 [(2,t176489),(5,t176490),(6,t176491)])
theorem t142051_ok : checkTreeNode 11 72 11 [4,1,0,8,6,0,0,3,7,2] [] [] t142051 = true := by
  dsimp only [t142051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176488_ok,t176489_ok,t176490_ok,t176491_ok]
  decide +kernel
def t142050 : CertTree := (.branch false t176485 [(2,t176486),(8,t176487)])
theorem t142050_ok : checkTreeNode 11 72 11 [4,1,0,8,6,9,7,3,0,2] [] [] t142050 = true := by
  dsimp only [t142050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176485_ok,t176486_ok,t176487_ok]
  decide +kernel
def t142049 : CertTree := (.branch false t176481 [(3,t176482),(5,t176483),(8,t176484)])
theorem t142049_ok : checkTreeNode 11 72 11 [4,1,8,0,6,0,7,3,0,2] [] [] t142049 = true := by
  dsimp only [t142049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176481_ok,t176482_ok,t176483_ok,t176484_ok]
  decide +kernel
def t142048 : CertTree := (.advance 6 8 t176480)
theorem t142048_ok : checkTreeNode 11 72 11 [4,1,9,0,6,7,8,3,0,2] [] [] t142048 = true := by
  dsimp only [t142048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176480_ok]
  decide +kernel
def t142047 : CertTree := (.conflictDup 6 8 8 10)
theorem t142047_ok : checkTreeNode 11 72 11 [4,1,0,8,6,7,9,3,10,2] [] [] t142047 = true := by
  decide +kernel
def t142046 : CertTree := (.conflictDup 1 4 5 8)
theorem t142046_ok : checkTreeNode 11 72 11 [4,1,10,8,6,7,9,3,0,2] [] [] t142046 = true := by
  decide +kernel
def t142045 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t142045_ok : checkTreeNode 11 72 11 [4,1,0,8,6,7,9,3,0,2] [10] [] t142045 = true := by
  decide +kernel
def t142044 : CertTree := (.conflictDup 4 6 7 10)
theorem t142044_ok : checkTreeNode 11 72 11 [4,1,0,7,6,9,8,3,10,2] [] [] t142044 = true := by
  decide +kernel
def t142043 : CertTree := (.conflictDup 1 3 6 8)
theorem t142043_ok : checkTreeNode 11 72 11 [4,1,10,7,6,9,8,3,0,2] [] [] t142043 = true := by
  decide +kernel
def t142042 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t142042_ok : checkTreeNode 11 72 11 [4,1,0,7,6,9,8,3,0,2] [10] [] t142042 = true := by
  decide +kernel
def t142041 : CertTree := (.conflictDup 6 8 8 10)
theorem t142041_ok : checkTreeNode 11 72 11 [4,1,0,7,6,8,9,3,10,2] [] [] t142041 = true := by
  decide +kernel
def t142040 : CertTree := (.conflictDup 2 4 5 7)
theorem t142040_ok : checkTreeNode 11 72 11 [4,1,10,7,6,8,9,3,0,2] [] [] t142040 = true := by
  decide +kernel
def t142039 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t142039_ok : checkTreeNode 11 72 11 [4,1,0,7,6,8,9,3,0,2] [10] [] t142039 = true := by
  decide +kernel
def t142038 : CertTree := (.conflictDup 0 3 8 10)
theorem t142038_ok : checkTreeNode 11 72 11 [4,1,7,0,6,9,0,3,10,2] [] [] t142038 = true := by
  decide +kernel
def t142037 : CertTree := (.branch false t176477 [(3,t176478),(8,t176479)])
theorem t142037_ok : checkTreeNode 11 72 11 [4,1,7,0,6,9,10,3,0,2] [] [] t142037 = true := by
  dsimp only [t142037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176477_ok,t176478_ok,t176479_ok]
  decide +kernel
def t142036 : CertTree := (.dual 8 [(1,p 0x2a525044839839ca),(1,p 0x1529282239cc)] [])
theorem t142036_ok : checkTreeNode 11 72 11 [4,1,7,10,6,9,0,3,0,2] [] [] t142036 = true := by
  decide +kernel
def t142035 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t142035_ok : checkTreeNode 11 72 11 [4,1,7,0,6,9,0,3,0,2] [10] [] t142035 = true := by
  decide +kernel
def t142034 : CertTree := (.branch false t176473 [(2,t176474),(4,t176475),(6,t176476)])
theorem t142034_ok : checkTreeNode 11 72 11 [4,1,0,6,0,8,0,3,7,2] [] [] t142034 = true := by
  dsimp only [t142034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176473_ok,t176474_ok,t176475_ok,t176476_ok]
  decide +kernel
def t142033 : CertTree := (.branch false t176469 [(2,t176470),(5,t176471),(6,t176472)])
theorem t142033_ok : checkTreeNode 11 72 11 [4,1,0,6,8,0,0,3,7,2] [] [] t142033 = true := by
  dsimp only [t142033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176469_ok,t176470_ok,t176471_ok,t176472_ok]
  decide +kernel
def t142032 : CertTree := (.advance 8 10 t176468)
theorem t142032_ok : checkTreeNode 11 72 11 [4,1,0,6,0,8,7,3,9,2] [] [] t142032 = true := by
  dsimp only [t142032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176468_ok]
  decide +kernel
def t142031 : CertTree := (.branch false t176465 [(2,t176466),(8,t176467)])
theorem t142031_ok : checkTreeNode 11 72 11 [4,1,0,6,8,9,7,3,0,2] [] [] t142031 = true := by
  dsimp only [t142031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176465_ok,t176466_ok,t176467_ok]
  decide +kernel
def t142030 : CertTree := (.advance 7 9 t176464)
theorem t142030_ok : checkTreeNode 11 72 11 [4,1,0,6,0,7,9,3,8,2] [] [] t142030 = true := by
  dsimp only [t142030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176464_ok]
  decide +kernel
def t142029 : CertTree := (.advance 7 9 t176463)
theorem t142029_ok : checkTreeNode 11 72 11 [4,1,0,6,9,7,0,3,8,2] [] [] t142029 = true := by
  dsimp only [t142029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176463_ok]
  decide +kernel
def t142028 : CertTree := (.conflictDup 6 8 8 10)
theorem t142028_ok : checkTreeNode 11 72 11 [4,1,0,6,8,7,9,3,10,2] [] [] t142028 = true := by
  decide +kernel
def t142027 : CertTree := (.conflictDup 2 4 5 7)
theorem t142027_ok : checkTreeNode 11 72 11 [4,1,10,6,8,7,9,3,0,2] [] [] t142027 = true := by
  decide +kernel
def t142026 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t142026_ok : checkTreeNode 11 72 11 [4,1,0,6,8,7,9,3,0,2] [10] [] t142026 = true := by
  decide +kernel
def t142025 : CertTree := (.conflictDup 3 5 7 9)
theorem t142025_ok : checkTreeNode 11 72 11 [4,1,0,6,7,9,8,3,10,2] [] [] t142025 = true := by
  decide +kernel
def t142024 : CertTree := (.conflictDup 1 3 6 8)
theorem t142024_ok : checkTreeNode 11 72 11 [4,1,10,6,7,9,8,3,0,2] [] [] t142024 = true := by
  decide +kernel
def t142023 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t142023_ok : checkTreeNode 11 72 11 [4,1,0,6,7,9,8,3,0,2] [10] [] t142023 = true := by
  decide +kernel
def t142022 : CertTree := (.conflictDup 3 5 6 8)
theorem t142022_ok : checkTreeNode 11 72 11 [4,1,0,6,7,8,10,3,9,2] [] [] t142022 = true := by
  decide +kernel
def t142021 : CertTree := (.conflictDup 1 3 8 10)
theorem t142021_ok : checkTreeNode 11 72 11 [4,1,10,6,7,8,0,3,9,2] [] [] t142021 = true := by
  decide +kernel
def t142020 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t142020_ok : checkTreeNode 11 72 11 [4,1,0,6,7,8,0,3,9,2] [10] [] t142020 = true := by
  decide +kernel
def t142019 : CertTree := (.conflictDup 6 8 8 10)
theorem t142019_ok : checkTreeNode 11 72 11 [4,1,0,6,7,8,9,3,10,2] [] [] t142019 = true := by
  decide +kernel
def t142018 : CertTree := (.conflictDup 1 4 5 7)
theorem t142018_ok : checkTreeNode 11 72 11 [4,1,10,6,7,8,9,3,0,2] [] [] t142018 = true := by
  decide +kernel
def t142017 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t142017_ok : checkTreeNode 11 72 11 [4,1,0,6,7,8,9,3,0,2] [10] [] t142017 = true := by
  decide +kernel
def t102637 : CertTree := (.advance 7 9 t142075)
theorem t102637_ok : checkTreeNode 11 72 10 [4,1,0,0,8,6,0,3,7,2] [] [] t102637 = true := by
  dsimp only [t102637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142075_ok]
  decide +kernel
def t102636 : CertTree := (.advance 7 9 t142074)
theorem t102636_ok : checkTreeNode 11 72 10 [4,1,0,8,0,6,0,3,7,2] [] [] t102636 = true := by
  dsimp only [t102636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142074_ok]
  decide +kernel
def t102635 : CertTree := (.conflictDup 4 6 7 10)
theorem t102635_ok : checkTreeNode 11 72 10 [4,1,0,0,8,6,7,3,9,2] [] [] t102635 = true := by
  decide +kernel
def t102634 : CertTree := (.advance 6 8 t142073)
theorem t102634_ok : checkTreeNode 11 72 10 [4,1,0,9,8,6,7,3,0,2] [] [] t102634 = true := by
  dsimp only [t102634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142073_ok]
  decide +kernel
def t102633 : CertTree := (.conflictDup 1 3 6 8)
theorem t102633_ok : checkTreeNode 11 72 10 [4,1,9,0,8,6,7,3,0,2] [] [] t102633 = true := by
  decide +kernel
def t102632 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102632_ok : checkTreeNode 11 72 10 [4,1,0,0,8,6,7,3,0,2] [9] [] t102632 = true := by
  decide +kernel
def t102631 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t102631_ok : checkTreeNode 11 72 10 [4,1,0,8,0,6,7,3,9,2] [] [] t102631 = true := by
  decide +kernel
def t102630 : CertTree := (.advance 6 8 t142072)
theorem t102630_ok : checkTreeNode 11 72 10 [4,1,0,8,9,6,7,3,0,2] [] [] t102630 = true := by
  dsimp only [t102630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142072_ok]
  decide +kernel
def t102629 : CertTree := (.conflictDup 1 3 6 8)
theorem t102629_ok : checkTreeNode 11 72 10 [4,1,9,8,0,6,7,3,0,2] [] [] t102629 = true := by
  decide +kernel
def t102628 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102628_ok : checkTreeNode 11 72 10 [4,1,0,8,0,6,7,3,0,2] [9] [] t102628 = true := by
  decide +kernel
def t102627 : CertTree := (.conflictDup 6 8 8 10)
theorem t102627_ok : checkTreeNode 11 72 10 [4,1,0,0,7,6,8,3,9,2] [] [] t102627 = true := by
  decide +kernel
def t102626 : CertTree := (.branch false t142069 [(2,t142070),(8,t142071)])
theorem t102626_ok : checkTreeNode 11 72 10 [4,1,0,9,7,6,8,3,0,2] [] [] t102626 = true := by
  dsimp only [t102626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142069_ok,t142070_ok,t142071_ok]
  decide +kernel
def t102625 : CertTree := (.conflictDup 0 3 5 7)
theorem t102625_ok : checkTreeNode 11 72 10 [4,1,9,0,7,6,8,3,0,2] [] [] t102625 = true := by
  decide +kernel
def t102624 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102624_ok : checkTreeNode 11 72 10 [4,1,0,0,7,6,8,3,0,2] [9] [] t102624 = true := by
  decide +kernel
def t102623 : CertTree := (.branch false t142066 [(2,t142067),(6,t142068)])
theorem t102623_ok : checkTreeNode 11 72 10 [4,1,0,8,7,6,0,3,9,2] [] [] t102623 = true := by
  dsimp only [t102623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142066_ok,t142067_ok,t142068_ok]
  decide +kernel
def t102622 : CertTree := (.conflictDup 3 5 5 7)
theorem t102622_ok : checkTreeNode 11 72 10 [4,1,0,8,7,6,9,3,0,2] [] [] t102622 = true := by
  decide +kernel
def t102621 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t102621_ok : checkTreeNode 11 72 10 [4,1,9,8,7,6,0,3,0,2] [] [] t102621 = true := by
  decide +kernel
def t102620 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t102620_ok : checkTreeNode 11 72 10 [4,1,0,8,7,6,0,3,0,2] [9] [] t102620 = true := by
  decide +kernel
def t102619 : CertTree := (.advance 8 10 t142065)
theorem t102619_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,9,3,8,2] [] [] t102619 = true := by
  dsimp only [t102619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142065_ok]
  decide +kernel
def t102618 : CertTree := (.advance 8 10 t142064)
theorem t102618_ok : checkTreeNode 11 72 10 [4,1,0,7,9,6,0,3,8,2] [] [] t102618 = true := by
  dsimp only [t102618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142064_ok]
  decide +kernel
def t102617 : CertTree := (.conflictDup 1 3 8 10)
theorem t102617_ok : checkTreeNode 11 72 10 [4,1,9,7,0,6,0,3,8,2] [] [] t102617 = true := by
  decide +kernel
def t102616 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102616_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,0,3,8,2] [9] [] t102616 = true := by
  decide +kernel
def t102615 : CertTree := (.conflictDup 6 8 8 10)
theorem t102615_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,8,3,9,2] [] [] t102615 = true := by
  decide +kernel
def t102614 : CertTree := (.branch false t142061 [(2,t142062),(8,t142063)])
theorem t102614_ok : checkTreeNode 11 72 10 [4,1,0,7,9,6,8,3,0,2] [] [] t102614 = true := by
  dsimp only [t102614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142061_ok,t142062_ok,t142063_ok]
  decide +kernel
def t102613 : CertTree := (.conflictDup 1 4 5 8)
theorem t102613_ok : checkTreeNode 11 72 10 [4,1,9,7,0,6,8,3,0,2] [] [] t102613 = true := by
  decide +kernel
def t102612 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102612_ok : checkTreeNode 11 72 10 [4,1,0,7,0,6,8,3,0,2] [9] [] t102612 = true := by
  decide +kernel
def t102611 : CertTree := (.conflictDup 4 6 7 10)
theorem t102611_ok : checkTreeNode 11 72 10 [4,1,0,7,8,6,0,3,9,2] [] [] t102611 = true := by
  decide +kernel
def t102610 : CertTree := (.conflictDup 3 5 5 7)
theorem t102610_ok : checkTreeNode 11 72 10 [4,1,0,7,8,6,9,3,0,2] [] [] t102610 = true := by
  decide +kernel
def t102609 : CertTree := (.conflictDup 0 3 4 6)
theorem t102609_ok : checkTreeNode 11 72 10 [4,1,9,7,8,6,0,3,0,2] [] [] t102609 = true := by
  decide +kernel
def t102608 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t102608_ok : checkTreeNode 11 72 10 [4,1,0,7,8,6,0,3,0,2] [9] [] t102608 = true := by
  decide +kernel
def t102607 : CertTree := (.conflictDup 0 3 7 9)
theorem t102607_ok : checkTreeNode 11 72 10 [4,1,7,0,0,6,0,3,9,2] [] [] t102607 = true := by
  decide +kernel
def t102606 : CertTree := (.conflictDup 0 3 6 8)
theorem t102606_ok : checkTreeNode 11 72 10 [4,1,7,0,0,6,9,3,0,2] [] [] t102606 = true := by
  decide +kernel
def t102605 : CertTree := (.branch false t142057 [(3,t142058),(6,t142059),(8,t142060)])
theorem t102605_ok : checkTreeNode 11 72 10 [4,1,7,0,9,6,0,3,0,2] [] [] t102605 = true := by
  dsimp only [t102605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142057_ok,t142058_ok,t142059_ok,t142060_ok]
  decide +kernel
def t102604 : CertTree := (.branch false t142053 [(4,t142054),(6,t142055),(8,t142056)])
theorem t102604_ok : checkTreeNode 11 72 10 [4,1,7,9,0,6,0,3,0,2] [] [] t102604 = true := by
  dsimp only [t102604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142053_ok,t142054_ok,t142055_ok,t142056_ok]
  decide +kernel
def t102603 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t102603_ok : checkTreeNode 11 72 10 [4,1,7,0,0,6,0,3,0,2] [9] [] t102603 = true := by
  decide +kernel
def t102602 : CertTree := (.advance 7 9 t142052)
theorem t102602_ok : checkTreeNode 11 72 10 [4,1,0,0,6,8,0,3,7,2] [] [] t102602 = true := by
  dsimp only [t102602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142052_ok]
  decide +kernel
def t102601 : CertTree := (.advance 7 9 t142051)
theorem t102601_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,0,3,7,2] [] [] t102601 = true := by
  dsimp only [t102601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142051_ok]
  decide +kernel
def t102600 : CertTree := (.conflictDup 4 6 7 10)
theorem t102600_ok : checkTreeNode 11 72 10 [4,1,0,0,6,8,7,3,9,2] [] [] t102600 = true := by
  decide +kernel
def t102599 : CertTree := (.conflictDup 3 5 5 7)
theorem t102599_ok : checkTreeNode 11 72 10 [4,1,0,9,6,8,7,3,0,2] [] [] t102599 = true := by
  decide +kernel
def t102598 : CertTree := (.conflictDup 1 3 6 8)
theorem t102598_ok : checkTreeNode 11 72 10 [4,1,9,0,6,8,7,3,0,2] [] [] t102598 = true := by
  decide +kernel
def t102597 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102597_ok : checkTreeNode 11 72 10 [4,1,0,0,6,8,7,3,0,2] [9] [] t102597 = true := by
  decide +kernel
def t102596 : CertTree := (.conflictDup 3 5 7 10)
theorem t102596_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,7,3,9,2] [] [] t102596 = true := by
  decide +kernel
def t102595 : CertTree := (.advance 6 8 t142050)
theorem t102595_ok : checkTreeNode 11 72 10 [4,1,0,8,6,9,7,3,0,2] [] [] t102595 = true := by
  dsimp only [t102595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142050_ok]
  decide +kernel
def t102594 : CertTree := (.conflictDup 1 3 6 8)
theorem t102594_ok : checkTreeNode 11 72 10 [4,1,9,8,6,0,7,3,0,2] [] [] t102594 = true := by
  decide +kernel
def t102593 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t102593_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,7,3,0,2] [9] [] t102593 = true := by
  decide +kernel
def t102592 : CertTree := (.advance 6 8 t142049)
theorem t102592_ok : checkTreeNode 11 72 10 [4,1,8,0,6,0,7,3,0,2] [] [] t102592 = true := by
  dsimp only [t102592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142049_ok]
  decide +kernel
def t102591 : CertTree := (.conflictDup 6 8 8 10)
theorem t102591_ok : checkTreeNode 11 72 10 [4,1,0,0,6,7,8,3,9,2] [] [] t102591 = true := by
  decide +kernel
def t102590 : CertTree := (.conflictDup 3 5 5 7)
theorem t102590_ok : checkTreeNode 11 72 10 [4,1,0,9,6,7,8,3,0,2] [] [] t102590 = true := by
  decide +kernel
def t102589 : CertTree := (.advance 1 3 t142048)
theorem t102589_ok : checkTreeNode 11 72 10 [4,1,9,0,6,7,8,3,0,2] [] [] t102589 = true := by
  dsimp only [t102589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142048_ok]
  decide +kernel
def t102588 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102588_ok : checkTreeNode 11 72 10 [4,1,0,0,6,7,8,3,0,2] [9] [] t102588 = true := by
  decide +kernel
def t102587 : CertTree := (.conflictDup 3 5 7 10)
theorem t102587_ok : checkTreeNode 11 72 10 [4,1,0,8,6,7,0,3,9,2] [] [] t102587 = true := by
  decide +kernel
def t102586 : CertTree := (.branch false t142045 [(2,t142046),(8,t142047)])
theorem t102586_ok : checkTreeNode 11 72 10 [4,1,0,8,6,7,9,3,0,2] [] [] t102586 = true := by
  dsimp only [t102586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142045_ok,t142046_ok,t142047_ok]
  decide +kernel
def t102585 : CertTree := (.conflictDup 0 3 3 5)
theorem t102585_ok : checkTreeNode 11 72 10 [4,1,9,8,6,7,0,3,0,2] [] [] t102585 = true := by
  decide +kernel
def t102584 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t102584_ok : checkTreeNode 11 72 10 [4,1,0,8,6,7,0,3,0,2] [9] [] t102584 = true := by
  decide +kernel
def t102583 : CertTree := (.conflictDup 6 8 8 10)
theorem t102583_ok : checkTreeNode 11 72 10 [4,1,0,7,6,0,8,3,9,2] [] [] t102583 = true := by
  decide +kernel
def t102582 : CertTree := (.branch false t142042 [(2,t142043),(8,t142044)])
theorem t102582_ok : checkTreeNode 11 72 10 [4,1,0,7,6,9,8,3,0,2] [] [] t102582 = true := by
  dsimp only [t102582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142042_ok,t142043_ok,t142044_ok]
  decide +kernel
def t102581 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t102581_ok : checkTreeNode 11 72 10 [4,1,9,7,6,0,8,3,0,2] [] [] t102581 = true := by
  decide +kernel
def t102580 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t102580_ok : checkTreeNode 11 72 10 [4,1,0,7,6,0,8,3,0,2] [9] [] t102580 = true := by
  decide +kernel
def t102579 : CertTree := (.conflictDup 4 6 7 10)
theorem t102579_ok : checkTreeNode 11 72 10 [4,1,0,7,6,8,0,3,9,2] [] [] t102579 = true := by
  decide +kernel
def t102578 : CertTree := (.branch false t142039 [(2,t142040),(8,t142041)])
theorem t102578_ok : checkTreeNode 11 72 10 [4,1,0,7,6,8,9,3,0,2] [] [] t102578 = true := by
  dsimp only [t102578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142039_ok,t142040_ok,t142041_ok]
  decide +kernel
def t102577 : CertTree := (.conflictDup 0 3 4 6)
theorem t102577_ok : checkTreeNode 11 72 10 [4,1,9,7,6,8,0,3,0,2] [] [] t102577 = true := by
  decide +kernel
def t102576 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t102576_ok : checkTreeNode 11 72 10 [4,1,0,7,6,8,0,3,0,2] [9] [] t102576 = true := by
  decide +kernel
def t102575 : CertTree := (.conflictDup 0 3 7 9)
theorem t102575_ok : checkTreeNode 11 72 10 [4,1,7,0,6,0,0,3,9,2] [] [] t102575 = true := by
  decide +kernel
def t102574 : CertTree := (.conflictDup 0 3 6 8)
theorem t102574_ok : checkTreeNode 11 72 10 [4,1,7,0,6,0,9,3,0,2] [] [] t102574 = true := by
  decide +kernel
def t102573 : CertTree := (.branch false t142035 [(3,t142036),(6,t142037),(8,t142038)])
theorem t102573_ok : checkTreeNode 11 72 10 [4,1,7,0,6,9,0,3,0,2] [] [] t102573 = true := by
  dsimp only [t102573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142035_ok,t142036_ok,t142037_ok,t142038_ok]
  decide +kernel
def t102572 : CertTree := (.dual 10 [(1,p 0xa9494154473143188),(1,p 0xa9494113c63143188)] [])
theorem t102572_ok : checkTreeNode 11 72 10 [4,1,7,9,6,0,0,3,0,2] [] [] t102572 = true := by
  decide +kernel
def t102571 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t102571_ok : checkTreeNode 11 72 10 [4,1,7,0,6,0,0,3,0,2] [9] [] t102571 = true := by
  decide +kernel
def t102570 : CertTree := (.advance 7 9 t142034)
theorem t102570_ok : checkTreeNode 11 72 10 [4,1,0,6,0,8,0,3,7,2] [] [] t102570 = true := by
  dsimp only [t102570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142034_ok]
  decide +kernel
def t102569 : CertTree := (.advance 7 9 t142033)
theorem t102569_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,0,3,7,2] [] [] t102569 = true := by
  dsimp only [t102569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142033_ok]
  decide +kernel
def t102568 : CertTree := (.advance 6 8 t142032)
theorem t102568_ok : checkTreeNode 11 72 10 [4,1,0,6,0,8,7,3,9,2] [] [] t102568 = true := by
  dsimp only [t102568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142032_ok]
  decide +kernel
def t102567 : CertTree := (.conflictDup 3 5 5 7)
theorem t102567_ok : checkTreeNode 11 72 10 [4,1,0,6,9,8,7,3,0,2] [] [] t102567 = true := by
  decide +kernel
def t102566 : CertTree := (.conflictDup 1 3 6 8)
theorem t102566_ok : checkTreeNode 11 72 10 [4,1,9,6,0,8,7,3,0,2] [] [] t102566 = true := by
  decide +kernel
def t102565 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102565_ok : checkTreeNode 11 72 10 [4,1,0,6,0,8,7,3,0,2] [9] [] t102565 = true := by
  decide +kernel
def t102564 : CertTree := (.conflictDup 3 5 7 10)
theorem t102564_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,7,3,9,2] [] [] t102564 = true := by
  decide +kernel
def t102563 : CertTree := (.advance 6 8 t142031)
theorem t102563_ok : checkTreeNode 11 72 10 [4,1,0,6,8,9,7,3,0,2] [] [] t102563 = true := by
  dsimp only [t102563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142031_ok]
  decide +kernel
def t102562 : CertTree := (.conflictDup 1 3 6 8)
theorem t102562_ok : checkTreeNode 11 72 10 [4,1,9,6,8,0,7,3,0,2] [] [] t102562 = true := by
  decide +kernel
def t102561 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t102561_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,7,3,0,2] [9] [] t102561 = true := by
  decide +kernel
def t102560 : CertTree := (.advance 8 10 t142030)
theorem t102560_ok : checkTreeNode 11 72 10 [4,1,0,6,0,7,9,3,8,2] [] [] t102560 = true := by
  dsimp only [t102560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142030_ok]
  decide +kernel
def t102559 : CertTree := (.advance 8 10 t142029)
theorem t102559_ok : checkTreeNode 11 72 10 [4,1,0,6,9,7,0,3,8,2] [] [] t102559 = true := by
  dsimp only [t102559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142029_ok]
  decide +kernel
def t102558 : CertTree := (.conflictDup 1 3 8 10)
theorem t102558_ok : checkTreeNode 11 72 10 [4,1,9,6,0,7,0,3,8,2] [] [] t102558 = true := by
  decide +kernel
def t102557 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102557_ok : checkTreeNode 11 72 10 [4,1,0,6,0,7,0,3,8,2] [9] [] t102557 = true := by
  decide +kernel
def t102556 : CertTree := (.conflictDup 6 8 8 10)
theorem t102556_ok : checkTreeNode 11 72 10 [4,1,0,6,0,7,8,3,9,2] [] [] t102556 = true := by
  decide +kernel
def t102555 : CertTree := (.conflictDup 3 5 5 7)
theorem t102555_ok : checkTreeNode 11 72 10 [4,1,0,6,9,7,8,3,0,2] [] [] t102555 = true := by
  decide +kernel
def t102554 : CertTree := (.conflictDup 2 4 5 7)
theorem t102554_ok : checkTreeNode 11 72 10 [4,1,9,6,0,7,8,3,0,2] [] [] t102554 = true := by
  decide +kernel
def t102553 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102553_ok : checkTreeNode 11 72 10 [4,1,0,6,0,7,8,3,0,2] [9] [] t102553 = true := by
  decide +kernel
def t102552 : CertTree := (.conflictDup 3 5 7 10)
theorem t102552_ok : checkTreeNode 11 72 10 [4,1,0,6,8,7,0,3,9,2] [] [] t102552 = true := by
  decide +kernel
def t102551 : CertTree := (.branch false t142026 [(2,t142027),(8,t142028)])
theorem t102551_ok : checkTreeNode 11 72 10 [4,1,0,6,8,7,9,3,0,2] [] [] t102551 = true := by
  dsimp only [t102551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142026_ok,t142027_ok,t142028_ok]
  decide +kernel
def t102550 : CertTree := (.conflictDup 2 4 4 6)
theorem t102550_ok : checkTreeNode 11 72 10 [4,1,9,6,8,7,0,3,0,2] [] [] t102550 = true := by
  decide +kernel
def t102549 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t102549_ok : checkTreeNode 11 72 10 [4,1,0,6,8,7,0,3,0,2] [9] [] t102549 = true := by
  decide +kernel
def t102548 : CertTree := (.conflictDup 6 8 8 10)
theorem t102548_ok : checkTreeNode 11 72 10 [4,1,0,6,7,0,8,3,9,2] [] [] t102548 = true := by
  decide +kernel
def t102547 : CertTree := (.branch false t142023 [(2,t142024),(8,t142025)])
theorem t102547_ok : checkTreeNode 11 72 10 [4,1,0,6,7,9,8,3,0,2] [] [] t102547 = true := by
  dsimp only [t102547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142023_ok,t142024_ok,t142025_ok]
  decide +kernel
def t102546 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t102546_ok : checkTreeNode 11 72 10 [4,1,9,6,7,0,8,3,0,2] [] [] t102546 = true := by
  decide +kernel
def t102545 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t102545_ok : checkTreeNode 11 72 10 [4,1,0,6,7,0,8,3,0,2] [9] [] t102545 = true := by
  decide +kernel
def t102544 : CertTree := (.branch false t142020 [(2,t142021),(6,t142022)])
theorem t102544_ok : checkTreeNode 11 72 10 [4,1,0,6,7,8,0,3,9,2] [] [] t102544 = true := by
  dsimp only [t102544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142020_ok,t142021_ok,t142022_ok]
  decide +kernel
def t102543 : CertTree := (.branch false t142017 [(2,t142018),(8,t142019)])
theorem t102543_ok : checkTreeNode 11 72 10 [4,1,0,6,7,8,9,3,0,2] [] [] t102543 = true := by
  dsimp only [t102543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142017_ok,t142018_ok,t142019_ok]
  decide +kernel
def t102542 : CertTree := (.conflictDup 2 4 4 6)
theorem t102542_ok : checkTreeNode 11 72 10 [4,1,9,6,7,8,0,3,0,2] [] [] t102542 = true := by
  decide +kernel
def t102541 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t102541_ok : checkTreeNode 11 72 10 [4,1,0,6,7,8,0,3,0,2] [9] [] t102541 = true := by
  decide +kernel
def t63460 : CertTree := (.dual 2 [(1,p 0x1a48e18c4),(1,p 0x2108)] [])
theorem t63460_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,8,3,7,2] [] [] t63460 = true := by
  decide +kernel
def t63459 : CertTree := (.advance 8 10 t102637)
theorem t63459_ok : checkTreeNode 11 72 9 [4,1,0,0,8,6,0,3,7,2] [] [] t63459 = true := by
  dsimp only [t63459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102637_ok]
  decide +kernel
def t63458 : CertTree := (.advance 8 10 t102636)
theorem t63458_ok : checkTreeNode 11 72 9 [4,1,0,8,0,6,0,3,7,2] [] [] t63458 = true := by
  dsimp only [t63458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102636_ok]
  decide +kernel
def t63457 : CertTree := (.conflictDup 1 3 8 10)
theorem t63457_ok : checkTreeNode 11 72 9 [4,1,8,0,0,6,0,3,7,2] [] [] t63457 = true := by
  decide +kernel
def t63456 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t63456_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,0,3,7,2] [8] [] t63456 = true := by
  decide +kernel
def t63455 : CertTree := (.conflictDup 6 8 8 10)
theorem t63455_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,7,3,8,2] [] [] t63455 = true := by
  decide +kernel
def t63454 : CertTree := (.branch false t102632 [(2,t102633),(3,t102634),(8,t102635)])
theorem t63454_ok : checkTreeNode 11 72 9 [4,1,0,0,8,6,7,3,0,2] [] [] t63454 = true := by
  dsimp only [t63454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102632_ok,t102633_ok,t102634_ok,t102635_ok]
  decide +kernel
def t63453 : CertTree := (.branch false t102628 [(2,t102629),(4,t102630),(8,t102631)])
theorem t63453_ok : checkTreeNode 11 72 9 [4,1,0,8,0,6,7,3,0,2] [] [] t63453 = true := by
  dsimp only [t63453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102628_ok,t102629_ok,t102630_ok,t102631_ok]
  decide +kernel
def t63452 : CertTree := (.conflictDup 0 3 5 7)
theorem t63452_ok : checkTreeNode 11 72 9 [4,1,8,0,0,6,7,3,0,2] [] [] t63452 = true := by
  decide +kernel
def t63451 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t63451_ok : checkTreeNode 11 72 9 [4,1,0,0,0,6,7,3,0,2] [8] [] t63451 = true := by
  decide +kernel
def t63450 : CertTree := (.conflictDup 4 6 7 10)
theorem t63450_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,0,3,8,2] [] [] t63450 = true := by
  decide +kernel
def t63449 : CertTree := (.branch false t102624 [(2,t102625),(3,t102626),(8,t102627)])
theorem t63449_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,8,3,0,2] [] [] t63449 = true := by
  dsimp only [t63449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102624_ok,t102625_ok,t102626_ok,t102627_ok]
  decide +kernel
def t63448 : CertTree := (.branch false t102620 [(2,t102621),(6,t102622),(8,t102623)])
theorem t63448_ok : checkTreeNode 11 72 9 [4,1,0,8,7,6,0,3,0,2] [] [] t63448 = true := by
  dsimp only [t63448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102620_ok,t102621_ok,t102622_ok,t102623_ok]
  decide +kernel
def t63447 : CertTree := (.conflictDup 0 3 4 6)
theorem t63447_ok : checkTreeNode 11 72 9 [4,1,8,0,7,6,0,3,0,2] [] [] t63447 = true := by
  decide +kernel
def t63446 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t63446_ok : checkTreeNode 11 72 9 [4,1,0,0,7,6,0,3,0,2] [8] [] t63446 = true := by
  decide +kernel
def t63445 : CertTree := (.branch false t102616 [(2,t102617),(4,t102618),(6,t102619)])
theorem t63445_ok : checkTreeNode 11 72 9 [4,1,0,7,0,6,0,3,8,2] [] [] t63445 = true := by
  dsimp only [t63445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102616_ok,t102617_ok,t102618_ok,t102619_ok]
  decide +kernel
def t63444 : CertTree := (.branch false t102612 [(2,t102613),(4,t102614),(8,t102615)])
theorem t63444_ok : checkTreeNode 11 72 9 [4,1,0,7,0,6,8,3,0,2] [] [] t63444 = true := by
  dsimp only [t63444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102612_ok,t102613_ok,t102614_ok,t102615_ok]
  decide +kernel
def t63443 : CertTree := (.branch false t102608 [(2,t102609),(6,t102610),(8,t102611)])
theorem t63443_ok : checkTreeNode 11 72 9 [4,1,0,7,8,6,0,3,0,2] [] [] t63443 = true := by
  dsimp only [t63443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102608_ok,t102609_ok,t102610_ok,t102611_ok]
  decide +kernel
def t63442 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t63442_ok : checkTreeNode 11 72 9 [4,1,8,7,0,6,0,3,0,2] [] [] t63442 = true := by
  decide +kernel
def t63441 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t63441_ok : checkTreeNode 11 72 9 [4,1,0,7,0,6,0,3,0,2] [8] [] t63441 = true := by
  decide +kernel
def t63440 : CertTree := (.branch false t102603 [(3,t102604),(4,t102605),(6,t102606),(8,t102607)])
theorem t63440_ok : checkTreeNode 11 72 9 [4,1,7,0,0,6,0,3,0,2] [] [] t63440 = true := by
  dsimp only [t63440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102603_ok,t102604_ok,t102605_ok,t102606_ok,t102607_ok]
  decide +kernel
def t63439 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t63439_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,8,3,7,2] [] [] t63439 = true := by
  decide +kernel
def t63438 : CertTree := (.advance 8 10 t102602)
theorem t63438_ok : checkTreeNode 11 72 9 [4,1,0,0,6,8,0,3,7,2] [] [] t63438 = true := by
  dsimp only [t63438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102602_ok]
  decide +kernel
def t63437 : CertTree := (.advance 8 10 t102601)
theorem t63437_ok : checkTreeNode 11 72 9 [4,1,0,8,6,0,0,3,7,2] [] [] t63437 = true := by
  dsimp only [t63437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102601_ok]
  decide +kernel
def t63436 : CertTree := (.conflictDup 1 3 8 10)
theorem t63436_ok : checkTreeNode 11 72 9 [4,1,8,0,6,0,0,3,7,2] [] [] t63436 = true := by
  decide +kernel
def t63435 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t63435_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,0,3,7,2] [8] [] t63435 = true := by
  decide +kernel
def t63434 : CertTree := (.conflictDup 6 8 8 10)
theorem t63434_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,7,3,8,2] [] [] t63434 = true := by
  decide +kernel
def t63433 : CertTree := (.branch false t102597 [(2,t102598),(3,t102599),(8,t102600)])
theorem t63433_ok : checkTreeNode 11 72 9 [4,1,0,0,6,8,7,3,0,2] [] [] t63433 = true := by
  dsimp only [t63433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102597_ok,t102598_ok,t102599_ok,t102600_ok]
  decide +kernel
def t63432 : CertTree := (.branch false t102593 [(2,t102594),(5,t102595),(8,t102596)])
theorem t63432_ok : checkTreeNode 11 72 9 [4,1,0,8,6,0,7,3,0,2] [] [] t63432 = true := by
  dsimp only [t63432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102593_ok,t102594_ok,t102595_ok,t102596_ok]
  decide +kernel
def t63431 : CertTree := (.advance 1 3 t102592)
theorem t63431_ok : checkTreeNode 11 72 9 [4,1,8,0,6,0,7,3,0,2] [] [] t63431 = true := by
  dsimp only [t63431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102592_ok]
  decide +kernel
def t63430 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t63430_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,7,3,0,2] [8] [] t63430 = true := by
  decide +kernel
def t63429 : CertTree := (.conflictDup 4 6 7 10)
theorem t63429_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,0,3,8,2] [] [] t63429 = true := by
  decide +kernel
def t63428 : CertTree := (.branch false t102588 [(2,t102589),(3,t102590),(8,t102591)])
theorem t63428_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,8,3,0,2] [] [] t63428 = true := by
  dsimp only [t63428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102588_ok,t102589_ok,t102590_ok,t102591_ok]
  decide +kernel
def t63427 : CertTree := (.branch false t102584 [(2,t102585),(6,t102586),(8,t102587)])
theorem t63427_ok : checkTreeNode 11 72 9 [4,1,0,8,6,7,0,3,0,2] [] [] t63427 = true := by
  dsimp only [t63427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102584_ok,t102585_ok,t102586_ok,t102587_ok]
  decide +kernel
def t63426 : CertTree := (.conflictDup 0 3 4 6)
theorem t63426_ok : checkTreeNode 11 72 9 [4,1,8,0,6,7,0,3,0,2] [] [] t63426 = true := by
  decide +kernel
def t63425 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t63425_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,0,3,0,2] [8] [] t63425 = true := by
  decide +kernel
def t63424 : CertTree := (.conflictDup 3 5 7 10)
theorem t63424_ok : checkTreeNode 11 72 9 [4,1,0,7,6,0,0,3,8,2] [] [] t63424 = true := by
  decide +kernel
def t63423 : CertTree := (.branch false t102580 [(2,t102581),(5,t102582),(8,t102583)])
theorem t63423_ok : checkTreeNode 11 72 9 [4,1,0,7,6,0,8,3,0,2] [] [] t63423 = true := by
  dsimp only [t63423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102580_ok,t102581_ok,t102582_ok,t102583_ok]
  decide +kernel
def t63422 : CertTree := (.branch false t102576 [(2,t102577),(6,t102578),(8,t102579)])
theorem t63422_ok : checkTreeNode 11 72 9 [4,1,0,7,6,8,0,3,0,2] [] [] t63422 = true := by
  dsimp only [t63422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102576_ok,t102577_ok,t102578_ok,t102579_ok]
  decide +kernel
def t63421 : CertTree := (.conflictDup 0 3 3 5)
theorem t63421_ok : checkTreeNode 11 72 9 [4,1,8,7,6,0,0,3,0,2] [] [] t63421 = true := by
  decide +kernel
def t63420 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t63420_ok : checkTreeNode 11 72 9 [4,1,0,7,6,0,0,3,0,2] [8] [] t63420 = true := by
  decide +kernel
def t63419 : CertTree := (.branch false t102571 [(3,t102572),(5,t102573),(6,t102574),(8,t102575)])
theorem t63419_ok : checkTreeNode 11 72 9 [4,1,7,0,6,0,0,3,0,2] [] [] t63419 = true := by
  dsimp only [t63419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102571_ok,t102572_ok,t102573_ok,t102574_ok,t102575_ok]
  decide +kernel
def t63418 : CertTree := (.dual 5 [(1,p 0x79a294824418818c2),(2,p 0x1a294a)] [])
theorem t63418_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,8,3,7,2] [] [] t63418 = true := by
  decide +kernel
def t63417 : CertTree := (.advance 8 10 t102570)
theorem t63417_ok : checkTreeNode 11 72 9 [4,1,0,6,0,8,0,3,7,2] [] [] t63417 = true := by
  dsimp only [t63417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102570_ok]
  decide +kernel
def t63416 : CertTree := (.advance 8 10 t102569)
theorem t63416_ok : checkTreeNode 11 72 9 [4,1,0,6,8,0,0,3,7,2] [] [] t63416 = true := by
  dsimp only [t63416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102569_ok]
  decide +kernel
def t63415 : CertTree := (.conflictDup 1 3 8 10)
theorem t63415_ok : checkTreeNode 11 72 9 [4,1,8,6,0,0,0,3,7,2] [] [] t63415 = true := by
  decide +kernel
def t63414 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t63414_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,0,3,7,2] [8] [] t63414 = true := by
  decide +kernel
def t63413 : CertTree := (.conflictDup 6 8 8 10)
theorem t63413_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,7,3,8,2] [] [] t63413 = true := by
  decide +kernel
def t63412 : CertTree := (.branch false t102565 [(2,t102566),(4,t102567),(8,t102568)])
theorem t63412_ok : checkTreeNode 11 72 9 [4,1,0,6,0,8,7,3,0,2] [] [] t63412 = true := by
  dsimp only [t63412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102565_ok,t102566_ok,t102567_ok,t102568_ok]
  decide +kernel
def t63411 : CertTree := (.branch false t102561 [(2,t102562),(5,t102563),(8,t102564)])
theorem t63411_ok : checkTreeNode 11 72 9 [4,1,0,6,8,0,7,3,0,2] [] [] t63411 = true := by
  dsimp only [t63411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102561_ok,t102562_ok,t102563_ok,t102564_ok]
  decide +kernel
def t63410 : CertTree := (.dual 9 [(1,p 0x2a525025272268c520528c2944),(1,p 0x54a4a089a2948)] [])
theorem t63410_ok : checkTreeNode 11 72 9 [4,1,8,6,0,0,7,3,0,2] [] [] t63410 = true := by
  decide +kernel
def t63409 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t63409_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,7,3,0,2] [8] [] t63409 = true := by
  decide +kernel
def t63408 : CertTree := (.branch false t102557 [(2,t102558),(4,t102559),(6,t102560)])
theorem t63408_ok : checkTreeNode 11 72 9 [4,1,0,6,0,7,0,3,8,2] [] [] t63408 = true := by
  dsimp only [t63408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102557_ok,t102558_ok,t102559_ok,t102560_ok]
  decide +kernel
def t63407 : CertTree := (.branch false t102553 [(2,t102554),(4,t102555),(8,t102556)])
theorem t63407_ok : checkTreeNode 11 72 9 [4,1,0,6,0,7,8,3,0,2] [] [] t63407 = true := by
  dsimp only [t63407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102553_ok,t102554_ok,t102555_ok,t102556_ok]
  decide +kernel
def t63406 : CertTree := (.branch false t102549 [(2,t102550),(6,t102551),(8,t102552)])
theorem t63406_ok : checkTreeNode 11 72 9 [4,1,0,6,8,7,0,3,0,2] [] [] t63406 = true := by
  dsimp only [t63406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102549_ok,t102550_ok,t102551_ok,t102552_ok]
  decide +kernel
def t63405 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t63405_ok : checkTreeNode 11 72 9 [4,1,8,6,0,7,0,3,0,2] [] [] t63405 = true := by
  decide +kernel
def t63404 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t63404_ok : checkTreeNode 11 72 9 [4,1,0,6,0,7,0,3,0,2] [8] [] t63404 = true := by
  decide +kernel
def t63403 : CertTree := (.conflictDup 3 5 7 10)
theorem t63403_ok : checkTreeNode 11 72 9 [4,1,0,6,7,0,0,3,8,2] [] [] t63403 = true := by
  decide +kernel
def t63402 : CertTree := (.branch false t102545 [(2,t102546),(5,t102547),(8,t102548)])
theorem t63402_ok : checkTreeNode 11 72 9 [4,1,0,6,7,0,8,3,0,2] [] [] t63402 = true := by
  dsimp only [t63402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102545_ok,t102546_ok,t102547_ok,t102548_ok]
  decide +kernel
def t63401 : CertTree := (.branch false t102541 [(2,t102542),(6,t102543),(8,t102544)])
theorem t63401_ok : checkTreeNode 11 72 9 [4,1,0,6,7,8,0,3,0,2] [] [] t63401 = true := by
  dsimp only [t63401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102541_ok,t102542_ok,t102543_ok,t102544_ok]
  decide +kernel
def t63400 : CertTree := (.conflictDup 0 3 3 5)
theorem t63400_ok : checkTreeNode 11 72 9 [4,1,8,6,7,0,0,3,0,2] [] [] t63400 = true := by
  decide +kernel
def t63399 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t63399_ok : checkTreeNode 11 72 9 [4,1,0,6,7,0,0,3,0,2] [8] [] t63399 = true := by
  decide +kernel
def t32367 : CertTree := (.branch false t63456 [(2,t63457),(3,t63458),(4,t63459),(6,t63460)])
theorem t32367_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,0,3,7,2] [] [] t32367 = true := by
  dsimp only [t32367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63456_ok,t63457_ok,t63458_ok,t63459_ok,t63460_ok]
  decide +kernel
def t32366 : CertTree := (.branch false t63451 [(2,t63452),(3,t63453),(4,t63454),(8,t63455)])
theorem t32366_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,7,3,0,2] [] [] t32366 = true := by
  dsimp only [t32366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63451_ok,t63452_ok,t63453_ok,t63454_ok,t63455_ok]
  decide +kernel
def t32365 : CertTree := (.branch false t63446 [(2,t63447),(3,t63448),(6,t63449),(8,t63450)])
theorem t32365_ok : checkTreeNode 11 72 8 [4,1,0,0,7,6,0,3,0,2] [] [] t32365 = true := by
  dsimp only [t32365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63446_ok,t63447_ok,t63448_ok,t63449_ok,t63450_ok]
  decide +kernel
def t32364 : CertTree := (.branch false t63441 [(2,t63442),(4,t63443),(6,t63444),(8,t63445)])
theorem t32364_ok : checkTreeNode 11 72 8 [4,1,0,7,0,6,0,3,0,2] [] [] t32364 = true := by
  dsimp only [t32364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63441_ok,t63442_ok,t63443_ok,t63444_ok,t63445_ok]
  decide +kernel
def t32363 : CertTree := (.advance 1 3 t63440)
theorem t32363_ok : checkTreeNode 11 72 8 [4,1,7,0,0,6,0,3,0,2] [] [] t32363 = true := by
  dsimp only [t32363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63440_ok]
  decide +kernel
def t32362 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t32362_ok : checkTreeNode 11 72 8 [4,1,0,0,0,6,0,3,0,2] [7] [] t32362 = true := by
  decide +kernel
def t32361 : CertTree := (.branch false t63435 [(2,t63436),(3,t63437),(5,t63438),(6,t63439)])
theorem t32361_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,0,3,7,2] [] [] t32361 = true := by
  dsimp only [t32361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63435_ok,t63436_ok,t63437_ok,t63438_ok,t63439_ok]
  decide +kernel
def t32360 : CertTree := (.branch false t63430 [(2,t63431),(3,t63432),(5,t63433),(8,t63434)])
theorem t32360_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,7,3,0,2] [] [] t32360 = true := by
  dsimp only [t32360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63430_ok,t63431_ok,t63432_ok,t63433_ok,t63434_ok]
  decide +kernel
def t32359 : CertTree := (.branch false t63425 [(2,t63426),(3,t63427),(6,t63428),(8,t63429)])
theorem t32359_ok : checkTreeNode 11 72 8 [4,1,0,0,6,7,0,3,0,2] [] [] t32359 = true := by
  dsimp only [t32359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63425_ok,t63426_ok,t63427_ok,t63428_ok,t63429_ok]
  decide +kernel
def t32358 : CertTree := (.branch false t63420 [(2,t63421),(5,t63422),(6,t63423),(8,t63424)])
theorem t32358_ok : checkTreeNode 11 72 8 [4,1,0,7,6,0,0,3,0,2] [] [] t32358 = true := by
  dsimp only [t32358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63420_ok,t63421_ok,t63422_ok,t63423_ok,t63424_ok]
  decide +kernel
def t32357 : CertTree := (.advance 1 3 t63419)
theorem t32357_ok : checkTreeNode 11 72 8 [4,1,7,0,6,0,0,3,0,2] [] [] t32357 = true := by
  dsimp only [t32357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63419_ok]
  decide +kernel
def t32356 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t32356_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,0,3,0,2] [7] [] t32356 = true := by
  decide +kernel
def t32355 : CertTree := (.branch false t63414 [(2,t63415),(4,t63416),(5,t63417),(6,t63418)])
theorem t32355_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,0,3,7,2] [] [] t32355 = true := by
  dsimp only [t32355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63414_ok,t63415_ok,t63416_ok,t63417_ok,t63418_ok]
  decide +kernel
def t32354 : CertTree := (.branch false t63409 [(2,t63410),(4,t63411),(5,t63412),(8,t63413)])
theorem t32354_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,7,3,0,2] [] [] t32354 = true := by
  dsimp only [t32354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63409_ok,t63410_ok,t63411_ok,t63412_ok,t63413_ok]
  decide +kernel
def t32353 : CertTree := (.branch false t63404 [(2,t63405),(4,t63406),(6,t63407),(8,t63408)])
theorem t32353_ok : checkTreeNode 11 72 8 [4,1,0,6,0,7,0,3,0,2] [] [] t32353 = true := by
  dsimp only [t32353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63404_ok,t63405_ok,t63406_ok,t63407_ok,t63408_ok]
  decide +kernel
def t32352 : CertTree := (.branch false t63399 [(2,t63400),(5,t63401),(6,t63402),(8,t63403)])
theorem t32352_ok : checkTreeNode 11 72 8 [4,1,0,6,7,0,0,3,0,2] [] [] t32352 = true := by
  dsimp only [t32352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63399_ok,t63400_ok,t63401_ok,t63402_ok,t63403_ok]
  decide +kernel
def t32351 : CertTree := (.dual 10000 [(1667,p 0x1529282279a2948),(1666,p 0x29292279a2948)] [])
theorem t32351_ok : checkTreeNode 11 72 8 [4,1,7,6,0,0,0,3,0,2] [] [] t32351 = true := by
  decide +kernel
def t32350 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t32350_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,0,3,0,2] [7] [] t32350 = true := by
  decide +kernel
def t13702 : CertTree := (.branch false t32362 [(2,t32363),(3,t32364),(4,t32365),(6,t32366),(8,t32367)])
theorem t13702_ok : checkTreeNode 11 72 7 [4,1,0,0,0,6,0,3,0,2] [] [] t13702 = true := by
  dsimp only [t13702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32362_ok,t32363_ok,t32364_ok,t32365_ok,t32366_ok,t32367_ok]
  decide +kernel
def t13701 : CertTree := (.branch false t32356 [(2,t32357),(3,t32358),(5,t32359),(6,t32360),(8,t32361)])
theorem t13701_ok : checkTreeNode 11 72 7 [4,1,0,0,6,0,0,3,0,2] [] [] t13701 = true := by
  dsimp only [t13701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32356_ok,t32357_ok,t32358_ok,t32359_ok,t32360_ok,t32361_ok]
  decide +kernel
def t13700 : CertTree := (.branch false t32350 [(2,t32351),(4,t32352),(5,t32353),(6,t32354),(8,t32355)])
theorem t13700_ok : checkTreeNode 11 72 7 [4,1,0,6,0,0,0,3,0,2] [] [] t13700 = true := by
  dsimp only [t13700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32350_ok,t32351_ok,t32352_ok,t32353_ok,t32354_ok,t32355_ok]
  decide +kernel
end Pure11L72
