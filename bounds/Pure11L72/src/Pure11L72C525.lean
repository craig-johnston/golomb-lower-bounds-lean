import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229313 : CertTree := (.conflictDup 0 3 5 9)
theorem t229313_ok : checkTreeNode 11 72 17 [1,11,16,4,9,6,14,3,5,2] [] [] t229313 = true := by
  decide +kernel
def t229312 : CertTree := (.dual 1 [] [])
theorem t229312_ok : checkTreeNode 11 72 17 [1,11,0,4,9,6,14,3,5,2] [16] [] t229312 = true := by
  decide +kernel
def t229311 : CertTree := (.conflictDup 0 3 6 10)
theorem t229311_ok : checkTreeNode 11 72 17 [1,11,14,4,9,6,16,3,5,2] [] [] t229311 = true := by
  decide +kernel
def t229310 : CertTree := (.dual 1 [] [])
theorem t229310_ok : checkTreeNode 11 72 17 [1,11,14,4,9,6,0,3,5,2] [16] [] t229310 = true := by
  decide +kernel
def t227300 : CertTree := (.branch false t229312 [(2,t229313)])
theorem t227300_ok : checkTreeNode 11 72 16 [1,11,0,4,9,6,14,3,5,2] [] [] t227300 = true := by
  dsimp only [t227300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229312_ok,t229313_ok]
  decide +kernel
def t227299 : CertTree := (.branch false t229310 [(6,t229311)])
theorem t227299_ok : checkTreeNode 11 72 16 [1,11,14,4,9,6,0,3,5,2] [] [] t227299 = true := by
  dsimp only [t227299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229310_ok,t229311_ok]
  decide +kernel
def t227298 : CertTree := (.conflictDup 4 6 6 9)
theorem t227298_ok : checkTreeNode 11 72 16 [1,6,0,4,15,5,9,3,8,2] [] [] t227298 = true := by
  decide +kernel
def t227297 : CertTree := (.conflictDup 0 3 6 10)
theorem t227297_ok : checkTreeNode 11 72 16 [1,6,15,4,0,5,9,3,8,2] [] [] t227297 = true := by
  decide +kernel
def t227296 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t227296_ok : checkTreeNode 11 72 16 [1,6,0,4,0,5,9,3,8,2] [15] [] t227296 = true := by
  decide +kernel
def t223534 : CertTree := (.advance 4 6 t227300)
theorem t223534_ok : checkTreeNode 11 72 15 [1,11,0,4,9,6,14,3,5,2] [] [] t223534 = true := by
  dsimp only [t223534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227300_ok]
  decide +kernel
def t223533 : CertTree := (.advance 4 6 t227299)
theorem t223533_ok : checkTreeNode 11 72 15 [1,11,14,4,9,6,0,3,5,2] [] [] t223533 = true := by
  dsimp only [t223533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227299_ok]
  decide +kernel
def t223532 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t223532_ok : checkTreeNode 11 72 15 [1,11,0,4,9,6,0,3,5,2] [14] [] t223532 = true := by
  decide +kernel
def t223531 : CertTree := (.conflictDup 1 4 6 10)
theorem t223531_ok : checkTreeNode 11 72 15 [1,11,9,4,0,6,14,3,5,2] [] [] t223531 = true := by
  decide +kernel
def t223530 : CertTree := (.conflictDup 1 3 4 6)
theorem t223530_ok : checkTreeNode 11 72 15 [1,11,9,4,14,6,0,3,5,2] [] [] t223530 = true := by
  decide +kernel
def t223529 : CertTree := (.dual 5 [(1,p 0x1320e61a3148),(1,p 0x294a)] [])
theorem t223529_ok : checkTreeNode 11 72 15 [1,11,9,4,0,6,0,3,5,2] [14] [] t223529 = true := by
  decide +kernel
def t223528 : CertTree := (.branch false t227296 [(2,t227297),(4,t227298)])
theorem t223528_ok : checkTreeNode 11 72 15 [1,6,0,4,0,5,9,3,8,2] [] [] t223528 = true := by
  dsimp only [t223528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227296_ok,t227297_ok,t227298_ok]
  decide +kernel
def t223527 : CertTree := (.conflictDup 3 6 6 9)
theorem t223527_ok : checkTreeNode 11 72 15 [1,6,0,4,5,14,12,3,8,2] [] [] t223527 = true := by
  decide +kernel
def t223526 : CertTree := (.conflictDup 0 4 6 10)
theorem t223526_ok : checkTreeNode 11 72 15 [1,6,14,4,5,0,12,3,8,2] [] [] t223526 = true := by
  decide +kernel
def t223525 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t223525_ok : checkTreeNode 11 72 15 [1,6,0,4,5,0,12,3,8,2] [14] [] t223525 = true := by
  decide +kernel
def t223524 : CertTree := (.conflictDup 4 6 6 8)
theorem t223524_ok : checkTreeNode 11 72 15 [1,6,0,4,5,12,14,3,8,2] [] [] t223524 = true := by
  decide +kernel
def t223523 : CertTree := (.conflictDup 0 3 3 6)
theorem t223523_ok : checkTreeNode 11 72 15 [1,6,14,4,5,12,0,3,8,2] [] [] t223523 = true := by
  decide +kernel
def t223522 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t223522_ok : checkTreeNode 11 72 15 [1,6,0,4,5,12,0,3,8,2] [14] [] t223522 = true := by
  decide +kernel
def t223521 : CertTree := (.conflictDup 1 5 6 10)
theorem t223521_ok : checkTreeNode 11 72 15 [1,6,12,4,5,0,14,3,8,2] [] [] t223521 = true := by
  decide +kernel
def t223520 : CertTree := (.conflictDup 0 3 4 6)
theorem t223520_ok : checkTreeNode 11 72 15 [1,6,12,4,5,14,0,3,8,2] [] [] t223520 = true := by
  decide +kernel
def t223519 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t223519_ok : checkTreeNode 11 72 15 [1,6,12,4,5,0,0,3,8,2] [14] [] t223519 = true := by
  decide +kernel
def t223518 : CertTree := (.conflictDup 3 6 6 10)
theorem t223518_ok : checkTreeNode 11 72 15 [1,6,0,4,5,14,8,3,10,2] [] [] t223518 = true := by
  decide +kernel
def t223517 : CertTree := (.conflictDup 2 5 6 10)
theorem t223517_ok : checkTreeNode 11 72 15 [1,6,14,4,5,0,8,3,10,2] [] [] t223517 = true := by
  decide +kernel
def t223516 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t223516_ok : checkTreeNode 11 72 15 [1,6,0,4,5,0,8,3,10,2] [14] [] t223516 = true := by
  decide +kernel
def t214652 : CertTree := (.branch false t223532 [(2,t223533),(6,t223534)])
theorem t214652_ok : checkTreeNode 11 72 14 [1,11,0,4,9,6,0,3,5,2] [] [] t214652 = true := by
  dsimp only [t214652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223532_ok,t223533_ok,t223534_ok]
  decide +kernel
def t214651 : CertTree := (.branch false t223529 [(4,t223530),(6,t223531)])
theorem t214651_ok : checkTreeNode 11 72 14 [1,11,9,4,0,6,0,3,5,2] [] [] t214651 = true := by
  dsimp only [t214651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223529_ok,t223530_ok,t223531_ok]
  decide +kernel
def t214650 : CertTree := (.conflictDup 3 5 6 9)
theorem t214650_ok : checkTreeNode 11 72 14 [1,6,0,4,13,10,5,3,9,2] [] [] t214650 = true := by
  decide +kernel
def t214649 : CertTree := (.conflictDup 1 3 6 10)
theorem t214649_ok : checkTreeNode 11 72 14 [1,6,13,4,0,10,5,3,9,2] [] [] t214649 = true := by
  decide +kernel
def t214648 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t214648_ok : checkTreeNode 11 72 14 [1,6,0,4,0,10,5,3,9,2] [13] [] t214648 = true := by
  decide +kernel
def t214647 : CertTree := (.advance 5 7 t223528)
theorem t214647_ok : checkTreeNode 11 72 14 [1,6,0,4,0,5,9,3,8,2] [] [] t214647 = true := by
  dsimp only [t214647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223528_ok]
  decide +kernel
def t214646 : CertTree := (.branch false t223525 [(2,t223526),(5,t223527)])
theorem t214646_ok : checkTreeNode 11 72 14 [1,6,0,4,5,0,12,3,8,2] [] [] t214646 = true := by
  dsimp only [t214646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223525_ok,t223526_ok,t223527_ok]
  decide +kernel
def t214645 : CertTree := (.branch false t223522 [(2,t223523),(6,t223524)])
theorem t214645_ok : checkTreeNode 11 72 14 [1,6,0,4,5,12,0,3,8,2] [] [] t214645 = true := by
  dsimp only [t214645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223522_ok,t223523_ok,t223524_ok]
  decide +kernel
def t214644 : CertTree := (.branch false t223519 [(5,t223520),(6,t223521)])
theorem t214644_ok : checkTreeNode 11 72 14 [1,6,12,4,5,0,0,3,8,2] [] [] t214644 = true := by
  dsimp only [t214644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223519_ok,t223520_ok,t223521_ok]
  decide +kernel
def t214643 : CertTree := (.branch false t223516 [(2,t223517),(5,t223518)])
theorem t214643_ok : checkTreeNode 11 72 14 [1,6,0,4,5,0,8,3,10,2] [] [] t214643 = true := by
  dsimp only [t214643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223516_ok,t223517_ok,t223518_ok]
  decide +kernel
def t196449 : CertTree := (.advance 3 5 t214652)
theorem t196449_ok : checkTreeNode 11 72 13 [1,11,0,4,9,6,0,3,5,2] [] [] t196449 = true := by
  dsimp only [t196449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214652_ok]
  decide +kernel
def t196448 : CertTree := (.conflictDup 2 5 5 9)
theorem t196448_ok : checkTreeNode 11 72 13 [1,0,9,4,12,6,11,3,5,2] [] [] t196448 = true := by
  decide +kernel
def t196447 : CertTree := (.conflictDup 1 3 6 10)
theorem t196447_ok : checkTreeNode 11 72 13 [1,12,9,4,0,6,11,3,5,2] [] [] t196447 = true := by
  decide +kernel
def t196446 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196446_ok : checkTreeNode 11 72 13 [1,0,9,4,0,6,11,3,5,2] [12] [] t196446 = true := by
  decide +kernel
def t196445 : CertTree := (.conflictDup 3 5 6 8)
theorem t196445_ok : checkTreeNode 11 72 13 [1,0,9,4,11,6,12,3,5,2] [] [] t196445 = true := by
  decide +kernel
def t196444 : CertTree := (.conflictDup 1 3 3 6)
theorem t196444_ok : checkTreeNode 11 72 13 [1,12,9,4,11,6,0,3,5,2] [] [] t196444 = true := by
  decide +kernel
def t196443 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196443_ok : checkTreeNode 11 72 13 [1,0,9,4,11,6,0,3,5,2] [12] [] t196443 = true := by
  decide +kernel
def t196442 : CertTree := (.advance 2 4 t214651)
theorem t196442_ok : checkTreeNode 11 72 13 [1,11,9,4,0,6,0,3,5,2] [] [] t196442 = true := by
  dsimp only [t196442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214651_ok]
  decide +kernel
def t196441 : CertTree := (.branch false t214648 [(2,t214649),(4,t214650)])
theorem t196441_ok : checkTreeNode 11 72 13 [1,6,0,4,0,10,5,3,9,2] [] [] t196441 = true := by
  dsimp only [t196441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214648_ok,t214649_ok,t214650_ok]
  decide +kernel
def t196440 : CertTree := (.advance 7 10 t214647)
theorem t196440_ok : checkTreeNode 11 72 13 [1,6,0,4,0,5,9,3,8,2] [] [] t196440 = true := by
  dsimp only [t196440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214647_ok]
  decide +kernel
def t196439 : CertTree := (.conflictDup 3 6 7 9)
theorem t196439_ok : checkTreeNode 11 72 13 [1,7,0,4,5,6,10,3,12,2] [] [] t196439 = true := by
  decide +kernel
def t196438 : CertTree := (.conflictDup 1 3 5 8)
theorem t196438_ok : checkTreeNode 11 72 13 [1,7,12,4,5,6,10,3,0,2] [] [] t196438 = true := by
  decide +kernel
def t196437 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196437_ok : checkTreeNode 11 72 13 [1,7,0,4,5,6,10,3,0,2] [12] [] t196437 = true := by
  decide +kernel
def t196436 : CertTree := (.advance 7 10 t214646)
theorem t196436_ok : checkTreeNode 11 72 13 [1,6,0,4,5,0,12,3,8,2] [] [] t196436 = true := by
  dsimp only [t196436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214646_ok]
  decide +kernel
def t196435 : CertTree := (.advance 7 10 t214645)
theorem t196435_ok : checkTreeNode 11 72 13 [1,6,0,4,5,12,0,3,8,2] [] [] t196435 = true := by
  dsimp only [t196435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214645_ok]
  decide +kernel
def t196434 : CertTree := (.advance 7 10 t214644)
theorem t196434_ok : checkTreeNode 11 72 13 [1,6,12,4,5,0,0,3,8,2] [] [] t196434 = true := by
  dsimp only [t196434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214644_ok]
  decide +kernel
def t196433 : CertTree := (.dual 4 [(1,p 0x89a318a24318818c2),(2,p 0x1e318c)] [])
theorem t196433_ok : checkTreeNode 11 72 13 [1,6,0,4,5,0,0,3,8,2] [12] [] t196433 = true := by
  decide +kernel
def t196432 : CertTree := (.advance 7 9 t214643)
theorem t196432_ok : checkTreeNode 11 72 13 [1,6,0,4,5,0,8,3,10,2] [] [] t196432 = true := by
  dsimp only [t196432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214643_ok]
  decide +kernel
def t196431 : CertTree := (.conflictDup 4 6 7 9)
theorem t196431_ok : checkTreeNode 11 72 13 [1,6,0,4,5,10,8,3,12,2] [] [] t196431 = true := by
  decide +kernel
def t196430 : CertTree := (.conflictDup 2 5 5 8)
theorem t196430_ok : checkTreeNode 11 72 13 [1,6,12,4,5,10,8,3,0,2] [] [] t196430 = true := by
  decide +kernel
def t196429 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196429_ok : checkTreeNode 11 72 13 [1,6,0,4,5,10,8,3,0,2] [12] [] t196429 = true := by
  decide +kernel
def t196428 : CertTree := (.conflictDup 2 4 8 10)
theorem t196428_ok : checkTreeNode 11 72 13 [1,6,10,4,5,0,8,3,12,2] [] [] t196428 = true := by
  decide +kernel
def t196427 : CertTree := (.conflictDup 1 4 5 7)
theorem t196427_ok : checkTreeNode 11 72 13 [1,6,10,4,5,12,8,3,0,2] [] [] t196427 = true := by
  decide +kernel
def t196426 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196426_ok : checkTreeNode 11 72 13 [1,6,10,4,5,0,8,3,0,2] [12] [] t196426 = true := by
  decide +kernel
def t167997 : CertTree := (.conflictDup 3 6 6 9)
theorem t167997_ok : checkTreeNode 11 72 12 [1,0,0,4,9,6,11,3,5,2] [] [] t167997 = true := by
  decide +kernel
def t167996 : CertTree := (.conflictDup 2 4 4 6)
theorem t167996_ok : checkTreeNode 11 72 12 [1,0,11,4,9,6,0,3,5,2] [] [] t167996 = true := by
  decide +kernel
def t167995 : CertTree := (.advance 0 2 t196449)
theorem t167995_ok : checkTreeNode 11 72 12 [1,11,0,4,9,6,0,3,5,2] [] [] t167995 = true := by
  dsimp only [t167995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196449_ok]
  decide +kernel
def t167994 : CertTree := (.dual 10004 [(78,p 0x1528e612728939069a2882),(310,p 0xa9273073945922082),(620,p 0x5493985922082),(310,p 0x5483985922082),(232,p 0x739c48a1082),(698,p 0xa1082)] [])
theorem t167994_ok : checkTreeNode 11 72 12 [1,0,0,4,9,6,0,3,5,2] [11] [] t167994 = true := by
  decide +kernel
def t167993 : CertTree := (.branch false t196446 [(1,t196447),(4,t196448)])
theorem t167993_ok : checkTreeNode 11 72 12 [1,0,9,4,0,6,11,3,5,2] [] [] t167993 = true := by
  dsimp only [t167993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196446_ok,t196447_ok,t196448_ok]
  decide +kernel
def t167992 : CertTree := (.branch false t196443 [(1,t196444),(6,t196445)])
theorem t167992_ok : checkTreeNode 11 72 12 [1,0,9,4,11,6,0,3,5,2] [] [] t167992 = true := by
  dsimp only [t167992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196443_ok,t196444_ok,t196445_ok]
  decide +kernel
def t167991 : CertTree := (.advance 0 2 t196442)
theorem t167991_ok : checkTreeNode 11 72 12 [1,11,9,4,0,6,0,3,5,2] [] [] t167991 = true := by
  dsimp only [t167991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196442_ok]
  decide +kernel
def t167990 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t167990_ok : checkTreeNode 11 72 12 [1,0,9,4,0,6,0,3,5,2] [11] [] t167990 = true := by
  decide +kernel
def t167989 : CertTree := (.advance 7 9 t196441)
theorem t167989_ok : checkTreeNode 11 72 12 [1,6,0,4,0,10,5,3,9,2] [] [] t167989 = true := by
  dsimp only [t167989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196441_ok]
  decide +kernel
def t167988 : CertTree := (.conflictDup 3 5 7 10)
theorem t167988_ok : checkTreeNode 11 72 12 [1,6,0,4,11,9,5,3,10,2] [] [] t167988 = true := by
  decide +kernel
def t167987 : CertTree := (.conflictDup 2 4 7 10)
theorem t167987_ok : checkTreeNode 11 72 12 [1,6,11,4,0,9,5,3,10,2] [] [] t167987 = true := by
  decide +kernel
def t167986 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t167986_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,5,3,10,2] [11] [] t167986 = true := by
  decide +kernel
def t167985 : CertTree := (.conflictDup 3 5 8 10)
theorem t167985_ok : checkTreeNode 11 72 12 [1,6,0,4,9,10,5,3,11,2] [] [] t167985 = true := by
  decide +kernel
def t167984 : CertTree := (.conflictDup 0 3 5 8)
theorem t167984_ok : checkTreeNode 11 72 12 [1,6,11,4,9,10,5,3,0,2] [] [] t167984 = true := by
  decide +kernel
def t167983 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167983_ok : checkTreeNode 11 72 12 [1,6,0,4,9,10,5,3,0,2] [11] [] t167983 = true := by
  decide +kernel
def t167982 : CertTree := (.conflictDup 3 5 8 10)
theorem t167982_ok : checkTreeNode 11 72 12 [1,6,10,4,9,0,5,3,11,2] [] [] t167982 = true := by
  decide +kernel
def t167981 : CertTree := (.conflictDup 1 3 5 7)
theorem t167981_ok : checkTreeNode 11 72 12 [1,6,10,4,9,11,5,3,0,2] [] [] t167981 = true := by
  decide +kernel
def t167980 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167980_ok : checkTreeNode 11 72 12 [1,6,10,4,9,0,5,3,0,2] [11] [] t167980 = true := by
  decide +kernel
def t167979 : CertTree := (.conflictDup 2 4 8 10)
theorem t167979_ok : checkTreeNode 11 72 12 [1,6,9,4,10,0,5,3,11,2] [] [] t167979 = true := by
  decide +kernel
def t167978 : CertTree := (.conflictDup 1 4 5 8)
theorem t167978_ok : checkTreeNode 11 72 12 [1,6,9,4,10,11,5,3,0,2] [] [] t167978 = true := by
  decide +kernel
def t167977 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167977_ok : checkTreeNode 11 72 12 [1,6,9,4,10,0,5,3,0,2] [11] [] t167977 = true := by
  decide +kernel
def t167976 : CertTree := (.advance 6 8 t196440)
theorem t167976_ok : checkTreeNode 11 72 12 [1,6,0,4,0,5,9,3,8,2] [] [] t167976 = true := by
  dsimp only [t167976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196440_ok]
  decide +kernel
def t167975 : CertTree := (.branch false t196437 [(2,t196438),(8,t196439)])
theorem t167975_ok : checkTreeNode 11 72 12 [1,7,0,4,5,6,10,3,0,2] [] [] t167975 = true := by
  dsimp only [t167975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196437_ok,t196438_ok,t196439_ok]
  decide +kernel
def t167974 : CertTree := (.branch false t196433 [(2,t196434),(5,t196435),(6,t196436)])
theorem t167974_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,0,3,8,2] [] [] t167974 = true := by
  dsimp only [t167974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196433_ok,t196434_ok,t196435_ok,t196436_ok]
  decide +kernel
def t167973 : CertTree := (.advance 8 10 t196432)
theorem t167973_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,8,3,10,2] [] [] t167973 = true := by
  dsimp only [t167973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196432_ok]
  decide +kernel
def t167972 : CertTree := (.branch false t196429 [(2,t196430),(8,t196431)])
theorem t167972_ok : checkTreeNode 11 72 12 [1,6,0,4,5,10,8,3,0,2] [] [] t167972 = true := by
  dsimp only [t167972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196429_ok,t196430_ok,t196431_ok]
  decide +kernel
def t167971 : CertTree := (.branch false t196426 [(5,t196427),(8,t196428)])
theorem t167971_ok : checkTreeNode 11 72 12 [1,6,10,4,5,0,8,3,0,2] [] [] t167971 = true := by
  dsimp only [t167971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196426_ok,t196427_ok,t196428_ok]
  decide +kernel
def t131431 : CertTree := (.branch false t167994 [(1,t167995),(2,t167996),(6,t167997)])
theorem t131431_ok : checkTreeNode 11 72 11 [1,0,0,4,9,6,0,3,5,2] [] [] t131431 = true := by
  dsimp only [t131431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167994_ok,t167995_ok,t167996_ok,t167997_ok]
  decide +kernel
def t131430 : CertTree := (.branch false t167990 [(1,t167991),(4,t167992),(6,t167993)])
theorem t131430_ok : checkTreeNode 11 72 11 [1,0,9,4,0,6,0,3,5,2] [] [] t131430 = true := by
  dsimp only [t131430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167990_ok,t167991_ok,t167992_ok,t167993_ok]
  decide +kernel
def t131429 : CertTree := (.advance 8 10 t167989)
theorem t131429_ok : checkTreeNode 11 72 11 [1,6,0,4,0,10,5,3,9,2] [] [] t131429 = true := by
  dsimp only [t131429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167989_ok]
  decide +kernel
def t131428 : CertTree := (.conflictDup 3 5 7 10)
theorem t131428_ok : checkTreeNode 11 72 11 [1,6,0,4,10,0,5,3,9,2] [] [] t131428 = true := by
  decide +kernel
def t131427 : CertTree := (.conflictDup 2 4 7 10)
theorem t131427_ok : checkTreeNode 11 72 11 [1,6,10,4,0,0,5,3,9,2] [] [] t131427 = true := by
  decide +kernel
def t131426 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t131426_ok : checkTreeNode 11 72 11 [1,6,0,4,0,0,5,3,9,2] [10] [] t131426 = true := by
  decide +kernel
def t131425 : CertTree := (.branch false t167986 [(2,t167987),(4,t167988)])
theorem t131425_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,5,3,10,2] [] [] t131425 = true := by
  dsimp only [t131425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167986_ok,t167987_ok,t167988_ok]
  decide +kernel
def t131424 : CertTree := (.conflictDup 3 5 5 7)
theorem t131424_ok : checkTreeNode 11 72 11 [1,6,0,4,10,9,5,3,0,2] [] [] t131424 = true := by
  decide +kernel
def t131423 : CertTree := (.conflictDup 0 3 5 8)
theorem t131423_ok : checkTreeNode 11 72 11 [1,6,10,4,0,9,5,3,0,2] [] [] t131423 = true := by
  decide +kernel
def t131422 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t131422_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,5,3,0,2] [10] [] t131422 = true := by
  decide +kernel
def t131421 : CertTree := (.conflictDup 3 5 7 9)
theorem t131421_ok : checkTreeNode 11 72 11 [1,6,0,4,9,0,5,3,10,2] [] [] t131421 = true := by
  decide +kernel
def t131420 : CertTree := (.branch false t167983 [(2,t167984),(8,t167985)])
theorem t131420_ok : checkTreeNode 11 72 11 [1,6,0,4,9,10,5,3,0,2] [] [] t131420 = true := by
  dsimp only [t131420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167983_ok,t167984_ok,t167985_ok]
  decide +kernel
def t131419 : CertTree := (.branch false t167980 [(5,t167981),(8,t167982)])
theorem t131419_ok : checkTreeNode 11 72 11 [1,6,10,4,9,0,5,3,0,2] [] [] t131419 = true := by
  dsimp only [t131419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167980_ok,t167981_ok,t167982_ok]
  decide +kernel
def t131418 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t131418_ok : checkTreeNode 11 72 11 [1,6,0,4,9,0,5,3,0,2] [10] [] t131418 = true := by
  decide +kernel
def t131417 : CertTree := (.conflictDup 1 3 7 10)
theorem t131417_ok : checkTreeNode 11 72 11 [1,6,9,4,0,0,5,3,10,2] [] [] t131417 = true := by
  decide +kernel
def t131416 : CertTree := (.conflictDup 1 3 5 7)
theorem t131416_ok : checkTreeNode 11 72 11 [1,6,9,4,0,10,5,3,0,2] [] [] t131416 = true := by
  decide +kernel
def t131415 : CertTree := (.branch false t167977 [(5,t167978),(8,t167979)])
theorem t131415_ok : checkTreeNode 11 72 11 [1,6,9,4,10,0,5,3,0,2] [] [] t131415 = true := by
  dsimp only [t131415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167977_ok,t167978_ok,t167979_ok]
  decide +kernel
def t131414 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t131414_ok : checkTreeNode 11 72 11 [1,6,9,4,0,0,5,3,0,2] [10] [] t131414 = true := by
  decide +kernel
def t131413 : CertTree := (.dual 10003 [(1429,p 0x22394824418820c2),(1428,p 0x18c6)] [])
theorem t131413_ok : checkTreeNode 11 72 11 [1,7,0,4,0,5,6,3,10,2] [] [] t131413 = true := by
  decide +kernel
def t131412 : CertTree := (.conflictDup 3 5 5 8)
theorem t131412_ok : checkTreeNode 11 72 11 [1,7,0,4,10,5,6,3,0,2] [] [] t131412 = true := by
  decide +kernel
def t131411 : CertTree := (.conflictDup 2 4 5 8)
theorem t131411_ok : checkTreeNode 11 72 11 [1,7,10,4,0,5,6,3,0,2] [] [] t131411 = true := by
  decide +kernel
def t131410 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t131410_ok : checkTreeNode 11 72 11 [1,7,0,4,0,5,6,3,0,2] [10] [] t131410 = true := by
  decide +kernel
def t131409 : CertTree := (.advance 7 9 t167976)
theorem t131409_ok : checkTreeNode 11 72 11 [1,6,0,4,0,5,9,3,8,2] [] [] t131409 = true := by
  dsimp only [t131409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167976_ok]
  decide +kernel
def t131408 : CertTree := (.conflictDup 3 6 7 10)
theorem t131408_ok : checkTreeNode 11 72 11 [1,7,0,4,5,6,0,3,10,2] [] [] t131408 = true := by
  decide +kernel
def t131407 : CertTree := (.advance 4 6 t167975)
theorem t131407_ok : checkTreeNode 11 72 11 [1,7,0,4,5,6,10,3,0,2] [] [] t131407 = true := by
  dsimp only [t131407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167975_ok]
  decide +kernel
def t131406 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839441c8),(1429,p 0x54a4a041ce)] [])
theorem t131406_ok : checkTreeNode 11 72 11 [1,7,10,4,5,6,0,3,0,2] [] [] t131406 = true := by
  decide +kernel
def t131405 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839441c834518828c2),(1429,p 0xa94940839c20c6)] [])
theorem t131405_ok : checkTreeNode 11 72 11 [1,7,0,4,5,6,0,3,0,2] [10] [] t131405 = true := by
  decide +kernel
def t131404 : CertTree := (.advance 7 9 t167974)
theorem t131404_ok : checkTreeNode 11 72 11 [1,6,0,4,5,0,0,3,8,2] [] [] t131404 = true := by
  dsimp only [t131404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167974_ok]
  decide +kernel
def t131403 : CertTree := (.advance 6 8 t167973)
theorem t131403_ok : checkTreeNode 11 72 11 [1,6,0,4,5,0,8,3,10,2] [] [] t131403 = true := by
  dsimp only [t131403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167973_ok]
  decide +kernel
def t131402 : CertTree := (.advance 6 8 t167972)
theorem t131402_ok : checkTreeNode 11 72 11 [1,6,0,4,5,10,8,3,0,2] [] [] t131402 = true := by
  dsimp only [t131402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167972_ok]
  decide +kernel
def t131401 : CertTree := (.advance 6 8 t167971)
theorem t131401_ok : checkTreeNode 11 72 11 [1,6,10,4,5,0,8,3,0,2] [] [] t131401 = true := by
  dsimp only [t131401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167971_ok]
  decide +kernel
def t131400 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t131400_ok : checkTreeNode 11 72 11 [1,6,0,4,5,0,8,3,0,2] [10] [] t131400 = true := by
  decide +kernel
def t131399 : CertTree := (.conflictDup 4 6 7 9)
theorem t131399_ok : checkTreeNode 11 72 11 [1,6,0,4,5,8,0,3,10,2] [] [] t131399 = true := by
  decide +kernel
def t131398 : CertTree := (.conflictDup 4 6 6 8)
theorem t131398_ok : checkTreeNode 11 72 11 [1,6,0,4,5,8,10,3,0,2] [] [] t131398 = true := by
  decide +kernel
def t131397 : CertTree := (.conflictDup 0 3 3 6)
theorem t131397_ok : checkTreeNode 11 72 11 [1,6,10,4,5,8,0,3,0,2] [] [] t131397 = true := by
  decide +kernel
def t131396 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839441c834518828c2),(1429,p 0xa94940839c20c6)] [])
theorem t131396_ok : checkTreeNode 11 72 11 [1,6,0,4,5,8,0,3,0,2] [10] [] t131396 = true := by
  decide +kernel
def t91791 : CertTree := (.dual 4 [(1,p 0x34629048e1882)] [])
theorem t91791_ok : checkTreeNode 11 72 10 [1,0,0,4,0,6,9,3,5,2] [] [] t91791 = true := by
  decide +kernel
def t91790 : CertTree := (.advance 7 10 t131431)
theorem t91790_ok : checkTreeNode 11 72 10 [1,0,0,4,9,6,0,3,5,2] [] [] t91790 = true := by
  dsimp only [t91790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131431_ok]
  decide +kernel
def t91789 : CertTree := (.advance 7 10 t131430)
theorem t91789_ok : checkTreeNode 11 72 10 [1,0,9,4,0,6,0,3,5,2] [] [] t91789 = true := by
  dsimp only [t91789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131430_ok]
  decide +kernel
def t91788 : CertTree := (.conflictDup 0 2 7 10)
theorem t91788_ok : checkTreeNode 11 72 10 [1,9,0,4,0,6,0,3,5,2] [] [] t91788 = true := by
  decide +kernel
def t91787 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t91787_ok : checkTreeNode 11 72 10 [1,0,0,4,0,6,0,3,5,2] [9] [] t91787 = true := by
  decide +kernel
def t91786 : CertTree := (.conflictDup 2 4 8 10)
theorem t91786_ok : checkTreeNode 11 72 10 [1,0,7,4,6,0,5,3,9,2] [] [] t91786 = true := by
  decide +kernel
def t91785 : CertTree := (.conflictDup 2 5 5 8)
theorem t91785_ok : checkTreeNode 11 72 10 [1,0,7,4,6,9,5,3,0,2] [] [] t91785 = true := by
  decide +kernel
def t91784 : CertTree := (.conflictDup 0 2 3 5)
theorem t91784_ok : checkTreeNode 11 72 10 [1,9,7,4,6,0,5,3,0,2] [] [] t91784 = true := by
  decide +kernel
def t91783 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91783_ok : checkTreeNode 11 72 10 [1,0,7,4,6,0,5,3,0,2] [9] [] t91783 = true := by
  decide +kernel
def t91782 : CertTree := (.conflictDup 5 7 7 9)
theorem t91782_ok : checkTreeNode 11 72 10 [1,0,6,4,0,7,5,3,9,2] [] [] t91782 = true := by
  decide +kernel
def t91781 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t91781_ok : checkTreeNode 11 72 10 [1,0,6,4,9,7,5,3,0,2] [] [] t91781 = true := by
  decide +kernel
def t91780 : CertTree := (.conflictDup 1 3 5 8)
theorem t91780_ok : checkTreeNode 11 72 10 [1,9,6,4,0,7,5,3,0,2] [] [] t91780 = true := by
  decide +kernel
def t91779 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t91779_ok : checkTreeNode 11 72 10 [1,0,6,4,0,7,5,3,0,2] [9] [] t91779 = true := by
  decide +kernel
def t91778 : CertTree := (.conflictDup 3 5 8 10)
theorem t91778_ok : checkTreeNode 11 72 10 [1,0,6,4,7,0,5,3,9,2] [] [] t91778 = true := by
  decide +kernel
def t91777 : CertTree := (.conflictDup 2 5 5 8)
theorem t91777_ok : checkTreeNode 11 72 10 [1,0,6,4,7,9,5,3,0,2] [] [] t91777 = true := by
  decide +kernel
def t91776 : CertTree := (.conflictDup 0 2 2 4)
theorem t91776_ok : checkTreeNode 11 72 10 [1,9,6,4,7,0,5,3,0,2] [] [] t91776 = true := by
  decide +kernel
def t91775 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91775_ok : checkTreeNode 11 72 10 [1,0,6,4,7,0,5,3,0,2] [9] [] t91775 = true := by
  decide +kernel
def t91774 : CertTree := (.branch false t131426 [(2,t131427),(4,t131428),(5,t131429)])
theorem t91774_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,5,3,9,2] [] [] t91774 = true := by
  dsimp only [t91774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131426_ok,t131427_ok,t131428_ok,t131429_ok]
  decide +kernel
def t91773 : CertTree := (.branch false t131422 [(2,t131423),(4,t131424),(8,t131425)])
theorem t91773_ok : checkTreeNode 11 72 10 [1,6,0,4,0,9,5,3,0,2] [] [] t91773 = true := by
  dsimp only [t91773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131422_ok,t131423_ok,t131424_ok,t131425_ok]
  decide +kernel
def t91772 : CertTree := (.branch false t131418 [(2,t131419),(5,t131420),(8,t131421)])
theorem t91772_ok : checkTreeNode 11 72 10 [1,6,0,4,9,0,5,3,0,2] [] [] t91772 = true := by
  dsimp only [t91772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131418_ok,t131419_ok,t131420_ok,t131421_ok]
  decide +kernel
def t91771 : CertTree := (.branch false t131414 [(4,t131415),(5,t131416),(8,t131417)])
theorem t91771_ok : checkTreeNode 11 72 10 [1,6,9,4,0,0,5,3,0,2] [] [] t91771 = true := by
  dsimp only [t91771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131414_ok,t131415_ok,t131416_ok,t131417_ok]
  decide +kernel
def t91770 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t91770_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,5,3,0,2] [9] [] t91770 = true := by
  decide +kernel
def t91769 : CertTree := (.branch false t131410 [(2,t131411),(4,t131412),(8,t131413)])
theorem t91769_ok : checkTreeNode 11 72 10 [1,7,0,4,0,5,6,3,0,2] [] [] t91769 = true := by
  dsimp only [t91769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131410_ok,t131411_ok,t131412_ok,t131413_ok]
  decide +kernel
def t91768 : CertTree := (.conflictDup 4 6 8 10)
theorem t91768_ok : checkTreeNode 11 72 10 [1,7,0,4,6,5,0,3,9,2] [] [] t91768 = true := by
  decide +kernel
def t91767 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c34518828c2),(833,p 0xa94940a49c524c2c418820c2)] [])
theorem t91767_ok : checkTreeNode 11 72 10 [1,7,0,4,6,5,9,3,0,2] [] [] t91767 = true := by
  decide +kernel
def t91766 : CertTree := (.dual 10000 [(1364,p 0x2a525044839839ca),(454,p 0x1529282241cc),(682,p 0x1529281e39cc)] [])
theorem t91766_ok : checkTreeNode 11 72 10 [1,7,9,4,6,5,0,3,0,2] [] [] t91766 = true := by
  decide +kernel
def t91765 : CertTree := (.dual 20 [(1,p 0x54a4a0a92730839441c834518828c2),(1,p 0x54a4a0a90730839439c834518828c2),(7,p 0x4a52)] [])
theorem t91765_ok : checkTreeNode 11 72 10 [1,7,0,4,6,5,0,3,0,2] [9] [] t91765 = true := by
  decide +kernel
def t91764 : CertTree := (.advance 8 10 t131409)
theorem t91764_ok : checkTreeNode 11 72 10 [1,6,0,4,0,5,9,3,8,2] [] [] t91764 = true := by
  dsimp only [t91764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131409_ok]
  decide +kernel
def t91763 : CertTree := (.conflictDup 3 5 7 10)
theorem t91763_ok : checkTreeNode 11 72 10 [1,6,0,4,9,5,0,3,8,2] [] [] t91763 = true := by
  decide +kernel
def t91762 : CertTree := (.conflictDup 2 4 7 10)
theorem t91762_ok : checkTreeNode 11 72 10 [1,6,9,4,0,5,0,3,8,2] [] [] t91762 = true := by
  decide +kernel
def t91761 : CertTree := (.dual 16 [(1,p 0x1520e61a314824418820c2),(1,p 0x1120e61a314824418820c2),(2,p 0x2239cc34629020c6)] [])
theorem t91761_ok : checkTreeNode 11 72 10 [1,6,0,4,0,5,0,3,8,2] [9] [] t91761 = true := by
  decide +kernel
def t91760 : CertTree := (.conflictDup 6 8 8 10)
theorem t91760_ok : checkTreeNode 11 72 10 [1,6,0,4,0,5,8,3,9,2] [] [] t91760 = true := by
  decide +kernel
def t91759 : CertTree := (.conflictDup 3 5 5 7)
theorem t91759_ok : checkTreeNode 11 72 10 [1,6,0,4,9,5,8,3,0,2] [] [] t91759 = true := by
  decide +kernel
def t91758 : CertTree := (.conflictDup 0 3 5 8)
theorem t91758_ok : checkTreeNode 11 72 10 [1,6,9,4,0,5,8,3,0,2] [] [] t91758 = true := by
  decide +kernel
def t91757 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t91757_ok : checkTreeNode 11 72 10 [1,6,0,4,0,5,8,3,0,2] [9] [] t91757 = true := by
  decide +kernel
def t91756 : CertTree := (.conflictDup 3 5 7 9)
theorem t91756_ok : checkTreeNode 11 72 10 [1,6,0,4,8,5,0,3,9,2] [] [] t91756 = true := by
  decide +kernel
def t91755 : CertTree := (.conflictDup 3 5 6 8)
theorem t91755_ok : checkTreeNode 11 72 10 [1,6,0,4,8,5,9,3,0,2] [] [] t91755 = true := by
  decide +kernel
def t91754 : CertTree := (.conflictDup 2 4 4 6)
theorem t91754_ok : checkTreeNode 11 72 10 [1,6,9,4,8,5,0,3,0,2] [] [] t91754 = true := by
  decide +kernel
def t91753 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t91753_ok : checkTreeNode 11 72 10 [1,6,0,4,8,5,0,3,0,2] [9] [] t91753 = true := by
  decide +kernel
def t91752 : CertTree := (.conflictDup 1 3 7 10)
theorem t91752_ok : checkTreeNode 11 72 10 [1,6,8,4,0,5,0,3,9,2] [] [] t91752 = true := by
  decide +kernel
def t91751 : CertTree := (.conflictDup 2 4 6 8)
theorem t91751_ok : checkTreeNode 11 72 10 [1,6,8,4,0,5,9,3,0,2] [] [] t91751 = true := by
  decide +kernel
def t91750 : CertTree := (.conflictDup 1 3 4 6)
theorem t91750_ok : checkTreeNode 11 72 10 [1,6,8,4,9,5,0,3,0,2] [] [] t91750 = true := by
  decide +kernel
def t91749 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91749_ok : checkTreeNode 11 72 10 [1,6,8,4,0,5,0,3,0,2] [9] [] t91749 = true := by
  decide +kernel
def t91748 : CertTree := (.branch false t131405 [(2,t131406),(6,t131407),(8,t131408)])
theorem t91748_ok : checkTreeNode 11 72 10 [1,7,0,4,5,6,0,3,0,2] [] [] t91748 = true := by
  dsimp only [t91748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131405_ok,t131406_ok,t131407_ok,t131408_ok]
  decide +kernel
def t91747 : CertTree := (.advance 8 10 t131404)
theorem t91747_ok : checkTreeNode 11 72 10 [1,6,0,4,5,0,0,3,8,2] [] [] t91747 = true := by
  dsimp only [t91747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131404_ok]
  decide +kernel
def t91746 : CertTree := (.branch false t131400 [(2,t131401),(5,t131402),(8,t131403)])
theorem t91746_ok : checkTreeNode 11 72 10 [1,6,0,4,5,0,8,3,0,2] [] [] t91746 = true := by
  dsimp only [t91746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131400_ok,t131401_ok,t131402_ok,t131403_ok]
  decide +kernel
def t91745 : CertTree := (.branch false t131396 [(2,t131397),(6,t131398),(8,t131399)])
theorem t91745_ok : checkTreeNode 11 72 10 [1,6,0,4,5,8,0,3,0,2] [] [] t91745 = true := by
  dsimp only [t91745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131396_ok,t131397_ok,t131398_ok,t131399_ok]
  decide +kernel
def t55490 : CertTree := (.branch false t91787 [(1,t91788),(2,t91789),(4,t91790),(6,t91791)])
theorem t55490_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,0,3,5,2] [] [] t55490 = true := by
  dsimp only [t55490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91787_ok,t91788_ok,t91789_ok,t91790_ok,t91791_ok]
  decide +kernel
def t55489 : CertTree := (.branch false t91783 [(1,t91784),(5,t91785),(8,t91786)])
theorem t55489_ok : checkTreeNode 11 72 9 [1,0,7,4,6,0,5,3,0,2] [] [] t55489 = true := by
  dsimp only [t55489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91783_ok,t91784_ok,t91785_ok,t91786_ok]
  decide +kernel
def t55488 : CertTree := (.branch false t91779 [(1,t91780),(4,t91781),(8,t91782)])
theorem t55488_ok : checkTreeNode 11 72 9 [1,0,6,4,0,7,5,3,0,2] [] [] t55488 = true := by
  dsimp only [t55488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91779_ok,t91780_ok,t91781_ok,t91782_ok]
  decide +kernel
def t55487 : CertTree := (.branch false t91775 [(1,t91776),(5,t91777),(8,t91778)])
theorem t55487_ok : checkTreeNode 11 72 9 [1,0,6,4,7,0,5,3,0,2] [] [] t55487 = true := by
  dsimp only [t55487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91775_ok,t91776_ok,t91777_ok,t91778_ok]
  decide +kernel
def t55486 : CertTree := (.branch false t91770 [(2,t91771),(4,t91772),(5,t91773),(8,t91774)])
theorem t55486_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,5,3,0,2] [] [] t55486 = true := by
  dsimp only [t55486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91770_ok,t91771_ok,t91772_ok,t91773_ok,t91774_ok]
  decide +kernel
def t55485 : CertTree := (.advance 6 8 t91769)
theorem t55485_ok : checkTreeNode 11 72 9 [1,7,0,4,0,5,6,3,0,2] [] [] t55485 = true := by
  dsimp only [t55485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91769_ok]
  decide +kernel
def t55484 : CertTree := (.branch false t91765 [(2,t91766),(6,t91767),(8,t91768)])
theorem t55484_ok : checkTreeNode 11 72 9 [1,7,0,4,6,5,0,3,0,2] [] [] t55484 = true := by
  dsimp only [t55484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91765_ok,t91766_ok,t91767_ok,t91768_ok]
  decide +kernel
def t55483 : CertTree := (.conflictDup 2 4 8 10)
theorem t55483_ok : checkTreeNode 11 72 9 [1,0,6,4,7,5,0,3,8,2] [] [] t55483 = true := by
  decide +kernel
def t55482 : CertTree := (.conflictDup 3 5 6 8)
theorem t55482_ok : checkTreeNode 11 72 9 [1,0,6,4,7,5,8,3,0,2] [] [] t55482 = true := by
  decide +kernel
def t55481 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t55481_ok : checkTreeNode 11 72 9 [1,8,6,4,7,5,0,3,0,2] [] [] t55481 = true := by
  decide +kernel
def t55480 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55480_ok : checkTreeNode 11 72 9 [1,0,6,4,7,5,0,3,0,2] [8] [] t55480 = true := by
  decide +kernel
def t55479 : CertTree := (.branch false t91761 [(2,t91762),(4,t91763),(6,t91764)])
theorem t55479_ok : checkTreeNode 11 72 9 [1,6,0,4,0,5,0,3,8,2] [] [] t55479 = true := by
  dsimp only [t55479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91761_ok,t91762_ok,t91763_ok,t91764_ok]
  decide +kernel
def t55478 : CertTree := (.branch false t91757 [(2,t91758),(4,t91759),(8,t91760)])
theorem t55478_ok : checkTreeNode 11 72 9 [1,6,0,4,0,5,8,3,0,2] [] [] t55478 = true := by
  dsimp only [t55478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91757_ok,t91758_ok,t91759_ok,t91760_ok]
  decide +kernel
def t55477 : CertTree := (.branch false t91753 [(2,t91754),(6,t91755),(8,t91756)])
theorem t55477_ok : checkTreeNode 11 72 9 [1,6,0,4,8,5,0,3,0,2] [] [] t55477 = true := by
  dsimp only [t55477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91753_ok,t91754_ok,t91755_ok,t91756_ok]
  decide +kernel
def t55476 : CertTree := (.branch false t91749 [(4,t91750),(6,t91751),(8,t91752)])
theorem t55476_ok : checkTreeNode 11 72 9 [1,6,8,4,0,5,0,3,0,2] [] [] t55476 = true := by
  dsimp only [t55476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91749_ok,t91750_ok,t91751_ok,t91752_ok]
  decide +kernel
def t55475 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t55475_ok : checkTreeNode 11 72 9 [1,6,0,4,0,5,0,3,0,2] [8] [] t55475 = true := by
  decide +kernel
def t55474 : CertTree := (.advance 3 5 t91748)
theorem t55474_ok : checkTreeNode 11 72 9 [1,7,0,4,5,6,0,3,0,2] [] [] t55474 = true := by
  dsimp only [t55474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91748_ok]
  decide +kernel
def t55473 : CertTree := (.conflictDup 2 4 8 10)
theorem t55473_ok : checkTreeNode 11 72 9 [1,0,6,4,5,7,0,3,8,2] [] [] t55473 = true := by
  decide +kernel
def t55472 : CertTree := (.conflictDup 2 5 5 7)
theorem t55472_ok : checkTreeNode 11 72 9 [1,0,6,4,5,7,8,3,0,2] [] [] t55472 = true := by
  decide +kernel
def t55471 : CertTree := (.conflictDup 0 2 3 5)
theorem t55471_ok : checkTreeNode 11 72 9 [1,8,6,4,5,7,0,3,0,2] [] [] t55471 = true := by
  decide +kernel
def t55470 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55470_ok : checkTreeNode 11 72 9 [1,0,6,4,5,7,0,3,0,2] [8] [] t55470 = true := by
  decide +kernel
def t55469 : CertTree := (.advance 3 5 t91747)
theorem t55469_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,0,3,8,2] [] [] t55469 = true := by
  dsimp only [t55469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91747_ok]
  decide +kernel
def t55468 : CertTree := (.advance 3 5 t91746)
theorem t55468_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,8,3,0,2] [] [] t55468 = true := by
  dsimp only [t55468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91746_ok]
  decide +kernel
def t55467 : CertTree := (.advance 3 5 t91745)
theorem t55467_ok : checkTreeNode 11 72 9 [1,6,0,4,5,8,0,3,0,2] [] [] t55467 = true := by
  dsimp only [t55467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91745_ok]
  decide +kernel
def t55466 : CertTree := (.dual 10000 [(1081,p 0xa9494154473143188),(270,p 0xa9494134463143188),(541,p 0x54a4a089a318a)] [])
theorem t55466_ok : checkTreeNode 11 72 9 [1,6,8,4,5,0,0,3,0,2] [] [] t55466 = true := by
  decide +kernel
def t55465 : CertTree := (.dual 10000 [(1081,p 0xa94941544731431882c418820c2),(270,p 0xa94941344631431882c418820c2),(541,p 0xa94941134631418c6)] [])
theorem t55465_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,0,3,0,2] [8] [] t55465 = true := by
  decide +kernel
def t55464 : CertTree := (.conflictDup 6 8 8 10)
theorem t55464_ok : checkTreeNode 11 72 9 [1,0,5,4,0,6,7,3,8,2] [] [] t55464 = true := by
  decide +kernel
def t55463 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t55463_ok : checkTreeNode 11 72 9 [1,0,5,4,8,6,7,3,0,2] [] [] t55463 = true := by
  decide +kernel
def t55462 : CertTree := (.conflictDup 1 3 5 7)
theorem t55462_ok : checkTreeNode 11 72 9 [1,8,5,4,0,6,7,3,0,2] [] [] t55462 = true := by
  decide +kernel
def t55461 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t55461_ok : checkTreeNode 11 72 9 [1,0,5,4,0,6,7,3,0,2] [8] [] t55461 = true := by
  decide +kernel
def t55460 : CertTree := (.conflictDup 4 6 7 10)
theorem t55460_ok : checkTreeNode 11 72 9 [1,0,5,4,7,6,0,3,8,2] [] [] t55460 = true := by
  decide +kernel
def t55459 : CertTree := (.conflictDup 3 5 6 8)
theorem t55459_ok : checkTreeNode 11 72 9 [1,0,5,4,7,6,8,3,0,2] [] [] t55459 = true := by
  decide +kernel
def t55458 : CertTree := (.conflictDup 1 3 4 6)
theorem t55458_ok : checkTreeNode 11 72 9 [1,8,5,4,7,6,0,3,0,2] [] [] t55458 = true := by
  decide +kernel
def t55457 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55457_ok : checkTreeNode 11 72 9 [1,0,5,4,7,6,0,3,0,2] [8] [] t55457 = true := by
  decide +kernel
def t55456 : CertTree := (.conflictDup 3 5 8 10)
theorem t55456_ok : checkTreeNode 11 72 9 [1,0,5,4,6,7,0,3,8,2] [] [] t55456 = true := by
  decide +kernel
def t55455 : CertTree := (.conflictDup 2 5 5 7)
theorem t55455_ok : checkTreeNode 11 72 9 [1,0,5,4,6,7,8,3,0,2] [] [] t55455 = true := by
  decide +kernel
def t55454 : CertTree := (.conflictDup 1 3 4 6)
theorem t55454_ok : checkTreeNode 11 72 9 [1,8,5,4,6,7,0,3,0,2] [] [] t55454 = true := by
  decide +kernel
def t55453 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55453_ok : checkTreeNode 11 72 9 [1,0,5,4,6,7,0,3,0,2] [8] [] t55453 = true := by
  decide +kernel
def t28652 : CertTree := (.advance 7 9 t55490)
theorem t28652_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,0,3,5,2] [] [] t28652 = true := by
  dsimp only [t28652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55490_ok]
  decide +kernel
def t28651 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t28651_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,5,3,7,2] [] [] t28651 = true := by
  decide +kernel
def t28650 : CertTree := (.conflictDup 3 5 5 7)
theorem t28650_ok : checkTreeNode 11 72 8 [1,0,0,4,7,6,5,3,0,2] [] [] t28650 = true := by
  decide +kernel
def t28649 : CertTree := (.conflictDup 2 4 5 7)
theorem t28649_ok : checkTreeNode 11 72 8 [1,0,7,4,0,6,5,3,0,2] [] [] t28649 = true := by
  decide +kernel
def t28648 : CertTree := (.conflictDup 0 2 6 8)
theorem t28648_ok : checkTreeNode 11 72 8 [1,7,0,4,0,6,5,3,0,2] [] [] t28648 = true := by
  decide +kernel
def t28647 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t28647_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,5,3,0,2] [7] [] t28647 = true := by
  decide +kernel
def t28646 : CertTree := (.conflictDup 3 5 7 9)
theorem t28646_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,5,3,7,2] [] [] t28646 = true := by
  decide +kernel
def t28645 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t28645_ok : checkTreeNode 11 72 8 [1,0,0,4,6,7,5,3,0,2] [] [] t28645 = true := by
  decide +kernel
def t28644 : CertTree := (.advance 6 8 t55489)
theorem t28644_ok : checkTreeNode 11 72 8 [1,0,7,4,6,0,5,3,0,2] [] [] t28644 = true := by
  dsimp only [t28644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55489_ok]
  decide +kernel
def t28643 : CertTree := (.conflictDup 0 2 6 8)
theorem t28643_ok : checkTreeNode 11 72 8 [1,7,0,4,6,0,5,3,0,2] [] [] t28643 = true := by
  decide +kernel
def t28642 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t28642_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,5,3,0,2] [7] [] t28642 = true := by
  decide +kernel
def t28641 : CertTree := (.conflictDup 2 4 7 9)
theorem t28641_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,5,3,7,2] [] [] t28641 = true := by
  decide +kernel
def t28640 : CertTree := (.advance 6 8 t55488)
theorem t28640_ok : checkTreeNode 11 72 8 [1,0,6,4,0,7,5,3,0,2] [] [] t28640 = true := by
  dsimp only [t28640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55488_ok]
  decide +kernel
def t28639 : CertTree := (.advance 6 8 t55487)
theorem t28639_ok : checkTreeNode 11 72 8 [1,0,6,4,7,0,5,3,0,2] [] [] t28639 = true := by
  dsimp only [t28639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55487_ok]
  decide +kernel
def t28638 : CertTree := (.conflictDup 0 2 6 8)
theorem t28638_ok : checkTreeNode 11 72 8 [1,7,6,4,0,0,5,3,0,2] [] [] t28638 = true := by
  decide +kernel
def t28637 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t28637_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,5,3,0,2] [7] [] t28637 = true := by
  decide +kernel
def t28636 : CertTree := (.advance 6 8 t55486)
theorem t28636_ok : checkTreeNode 11 72 8 [1,6,0,4,0,0,5,3,0,2] [] [] t28636 = true := by
  dsimp only [t28636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55486_ok]
  decide +kernel
def t28635 : CertTree := (.dual 10000 [(833,p 0x34629048a1082),(2500,p 0x2c529048a1082),(1667,p 0x529448a1082)] [])
theorem t28635_ok : checkTreeNode 11 72 8 [1,0,0,4,0,5,7,3,6,2] [] [] t28635 = true := by
  decide +kernel
def t28634 : CertTree := (.conflictDup 3 5 7 10)
theorem t28634_ok : checkTreeNode 11 72 8 [1,0,0,4,7,5,0,3,6,2] [] [] t28634 = true := by
  decide +kernel
def t28633 : CertTree := (.conflictDup 2 4 7 10)
theorem t28633_ok : checkTreeNode 11 72 8 [1,0,7,4,0,5,0,3,6,2] [] [] t28633 = true := by
  decide +kernel
def t28632 : CertTree := (.conflictDup 0 2 8 10)
theorem t28632_ok : checkTreeNode 11 72 8 [1,7,0,4,0,5,0,3,6,2] [] [] t28632 = true := by
  decide +kernel
def t28631 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t28631_ok : checkTreeNode 11 72 8 [1,0,0,4,0,5,0,3,6,2] [7] [] t28631 = true := by
  decide +kernel
def t28630 : CertTree := (.conflictDup 6 8 8 10)
theorem t28630_ok : checkTreeNode 11 72 8 [1,0,0,4,0,5,6,3,7,2] [] [] t28630 = true := by
  decide +kernel
def t28629 : CertTree := (.conflictDup 3 5 5 7)
theorem t28629_ok : checkTreeNode 11 72 8 [1,0,0,4,7,5,6,3,0,2] [] [] t28629 = true := by
  decide +kernel
def t28628 : CertTree := (.conflictDup 2 4 5 7)
theorem t28628_ok : checkTreeNode 11 72 8 [1,0,7,4,0,5,6,3,0,2] [] [] t28628 = true := by
  decide +kernel
def t28627 : CertTree := (.advance 0 2 t55485)
theorem t28627_ok : checkTreeNode 11 72 8 [1,7,0,4,0,5,6,3,0,2] [] [] t28627 = true := by
  dsimp only [t28627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55485_ok]
  decide +kernel
def t28626 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t28626_ok : checkTreeNode 11 72 8 [1,0,0,4,0,5,6,3,0,2] [7] [] t28626 = true := by
  decide +kernel
def t28625 : CertTree := (.conflictDup 3 5 7 9)
theorem t28625_ok : checkTreeNode 11 72 8 [1,0,0,4,6,5,0,3,7,2] [] [] t28625 = true := by
  decide +kernel
def t28624 : CertTree := (.conflictDup 3 5 6 8)
theorem t28624_ok : checkTreeNode 11 72 8 [1,0,0,4,6,5,7,3,0,2] [] [] t28624 = true := by
  decide +kernel
def t28623 : CertTree := (.conflictDup 2 4 4 6)
theorem t28623_ok : checkTreeNode 11 72 8 [1,0,7,4,6,5,0,3,0,2] [] [] t28623 = true := by
  decide +kernel
def t28622 : CertTree := (.advance 0 2 t55484)
theorem t28622_ok : checkTreeNode 11 72 8 [1,7,0,4,6,5,0,3,0,2] [] [] t28622 = true := by
  dsimp only [t28622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55484_ok]
  decide +kernel
def t28621 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t28621_ok : checkTreeNode 11 72 8 [1,0,0,4,6,5,0,3,0,2] [7] [] t28621 = true := by
  decide +kernel
def t28620 : CertTree := (.conflictDup 2 4 7 9)
theorem t28620_ok : checkTreeNode 11 72 8 [1,0,6,4,0,5,0,3,7,2] [] [] t28620 = true := by
  decide +kernel
def t28619 : CertTree := (.conflictDup 2 4 6 8)
theorem t28619_ok : checkTreeNode 11 72 8 [1,0,6,4,0,5,7,3,0,2] [] [] t28619 = true := by
  decide +kernel
def t28618 : CertTree := (.branch false t55480 [(1,t55481),(6,t55482),(8,t55483)])
theorem t28618_ok : checkTreeNode 11 72 8 [1,0,6,4,7,5,0,3,0,2] [] [] t28618 = true := by
  dsimp only [t28618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55480_ok,t55481_ok,t55482_ok,t55483_ok]
  decide +kernel
def t28617 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t28617_ok : checkTreeNode 11 72 8 [1,7,6,4,0,5,0,3,0,2] [] [] t28617 = true := by
  decide +kernel
def t28616 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t28616_ok : checkTreeNode 11 72 8 [1,0,6,4,0,5,0,3,0,2] [7] [] t28616 = true := by
  decide +kernel
def t28615 : CertTree := (.branch false t55475 [(2,t55476),(4,t55477),(6,t55478),(8,t55479)])
theorem t28615_ok : checkTreeNode 11 72 8 [1,6,0,4,0,5,0,3,0,2] [] [] t28615 = true := by
  dsimp only [t28615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55475_ok,t55476_ok,t55477_ok,t55478_ok,t55479_ok]
  decide +kernel
def t28614 : CertTree := (.conflictDup 3 5 8 10)
theorem t28614_ok : checkTreeNode 11 72 8 [1,0,0,4,5,6,0,3,7,2] [] [] t28614 = true := by
  decide +kernel
def t28613 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t28613_ok : checkTreeNode 11 72 8 [1,0,0,4,5,6,7,3,0,2] [] [] t28613 = true := by
  decide +kernel
def t28612 : CertTree := (.conflictDup 2 4 4 6)
theorem t28612_ok : checkTreeNode 11 72 8 [1,0,7,4,5,6,0,3,0,2] [] [] t28612 = true := by
  decide +kernel
def t28611 : CertTree := (.advance 0 2 t55474)
theorem t28611_ok : checkTreeNode 11 72 8 [1,7,0,4,5,6,0,3,0,2] [] [] t28611 = true := by
  dsimp only [t28611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55474_ok]
  decide +kernel
def t28610 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t28610_ok : checkTreeNode 11 72 8 [1,0,0,4,5,6,0,3,0,2] [7] [] t28610 = true := by
  decide +kernel
def t28609 : CertTree := (.conflictDup 3 5 8 10)
theorem t28609_ok : checkTreeNode 11 72 8 [1,0,6,4,5,0,0,3,7,2] [] [] t28609 = true := by
  decide +kernel
def t28608 : CertTree := (.conflictDup 2 4 6 8)
theorem t28608_ok : checkTreeNode 11 72 8 [1,0,6,4,5,0,7,3,0,2] [] [] t28608 = true := by
  decide +kernel
def t28607 : CertTree := (.branch false t55470 [(1,t55471),(6,t55472),(8,t55473)])
theorem t28607_ok : checkTreeNode 11 72 8 [1,0,6,4,5,7,0,3,0,2] [] [] t28607 = true := by
  dsimp only [t28607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55470_ok,t55471_ok,t55472_ok,t55473_ok]
  decide +kernel
def t28606 : CertTree := (.dual 16 [(2,p 0xa9494154473143188),(1,p 0x54a4a089a318a)] [])
theorem t28606_ok : checkTreeNode 11 72 8 [1,7,6,4,5,0,0,3,0,2] [] [] t28606 = true := by
  decide +kernel
def t28605 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t28605_ok : checkTreeNode 11 72 8 [1,0,6,4,5,0,0,3,0,2] [7] [] t28605 = true := by
  decide +kernel
def t28604 : CertTree := (.branch false t55465 [(2,t55466),(5,t55467),(6,t55468),(8,t55469)])
theorem t28604_ok : checkTreeNode 11 72 8 [1,6,0,4,5,0,0,3,0,2] [] [] t28604 = true := by
  dsimp only [t28604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55465_ok,t55466_ok,t55467_ok,t55468_ok,t55469_ok]
  decide +kernel
def t28603 : CertTree := (.conflictDup 2 4 8 10)
theorem t28603_ok : checkTreeNode 11 72 8 [1,0,5,4,0,6,0,3,7,2] [] [] t28603 = true := by
  decide +kernel
def t28602 : CertTree := (.branch false t55461 [(1,t55462),(4,t55463),(8,t55464)])
theorem t28602_ok : checkTreeNode 11 72 8 [1,0,5,4,0,6,7,3,0,2] [] [] t28602 = true := by
  dsimp only [t28602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55461_ok,t55462_ok,t55463_ok,t55464_ok]
  decide +kernel
def t28601 : CertTree := (.branch false t55457 [(1,t55458),(6,t55459),(8,t55460)])
theorem t28601_ok : checkTreeNode 11 72 8 [1,0,5,4,7,6,0,3,0,2] [] [] t28601 = true := by
  dsimp only [t28601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55457_ok,t55458_ok,t55459_ok,t55460_ok]
  decide +kernel
def t28600 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc3462902946),(833,p 0xa9494111ce6162948)] [])
theorem t28600_ok : checkTreeNode 11 72 8 [1,7,5,4,0,6,0,3,0,2] [] [] t28600 = true := by
  decide +kernel
def t28599 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t28599_ok : checkTreeNode 11 72 8 [1,0,5,4,0,6,0,3,0,2] [7] [] t28599 = true := by
  decide +kernel
def t28598 : CertTree := (.conflictDup 2 4 8 10)
theorem t28598_ok : checkTreeNode 11 72 8 [1,0,5,4,6,0,0,3,7,2] [] [] t28598 = true := by
  decide +kernel
def t28597 : CertTree := (.conflictDup 3 5 6 8)
theorem t28597_ok : checkTreeNode 11 72 8 [1,0,5,4,6,0,7,3,0,2] [] [] t28597 = true := by
  decide +kernel
def t28596 : CertTree := (.branch false t55453 [(1,t55454),(6,t55455),(8,t55456)])
theorem t28596_ok : checkTreeNode 11 72 8 [1,0,5,4,6,7,0,3,0,2] [] [] t28596 = true := by
  dsimp only [t28596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55453_ok,t55454_ok,t55455_ok,t55456_ok]
  decide +kernel
def t28595 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t28595_ok : checkTreeNode 11 72 8 [1,7,5,4,6,0,0,3,0,2] [] [] t28595 = true := by
  decide +kernel
def t28594 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t28594_ok : checkTreeNode 11 72 8 [1,0,5,4,6,0,0,3,0,2] [7] [] t28594 = true := by
  decide +kernel
def t11954 : CertTree := (.dual 10000 [(833,p 0x113c529058e1882),(834,p 0xf34529048e1882),(833,p 0xf2c529048a1082),(833,p 0xf2c529038a1082)] [])
theorem t11954_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,6,3,5,2] [] [] t11954 = true := by
  decide +kernel
def t11953 : CertTree := (.advance 8 10 t28652)
theorem t11953_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,0,3,5,2] [] [] t11953 = true := by
  dsimp only [t11953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28652_ok]
  decide +kernel
def t11952 : CertTree := (.conflictDup 3 5 7 10)
theorem t11952_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,0,3,5,2] [] [] t11952 = true := by
  decide +kernel
def t11951 : CertTree := (.conflictDup 2 4 7 10)
theorem t11951_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,0,3,5,2] [] [] t11951 = true := by
  decide +kernel
def t11950 : CertTree := (.conflictDup 0 2 8 10)
theorem t11950_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,0,3,5,2] [] [] t11950 = true := by
  decide +kernel
def t11949 : CertTree := (.dual 10000 [(57,p 0x5554472906962882),(1150,p 0x5513c62905922082),(230,p 0x3cf34629048e1882),(230,p 0x3cd34629048a1082),(632,p 0x3cd14a50a1082)] [])
theorem t11949_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,0,3,5,2] [6] [] t11949 = true := by
  decide +kernel
def t11948 : CertTree := (.conflictDup 6 8 8 10)
theorem t11948_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,5,3,6,2] [] [] t11948 = true := by
  decide +kernel
def t11947 : CertTree := (.branch false t28647 [(1,t28648),(2,t28649),(4,t28650),(8,t28651)])
theorem t11947_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,5,3,0,2] [] [] t11947 = true := by
  dsimp only [t11947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28647_ok,t28648_ok,t28649_ok,t28650_ok,t28651_ok]
  decide +kernel
def t11946 : CertTree := (.branch false t28642 [(1,t28643),(2,t28644),(5,t28645),(8,t28646)])
theorem t11946_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,5,3,0,2] [] [] t11946 = true := by
  dsimp only [t11946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28642_ok,t28643_ok,t28644_ok,t28645_ok,t28646_ok]
  decide +kernel
def t11945 : CertTree := (.branch false t28637 [(1,t28638),(4,t28639),(5,t28640),(8,t28641)])
theorem t11945_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,5,3,0,2] [] [] t11945 = true := by
  dsimp only [t11945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28637_ok,t28638_ok,t28639_ok,t28640_ok,t28641_ok]
  decide +kernel
def t11944 : CertTree := (.advance 0 2 t28636)
theorem t11944_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,5,3,0,2] [] [] t11944 = true := by
  dsimp only [t11944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28636_ok]
  decide +kernel
def t11943 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t11943_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,5,3,0,2] [6] [] t11943 = true := by
  decide +kernel
def t11942 : CertTree := (.branch false t28631 [(1,t28632),(2,t28633),(4,t28634),(6,t28635)])
theorem t11942_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,0,3,6,2] [] [] t11942 = true := by
  dsimp only [t11942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28631_ok,t28632_ok,t28633_ok,t28634_ok,t28635_ok]
  decide +kernel
def t11941 : CertTree := (.branch false t28626 [(1,t28627),(2,t28628),(4,t28629),(8,t28630)])
theorem t11941_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,6,3,0,2] [] [] t11941 = true := by
  dsimp only [t11941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28626_ok,t28627_ok,t28628_ok,t28629_ok,t28630_ok]
  decide +kernel
def t11940 : CertTree := (.branch false t28621 [(1,t28622),(2,t28623),(6,t28624),(8,t28625)])
theorem t11940_ok : checkTreeNode 11 72 7 [1,0,0,4,6,5,0,3,0,2] [] [] t11940 = true := by
  dsimp only [t11940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28621_ok,t28622_ok,t28623_ok,t28624_ok,t28625_ok]
  decide +kernel
def t11939 : CertTree := (.branch false t28616 [(1,t28617),(4,t28618),(6,t28619),(8,t28620)])
theorem t11939_ok : checkTreeNode 11 72 7 [1,0,6,4,0,5,0,3,0,2] [] [] t11939 = true := by
  dsimp only [t11939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28616_ok,t28617_ok,t28618_ok,t28619_ok,t28620_ok]
  decide +kernel
def t11938 : CertTree := (.advance 0 2 t28615)
theorem t11938_ok : checkTreeNode 11 72 7 [1,6,0,4,0,5,0,3,0,2] [] [] t11938 = true := by
  dsimp only [t11938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28615_ok]
  decide +kernel
def t11937 : CertTree := (.dual 10001 [(185,p 0x1529282a51cc4472906962882),(741,p 0x1529282a41cc3c62905922082),(741,p 0x1529282239cc34629048e1882),(555,p 0xa4a439ce14a50a1082)] [])
theorem t11937_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,0,3,0,2] [6] [] t11937 = true := by
  decide +kernel
def t11936 : CertTree := (.conflictDup 3 5 7 9)
theorem t11936_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,0,3,6,2] [] [] t11936 = true := by
  decide +kernel
def t11935 : CertTree := (.conflictDup 3 5 6 8)
theorem t11935_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,6,3,0,2] [] [] t11935 = true := by
  decide +kernel
def t11934 : CertTree := (.branch false t28610 [(1,t28611),(2,t28612),(6,t28613),(8,t28614)])
theorem t11934_ok : checkTreeNode 11 72 7 [1,0,0,4,5,6,0,3,0,2] [] [] t11934 = true := by
  dsimp only [t11934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28610_ok,t28611_ok,t28612_ok,t28613_ok,t28614_ok]
  decide +kernel
def t11933 : CertTree := (.branch false t28605 [(1,t28606),(5,t28607),(6,t28608),(8,t28609)])
theorem t11933_ok : checkTreeNode 11 72 7 [1,0,6,4,5,0,0,3,0,2] [] [] t11933 = true := by
  dsimp only [t11933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28605_ok,t28606_ok,t28607_ok,t28608_ok,t28609_ok]
  decide +kernel
def t11932 : CertTree := (.advance 0 2 t28604)
theorem t11932_ok : checkTreeNode 11 72 7 [1,6,0,4,5,0,0,3,0,2] [] [] t11932 = true := by
  dsimp only [t11932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28604_ok]
  decide +kernel
def t11931 : CertTree := (.dual 8 [(1,p 0x1529282a88e62863105922082),(1,p 0x14948f34631438a1082)] [])
theorem t11931_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,0,3,0,2] [6] [] t11931 = true := by
  decide +kernel
def t11930 : CertTree := (.conflictDup 2 4 7 9)
theorem t11930_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,0,3,6,2] [] [] t11930 = true := by
  decide +kernel
def t11929 : CertTree := (.conflictDup 2 4 6 8)
theorem t11929_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,6,3,0,2] [] [] t11929 = true := by
  decide +kernel
def t11928 : CertTree := (.branch false t28599 [(1,t28600),(4,t28601),(6,t28602),(8,t28603)])
theorem t11928_ok : checkTreeNode 11 72 7 [1,0,5,4,0,6,0,3,0,2] [] [] t11928 = true := by
  dsimp only [t11928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28599_ok,t28600_ok,t28601_ok,t28602_ok,t28603_ok]
  decide +kernel
def t11927 : CertTree := (.branch false t28594 [(1,t28595),(5,t28596),(6,t28597),(8,t28598)])
theorem t11927_ok : checkTreeNode 11 72 7 [1,0,5,4,6,0,0,3,0,2] [] [] t11927 = true := by
  dsimp only [t11927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28594_ok,t28595_ok,t28596_ok,t28597_ok,t28598_ok]
  decide +kernel
def t11926 : CertTree := (.dual 4 [(1,p 0x2a52504513452902946)] [])
theorem t11926_ok : checkTreeNode 11 72 7 [1,6,5,4,0,0,0,3,0,2] [] [] t11926 = true := by
  decide +kernel
def t11925 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a3162882),(2,p 0x1529282a89e314814a3122082),(2,p 0xa94940f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t11925_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,0,3,0,2] [6] [] t11925 = true := by
  decide +kernel
def t3768 : CertTree := (.dual 10002 [(366,p 0x2a525055520c51e6962882),(610,p 0x2a52505511cc51a5922082),(244,p 0x2a525044f18c51638e1882),(365,p 0x2a52503cf18c51638e1882),(244,p 0x2a52503cd18c51638a1082)] [])
theorem t3768_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,0,3,0,2] [5] [] t3768 = true := by
  decide +kernel
def t3767 : CertTree := (.branch false t11949 [(1,t11950),(2,t11951),(4,t11952),(5,t11953),(6,t11954)])
theorem t3767_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,0,3,5,2] [] [] t3767 = true := by
  dsimp only [t3767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11949_ok,t11950_ok,t11951_ok,t11952_ok,t11953_ok,t11954_ok]
  decide +kernel
def t3766 : CertTree := (.branch false t11943 [(1,t11944),(2,t11945),(4,t11946),(5,t11947),(8,t11948)])
theorem t3766_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,5,3,0,2] [] [] t3766 = true := by
  dsimp only [t3766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11943_ok,t11944_ok,t11945_ok,t11946_ok,t11947_ok,t11948_ok]
  decide +kernel
def t3765 : CertTree := (.branch false t11937 [(1,t11938),(2,t11939),(4,t11940),(6,t11941),(8,t11942)])
theorem t3765_ok : checkTreeNode 11 72 6 [1,0,0,4,0,5,0,3,0,2] [] [] t3765 = true := by
  dsimp only [t3765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11937_ok,t11938_ok,t11939_ok,t11940_ok,t11941_ok,t11942_ok]
  decide +kernel
def t3764 : CertTree := (.branch false t11931 [(1,t11932),(2,t11933),(5,t11934),(6,t11935),(8,t11936)])
theorem t3764_ok : checkTreeNode 11 72 6 [1,0,0,4,5,0,0,3,0,2] [] [] t3764 = true := by
  dsimp only [t3764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11931_ok,t11932_ok,t11933_ok,t11934_ok,t11935_ok,t11936_ok]
  decide +kernel
def t3763 : CertTree := (.branch false t11925 [(1,t11926),(4,t11927),(5,t11928),(6,t11929),(8,t11930)])
theorem t3763_ok : checkTreeNode 11 72 6 [1,0,5,4,0,0,0,3,0,2] [] [] t3763 = true := by
  dsimp only [t3763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11925_ok,t11926_ok,t11927_ok,t11928_ok,t11929_ok,t11930_ok]
  decide +kernel
end Pure11L72
