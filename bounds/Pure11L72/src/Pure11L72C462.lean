import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230403 : CertTree := (.conflictDup 1 6 6 10)
theorem t230403_ok : checkTreeNode 11 72 19 [1,7,12,5,4,6,18,2,11,3] [] [] t230403 = true := by
  decide +kernel
def t230402 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t230402_ok : checkTreeNode 11 72 19 [1,7,12,5,4,6,0,2,11,3] [18] [] t230402 = true := by
  decide +kernel
def t229946 : CertTree := (.conflictDup 0 5 6 9)
theorem t229946_ok : checkTreeNode 11 72 18 [1,7,12,6,4,5,17,2,11,3] [] [] t229946 = true := by
  decide +kernel
def t229945 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229945_ok : checkTreeNode 11 72 18 [1,7,12,6,4,5,0,2,11,3] [17] [] t229945 = true := by
  decide +kernel
def t229944 : CertTree := (.branch false t230402 [(6,t230403)])
theorem t229944_ok : checkTreeNode 11 72 18 [1,7,12,5,4,6,0,2,11,3] [] [] t229944 = true := by
  dsimp only [t229944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230402_ok,t230403_ok]
  decide +kernel
def t228860 : CertTree := (.branch false t229945 [(6,t229946)])
theorem t228860_ok : checkTreeNode 11 72 17 [1,7,12,6,4,5,0,2,11,3] [] [] t228860 = true := by
  dsimp only [t228860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229945_ok,t229946_ok]
  decide +kernel
def t228859 : CertTree := (.advance 2 4 t229944)
theorem t228859_ok : checkTreeNode 11 72 17 [1,7,12,5,4,6,0,2,11,3] [] [] t228859 = true := by
  dsimp only [t228859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229944_ok]
  decide +kernel
def t226475 : CertTree := (.conflictDup 2 4 6 9)
theorem t226475_ok : checkTreeNode 11 72 16 [1,11,6,15,4,9,14,2,5,3] [] [] t226475 = true := by
  decide +kernel
def t226474 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t226474_ok : checkTreeNode 11 72 16 [1,11,6,0,4,9,14,2,5,3] [15] [] t226474 = true := by
  decide +kernel
def t226473 : CertTree := (.advance 7 10 t228860)
theorem t226473_ok : checkTreeNode 11 72 16 [1,7,12,6,4,5,0,2,11,3] [] [] t226473 = true := by
  dsimp only [t226473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228860_ok]
  decide +kernel
def t226472 : CertTree := (.advance 7 10 t228859)
theorem t226472_ok : checkTreeNode 11 72 16 [1,7,12,5,4,6,0,2,11,3] [] [] t226472 = true := by
  dsimp only [t226472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228859_ok]
  decide +kernel
def t221757 : CertTree := (.branch false t226474 [(3,t226475)])
theorem t221757_ok : checkTreeNode 11 72 15 [1,11,6,0,4,9,14,2,5,3] [] [] t221757 = true := by
  dsimp only [t221757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226474_ok,t226475_ok]
  decide +kernel
def t221756 : CertTree := (.conflictDup 0 3 3 5)
theorem t221756_ok : checkTreeNode 11 72 15 [1,11,6,14,4,9,0,2,5,3] [] [] t221756 = true := by
  decide +kernel
def t221755 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t221755_ok : checkTreeNode 11 72 15 [1,11,6,0,4,9,0,2,5,3] [14] [] t221755 = true := by
  decide +kernel
def t221754 : CertTree := (.advance 3 6 t226473)
theorem t221754_ok : checkTreeNode 11 72 15 [1,7,12,6,4,5,0,2,11,3] [] [] t221754 = true := by
  dsimp only [t221754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226473_ok]
  decide +kernel
def t221753 : CertTree := (.conflictDup 3 5 6 8)
theorem t221753_ok : checkTreeNode 11 72 15 [1,6,0,12,4,5,14,2,8,3] [] [] t221753 = true := by
  decide +kernel
def t221752 : CertTree := (.conflictDup 0 3 3 6)
theorem t221752_ok : checkTreeNode 11 72 15 [1,6,14,12,4,5,0,2,8,3] [] [] t221752 = true := by
  decide +kernel
def t221751 : CertTree := (.dual 4 [(1,p 0x2241cc1c318818c2)] [])
theorem t221751_ok : checkTreeNode 11 72 15 [1,6,0,12,4,5,0,2,8,3] [14] [] t221751 = true := by
  decide +kernel
def t221750 : CertTree := (.conflictDup 0 3 5 7)
theorem t221750_ok : checkTreeNode 11 72 15 [1,6,12,0,4,5,14,2,8,3] [] [] t221750 = true := by
  decide +kernel
def t221749 : CertTree := (.conflictDup 1 3 3 5)
theorem t221749_ok : checkTreeNode 11 72 15 [1,6,12,14,4,5,0,2,8,3] [] [] t221749 = true := by
  decide +kernel
def t221748 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t221748_ok : checkTreeNode 11 72 15 [1,6,12,0,4,5,0,2,8,3] [14] [] t221748 = true := by
  decide +kernel
def t221747 : CertTree := (.advance 3 6 t226472)
theorem t221747_ok : checkTreeNode 11 72 15 [1,7,12,5,4,6,0,2,11,3] [] [] t221747 = true := by
  dsimp only [t221747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226472_ok]
  decide +kernel
def t221746 : CertTree := (.conflictDup 4 6 6 8)
theorem t221746_ok : checkTreeNode 11 72 15 [1,6,0,5,4,12,14,2,8,3] [] [] t221746 = true := by
  decide +kernel
def t221745 : CertTree := (.conflictDup 0 3 3 6)
theorem t221745_ok : checkTreeNode 11 72 15 [1,6,14,5,4,12,0,2,8,3] [] [] t221745 = true := by
  decide +kernel
def t221744 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t221744_ok : checkTreeNode 11 72 15 [1,6,0,5,4,12,0,2,8,3] [14] [] t221744 = true := by
  decide +kernel
def t221743 : CertTree := (.conflictDup 1 5 6 10)
theorem t221743_ok : checkTreeNode 11 72 15 [1,6,12,5,4,0,14,2,8,3] [] [] t221743 = true := by
  decide +kernel
def t221742 : CertTree := (.conflictDup 1 3 4 6)
theorem t221742_ok : checkTreeNode 11 72 15 [1,6,12,5,4,14,0,2,8,3] [] [] t221742 = true := by
  decide +kernel
def t221741 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t221741_ok : checkTreeNode 11 72 15 [1,6,12,5,4,0,0,2,8,3] [14] [] t221741 = true := by
  decide +kernel
def t210792 : CertTree := (.branch false t221755 [(3,t221756),(6,t221757)])
theorem t210792_ok : checkTreeNode 11 72 14 [1,11,6,0,4,9,0,2,5,3] [] [] t210792 = true := by
  dsimp only [t210792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221755_ok,t221756_ok,t221757_ok]
  decide +kernel
def t210791 : CertTree := (.advance 8 10 t221754)
theorem t210791_ok : checkTreeNode 11 72 14 [1,7,12,6,4,5,0,2,11,3] [] [] t210791 = true := by
  dsimp only [t210791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221754_ok]
  decide +kernel
def t210790 : CertTree := (.branch false t221751 [(2,t221752),(6,t221753)])
theorem t210790_ok : checkTreeNode 11 72 14 [1,6,0,12,4,5,0,2,8,3] [] [] t210790 = true := by
  dsimp only [t210790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221751_ok,t221752_ok,t221753_ok]
  decide +kernel
def t210789 : CertTree := (.branch false t221748 [(3,t221749),(6,t221750)])
theorem t210789_ok : checkTreeNode 11 72 14 [1,6,12,0,4,5,0,2,8,3] [] [] t210789 = true := by
  dsimp only [t210789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221748_ok,t221749_ok,t221750_ok]
  decide +kernel
def t210788 : CertTree := (.advance 8 10 t221747)
theorem t210788_ok : checkTreeNode 11 72 14 [1,7,12,5,4,6,0,2,11,3] [] [] t210788 = true := by
  dsimp only [t210788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221747_ok]
  decide +kernel
def t210787 : CertTree := (.branch false t221744 [(2,t221745),(6,t221746)])
theorem t210787_ok : checkTreeNode 11 72 14 [1,6,0,5,4,12,0,2,8,3] [] [] t210787 = true := by
  dsimp only [t210787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221744_ok,t221745_ok,t221746_ok]
  decide +kernel
def t210786 : CertTree := (.branch false t221741 [(5,t221742),(6,t221743)])
theorem t210786_ok : checkTreeNode 11 72 14 [1,6,12,5,4,0,0,2,8,3] [] [] t210786 = true := by
  dsimp only [t210786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221741_ok,t221742_ok,t221743_ok]
  decide +kernel
def t189526 : CertTree := (.conflictDup 2 5 5 7)
theorem t189526_ok : checkTreeNode 11 72 13 [1,0,6,11,4,9,12,2,5,3] [] [] t189526 = true := by
  decide +kernel
def t189525 : CertTree := (.conflictDup 0 2 4 6)
theorem t189525_ok : checkTreeNode 11 72 13 [1,12,6,11,4,9,0,2,5,3] [] [] t189525 = true := by
  decide +kernel
def t189524 : CertTree := (.dual 10000 [(833,p 0x2a49cc24e5162882),(834,p 0x20e70e1882)] [])
theorem t189524_ok : checkTreeNode 11 72 13 [1,0,6,11,4,9,0,2,5,3] [12] [] t189524 = true := by
  decide +kernel
def t189523 : CertTree := (.advance 4 6 t210792)
theorem t189523_ok : checkTreeNode 11 72 13 [1,11,6,0,4,9,0,2,5,3] [] [] t189523 = true := by
  dsimp only [t189523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210792_ok]
  decide +kernel
def t189522 : CertTree := (.conflictDup 4 6 7 10)
theorem t189522_ok : checkTreeNode 11 72 13 [1,8,0,6,4,12,5,2,11,3] [] [] t189522 = true := by
  decide +kernel
def t189521 : CertTree := (.conflictDup 0 3 6 10)
theorem t189521_ok : checkTreeNode 11 72 13 [1,8,12,6,4,0,5,2,11,3] [] [] t189521 = true := by
  decide +kernel
def t189520 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189520_ok : checkTreeNode 11 72 13 [1,8,0,6,4,0,5,2,11,3] [12] [] t189520 = true := by
  decide +kernel
def t189519 : CertTree := (.conflictDup 2 4 7 10)
theorem t189519_ok : checkTreeNode 11 72 13 [1,8,11,6,4,0,5,2,12,3] [] [] t189519 = true := by
  decide +kernel
def t189518 : CertTree := (.conflictDup 1 3 5 8)
theorem t189518_ok : checkTreeNode 11 72 13 [1,8,11,6,4,12,5,2,0,3] [] [] t189518 = true := by
  decide +kernel
def t189517 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t189517_ok : checkTreeNode 11 72 13 [1,8,11,6,4,0,5,2,0,3] [12] [] t189517 = true := by
  decide +kernel
def t189516 : CertTree := (.conflictDup 6 8 8 10)
theorem t189516_ok : checkTreeNode 11 72 13 [1,7,0,6,4,5,12,2,11,3] [] [] t189516 = true := by
  decide +kernel
def t189515 : CertTree := (.advance 7 9 t210791)
theorem t189515_ok : checkTreeNode 11 72 13 [1,7,12,6,4,5,0,2,11,3] [] [] t189515 = true := by
  dsimp only [t189515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210791_ok]
  decide +kernel
def t189514 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t189514_ok : checkTreeNode 11 72 13 [1,7,0,6,4,5,0,2,11,3] [12] [] t189514 = true := by
  decide +kernel
def t189513 : CertTree := (.conflictDup 3 6 8 10)
theorem t189513_ok : checkTreeNode 11 72 13 [1,7,11,6,4,5,0,2,12,3] [] [] t189513 = true := by
  decide +kernel
def t189512 : CertTree := (.conflictDup 0 3 5 8)
theorem t189512_ok : checkTreeNode 11 72 13 [1,7,11,6,4,5,12,2,0,3] [] [] t189512 = true := by
  decide +kernel
def t189511 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t189511_ok : checkTreeNode 11 72 13 [1,7,11,6,4,5,0,2,0,3] [12] [] t189511 = true := by
  decide +kernel
def t189510 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t189510_ok : checkTreeNode 11 72 13 [1,6,0,0,4,5,12,2,8,3] [] [] t189510 = true := by
  decide +kernel
def t189509 : CertTree := (.advance 7 10 t210790)
theorem t189509_ok : checkTreeNode 11 72 13 [1,6,0,12,4,5,0,2,8,3] [] [] t189509 = true := by
  dsimp only [t189509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210790_ok]
  decide +kernel
def t189508 : CertTree := (.advance 7 10 t210789)
theorem t189508_ok : checkTreeNode 11 72 13 [1,6,12,0,4,5,0,2,8,3] [] [] t189508 = true := by
  dsimp only [t189508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210789_ok]
  decide +kernel
def t189507 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t189507_ok : checkTreeNode 11 72 13 [1,6,0,0,4,5,0,2,8,3] [12] [] t189507 = true := by
  decide +kernel
def t189506 : CertTree := (.conflictDup 6 8 8 10)
theorem t189506_ok : checkTreeNode 11 72 13 [1,7,0,5,4,6,12,2,11,3] [] [] t189506 = true := by
  decide +kernel
def t189505 : CertTree := (.advance 7 9 t210788)
theorem t189505_ok : checkTreeNode 11 72 13 [1,7,12,5,4,6,0,2,11,3] [] [] t189505 = true := by
  dsimp only [t189505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210788_ok]
  decide +kernel
def t189504 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t189504_ok : checkTreeNode 11 72 13 [1,7,0,5,4,6,0,2,11,3] [12] [] t189504 = true := by
  decide +kernel
def t189503 : CertTree := (.conflictDup 3 6 8 10)
theorem t189503_ok : checkTreeNode 11 72 13 [1,7,11,5,4,6,0,2,12,3] [] [] t189503 = true := by
  decide +kernel
def t189502 : CertTree := (.conflictDup 2 5 5 8)
theorem t189502_ok : checkTreeNode 11 72 13 [1,7,11,5,4,6,12,2,0,3] [] [] t189502 = true := by
  decide +kernel
def t189501 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t189501_ok : checkTreeNode 11 72 13 [1,7,11,5,4,6,0,2,0,3] [12] [] t189501 = true := by
  decide +kernel
def t189500 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t189500_ok : checkTreeNode 11 72 13 [1,6,0,5,4,0,12,2,8,3] [] [] t189500 = true := by
  decide +kernel
def t189499 : CertTree := (.advance 7 10 t210787)
theorem t189499_ok : checkTreeNode 11 72 13 [1,6,0,5,4,12,0,2,8,3] [] [] t189499 = true := by
  dsimp only [t189499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210787_ok]
  decide +kernel
def t189498 : CertTree := (.advance 7 10 t210786)
theorem t189498_ok : checkTreeNode 11 72 13 [1,6,12,5,4,0,0,2,8,3] [] [] t189498 = true := by
  dsimp only [t189498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210786_ok]
  decide +kernel
def t189497 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t189497_ok : checkTreeNode 11 72 13 [1,6,0,5,4,0,0,2,8,3] [12] [] t189497 = true := by
  decide +kernel
def t189496 : CertTree := (.conflictDup 4 6 7 10)
theorem t189496_ok : checkTreeNode 11 72 13 [1,6,0,5,4,12,8,2,11,3] [] [] t189496 = true := by
  decide +kernel
def t189495 : CertTree := (.conflictDup 0 4 6 10)
theorem t189495_ok : checkTreeNode 11 72 13 [1,6,12,5,4,0,8,2,11,3] [] [] t189495 = true := by
  decide +kernel
def t189494 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t189494_ok : checkTreeNode 11 72 13 [1,6,0,5,4,0,8,2,11,3] [12] [] t189494 = true := by
  decide +kernel
def t189493 : CertTree := (.conflictDup 4 6 8 10)
theorem t189493_ok : checkTreeNode 11 72 13 [1,6,0,5,4,11,8,2,12,3] [] [] t189493 = true := by
  decide +kernel
def t189492 : CertTree := (.conflictDup 2 5 5 8)
theorem t189492_ok : checkTreeNode 11 72 13 [1,6,12,5,4,11,8,2,0,3] [] [] t189492 = true := by
  decide +kernel
def t189491 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t189491_ok : checkTreeNode 11 72 13 [1,6,0,5,4,11,8,2,0,3] [12] [] t189491 = true := by
  decide +kernel
def t189490 : CertTree := (.conflictDup 1 3 7 10)
theorem t189490_ok : checkTreeNode 11 72 13 [1,6,11,5,4,0,8,2,12,3] [] [] t189490 = true := by
  decide +kernel
def t189489 : CertTree := (.conflictDup 1 4 5 8)
theorem t189489_ok : checkTreeNode 11 72 13 [1,6,11,5,4,12,8,2,0,3] [] [] t189489 = true := by
  decide +kernel
def t189488 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t189488_ok : checkTreeNode 11 72 13 [1,6,11,5,4,0,8,2,0,3] [12] [] t189488 = true := by
  decide +kernel
def t159418 : CertTree := (.conflictDup 4 6 6 8)
theorem t159418_ok : checkTreeNode 11 72 12 [1,0,6,0,4,9,11,2,5,3] [] [] t159418 = true := by
  decide +kernel
def t159417 : CertTree := (.branch false t189524 [(1,t189525),(6,t189526)])
theorem t159417_ok : checkTreeNode 11 72 12 [1,0,6,11,4,9,0,2,5,3] [] [] t159417 = true := by
  dsimp only [t159417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189524_ok,t189525_ok,t189526_ok]
  decide +kernel
def t159416 : CertTree := (.advance 0 2 t189523)
theorem t159416_ok : checkTreeNode 11 72 12 [1,11,6,0,4,9,0,2,5,3] [] [] t159416 = true := by
  dsimp only [t159416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189523_ok]
  decide +kernel
def t159415 : CertTree := (.dual 16 [(1,p 0x1524e612728d1883162882),(2,p 0x49ce14840e1082),(1,p 0x14840a1082)] [])
theorem t159415_ok : checkTreeNode 11 72 12 [1,0,6,0,4,9,0,2,5,3] [11] [] t159415 = true := by
  decide +kernel
def t159414 : CertTree := (.conflictDup 3 5 6 8)
theorem t159414_ok : checkTreeNode 11 72 12 [1,0,6,9,4,0,11,2,5,3] [] [] t159414 = true := by
  decide +kernel
def t159413 : CertTree := (.conflictDup 2 4 4 6)
theorem t159413_ok : checkTreeNode 11 72 12 [1,0,6,9,4,11,0,2,5,3] [] [] t159413 = true := by
  decide +kernel
def t159412 : CertTree := (.dual 2 [(1,p 0x89a318a)] [])
theorem t159412_ok : checkTreeNode 11 72 12 [1,11,6,9,4,0,0,2,5,3] [] [] t159412 = true := by
  decide +kernel
def t159411 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t159411_ok : checkTreeNode 11 72 12 [1,0,6,9,4,0,0,2,5,3] [11] [] t159411 = true := by
  decide +kernel
def t159410 : CertTree := (.branch false t189520 [(2,t189521),(5,t189522)])
theorem t159410_ok : checkTreeNode 11 72 12 [1,8,0,6,4,0,5,2,11,3] [] [] t159410 = true := by
  dsimp only [t159410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189520_ok,t189521_ok,t189522_ok]
  decide +kernel
def t159409 : CertTree := (.dual 10002 [(1333,p 0x54a4a0524e2c418820c2),(334,p 0x2a525029270e18c4)] [])
theorem t159409_ok : checkTreeNode 11 72 12 [1,8,0,6,4,11,5,2,0,3] [] [] t159409 = true := by
  decide +kernel
def t159408 : CertTree := (.branch false t189517 [(5,t189518),(8,t189519)])
theorem t159408_ok : checkTreeNode 11 72 12 [1,8,11,6,4,0,5,2,0,3] [] [] t159408 = true := by
  dsimp only [t159408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189517_ok,t189518_ok,t189519_ok]
  decide +kernel
def t159407 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t159407_ok : checkTreeNode 11 72 12 [1,8,0,6,4,0,5,2,0,3] [11] [] t159407 = true := by
  decide +kernel
def t159406 : CertTree := (.branch false t189514 [(2,t189515),(6,t189516)])
theorem t159406_ok : checkTreeNode 11 72 12 [1,7,0,6,4,5,0,2,11,3] [] [] t159406 = true := by
  dsimp only [t159406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189514_ok,t189515_ok,t189516_ok]
  decide +kernel
def t159405 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t159405_ok : checkTreeNode 11 72 12 [1,7,0,6,4,5,11,2,0,3] [] [] t159405 = true := by
  decide +kernel
def t159404 : CertTree := (.branch false t189511 [(6,t189512),(8,t189513)])
theorem t159404_ok : checkTreeNode 11 72 12 [1,7,11,6,4,5,0,2,0,3] [] [] t159404 = true := by
  dsimp only [t159404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189511_ok,t189512_ok,t189513_ok]
  decide +kernel
def t159403 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t159403_ok : checkTreeNode 11 72 12 [1,7,0,6,4,5,0,2,0,3] [11] [] t159403 = true := by
  decide +kernel
def t159402 : CertTree := (.conflictDup 0 3 8 10)
theorem t159402_ok : checkTreeNode 11 72 12 [1,7,6,0,4,5,10,2,11,3] [] [] t159402 = true := by
  decide +kernel
def t159401 : CertTree := (.conflictDup 2 4 5 8)
theorem t159401_ok : checkTreeNode 11 72 12 [1,7,6,11,4,5,10,2,0,3] [] [] t159401 = true := by
  decide +kernel
def t159400 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t159400_ok : checkTreeNode 11 72 12 [1,7,6,0,4,5,10,2,0,3] [11] [] t159400 = true := by
  decide +kernel
def t159399 : CertTree := (.branch false t189507 [(2,t189508),(3,t189509),(6,t189510)])
theorem t159399_ok : checkTreeNode 11 72 12 [1,6,0,0,4,5,0,2,8,3] [] [] t159399 = true := by
  dsimp only [t159399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189507_ok,t189508_ok,t189509_ok,t189510_ok]
  decide +kernel
def t159398 : CertTree := (.branch false t189504 [(2,t189505),(6,t189506)])
theorem t159398_ok : checkTreeNode 11 72 12 [1,7,0,5,4,6,0,2,11,3] [] [] t159398 = true := by
  dsimp only [t159398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189504_ok,t189505_ok,t189506_ok]
  decide +kernel
def t159397 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t159397_ok : checkTreeNode 11 72 12 [1,7,0,5,4,6,11,2,0,3] [] [] t159397 = true := by
  decide +kernel
def t159396 : CertTree := (.branch false t189501 [(6,t189502),(8,t189503)])
theorem t159396_ok : checkTreeNode 11 72 12 [1,7,11,5,4,6,0,2,0,3] [] [] t159396 = true := by
  dsimp only [t159396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189501_ok,t189502_ok,t189503_ok]
  decide +kernel
def t159395 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t159395_ok : checkTreeNode 11 72 12 [1,7,0,5,4,6,0,2,0,3] [11] [] t159395 = true := by
  decide +kernel
def t159394 : CertTree := (.branch false t189497 [(2,t189498),(5,t189499),(6,t189500)])
theorem t159394_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,0,2,8,3] [] [] t159394 = true := by
  dsimp only [t159394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189497_ok,t189498_ok,t189499_ok,t189500_ok]
  decide +kernel
def t159393 : CertTree := (.branch false t189494 [(2,t189495),(5,t189496)])
theorem t159393_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,8,2,11,3] [] [] t159393 = true := by
  dsimp only [t159393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189494_ok,t189495_ok,t189496_ok]
  decide +kernel
def t159392 : CertTree := (.branch false t189491 [(2,t189492),(8,t189493)])
theorem t159392_ok : checkTreeNode 11 72 12 [1,6,0,5,4,11,8,2,0,3] [] [] t159392 = true := by
  dsimp only [t159392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189491_ok,t189492_ok,t189493_ok]
  decide +kernel
def t159391 : CertTree := (.branch false t189488 [(5,t189489),(8,t189490)])
theorem t159391_ok : checkTreeNode 11 72 12 [1,6,11,5,4,0,8,2,0,3] [] [] t159391 = true := by
  dsimp only [t159391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189488_ok,t189489_ok,t189490_ok]
  decide +kernel
def t159390 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t159390_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,8,2,0,3] [11] [] t159390 = true := by
  decide +kernel
def t122996 : CertTree := (.branch false t159415 [(1,t159416),(3,t159417),(6,t159418)])
theorem t122996_ok : checkTreeNode 11 72 11 [1,0,6,0,4,9,0,2,5,3] [] [] t122996 = true := by
  dsimp only [t122996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159415_ok,t159416_ok,t159417_ok,t159418_ok]
  decide +kernel
def t122995 : CertTree := (.branch false t159411 [(1,t159412),(5,t159413),(6,t159414)])
theorem t122995_ok : checkTreeNode 11 72 11 [1,0,6,9,4,0,0,2,5,3] [] [] t122995 = true := by
  dsimp only [t122995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159411_ok,t159412_ok,t159413_ok,t159414_ok]
  decide +kernel
def t122994 : CertTree := (.branch false t159407 [(2,t159408),(5,t159409),(8,t159410)])
theorem t122994_ok : checkTreeNode 11 72 11 [1,8,0,6,4,0,5,2,0,3] [] [] t122994 = true := by
  dsimp only [t122994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159407_ok,t159408_ok,t159409_ok,t159410_ok]
  decide +kernel
def t122993 : CertTree := (.conflictDup 0 3 7 10)
theorem t122993_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,5,2,10,3] [] [] t122993 = true := by
  decide +kernel
def t122992 : CertTree := (.conflictDup 0 3 5 7)
theorem t122992_ok : checkTreeNode 11 72 11 [1,8,6,0,4,10,5,2,0,3] [] [] t122992 = true := by
  decide +kernel
def t122991 : CertTree := (.conflictDup 1 3 3 5)
theorem t122991_ok : checkTreeNode 11 72 11 [1,8,6,10,4,0,5,2,0,3] [] [] t122991 = true := by
  decide +kernel
def t122990 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122990_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,5,2,0,3] [10] [] t122990 = true := by
  decide +kernel
def t122989 : CertTree := (.branch false t159403 [(2,t159404),(6,t159405),(8,t159406)])
theorem t122989_ok : checkTreeNode 11 72 11 [1,7,0,6,4,5,0,2,0,3] [] [] t122989 = true := by
  dsimp only [t122989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159403_ok,t159404_ok,t159405_ok,t159406_ok]
  decide +kernel
def t122988 : CertTree := (.conflictDup 1 3 8 10)
theorem t122988_ok : checkTreeNode 11 72 11 [1,7,6,0,4,5,0,2,10,3] [] [] t122988 = true := by
  decide +kernel
def t122987 : CertTree := (.branch false t159400 [(3,t159401),(8,t159402)])
theorem t122987_ok : checkTreeNode 11 72 11 [1,7,6,0,4,5,10,2,0,3] [] [] t122987 = true := by
  dsimp only [t122987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159400_ok,t159401_ok,t159402_ok]
  decide +kernel
def t122986 : CertTree := (.conflictDup 0 3 3 5)
theorem t122986_ok : checkTreeNode 11 72 11 [1,7,6,10,4,5,0,2,0,3] [] [] t122986 = true := by
  decide +kernel
def t122985 : CertTree := (.dual 8 [(1,p 0x1529282241cc1ce51a2106),(1,p 0xa9494111ce61a2106)] [])
theorem t122985_ok : checkTreeNode 11 72 11 [1,7,6,0,4,5,0,2,0,3] [10] [] t122985 = true := by
  decide +kernel
def t122984 : CertTree := (.advance 8 10 t159399)
theorem t122984_ok : checkTreeNode 11 72 11 [1,6,0,0,4,5,0,2,8,3] [] [] t122984 = true := by
  dsimp only [t122984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159399_ok]
  decide +kernel
def t122983 : CertTree := (.conflictDup 3 5 7 9)
theorem t122983_ok : checkTreeNode 11 72 11 [1,6,0,8,4,5,0,2,10,3] [] [] t122983 = true := by
  decide +kernel
def t122982 : CertTree := (.conflictDup 3 5 6 8)
theorem t122982_ok : checkTreeNode 11 72 11 [1,6,0,8,4,5,10,2,0,3] [] [] t122982 = true := by
  decide +kernel
def t122981 : CertTree := (.conflictDup 0 3 3 6)
theorem t122981_ok : checkTreeNode 11 72 11 [1,6,10,8,4,5,0,2,0,3] [] [] t122981 = true := by
  decide +kernel
def t122980 : CertTree := (.dual 13 [(1,p 0x54a4a0a94730839439c834518828c2),(1,p 0x1529281e39cc1c318818c2)] [])
theorem t122980_ok : checkTreeNode 11 72 11 [1,6,0,8,4,5,0,2,0,3] [10] [] t122980 = true := by
  decide +kernel
def t122979 : CertTree := (.conflictDup 0 3 7 10)
theorem t122979_ok : checkTreeNode 11 72 11 [1,6,8,0,4,5,0,2,10,3] [] [] t122979 = true := by
  decide +kernel
def t122978 : CertTree := (.conflictDup 0 3 5 7)
theorem t122978_ok : checkTreeNode 11 72 11 [1,6,8,0,4,5,10,2,0,3] [] [] t122978 = true := by
  decide +kernel
def t122977 : CertTree := (.conflictDup 1 3 3 5)
theorem t122977_ok : checkTreeNode 11 72 11 [1,6,8,10,4,5,0,2,0,3] [] [] t122977 = true := by
  decide +kernel
def t122976 : CertTree := (.dual 8 [(1,p 0x1529282241cc1ce51a2106),(1,p 0xa9494111ce61a2106)] [])
theorem t122976_ok : checkTreeNode 11 72 11 [1,6,8,0,4,5,0,2,0,3] [10] [] t122976 = true := by
  decide +kernel
def t122975 : CertTree := (.conflictDup 2 4 7 9)
theorem t122975_ok : checkTreeNode 11 72 11 [1,0,7,5,4,0,6,2,10,3] [] [] t122975 = true := by
  decide +kernel
def t122974 : CertTree := (.conflictDup 2 5 5 7)
theorem t122974_ok : checkTreeNode 11 72 11 [1,0,7,5,4,10,6,2,0,3] [] [] t122974 = true := by
  decide +kernel
def t122973 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t122973_ok : checkTreeNode 11 72 11 [1,10,7,5,4,0,6,2,0,3] [] [] t122973 = true := by
  decide +kernel
def t122972 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t122972_ok : checkTreeNode 11 72 11 [1,0,7,5,4,0,6,2,0,3] [10] [] t122972 = true := by
  decide +kernel
def t122971 : CertTree := (.branch false t159395 [(2,t159396),(6,t159397),(8,t159398)])
theorem t122971_ok : checkTreeNode 11 72 11 [1,7,0,5,4,6,0,2,0,3] [] [] t122971 = true := by
  dsimp only [t122971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159395_ok,t159396_ok,t159397_ok,t159398_ok]
  decide +kernel
def t122970 : CertTree := (.advance 8 10 t159394)
theorem t122970_ok : checkTreeNode 11 72 11 [1,6,0,5,4,0,0,2,8,3] [] [] t122970 = true := by
  dsimp only [t122970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159394_ok]
  decide +kernel
def t122969 : CertTree := (.branch false t159390 [(2,t159391),(5,t159392),(8,t159393)])
theorem t122969_ok : checkTreeNode 11 72 11 [1,6,0,5,4,0,8,2,0,3] [] [] t122969 = true := by
  dsimp only [t122969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159390_ok,t159391_ok,t159392_ok,t159393_ok]
  decide +kernel
def t122968 : CertTree := (.conflictDup 4 6 7 9)
theorem t122968_ok : checkTreeNode 11 72 11 [1,6,0,5,4,8,0,2,10,3] [] [] t122968 = true := by
  decide +kernel
def t122967 : CertTree := (.conflictDup 4 6 6 8)
theorem t122967_ok : checkTreeNode 11 72 11 [1,6,0,5,4,8,10,2,0,3] [] [] t122967 = true := by
  decide +kernel
def t122966 : CertTree := (.conflictDup 0 3 3 6)
theorem t122966_ok : checkTreeNode 11 72 11 [1,6,10,5,4,8,0,2,0,3] [] [] t122966 = true := by
  decide +kernel
def t122965 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t122965_ok : checkTreeNode 11 72 11 [1,6,0,5,4,8,0,2,0,3] [10] [] t122965 = true := by
  decide +kernel
def t84357 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0x68c628b14830e1882)] [])
theorem t84357_ok : checkTreeNode 11 72 10 [1,0,6,0,4,0,9,2,5,3] [] [] t84357 = true := by
  decide +kernel
def t84356 : CertTree := (.advance 7 10 t122996)
theorem t84356_ok : checkTreeNode 11 72 10 [1,0,6,0,4,9,0,2,5,3] [] [] t84356 = true := by
  dsimp only [t84356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122996_ok]
  decide +kernel
def t84355 : CertTree := (.advance 7 10 t122995)
theorem t84355_ok : checkTreeNode 11 72 10 [1,0,6,9,4,0,0,2,5,3] [] [] t84355 = true := by
  dsimp only [t84355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122995_ok]
  decide +kernel
def t84354 : CertTree := (.conflictDup 0 2 7 10)
theorem t84354_ok : checkTreeNode 11 72 10 [1,9,6,0,4,0,0,2,5,3] [] [] t84354 = true := by
  decide +kernel
def t84353 : CertTree := (.dual 16 [(1,p 0x2a992628d1883162882),(2,p 0x99a318a14840e1082),(1,p 0x1a318a14840a1082)] [])
theorem t84353_ok : checkTreeNode 11 72 10 [1,0,6,0,4,0,0,2,5,3] [9] [] t84353 = true := by
  decide +kernel
def t84352 : CertTree := (.conflictDup 2 4 7 10)
theorem t84352_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,5,2,9,3] [] [] t84352 = true := by
  decide +kernel
def t84351 : CertTree := (.conflictDup 2 4 5 7)
theorem t84351_ok : checkTreeNode 11 72 10 [1,0,8,6,4,9,5,2,0,3] [] [] t84351 = true := by
  decide +kernel
def t84350 : CertTree := (.conflictDup 0 2 3 5)
theorem t84350_ok : checkTreeNode 11 72 10 [1,9,8,6,4,0,5,2,0,3] [] [] t84350 = true := by
  decide +kernel
def t84349 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84349_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,5,2,0,3] [9] [] t84349 = true := by
  decide +kernel
def t84348 : CertTree := (.advance 3 5 t122994)
theorem t84348_ok : checkTreeNode 11 72 10 [1,8,0,6,4,0,5,2,0,3] [] [] t84348 = true := by
  dsimp only [t84348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122994_ok]
  decide +kernel
def t84347 : CertTree := (.conflictDup 3 5 8 10)
theorem t84347_ok : checkTreeNode 11 72 10 [1,0,6,8,4,0,5,2,9,3] [] [] t84347 = true := by
  decide +kernel
def t84346 : CertTree := (.conflictDup 2 4 5 7)
theorem t84346_ok : checkTreeNode 11 72 10 [1,0,6,8,4,9,5,2,0,3] [] [] t84346 = true := by
  decide +kernel
def t84345 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t84345_ok : checkTreeNode 11 72 10 [1,9,6,8,4,0,5,2,0,3] [] [] t84345 = true := by
  decide +kernel
def t84344 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84344_ok : checkTreeNode 11 72 10 [1,0,6,8,4,0,5,2,0,3] [9] [] t84344 = true := by
  decide +kernel
def t84343 : CertTree := (.branch false t122990 [(3,t122991),(5,t122992),(8,t122993)])
theorem t84343_ok : checkTreeNode 11 72 10 [1,8,6,0,4,0,5,2,0,3] [] [] t84343 = true := by
  dsimp only [t84343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122990_ok,t122991_ok,t122992_ok,t122993_ok]
  decide +kernel
def t84342 : CertTree := (.advance 3 5 t122989)
theorem t84342_ok : checkTreeNode 11 72 10 [1,7,0,6,4,5,0,2,0,3] [] [] t84342 = true := by
  dsimp only [t84342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122989_ok]
  decide +kernel
def t84341 : CertTree := (.branch false t122985 [(3,t122986),(6,t122987),(8,t122988)])
theorem t84341_ok : checkTreeNode 11 72 10 [1,7,6,0,4,5,0,2,0,3] [] [] t84341 = true := by
  dsimp only [t84341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122985_ok,t122986_ok,t122987_ok,t122988_ok]
  decide +kernel
def t84340 : CertTree := (.advance 7 9 t122984)
theorem t84340_ok : checkTreeNode 11 72 10 [1,6,0,0,4,5,0,2,8,3] [] [] t84340 = true := by
  dsimp only [t84340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122984_ok]
  decide +kernel
def t84339 : CertTree := (.branch false t122980 [(2,t122981),(6,t122982),(8,t122983)])
theorem t84339_ok : checkTreeNode 11 72 10 [1,6,0,8,4,5,0,2,0,3] [] [] t84339 = true := by
  dsimp only [t84339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122980_ok,t122981_ok,t122982_ok,t122983_ok]
  decide +kernel
def t84338 : CertTree := (.branch false t122976 [(3,t122977),(6,t122978),(8,t122979)])
theorem t84338_ok : checkTreeNode 11 72 10 [1,6,8,0,4,5,0,2,0,3] [] [] t84338 = true := by
  dsimp only [t84338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122976_ok,t122977_ok,t122978_ok,t122979_ok]
  decide +kernel
def t84337 : CertTree := (.branch false t122972 [(1,t122973),(5,t122974),(8,t122975)])
theorem t84337_ok : checkTreeNode 11 72 10 [1,0,7,5,4,0,6,2,0,3] [] [] t84337 = true := by
  dsimp only [t84337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122972_ok,t122973_ok,t122974_ok,t122975_ok]
  decide +kernel
def t84336 : CertTree := (.advance 4 6 t122971)
theorem t84336_ok : checkTreeNode 11 72 10 [1,7,0,5,4,6,0,2,0,3] [] [] t84336 = true := by
  dsimp only [t84336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122971_ok]
  decide +kernel
def t84335 : CertTree := (.advance 7 9 t122970)
theorem t84335_ok : checkTreeNode 11 72 10 [1,6,0,5,4,0,0,2,8,3] [] [] t84335 = true := by
  dsimp only [t84335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122970_ok]
  decide +kernel
def t84334 : CertTree := (.advance 6 8 t122969)
theorem t84334_ok : checkTreeNode 11 72 10 [1,6,0,5,4,0,8,2,0,3] [] [] t84334 = true := by
  dsimp only [t84334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122969_ok]
  decide +kernel
def t84333 : CertTree := (.branch false t122965 [(2,t122966),(6,t122967),(8,t122968)])
theorem t84333_ok : checkTreeNode 11 72 10 [1,6,0,5,4,8,0,2,0,3] [] [] t84333 = true := by
  dsimp only [t84333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122965_ok,t122966_ok,t122967_ok,t122968_ok]
  decide +kernel
def t50337 : CertTree := (.branch false t84353 [(1,t84354),(3,t84355),(5,t84356),(6,t84357)])
theorem t50337_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,0,2,5,3] [] [] t50337 = true := by
  dsimp only [t50337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84353_ok,t84354_ok,t84355_ok,t84356_ok,t84357_ok]
  decide +kernel
def t50336 : CertTree := (.conflictDup 3 5 7 9)
theorem t50336_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,5,2,8,3] [] [] t50336 = true := by
  decide +kernel
def t50335 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t50335_ok : checkTreeNode 11 72 9 [1,0,0,6,4,8,5,2,0,3] [] [] t50335 = true := by
  decide +kernel
def t50334 : CertTree := (.branch false t84349 [(1,t84350),(5,t84351),(8,t84352)])
theorem t50334_ok : checkTreeNode 11 72 9 [1,0,8,6,4,0,5,2,0,3] [] [] t50334 = true := by
  dsimp only [t50334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84349_ok,t84350_ok,t84351_ok,t84352_ok]
  decide +kernel
def t50333 : CertTree := (.advance 0 2 t84348)
theorem t50333_ok : checkTreeNode 11 72 9 [1,8,0,6,4,0,5,2,0,3] [] [] t50333 = true := by
  dsimp only [t50333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84348_ok]
  decide +kernel
def t50332 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t50332_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,5,2,0,3] [8] [] t50332 = true := by
  decide +kernel
def t50331 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t50331_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,5,2,8,3] [] [] t50331 = true := by
  decide +kernel
def t50330 : CertTree := (.dual 10001 [(1176,p 0x15292814938d1483122082),(589,p 0x15292812938b10830e1882)] [])
theorem t50330_ok : checkTreeNode 11 72 9 [1,0,6,0,4,8,5,2,0,3] [] [] t50330 = true := by
  decide +kernel
def t50329 : CertTree := (.branch false t84344 [(1,t84345),(5,t84346),(8,t84347)])
theorem t50329_ok : checkTreeNode 11 72 9 [1,0,6,8,4,0,5,2,0,3] [] [] t50329 = true := by
  dsimp only [t50329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84344_ok,t84345_ok,t84346_ok,t84347_ok]
  decide +kernel
def t50328 : CertTree := (.advance 0 2 t84343)
theorem t50328_ok : checkTreeNode 11 72 9 [1,8,6,0,4,0,5,2,0,3] [] [] t50328 = true := by
  dsimp only [t50328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84343_ok]
  decide +kernel
def t50327 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t50327_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,5,2,0,3] [8] [] t50327 = true := by
  decide +kernel
def t50326 : CertTree := (.conflictDup 2 4 7 10)
theorem t50326_ok : checkTreeNode 11 72 9 [1,0,7,6,4,5,0,2,8,3] [] [] t50326 = true := by
  decide +kernel
def t50325 : CertTree := (.conflictDup 3 5 6 8)
theorem t50325_ok : checkTreeNode 11 72 9 [1,0,7,6,4,5,8,2,0,3] [] [] t50325 = true := by
  decide +kernel
def t50324 : CertTree := (.conflictDup 0 2 4 6)
theorem t50324_ok : checkTreeNode 11 72 9 [1,8,7,6,4,5,0,2,0,3] [] [] t50324 = true := by
  decide +kernel
def t50323 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50323_ok : checkTreeNode 11 72 9 [1,0,7,6,4,5,0,2,0,3] [8] [] t50323 = true := by
  decide +kernel
def t50322 : CertTree := (.advance 4 6 t84342)
theorem t50322_ok : checkTreeNode 11 72 9 [1,7,0,6,4,5,0,2,0,3] [] [] t50322 = true := by
  dsimp only [t50322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84342_ok]
  decide +kernel
def t50321 : CertTree := (.conflictDup 3 5 8 10)
theorem t50321_ok : checkTreeNode 11 72 9 [1,0,6,7,4,5,0,2,8,3] [] [] t50321 = true := by
  decide +kernel
def t50320 : CertTree := (.conflictDup 2 4 5 7)
theorem t50320_ok : checkTreeNode 11 72 9 [1,0,6,7,4,5,8,2,0,3] [] [] t50320 = true := by
  decide +kernel
def t50319 : CertTree := (.conflictDup 0 2 4 6)
theorem t50319_ok : checkTreeNode 11 72 9 [1,8,6,7,4,5,0,2,0,3] [] [] t50319 = true := by
  decide +kernel
def t50318 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50318_ok : checkTreeNode 11 72 9 [1,0,6,7,4,5,0,2,0,3] [8] [] t50318 = true := by
  decide +kernel
def t50317 : CertTree := (.advance 4 6 t84341)
theorem t50317_ok : checkTreeNode 11 72 9 [1,7,6,0,4,5,0,2,0,3] [] [] t50317 = true := by
  dsimp only [t50317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84341_ok]
  decide +kernel
def t50316 : CertTree := (.advance 4 6 t84340)
theorem t50316_ok : checkTreeNode 11 72 9 [1,6,0,0,4,5,0,2,8,3] [] [] t50316 = true := by
  dsimp only [t50316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84340_ok]
  decide +kernel
def t50315 : CertTree := (.dual 4 [(1,p 0xa94940d24318818c2)] [])
theorem t50315_ok : checkTreeNode 11 72 9 [1,6,0,0,4,5,8,2,0,3] [] [] t50315 = true := by
  decide +kernel
def t50314 : CertTree := (.advance 4 6 t84339)
theorem t50314_ok : checkTreeNode 11 72 9 [1,6,0,8,4,5,0,2,0,3] [] [] t50314 = true := by
  dsimp only [t50314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84339_ok]
  decide +kernel
def t50313 : CertTree := (.advance 4 6 t84338)
theorem t50313_ok : checkTreeNode 11 72 9 [1,6,8,0,4,5,0,2,0,3] [] [] t50313 = true := by
  dsimp only [t50313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84338_ok]
  decide +kernel
def t50312 : CertTree := (.dual 10002 [(656,p 0xa94941528e610728f34518828c2),(164,p 0x54a4a0990730d1c318818c2),(983,p 0x15292810738b1c318818c2)] [])
theorem t50312_ok : checkTreeNode 11 72 9 [1,6,0,0,4,5,0,2,0,3] [8] [] t50312 = true := by
  decide +kernel
def t50311 : CertTree := (.advance 3 5 t84337)
theorem t50311_ok : checkTreeNode 11 72 9 [1,0,7,5,4,0,6,2,0,3] [] [] t50311 = true := by
  dsimp only [t50311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84337_ok]
  decide +kernel
def t50310 : CertTree := (.conflictDup 4 6 7 9)
theorem t50310_ok : checkTreeNode 11 72 9 [1,0,7,5,4,6,0,2,8,3] [] [] t50310 = true := by
  decide +kernel
def t50309 : CertTree := (.conflictDup 4 6 6 8)
theorem t50309_ok : checkTreeNode 11 72 9 [1,0,7,5,4,6,8,2,0,3] [] [] t50309 = true := by
  decide +kernel
def t50308 : CertTree := (.conflictDup 1 3 3 6)
theorem t50308_ok : checkTreeNode 11 72 9 [1,8,7,5,4,6,0,2,0,3] [] [] t50308 = true := by
  decide +kernel
def t50307 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50307_ok : checkTreeNode 11 72 9 [1,0,7,5,4,6,0,2,0,3] [8] [] t50307 = true := by
  decide +kernel
def t50306 : CertTree := (.advance 3 5 t84336)
theorem t50306_ok : checkTreeNode 11 72 9 [1,7,0,5,4,6,0,2,0,3] [] [] t50306 = true := by
  dsimp only [t50306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84336_ok]
  decide +kernel
def t50305 : CertTree := (.advance 3 5 t84335)
theorem t50305_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,0,2,8,3] [] [] t50305 = true := by
  dsimp only [t50305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84335_ok]
  decide +kernel
def t50304 : CertTree := (.advance 3 5 t84334)
theorem t50304_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,8,2,0,3] [] [] t50304 = true := by
  dsimp only [t50304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84334_ok]
  decide +kernel
def t50303 : CertTree := (.advance 3 5 t84333)
theorem t50303_ok : checkTreeNode 11 72 9 [1,6,0,5,4,8,0,2,0,3] [] [] t50303 = true := by
  dsimp only [t50303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84333_ok]
  decide +kernel
def t50302 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t50302_ok : checkTreeNode 11 72 9 [1,6,8,5,4,0,0,2,0,3] [] [] t50302 = true := by
  decide +kernel
def t50301 : CertTree := (.dual 10001 [(1250,p 0xa94941544731431882c418820c2),(313,p 0x54a4a089e318a1c318818c2),(312,p 0xa94940f34631418c6)] [])
theorem t50301_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,0,2,0,3] [8] [] t50301 = true := by
  decide +kernel
def t25790 : CertTree := (.advance 8 10 t50337)
theorem t25790_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,0,2,5,3] [] [] t25790 = true := by
  dsimp only [t25790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50337_ok]
  decide +kernel
def t25789 : CertTree := (.branch false t50332 [(1,t50333),(2,t50334),(5,t50335),(8,t50336)])
theorem t25789_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,5,2,0,3] [] [] t25789 = true := by
  dsimp only [t25789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50332_ok,t50333_ok,t50334_ok,t50335_ok,t50336_ok]
  decide +kernel
def t25788 : CertTree := (.branch false t50327 [(1,t50328),(3,t50329),(5,t50330),(8,t50331)])
theorem t25788_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,5,2,0,3] [] [] t25788 = true := by
  dsimp only [t25788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50327_ok,t50328_ok,t50329_ok,t50330_ok,t50331_ok]
  decide +kernel
def t25787 : CertTree := (.conflictDup 3 5 8 10)
theorem t25787_ok : checkTreeNode 11 72 8 [1,0,0,6,4,5,0,2,7,3] [] [] t25787 = true := by
  decide +kernel
def t25786 : CertTree := (.conflictDup 4 6 6 8)
theorem t25786_ok : checkTreeNode 11 72 8 [1,0,0,6,4,5,7,2,0,3] [] [] t25786 = true := by
  decide +kernel
def t25785 : CertTree := (.branch false t50323 [(1,t50324),(6,t50325),(8,t50326)])
theorem t25785_ok : checkTreeNode 11 72 8 [1,0,7,6,4,5,0,2,0,3] [] [] t25785 = true := by
  dsimp only [t25785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50323_ok,t50324_ok,t50325_ok,t50326_ok]
  decide +kernel
def t25784 : CertTree := (.advance 0 2 t50322)
theorem t25784_ok : checkTreeNode 11 72 8 [1,7,0,6,4,5,0,2,0,3] [] [] t25784 = true := by
  dsimp only [t25784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50322_ok]
  decide +kernel
def t25783 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25783_ok : checkTreeNode 11 72 8 [1,0,0,6,4,5,0,2,0,3] [7] [] t25783 = true := by
  decide +kernel
def t25782 : CertTree := (.conflictDup 4 6 7 9)
theorem t25782_ok : checkTreeNode 11 72 8 [1,0,6,0,4,5,0,2,7,3] [] [] t25782 = true := by
  decide +kernel
def t25781 : CertTree := (.conflictDup 4 6 6 8)
theorem t25781_ok : checkTreeNode 11 72 8 [1,0,6,0,4,5,7,2,0,3] [] [] t25781 = true := by
  decide +kernel
def t25780 : CertTree := (.branch false t50318 [(1,t50319),(6,t50320),(8,t50321)])
theorem t25780_ok : checkTreeNode 11 72 8 [1,0,6,7,4,5,0,2,0,3] [] [] t25780 = true := by
  dsimp only [t25780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50318_ok,t50319_ok,t50320_ok,t50321_ok]
  decide +kernel
def t25779 : CertTree := (.advance 0 2 t50317)
theorem t25779_ok : checkTreeNode 11 72 8 [1,7,6,0,4,5,0,2,0,3] [] [] t25779 = true := by
  dsimp only [t25779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50317_ok]
  decide +kernel
def t25778 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25778_ok : checkTreeNode 11 72 8 [1,0,6,0,4,5,0,2,0,3] [7] [] t25778 = true := by
  decide +kernel
def t25777 : CertTree := (.branch false t50312 [(2,t50313),(3,t50314),(6,t50315),(8,t50316)])
theorem t25777_ok : checkTreeNode 11 72 8 [1,6,0,0,4,5,0,2,0,3] [] [] t25777 = true := by
  dsimp only [t25777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50312_ok,t50313_ok,t50314_ok,t50315_ok,t50316_ok]
  decide +kernel
def t25776 : CertTree := (.conflictDup 3 5 7 9)
theorem t25776_ok : checkTreeNode 11 72 8 [1,0,0,5,4,0,6,2,7,3] [] [] t25776 = true := by
  decide +kernel
def t25775 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t25775_ok : checkTreeNode 11 72 8 [1,0,0,5,4,7,6,2,0,3] [] [] t25775 = true := by
  decide +kernel
def t25774 : CertTree := (.advance 6 8 t50311)
theorem t25774_ok : checkTreeNode 11 72 8 [1,0,7,5,4,0,6,2,0,3] [] [] t25774 = true := by
  dsimp only [t25774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50311_ok]
  decide +kernel
def t25773 : CertTree := (.conflictDup 0 2 6 8)
theorem t25773_ok : checkTreeNode 11 72 8 [1,7,0,5,4,0,6,2,0,3] [] [] t25773 = true := by
  decide +kernel
def t25772 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t25772_ok : checkTreeNode 11 72 8 [1,0,0,5,4,0,6,2,0,3] [7] [] t25772 = true := by
  decide +kernel
def t25771 : CertTree := (.conflictDup 4 6 8 10)
theorem t25771_ok : checkTreeNode 11 72 8 [1,0,0,5,4,6,0,2,7,3] [] [] t25771 = true := by
  decide +kernel
def t25770 : CertTree := (.conflictDup 3 5 6 8)
theorem t25770_ok : checkTreeNode 11 72 8 [1,0,0,5,4,6,7,2,0,3] [] [] t25770 = true := by
  decide +kernel
def t25769 : CertTree := (.branch false t50307 [(1,t50308),(6,t50309),(8,t50310)])
theorem t25769_ok : checkTreeNode 11 72 8 [1,0,7,5,4,6,0,2,0,3] [] [] t25769 = true := by
  dsimp only [t25769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50307_ok,t50308_ok,t50309_ok,t50310_ok]
  decide +kernel
def t25768 : CertTree := (.advance 0 2 t50306)
theorem t25768_ok : checkTreeNode 11 72 8 [1,7,0,5,4,6,0,2,0,3] [] [] t25768 = true := by
  dsimp only [t25768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50306_ok]
  decide +kernel
def t25767 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25767_ok : checkTreeNode 11 72 8 [1,0,0,5,4,6,0,2,0,3] [7] [] t25767 = true := by
  decide +kernel
def t25766 : CertTree := (.conflictDup 3 5 7 9)
theorem t25766_ok : checkTreeNode 11 72 8 [1,0,6,5,4,0,0,2,7,3] [] [] t25766 = true := by
  decide +kernel
def t25765 : CertTree := (.conflictDup 3 5 6 8)
theorem t25765_ok : checkTreeNode 11 72 8 [1,0,6,5,4,0,7,2,0,3] [] [] t25765 = true := by
  decide +kernel
def t25764 : CertTree := (.conflictDup 2 4 4 6)
theorem t25764_ok : checkTreeNode 11 72 8 [1,0,6,5,4,7,0,2,0,3] [] [] t25764 = true := by
  decide +kernel
def t25763 : CertTree := (.dual 5 [(1,p 0xa9494134463143188)] [])
theorem t25763_ok : checkTreeNode 11 72 8 [1,7,6,5,4,0,0,2,0,3] [] [] t25763 = true := by
  decide +kernel
def t25762 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t25762_ok : checkTreeNode 11 72 8 [1,0,6,5,4,0,0,2,0,3] [7] [] t25762 = true := by
  decide +kernel
def t25761 : CertTree := (.branch false t50301 [(2,t50302),(5,t50303),(6,t50304),(8,t50305)])
theorem t25761_ok : checkTreeNode 11 72 8 [1,6,0,5,4,0,0,2,0,3] [] [] t25761 = true := by
  dsimp only [t25761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50301_ok,t50302_ok,t50303_ok,t50304_ok,t50305_ok]
  decide +kernel
def t10472 : CertTree := (.conflictDup 6 8 8 10)
theorem t10472_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,6,2,5,3] [] [] t10472 = true := by
  decide +kernel
def t10471 : CertTree := (.conflictDup 4 6 7 10)
theorem t10471_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,0,2,5,3] [] [] t10471 = true := by
  decide +kernel
def t10470 : CertTree := (.conflictDup 3 5 7 10)
theorem t10470_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,0,2,5,3] [] [] t10470 = true := by
  decide +kernel
def t10469 : CertTree := (.advance 7 9 t25790)
theorem t10469_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,0,2,5,3] [] [] t10469 = true := by
  dsimp only [t10469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25790_ok]
  decide +kernel
def t10468 : CertTree := (.conflictDup 0 2 7 9)
theorem t10468_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,0,2,5,3] [] [] t10468 = true := by
  decide +kernel
def t10467 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t10467_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,0,2,5,3] [6] [] t10467 = true := by
  decide +kernel
def t10466 : CertTree := (.dual 10000 [(833,p 0x111cc51658e1882),(834,p 0xf18c51648e1882),(833,p 0x1cc61648a1082),(833,p 0x1cc61638a1082)] [])
theorem t10466_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,5,2,6,3] [] [] t10466 = true := by
  decide +kernel
def t10465 : CertTree := (.dual 10005 [(556,p 0xa94940a49c524c29251e69a3082),(555,p 0x1529281a38e1882),(556,p 0x1529281638e1882)] [])
theorem t10465_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,5,2,0,3] [] [] t10465 = true := by
  decide +kernel
def t10464 : CertTree := (.advance 6 8 t25789)
theorem t10464_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,5,2,0,3] [] [] t10464 = true := by
  dsimp only [t10464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25789_ok]
  decide +kernel
def t10463 : CertTree := (.advance 6 8 t25788)
theorem t10463_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,5,2,0,3] [] [] t10463 = true := by
  dsimp only [t10463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25788_ok]
  decide +kernel
def t10462 : CertTree := (.conflictDup 0 2 6 8)
theorem t10462_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,5,2,0,3] [] [] t10462 = true := by
  decide +kernel
def t10461 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t10461_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,5,2,0,3] [6] [] t10461 = true := by
  decide +kernel
def t10460 : CertTree := (.conflictDup 4 6 8 10)
theorem t10460_ok : checkTreeNode 11 72 7 [1,0,0,0,4,5,0,2,6,3] [] [] t10460 = true := by
  decide +kernel
def t10459 : CertTree := (.dual 10005 [(556,p 0xa94940a49c524c29251e69a3082),(555,p 0x1529281a38e1882),(556,p 0x1529281638e1882)] [])
theorem t10459_ok : checkTreeNode 11 72 7 [1,0,0,0,4,5,6,2,0,3] [] [] t10459 = true := by
  decide +kernel
def t10458 : CertTree := (.branch false t25783 [(1,t25784),(2,t25785),(6,t25786),(8,t25787)])
theorem t10458_ok : checkTreeNode 11 72 7 [1,0,0,6,4,5,0,2,0,3] [] [] t10458 = true := by
  dsimp only [t10458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25783_ok,t25784_ok,t25785_ok,t25786_ok,t25787_ok]
  decide +kernel
def t10457 : CertTree := (.branch false t25778 [(1,t25779),(3,t25780),(6,t25781),(8,t25782)])
theorem t10457_ok : checkTreeNode 11 72 7 [1,0,6,0,4,5,0,2,0,3] [] [] t10457 = true := by
  dsimp only [t10457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25778_ok,t25779_ok,t25780_ok,t25781_ok,t25782_ok]
  decide +kernel
def t10456 : CertTree := (.advance 0 2 t25777)
theorem t10456_ok : checkTreeNode 11 72 7 [1,6,0,0,4,5,0,2,0,3] [] [] t10456 = true := by
  dsimp only [t10456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25777_ok]
  decide +kernel
def t10455 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t10455_ok : checkTreeNode 11 72 7 [1,0,0,0,4,5,0,2,0,3] [6] [] t10455 = true := by
  decide +kernel
def t10454 : CertTree := (.conflictDup 3 5 8 10)
theorem t10454_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,0,2,6,3] [] [] t10454 = true := by
  decide +kernel
def t10453 : CertTree := (.branch false t25772 [(1,t25773),(2,t25774),(5,t25775),(8,t25776)])
theorem t10453_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,6,2,0,3] [] [] t10453 = true := by
  dsimp only [t10453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25772_ok,t25773_ok,t25774_ok,t25775_ok,t25776_ok]
  decide +kernel
def t10452 : CertTree := (.branch false t25767 [(1,t25768),(2,t25769),(6,t25770),(8,t25771)])
theorem t10452_ok : checkTreeNode 11 72 7 [1,0,0,5,4,6,0,2,0,3] [] [] t10452 = true := by
  dsimp only [t10452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25767_ok,t25768_ok,t25769_ok,t25770_ok,t25771_ok]
  decide +kernel
def t10451 : CertTree := (.branch false t25762 [(1,t25763),(5,t25764),(6,t25765),(8,t25766)])
theorem t10451_ok : checkTreeNode 11 72 7 [1,0,6,5,4,0,0,2,0,3] [] [] t10451 = true := by
  dsimp only [t10451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25762_ok,t25763_ok,t25764_ok,t25765_ok,t25766_ok]
  decide +kernel
def t10450 : CertTree := (.advance 0 2 t25761)
theorem t10450_ok : checkTreeNode 11 72 7 [1,6,0,5,4,0,0,2,0,3] [] [] t10450 = true := by
  dsimp only [t10450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25761_ok]
  decide +kernel
def t10449 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t10449_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,0,2,0,3] [6] [] t10449 = true := by
  decide +kernel
def t3283 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e6962882),(2,p 0x2a525054839879a5922082),(2,p 0x2a52503c739869638e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t3283_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,0,2,0,3] [5] [] t3283 = true := by
  decide +kernel
def t3282 : CertTree := (.branch false t10467 [(1,t10468),(2,t10469),(3,t10470),(5,t10471),(6,t10472)])
theorem t3282_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,0,2,5,3] [] [] t3282 = true := by
  dsimp only [t3282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10467_ok,t10468_ok,t10469_ok,t10470_ok,t10471_ok,t10472_ok]
  decide +kernel
def t3281 : CertTree := (.branch false t10461 [(1,t10462),(2,t10463),(3,t10464),(5,t10465),(8,t10466)])
theorem t3281_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,5,2,0,3] [] [] t3281 = true := by
  dsimp only [t3281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10461_ok,t10462_ok,t10463_ok,t10464_ok,t10465_ok,t10466_ok]
  decide +kernel
def t3280 : CertTree := (.branch false t10455 [(1,t10456),(2,t10457),(3,t10458),(6,t10459),(8,t10460)])
theorem t3280_ok : checkTreeNode 11 72 6 [1,0,0,0,4,5,0,2,0,3] [] [] t3280 = true := by
  dsimp only [t3280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10455_ok,t10456_ok,t10457_ok,t10458_ok,t10459_ok,t10460_ok]
  decide +kernel
def t3279 : CertTree := (.branch false t10449 [(1,t10450),(2,t10451),(5,t10452),(6,t10453),(8,t10454)])
theorem t3279_ok : checkTreeNode 11 72 6 [1,0,0,5,4,0,0,2,0,3] [] [] t3279 = true := by
  dsimp only [t3279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10449_ok,t10450_ok,t10451_ok,t10452_ok,t10453_ok,t10454_ok]
  decide +kernel
end Pure11L72
