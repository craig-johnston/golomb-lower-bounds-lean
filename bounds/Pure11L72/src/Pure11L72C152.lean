import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210762 : CertTree := (.conflictDup 2 5 6 9)
theorem t210762_ok : checkTreeNode 11 72 14 [1,0,4,10,7,5,13,2,6,3] [] [] t210762 = true := by
  decide +kernel
def t210761 : CertTree := (.conflictDup 1 3 3 5)
theorem t210761_ok : checkTreeNode 11 72 14 [1,13,4,10,7,5,0,2,6,3] [] [] t210761 = true := by
  decide +kernel
def t210760 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210760_ok : checkTreeNode 11 72 14 [1,0,4,10,7,5,0,2,6,3] [13] [] t210760 = true := by
  decide +kernel
def t210759 : CertTree := (.conflictDup 3 5 6 8)
theorem t210759_ok : checkTreeNode 11 72 14 [1,0,4,10,5,7,13,2,6,3] [] [] t210759 = true := by
  decide +kernel
def t210758 : CertTree := (.conflictDup 0 2 2 4)
theorem t210758_ok : checkTreeNode 11 72 14 [1,13,4,10,5,7,0,2,6,3] [] [] t210758 = true := by
  decide +kernel
def t210757 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t210757_ok : checkTreeNode 11 72 14 [1,0,4,10,5,7,0,2,6,3] [13] [] t210757 = true := by
  decide +kernel
def t189437 : CertTree := (.conflictDup 3 5 5 8)
theorem t189437_ok : checkTreeNode 11 72 13 [1,0,4,9,11,6,12,2,5,3] [] [] t189437 = true := by
  decide +kernel
def t189436 : CertTree := (.conflictDup 0 3 4 6)
theorem t189436_ok : checkTreeNode 11 72 13 [1,12,4,9,11,6,0,2,5,3] [] [] t189436 = true := by
  decide +kernel
def t189435 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189435_ok : checkTreeNode 11 72 13 [1,0,4,9,11,6,0,2,5,3] [12] [] t189435 = true := by
  decide +kernel
def t189434 : CertTree := (.conflictDup 3 5 6 9)
theorem t189434_ok : checkTreeNode 11 72 13 [1,0,4,12,6,9,11,2,5,3] [] [] t189434 = true := by
  decide +kernel
def t189433 : CertTree := (.conflictDup 0 2 6 8)
theorem t189433_ok : checkTreeNode 11 72 13 [1,12,4,0,6,9,11,2,5,3] [] [] t189433 = true := by
  decide +kernel
def t189432 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t189432_ok : checkTreeNode 11 72 13 [1,0,4,0,6,9,11,2,5,3] [12] [] t189432 = true := by
  decide +kernel
def t189431 : CertTree := (.conflictDup 2 5 6 9)
theorem t189431_ok : checkTreeNode 11 72 13 [1,0,4,9,6,11,12,2,5,3] [] [] t189431 = true := by
  decide +kernel
def t189430 : CertTree := (.conflictDup 0 3 4 6)
theorem t189430_ok : checkTreeNode 11 72 13 [1,12,4,9,6,11,0,2,5,3] [] [] t189430 = true := by
  decide +kernel
def t189429 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189429_ok : checkTreeNode 11 72 13 [1,0,4,9,6,11,0,2,5,3] [12] [] t189429 = true := by
  decide +kernel
def t189428 : CertTree := (.branch false t210760 [(1,t210761),(6,t210762)])
theorem t189428_ok : checkTreeNode 11 72 13 [1,0,4,10,7,5,0,2,6,3] [] [] t189428 = true := by
  dsimp only [t189428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210760_ok,t210761_ok,t210762_ok]
  decide +kernel
def t189427 : CertTree := (.branch false t210757 [(1,t210758),(6,t210759)])
theorem t189427_ok : checkTreeNode 11 72 13 [1,0,4,10,5,7,0,2,6,3] [] [] t189427 = true := by
  dsimp only [t189427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210757_ok,t210758_ok,t210759_ok]
  decide +kernel
def t189426 : CertTree := (.conflictDup 6 8 8 10)
theorem t189426_ok : checkTreeNode 11 72 13 [1,5,4,0,8,7,12,2,11,3] [] [] t189426 = true := by
  decide +kernel
def t189425 : CertTree := (.conflictDup 2 4 7 10)
theorem t189425_ok : checkTreeNode 11 72 13 [1,5,4,12,8,7,0,2,11,3] [] [] t189425 = true := by
  decide +kernel
def t189424 : CertTree := (.dual 4 [(1,p 0x20e7162906),(2,p 0x39ce)] [])
theorem t189424_ok : checkTreeNode 11 72 13 [1,5,4,0,8,7,0,2,11,3] [12] [] t189424 = true := by
  decide +kernel
def t189423 : CertTree := (.conflictDup 4 6 8 10)
theorem t189423_ok : checkTreeNode 11 72 13 [1,5,4,0,8,7,11,2,12,3] [] [] t189423 = true := by
  decide +kernel
def t189422 : CertTree := (.conflictDup 3 5 5 8)
theorem t189422_ok : checkTreeNode 11 72 13 [1,5,4,12,8,7,11,2,0,3] [] [] t189422 = true := by
  decide +kernel
def t189421 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t189421_ok : checkTreeNode 11 72 13 [1,5,4,0,8,7,11,2,0,3] [12] [] t189421 = true := by
  decide +kernel
def t189420 : CertTree := (.conflictDup 6 8 8 10)
theorem t189420_ok : checkTreeNode 11 72 13 [1,5,4,0,7,8,12,2,11,3] [] [] t189420 = true := by
  decide +kernel
def t189419 : CertTree := (.conflictDup 2 4 7 10)
theorem t189419_ok : checkTreeNode 11 72 13 [1,5,4,12,7,8,0,2,11,3] [] [] t189419 = true := by
  decide +kernel
def t189418 : CertTree := (.dual 4 [(1,p 0x20e7162906),(2,p 0x39ce)] [])
theorem t189418_ok : checkTreeNode 11 72 13 [1,5,4,0,7,8,0,2,11,3] [12] [] t189418 = true := by
  decide +kernel
def t189417 : CertTree := (.conflictDup 4 6 8 10)
theorem t189417_ok : checkTreeNode 11 72 13 [1,5,4,0,7,8,11,2,12,3] [] [] t189417 = true := by
  decide +kernel
def t189416 : CertTree := (.conflictDup 1 4 5 8)
theorem t189416_ok : checkTreeNode 11 72 13 [1,5,4,12,7,8,11,2,0,3] [] [] t189416 = true := by
  decide +kernel
def t189415 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t189415_ok : checkTreeNode 11 72 13 [1,5,4,0,7,8,11,2,0,3] [12] [] t189415 = true := by
  decide +kernel
def t159334 : CertTree := (.dual 4 [(1,p 0xb10830e1882)] [])
theorem t159334_ok : checkTreeNode 11 72 12 [1,0,4,0,9,6,11,2,5,3] [] [] t159334 = true := by
  decide +kernel
def t159333 : CertTree := (.conflictDup 2 4 4 6)
theorem t159333_ok : checkTreeNode 11 72 12 [1,0,4,11,9,6,0,2,5,3] [] [] t159333 = true := by
  decide +kernel
def t159332 : CertTree := (.conflictDup 1 3 4 6)
theorem t159332_ok : checkTreeNode 11 72 12 [1,11,4,0,9,6,0,2,5,3] [] [] t159332 = true := by
  decide +kernel
def t159331 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t159331_ok : checkTreeNode 11 72 12 [1,0,4,0,9,6,0,2,5,3] [11] [] t159331 = true := by
  decide +kernel
def t159330 : CertTree := (.conflictDup 2 4 6 8)
theorem t159330_ok : checkTreeNode 11 72 12 [1,0,4,9,0,6,11,2,5,3] [] [] t159330 = true := by
  decide +kernel
def t159329 : CertTree := (.branch false t189435 [(1,t189436),(6,t189437)])
theorem t159329_ok : checkTreeNode 11 72 12 [1,0,4,9,11,6,0,2,5,3] [] [] t159329 = true := by
  dsimp only [t159329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189435_ok,t189436_ok,t189437_ok]
  decide +kernel
def t159328 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t159328_ok : checkTreeNode 11 72 12 [1,11,4,9,0,6,0,2,5,3] [] [] t159328 = true := by
  decide +kernel
def t159327 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t159327_ok : checkTreeNode 11 72 12 [1,0,4,9,0,6,0,2,5,3] [11] [] t159327 = true := by
  decide +kernel
def t159326 : CertTree := (.branch false t189432 [(1,t189433),(3,t189434)])
theorem t159326_ok : checkTreeNode 11 72 12 [1,0,4,0,6,9,11,2,5,3] [] [] t159326 = true := by
  dsimp only [t159326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189432_ok,t189433_ok,t189434_ok]
  decide +kernel
def t159325 : CertTree := (.conflictDup 2 4 4 6)
theorem t159325_ok : checkTreeNode 11 72 12 [1,0,4,11,6,9,0,2,5,3] [] [] t159325 = true := by
  decide +kernel
def t159324 : CertTree := (.conflictDup 1 3 4 6)
theorem t159324_ok : checkTreeNode 11 72 12 [1,11,4,0,6,9,0,2,5,3] [] [] t159324 = true := by
  decide +kernel
def t159323 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t159323_ok : checkTreeNode 11 72 12 [1,0,4,0,6,9,0,2,5,3] [11] [] t159323 = true := by
  decide +kernel
def t159322 : CertTree := (.conflictDup 2 4 6 8)
theorem t159322_ok : checkTreeNode 11 72 12 [1,0,4,9,6,0,11,2,5,3] [] [] t159322 = true := by
  decide +kernel
def t159321 : CertTree := (.branch false t189429 [(1,t189430),(6,t189431)])
theorem t159321_ok : checkTreeNode 11 72 12 [1,0,4,9,6,11,0,2,5,3] [] [] t159321 = true := by
  dsimp only [t159321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189429_ok,t189430_ok,t189431_ok]
  decide +kernel
def t159320 : CertTree := (.conflictDup 1 3 3 5)
theorem t159320_ok : checkTreeNode 11 72 12 [1,11,4,9,6,0,0,2,5,3] [] [] t159320 = true := by
  decide +kernel
def t159319 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t159319_ok : checkTreeNode 11 72 12 [1,0,4,9,6,0,0,2,5,3] [11] [] t159319 = true := by
  decide +kernel
def t159318 : CertTree := (.conflictDup 4 6 7 10)
theorem t159318_ok : checkTreeNode 11 72 12 [1,8,4,0,6,10,5,2,11,3] [] [] t159318 = true := by
  decide +kernel
def t159317 : CertTree := (.conflictDup 3 5 5 8)
theorem t159317_ok : checkTreeNode 11 72 12 [1,8,4,11,6,10,5,2,0,3] [] [] t159317 = true := by
  decide +kernel
def t159316 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t159316_ok : checkTreeNode 11 72 12 [1,8,4,0,6,10,5,2,0,3] [11] [] t159316 = true := by
  decide +kernel
def t159315 : CertTree := (.advance 4 6 t189428)
theorem t159315_ok : checkTreeNode 11 72 12 [1,0,4,10,7,5,0,2,6,3] [] [] t159315 = true := by
  dsimp only [t159315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189428_ok]
  decide +kernel
def t159314 : CertTree := (.advance 4 6 t189427)
theorem t159314_ok : checkTreeNode 11 72 12 [1,0,4,10,5,7,0,2,6,3] [] [] t159314 = true := by
  dsimp only [t159314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189427_ok]
  decide +kernel
def t159313 : CertTree := (.branch false t189424 [(3,t189425),(6,t189426)])
theorem t159313_ok : checkTreeNode 11 72 12 [1,5,4,0,8,7,0,2,11,3] [] [] t159313 = true := by
  dsimp only [t159313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189424_ok,t189425_ok,t189426_ok]
  decide +kernel
def t159312 : CertTree := (.branch false t189421 [(3,t189422),(8,t189423)])
theorem t159312_ok : checkTreeNode 11 72 12 [1,5,4,0,8,7,11,2,0,3] [] [] t159312 = true := by
  dsimp only [t159312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189421_ok,t189422_ok,t189423_ok]
  decide +kernel
def t159311 : CertTree := (.conflictDup 2 4 4 6)
theorem t159311_ok : checkTreeNode 11 72 12 [1,5,4,11,8,7,0,2,0,3] [] [] t159311 = true := by
  decide +kernel
def t159310 : CertTree := (.dual 7 [(1,p 0x54a4a0a90730739468a41842082102)] [])
theorem t159310_ok : checkTreeNode 11 72 12 [1,5,4,0,8,7,0,2,0,3] [11] [] t159310 = true := by
  decide +kernel
def t159309 : CertTree := (.branch false t189418 [(3,t189419),(6,t189420)])
theorem t159309_ok : checkTreeNode 11 72 12 [1,5,4,0,7,8,0,2,11,3] [] [] t159309 = true := by
  dsimp only [t159309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189418_ok,t189419_ok,t189420_ok]
  decide +kernel
def t159308 : CertTree := (.branch false t189415 [(3,t189416),(8,t189417)])
theorem t159308_ok : checkTreeNode 11 72 12 [1,5,4,0,7,8,11,2,0,3] [] [] t159308 = true := by
  dsimp only [t159308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189415_ok,t189416_ok,t189417_ok]
  decide +kernel
def t159307 : CertTree := (.conflictDup 2 4 4 6)
theorem t159307_ok : checkTreeNode 11 72 12 [1,5,4,11,7,8,0,2,0,3] [] [] t159307 = true := by
  decide +kernel
def t159306 : CertTree := (.dual 7 [(1,p 0x54a4a0a90730739468a41842082102)] [])
theorem t159306_ok : checkTreeNode 11 72 12 [1,5,4,0,7,8,0,2,0,3] [11] [] t159306 = true := by
  decide +kernel
def t122899 : CertTree := (.branch false t159331 [(1,t159332),(3,t159333),(6,t159334)])
theorem t122899_ok : checkTreeNode 11 72 11 [1,0,4,0,9,6,0,2,5,3] [] [] t122899 = true := by
  dsimp only [t122899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159331_ok,t159332_ok,t159333_ok,t159334_ok]
  decide +kernel
def t122898 : CertTree := (.branch false t159327 [(1,t159328),(4,t159329),(6,t159330)])
theorem t122898_ok : checkTreeNode 11 72 11 [1,0,4,9,0,6,0,2,5,3] [] [] t122898 = true := by
  dsimp only [t122898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159327_ok,t159328_ok,t159329_ok,t159330_ok]
  decide +kernel
def t122897 : CertTree := (.branch false t159323 [(1,t159324),(3,t159325),(6,t159326)])
theorem t122897_ok : checkTreeNode 11 72 11 [1,0,4,0,6,9,0,2,5,3] [] [] t122897 = true := by
  dsimp only [t122897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159323_ok,t159324_ok,t159325_ok,t159326_ok]
  decide +kernel
def t122896 : CertTree := (.branch false t159319 [(1,t159320),(5,t159321),(6,t159322)])
theorem t122896_ok : checkTreeNode 11 72 11 [1,0,4,9,6,0,0,2,5,3] [] [] t122896 = true := by
  dsimp only [t122896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159319_ok,t159320_ok,t159321_ok,t159322_ok]
  decide +kernel
def t122895 : CertTree := (.conflictDup 0 3 8 10)
theorem t122895_ok : checkTreeNode 11 72 11 [1,8,4,0,6,0,5,2,10,3] [] [] t122895 = true := by
  decide +kernel
def t122894 : CertTree := (.branch false t159316 [(3,t159317),(8,t159318)])
theorem t122894_ok : checkTreeNode 11 72 11 [1,8,4,0,6,10,5,2,0,3] [] [] t122894 = true := by
  dsimp only [t122894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159316_ok,t159317_ok,t159318_ok]
  decide +kernel
def t122893 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t122893_ok : checkTreeNode 11 72 11 [1,8,4,10,6,0,5,2,0,3] [] [] t122893 = true := by
  decide +kernel
def t122892 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122892_ok : checkTreeNode 11 72 11 [1,8,4,0,6,0,5,2,0,3] [10] [] t122892 = true := by
  decide +kernel
def t122891 : CertTree := (.conflictDup 4 6 6 8)
theorem t122891_ok : checkTreeNode 11 72 11 [1,0,4,0,7,5,10,2,6,3] [] [] t122891 = true := by
  decide +kernel
def t122890 : CertTree := (.advance 7 10 t159315)
theorem t122890_ok : checkTreeNode 11 72 11 [1,0,4,10,7,5,0,2,6,3] [] [] t122890 = true := by
  dsimp only [t122890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159315_ok]
  decide +kernel
def t122889 : CertTree := (.conflictDup 0 2 7 10)
theorem t122889_ok : checkTreeNode 11 72 11 [1,10,4,0,7,5,0,2,6,3] [] [] t122889 = true := by
  decide +kernel
def t122888 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(476,p 0x78e730d14830e1882),(953,p 0x78e730910830e1882)] [])
theorem t122888_ok : checkTreeNode 11 72 11 [1,0,4,0,7,5,0,2,6,3] [10] [] t122888 = true := by
  decide +kernel
def t122887 : CertTree := (.conflictDup 4 6 6 8)
theorem t122887_ok : checkTreeNode 11 72 11 [1,0,4,0,5,7,10,2,6,3] [] [] t122887 = true := by
  decide +kernel
def t122886 : CertTree := (.advance 7 10 t159314)
theorem t122886_ok : checkTreeNode 11 72 11 [1,0,4,10,5,7,0,2,6,3] [] [] t122886 = true := by
  dsimp only [t122886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159314_ok]
  decide +kernel
def t122885 : CertTree := (.conflictDup 0 2 7 10)
theorem t122885_ok : checkTreeNode 11 72 11 [1,10,4,0,5,7,0,2,6,3] [] [] t122885 = true := by
  decide +kernel
def t122884 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(476,p 0x78e730d14830e1882),(953,p 0x78e730910830e1882)] [])
theorem t122884_ok : checkTreeNode 11 72 11 [1,0,4,0,5,7,0,2,6,3] [10] [] t122884 = true := by
  decide +kernel
def t122883 : CertTree := (.conflictDup 5 7 8 10)
theorem t122883_ok : checkTreeNode 11 72 11 [1,0,4,5,0,7,6,2,10,3] [] [] t122883 = true := by
  decide +kernel
def t122882 : CertTree := (.conflictDup 3 5 5 8)
theorem t122882_ok : checkTreeNode 11 72 11 [1,0,4,5,10,7,6,2,0,3] [] [] t122882 = true := by
  decide +kernel
def t122881 : CertTree := (.conflictDup 0 3 5 8)
theorem t122881_ok : checkTreeNode 11 72 11 [1,10,4,5,0,7,6,2,0,3] [] [] t122881 = true := by
  decide +kernel
def t122880 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t122880_ok : checkTreeNode 11 72 11 [1,0,4,5,0,7,6,2,0,3] [10] [] t122880 = true := by
  decide +kernel
def t122879 : CertTree := (.conflictDup 3 5 7 9)
theorem t122879_ok : checkTreeNode 11 72 11 [1,0,4,5,7,0,6,2,10,3] [] [] t122879 = true := by
  decide +kernel
def t122878 : CertTree := (.conflictDup 2 5 5 7)
theorem t122878_ok : checkTreeNode 11 72 11 [1,0,4,5,7,10,6,2,0,3] [] [] t122878 = true := by
  decide +kernel
def t122877 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t122877_ok : checkTreeNode 11 72 11 [1,10,4,5,7,0,6,2,0,3] [] [] t122877 = true := by
  decide +kernel
def t122876 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t122876_ok : checkTreeNode 11 72 11 [1,0,4,5,7,0,6,2,0,3] [10] [] t122876 = true := by
  decide +kernel
def t122875 : CertTree := (.branch false t159310 [(3,t159311),(6,t159312),(8,t159313)])
theorem t122875_ok : checkTreeNode 11 72 11 [1,5,4,0,8,7,0,2,0,3] [] [] t122875 = true := by
  dsimp only [t122875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159310_ok,t159311_ok,t159312_ok,t159313_ok]
  decide +kernel
def t122874 : CertTree := (.branch false t159306 [(3,t159307),(6,t159308),(8,t159309)])
theorem t122874_ok : checkTreeNode 11 72 11 [1,5,4,0,7,8,0,2,0,3] [] [] t122874 = true := by
  dsimp only [t122874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159306_ok,t159307_ok,t159308_ok,t159309_ok]
  decide +kernel
def t84226 : CertTree := (.dual 10000 [(833,p 0x44d10830e1882),(1667,p 0x3c910830e1882)] [])
theorem t84226_ok : checkTreeNode 11 72 10 [1,0,4,0,0,6,9,2,5,3] [] [] t84226 = true := by
  decide +kernel
def t84225 : CertTree := (.advance 7 10 t122899)
theorem t84225_ok : checkTreeNode 11 72 10 [1,0,4,0,9,6,0,2,5,3] [] [] t84225 = true := by
  dsimp only [t84225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122899_ok]
  decide +kernel
def t84224 : CertTree := (.advance 7 10 t122898)
theorem t84224_ok : checkTreeNode 11 72 10 [1,0,4,9,0,6,0,2,5,3] [] [] t84224 = true := by
  dsimp only [t84224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122898_ok]
  decide +kernel
def t84223 : CertTree := (.conflictDup 0 2 7 10)
theorem t84223_ok : checkTreeNode 11 72 10 [1,9,4,0,0,6,0,2,5,3] [] [] t84223 = true := by
  decide +kernel
def t84222 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t84222_ok : checkTreeNode 11 72 10 [1,0,4,0,0,6,0,2,5,3] [9] [] t84222 = true := by
  decide +kernel
def t84221 : CertTree := (.dual 4 [(1,p 0x88c628b14830e1882)] [])
theorem t84221_ok : checkTreeNode 11 72 10 [1,0,4,0,6,0,9,2,5,3] [] [] t84221 = true := by
  decide +kernel
def t84220 : CertTree := (.advance 7 10 t122897)
theorem t84220_ok : checkTreeNode 11 72 10 [1,0,4,0,6,9,0,2,5,3] [] [] t84220 = true := by
  dsimp only [t84220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122897_ok]
  decide +kernel
def t84219 : CertTree := (.advance 7 10 t122896)
theorem t84219_ok : checkTreeNode 11 72 10 [1,0,4,9,6,0,0,2,5,3] [] [] t84219 = true := by
  dsimp only [t84219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122896_ok]
  decide +kernel
def t84218 : CertTree := (.conflictDup 0 2 7 10)
theorem t84218_ok : checkTreeNode 11 72 10 [1,9,4,0,6,0,0,2,5,3] [] [] t84218 = true := by
  decide +kernel
def t84217 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t84217_ok : checkTreeNode 11 72 10 [1,0,4,0,6,0,0,2,5,3] [9] [] t84217 = true := by
  decide +kernel
def t84216 : CertTree := (.conflictDup 4 6 7 10)
theorem t84216_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,5,2,9,3] [] [] t84216 = true := by
  decide +kernel
def t84215 : CertTree := (.conflictDup 3 5 5 8)
theorem t84215_ok : checkTreeNode 11 72 10 [1,0,4,9,6,8,5,2,0,3] [] [] t84215 = true := by
  decide +kernel
def t84214 : CertTree := (.conflictDup 1 3 5 7)
theorem t84214_ok : checkTreeNode 11 72 10 [1,9,4,0,6,8,5,2,0,3] [] [] t84214 = true := by
  decide +kernel
def t84213 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t84213_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,5,2,0,3] [9] [] t84213 = true := by
  decide +kernel
def t84212 : CertTree := (.conflictDup 2 4 8 10)
theorem t84212_ok : checkTreeNode 11 72 10 [1,0,4,8,6,0,5,2,9,3] [] [] t84212 = true := by
  decide +kernel
def t84211 : CertTree := (.conflictDup 3 5 5 7)
theorem t84211_ok : checkTreeNode 11 72 10 [1,0,4,8,6,9,5,2,0,3] [] [] t84211 = true := by
  decide +kernel
def t84210 : CertTree := (.conflictDup 0 3 3 5)
theorem t84210_ok : checkTreeNode 11 72 10 [1,9,4,8,6,0,5,2,0,3] [] [] t84210 = true := by
  decide +kernel
def t84209 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84209_ok : checkTreeNode 11 72 10 [1,0,4,8,6,0,5,2,0,3] [9] [] t84209 = true := by
  decide +kernel
def t84208 : CertTree := (.branch false t122892 [(3,t122893),(5,t122894),(8,t122895)])
theorem t84208_ok : checkTreeNode 11 72 10 [1,8,4,0,6,0,5,2,0,3] [] [] t84208 = true := by
  dsimp only [t84208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122892_ok,t122893_ok,t122894_ok,t122895_ok]
  decide +kernel
def t84207 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t84207_ok : checkTreeNode 11 72 10 [1,0,4,6,0,8,5,2,9,3] [] [] t84207 = true := by
  decide +kernel
def t84206 : CertTree := (.conflictDup 3 5 5 8)
theorem t84206_ok : checkTreeNode 11 72 10 [1,0,4,6,9,8,5,2,0,3] [] [] t84206 = true := by
  decide +kernel
def t84205 : CertTree := (.conflictDup 1 3 5 7)
theorem t84205_ok : checkTreeNode 11 72 10 [1,9,4,6,0,8,5,2,0,3] [] [] t84205 = true := by
  decide +kernel
def t84204 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t84204_ok : checkTreeNode 11 72 10 [1,0,4,6,0,8,5,2,0,3] [9] [] t84204 = true := by
  decide +kernel
def t84203 : CertTree := (.conflictDup 3 5 7 10)
theorem t84203_ok : checkTreeNode 11 72 10 [1,0,4,6,8,0,5,2,9,3] [] [] t84203 = true := by
  decide +kernel
def t84202 : CertTree := (.conflictDup 3 5 5 7)
theorem t84202_ok : checkTreeNode 11 72 10 [1,0,4,6,8,9,5,2,0,3] [] [] t84202 = true := by
  decide +kernel
def t84201 : CertTree := (.conflictDup 0 3 3 5)
theorem t84201_ok : checkTreeNode 11 72 10 [1,9,4,6,8,0,5,2,0,3] [] [] t84201 = true := by
  decide +kernel
def t84200 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84200_ok : checkTreeNode 11 72 10 [1,0,4,6,8,0,5,2,0,3] [9] [] t84200 = true := by
  decide +kernel
def t84199 : CertTree := (.branch false t122888 [(1,t122889),(3,t122890),(6,t122891)])
theorem t84199_ok : checkTreeNode 11 72 10 [1,0,4,0,7,5,0,2,6,3] [] [] t84199 = true := by
  dsimp only [t84199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122888_ok,t122889_ok,t122890_ok,t122891_ok]
  decide +kernel
def t84198 : CertTree := (.conflictDup 0 3 7 9)
theorem t84198_ok : checkTreeNode 11 72 10 [1,6,4,0,8,5,0,2,9,3] [] [] t84198 = true := by
  decide +kernel
def t84197 : CertTree := (.conflictDup 0 3 6 8)
theorem t84197_ok : checkTreeNode 11 72 10 [1,6,4,0,8,5,9,2,0,3] [] [] t84197 = true := by
  decide +kernel
def t84196 : CertTree := (.conflictDup 2 4 4 6)
theorem t84196_ok : checkTreeNode 11 72 10 [1,6,4,9,8,5,0,2,0,3] [] [] t84196 = true := by
  decide +kernel
def t84195 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t84195_ok : checkTreeNode 11 72 10 [1,6,4,0,8,5,0,2,0,3] [9] [] t84195 = true := by
  decide +kernel
def t84194 : CertTree := (.branch false t122884 [(1,t122885),(3,t122886),(6,t122887)])
theorem t84194_ok : checkTreeNode 11 72 10 [1,0,4,0,5,7,0,2,6,3] [] [] t84194 = true := by
  dsimp only [t84194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122884_ok,t122885_ok,t122886_ok,t122887_ok]
  decide +kernel
def t84193 : CertTree := (.conflictDup 3 5 8 10)
theorem t84193_ok : checkTreeNode 11 72 10 [1,0,4,7,5,0,6,2,9,3] [] [] t84193 = true := by
  decide +kernel
def t84192 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t84192_ok : checkTreeNode 11 72 10 [1,0,4,7,5,9,6,2,0,3] [] [] t84192 = true := by
  decide +kernel
def t84191 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t84191_ok : checkTreeNode 11 72 10 [1,9,4,7,5,0,6,2,0,3] [] [] t84191 = true := by
  decide +kernel
def t84190 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84190_ok : checkTreeNode 11 72 10 [1,0,4,7,5,0,6,2,0,3] [9] [] t84190 = true := by
  decide +kernel
def t84189 : CertTree := (.conflictDup 0 3 7 9)
theorem t84189_ok : checkTreeNode 11 72 10 [1,6,4,0,5,8,0,2,9,3] [] [] t84189 = true := by
  decide +kernel
def t84188 : CertTree := (.conflictDup 0 3 6 8)
theorem t84188_ok : checkTreeNode 11 72 10 [1,6,4,0,5,8,9,2,0,3] [] [] t84188 = true := by
  decide +kernel
def t84187 : CertTree := (.conflictDup 2 4 4 6)
theorem t84187_ok : checkTreeNode 11 72 10 [1,6,4,9,5,8,0,2,0,3] [] [] t84187 = true := by
  decide +kernel
def t84186 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t84186_ok : checkTreeNode 11 72 10 [1,6,4,0,5,8,0,2,0,3] [9] [] t84186 = true := by
  decide +kernel
def t84185 : CertTree := (.branch false t122880 [(1,t122881),(4,t122882),(8,t122883)])
theorem t84185_ok : checkTreeNode 11 72 10 [1,0,4,5,0,7,6,2,0,3] [] [] t84185 = true := by
  dsimp only [t84185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122880_ok,t122881_ok,t122882_ok,t122883_ok]
  decide +kernel
def t84184 : CertTree := (.branch false t122876 [(1,t122877),(5,t122878),(8,t122879)])
theorem t84184_ok : checkTreeNode 11 72 10 [1,0,4,5,7,0,6,2,0,3] [] [] t84184 = true := by
  dsimp only [t84184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122876_ok,t122877_ok,t122878_ok,t122879_ok]
  decide +kernel
def t84183 : CertTree := (.advance 0 3 t122875)
theorem t84183_ok : checkTreeNode 11 72 10 [1,5,4,0,8,7,0,2,0,3] [] [] t84183 = true := by
  dsimp only [t84183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122875_ok]
  decide +kernel
def t84182 : CertTree := (.advance 0 3 t122874)
theorem t84182_ok : checkTreeNode 11 72 10 [1,5,4,0,7,8,0,2,0,3] [] [] t84182 = true := by
  dsimp only [t84182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122874_ok]
  decide +kernel
def t50194 : CertTree := (.branch false t84222 [(1,t84223),(3,t84224),(4,t84225),(6,t84226)])
theorem t50194_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,0,2,5,3] [] [] t50194 = true := by
  dsimp only [t50194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84222_ok,t84223_ok,t84224_ok,t84225_ok,t84226_ok]
  decide +kernel
def t50193 : CertTree := (.branch false t84217 [(1,t84218),(3,t84219),(5,t84220),(6,t84221)])
theorem t50193_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,0,2,5,3] [] [] t50193 = true := by
  dsimp only [t50193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84217_ok,t84218_ok,t84219_ok,t84220_ok,t84221_ok]
  decide +kernel
def t50192 : CertTree := (.conflictDup 5 7 8 10)
theorem t50192_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,5,2,8,3] [] [] t50192 = true := by
  decide +kernel
def t50191 : CertTree := (.dual 10001 [(1176,p 0x15292814938d1483122082),(589,p 0x15292812938b10830e1882)] [])
theorem t50191_ok : checkTreeNode 11 72 9 [1,0,4,0,8,6,5,2,0,3] [] [] t50191 = true := by
  decide +kernel
def t50190 : CertTree := (.dual 10002 [(1364,p 0x54a4a0524e252622314814a3122082),(151,p 0x2a4a5014a50e1882),(303,p 0x14a50e1882)] [])
theorem t50190_ok : checkTreeNode 11 72 9 [1,0,4,8,0,6,5,2,0,3] [] [] t50190 = true := by
  decide +kernel
def t50189 : CertTree := (.conflictDup 0 3 5 8)
theorem t50189_ok : checkTreeNode 11 72 9 [1,8,4,0,0,6,5,2,0,3] [] [] t50189 = true := by
  decide +kernel
def t50188 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t50188_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,5,2,0,3] [8] [] t50188 = true := by
  decide +kernel
def t50187 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t50187_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,5,2,8,3] [] [] t50187 = true := by
  decide +kernel
def t50186 : CertTree := (.branch false t84213 [(1,t84214),(3,t84215),(8,t84216)])
theorem t50186_ok : checkTreeNode 11 72 9 [1,0,4,0,6,8,5,2,0,3] [] [] t50186 = true := by
  dsimp only [t50186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84213_ok,t84214_ok,t84215_ok,t84216_ok]
  decide +kernel
def t50185 : CertTree := (.branch false t84209 [(1,t84210),(5,t84211),(8,t84212)])
theorem t50185_ok : checkTreeNode 11 72 9 [1,0,4,8,6,0,5,2,0,3] [] [] t50185 = true := by
  dsimp only [t50185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84209_ok,t84210_ok,t84211_ok,t84212_ok]
  decide +kernel
def t50184 : CertTree := (.advance 0 2 t84208)
theorem t50184_ok : checkTreeNode 11 72 9 [1,8,4,0,6,0,5,2,0,3] [] [] t50184 = true := by
  dsimp only [t50184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84208_ok]
  decide +kernel
def t50183 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t50183_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,5,2,0,3] [8] [] t50183 = true := by
  decide +kernel
def t50182 : CertTree := (.conflictDup 2 4 7 9)
theorem t50182_ok : checkTreeNode 11 72 9 [1,0,4,6,0,0,5,2,8,3] [] [] t50182 = true := by
  decide +kernel
def t50181 : CertTree := (.branch false t84204 [(1,t84205),(4,t84206),(8,t84207)])
theorem t50181_ok : checkTreeNode 11 72 9 [1,0,4,6,0,8,5,2,0,3] [] [] t50181 = true := by
  dsimp only [t50181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84204_ok,t84205_ok,t84206_ok,t84207_ok]
  decide +kernel
def t50180 : CertTree := (.branch false t84200 [(1,t84201),(5,t84202),(8,t84203)])
theorem t50180_ok : checkTreeNode 11 72 9 [1,0,4,6,8,0,5,2,0,3] [] [] t50180 = true := by
  dsimp only [t50180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84200_ok,t84201_ok,t84202_ok,t84203_ok]
  decide +kernel
def t50179 : CertTree := (.dual 10002 [(1667,p 0x1529281493913452902946),(3333,p 0x1a294a)] [])
theorem t50179_ok : checkTreeNode 11 72 9 [1,8,4,6,0,0,5,2,0,3] [] [] t50179 = true := by
  decide +kernel
def t50178 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t50178_ok : checkTreeNode 11 72 9 [1,0,4,6,0,0,5,2,0,3] [8] [] t50178 = true := by
  decide +kernel
def t50177 : CertTree := (.advance 8 10 t84199)
theorem t50177_ok : checkTreeNode 11 72 9 [1,0,4,0,7,5,0,2,6,3] [] [] t50177 = true := by
  dsimp only [t50177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84199_ok]
  decide +kernel
def t50176 : CertTree := (.conflictDup 6 8 8 10)
theorem t50176_ok : checkTreeNode 11 72 9 [1,0,4,0,6,5,8,2,7,3] [] [] t50176 = true := by
  decide +kernel
def t50175 : CertTree := (.conflictDup 2 4 7 10)
theorem t50175_ok : checkTreeNode 11 72 9 [1,0,4,8,6,5,0,2,7,3] [] [] t50175 = true := by
  decide +kernel
def t50174 : CertTree := (.conflictDup 1 3 7 10)
theorem t50174_ok : checkTreeNode 11 72 9 [1,8,4,0,6,5,0,2,7,3] [] [] t50174 = true := by
  decide +kernel
def t50173 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t50173_ok : checkTreeNode 11 72 9 [1,0,4,0,6,5,0,2,7,3] [8] [] t50173 = true := by
  decide +kernel
def t50172 : CertTree := (.conflictDup 2 4 7 9)
theorem t50172_ok : checkTreeNode 11 72 9 [1,0,4,6,0,5,7,2,8,3] [] [] t50172 = true := by
  decide +kernel
def t50171 : CertTree := (.conflictDup 3 5 5 8)
theorem t50171_ok : checkTreeNode 11 72 9 [1,0,4,6,8,5,7,2,0,3] [] [] t50171 = true := by
  decide +kernel
def t50170 : CertTree := (.conflictDup 0 2 6 8)
theorem t50170_ok : checkTreeNode 11 72 9 [1,8,4,6,0,5,7,2,0,3] [] [] t50170 = true := by
  decide +kernel
def t50169 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t50169_ok : checkTreeNode 11 72 9 [1,0,4,6,0,5,7,2,0,3] [8] [] t50169 = true := by
  decide +kernel
def t50168 : CertTree := (.conflictDup 3 5 7 10)
theorem t50168_ok : checkTreeNode 11 72 9 [1,0,4,6,7,5,0,2,8,3] [] [] t50168 = true := by
  decide +kernel
def t50167 : CertTree := (.conflictDup 2 4 6 8)
theorem t50167_ok : checkTreeNode 11 72 9 [1,0,4,6,7,5,8,2,0,3] [] [] t50167 = true := by
  decide +kernel
def t50166 : CertTree := (.conflictDup 1 3 4 6)
theorem t50166_ok : checkTreeNode 11 72 9 [1,8,4,6,7,5,0,2,0,3] [] [] t50166 = true := by
  decide +kernel
def t50165 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50165_ok : checkTreeNode 11 72 9 [1,0,4,6,7,5,0,2,0,3] [8] [] t50165 = true := by
  decide +kernel
def t50164 : CertTree := (.conflictDup 0 3 8 10)
theorem t50164_ok : checkTreeNode 11 72 9 [1,6,4,0,0,5,0,2,8,3] [] [] t50164 = true := by
  decide +kernel
def t50163 : CertTree := (.conflictDup 1 3 6 8)
theorem t50163_ok : checkTreeNode 11 72 9 [1,6,4,0,0,5,8,2,0,3] [] [] t50163 = true := by
  decide +kernel
def t50162 : CertTree := (.branch false t84195 [(3,t84196),(6,t84197),(8,t84198)])
theorem t50162_ok : checkTreeNode 11 72 9 [1,6,4,0,8,5,0,2,0,3] [] [] t50162 = true := by
  dsimp only [t50162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84195_ok,t84196_ok,t84197_ok,t84198_ok]
  decide +kernel
def t50161 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t50161_ok : checkTreeNode 11 72 9 [1,6,4,8,0,5,0,2,0,3] [] [] t50161 = true := by
  decide +kernel
def t50160 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t50160_ok : checkTreeNode 11 72 9 [1,6,4,0,0,5,0,2,0,3] [8] [] t50160 = true := by
  decide +kernel
def t50159 : CertTree := (.advance 8 10 t84194)
theorem t50159_ok : checkTreeNode 11 72 9 [1,0,4,0,5,7,0,2,6,3] [] [] t50159 = true := by
  dsimp only [t50159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84194_ok]
  decide +kernel
def t50158 : CertTree := (.branch false t84190 [(1,t84191),(5,t84192),(8,t84193)])
theorem t50158_ok : checkTreeNode 11 72 9 [1,0,4,7,5,0,6,2,0,3] [] [] t50158 = true := by
  dsimp only [t50158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84190_ok,t84191_ok,t84192_ok,t84193_ok]
  decide +kernel
def t50157 : CertTree := (.conflictDup 6 8 8 10)
theorem t50157_ok : checkTreeNode 11 72 9 [1,0,4,0,5,6,8,2,7,3] [] [] t50157 = true := by
  decide +kernel
def t50156 : CertTree := (.conflictDup 2 4 7 10)
theorem t50156_ok : checkTreeNode 11 72 9 [1,0,4,8,5,6,0,2,7,3] [] [] t50156 = true := by
  decide +kernel
def t50155 : CertTree := (.conflictDup 1 3 7 10)
theorem t50155_ok : checkTreeNode 11 72 9 [1,8,4,0,5,6,0,2,7,3] [] [] t50155 = true := by
  decide +kernel
def t50154 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t50154_ok : checkTreeNode 11 72 9 [1,0,4,0,5,6,0,2,7,3] [8] [] t50154 = true := by
  decide +kernel
def t50153 : CertTree := (.conflictDup 3 5 8 10)
theorem t50153_ok : checkTreeNode 11 72 9 [1,0,4,6,5,0,7,2,8,3] [] [] t50153 = true := by
  decide +kernel
def t50152 : CertTree := (.conflictDup 2 5 5 7)
theorem t50152_ok : checkTreeNode 11 72 9 [1,0,4,6,5,8,7,2,0,3] [] [] t50152 = true := by
  decide +kernel
def t50151 : CertTree := (.conflictDup 0 2 6 8)
theorem t50151_ok : checkTreeNode 11 72 9 [1,8,4,6,5,0,7,2,0,3] [] [] t50151 = true := by
  decide +kernel
def t50150 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t50150_ok : checkTreeNode 11 72 9 [1,0,4,6,5,0,7,2,0,3] [8] [] t50150 = true := by
  decide +kernel
def t50149 : CertTree := (.conflictDup 3 5 8 10)
theorem t50149_ok : checkTreeNode 11 72 9 [1,0,4,6,5,7,0,2,8,3] [] [] t50149 = true := by
  decide +kernel
def t50148 : CertTree := (.conflictDup 2 4 6 8)
theorem t50148_ok : checkTreeNode 11 72 9 [1,0,4,6,5,7,8,2,0,3] [] [] t50148 = true := by
  decide +kernel
def t50147 : CertTree := (.conflictDup 1 3 4 6)
theorem t50147_ok : checkTreeNode 11 72 9 [1,8,4,6,5,7,0,2,0,3] [] [] t50147 = true := by
  decide +kernel
def t50146 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50146_ok : checkTreeNode 11 72 9 [1,0,4,6,5,7,0,2,0,3] [8] [] t50146 = true := by
  decide +kernel
def t50145 : CertTree := (.conflictDup 0 3 8 10)
theorem t50145_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,0,2,8,3] [] [] t50145 = true := by
  decide +kernel
def t50144 : CertTree := (.conflictDup 1 3 6 8)
theorem t50144_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,8,2,0,3] [] [] t50144 = true := by
  decide +kernel
def t50143 : CertTree := (.branch false t84186 [(3,t84187),(6,t84188),(8,t84189)])
theorem t50143_ok : checkTreeNode 11 72 9 [1,6,4,0,5,8,0,2,0,3] [] [] t50143 = true := by
  dsimp only [t50143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84186_ok,t84187_ok,t84188_ok,t84189_ok]
  decide +kernel
def t50142 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t50142_ok : checkTreeNode 11 72 9 [1,6,4,8,5,0,0,2,0,3] [] [] t50142 = true := by
  decide +kernel
def t50141 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t50141_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,0,2,0,3] [8] [] t50141 = true := by
  decide +kernel
def t50140 : CertTree := (.advance 2 4 t84185)
theorem t50140_ok : checkTreeNode 11 72 9 [1,0,4,5,0,7,6,2,0,3] [] [] t50140 = true := by
  dsimp only [t50140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84185_ok]
  decide +kernel
def t50139 : CertTree := (.advance 2 4 t84184)
theorem t50139_ok : checkTreeNode 11 72 9 [1,0,4,5,7,0,6,2,0,3] [] [] t50139 = true := by
  dsimp only [t50139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84184_ok]
  decide +kernel
def t50138 : CertTree := (.conflictDup 4 6 7 10)
theorem t50138_ok : checkTreeNode 11 72 9 [1,0,4,5,7,6,0,2,8,3] [] [] t50138 = true := by
  decide +kernel
def t50137 : CertTree := (.conflictDup 2 5 5 8)
theorem t50137_ok : checkTreeNode 11 72 9 [1,0,4,5,7,6,8,2,0,3] [] [] t50137 = true := by
  decide +kernel
def t50136 : CertTree := (.conflictDup 0 3 4 6)
theorem t50136_ok : checkTreeNode 11 72 9 [1,8,4,5,7,6,0,2,0,3] [] [] t50136 = true := by
  decide +kernel
def t50135 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50135_ok : checkTreeNode 11 72 9 [1,0,4,5,7,6,0,2,0,3] [8] [] t50135 = true := by
  decide +kernel
def t50134 : CertTree := (.conflictDup 3 5 8 10)
theorem t50134_ok : checkTreeNode 11 72 9 [1,0,4,5,6,7,0,2,8,3] [] [] t50134 = true := by
  decide +kernel
def t50133 : CertTree := (.conflictDup 2 5 5 7)
theorem t50133_ok : checkTreeNode 11 72 9 [1,0,4,5,6,7,8,2,0,3] [] [] t50133 = true := by
  decide +kernel
def t50132 : CertTree := (.conflictDup 0 3 4 6)
theorem t50132_ok : checkTreeNode 11 72 9 [1,8,4,5,6,7,0,2,0,3] [] [] t50132 = true := by
  decide +kernel
def t50131 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50131_ok : checkTreeNode 11 72 9 [1,0,4,5,6,7,0,2,0,3] [8] [] t50131 = true := by
  decide +kernel
def t50130 : CertTree := (.conflictDup 0 3 7 9)
theorem t50130_ok : checkTreeNode 11 72 9 [1,5,4,0,0,7,0,2,8,3] [] [] t50130 = true := by
  decide +kernel
def t50129 : CertTree := (.conflictDup 0 3 6 8)
theorem t50129_ok : checkTreeNode 11 72 9 [1,5,4,0,0,7,8,2,0,3] [] [] t50129 = true := by
  decide +kernel
def t50128 : CertTree := (.advance 1 3 t84183)
theorem t50128_ok : checkTreeNode 11 72 9 [1,5,4,0,8,7,0,2,0,3] [] [] t50128 = true := by
  dsimp only [t50128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84183_ok]
  decide +kernel
def t50127 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t50127_ok : checkTreeNode 11 72 9 [1,5,4,8,0,7,0,2,0,3] [] [] t50127 = true := by
  decide +kernel
def t50126 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t50126_ok : checkTreeNode 11 72 9 [1,5,4,0,0,7,0,2,0,3] [8] [] t50126 = true := by
  decide +kernel
def t50125 : CertTree := (.conflictDup 0 3 7 9)
theorem t50125_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,0,2,8,3] [] [] t50125 = true := by
  decide +kernel
def t50124 : CertTree := (.conflictDup 0 3 6 8)
theorem t50124_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,8,2,0,3] [] [] t50124 = true := by
  decide +kernel
def t50123 : CertTree := (.advance 1 3 t84182)
theorem t50123_ok : checkTreeNode 11 72 9 [1,5,4,0,7,8,0,2,0,3] [] [] t50123 = true := by
  dsimp only [t50123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84182_ok]
  decide +kernel
def t50122 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t50122_ok : checkTreeNode 11 72 9 [1,5,4,8,7,0,0,2,0,3] [] [] t50122 = true := by
  decide +kernel
def t50121 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t50121_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,0,2,0,3] [8] [] t50121 = true := by
  decide +kernel
def t25672 : CertTree := (.advance 8 10 t50194)
theorem t25672_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,0,2,5,3] [] [] t25672 = true := by
  dsimp only [t25672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50194_ok]
  decide +kernel
def t25671 : CertTree := (.advance 8 10 t50193)
theorem t25671_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,0,2,5,3] [] [] t25671 = true := by
  dsimp only [t25671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50193_ok]
  decide +kernel
def t25670 : CertTree := (.branch false t50188 [(1,t50189),(3,t50190),(4,t50191),(8,t50192)])
theorem t25670_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,5,2,0,3] [] [] t25670 = true := by
  dsimp only [t25670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50188_ok,t50189_ok,t50190_ok,t50191_ok,t50192_ok]
  decide +kernel
def t25669 : CertTree := (.branch false t50183 [(1,t50184),(3,t50185),(5,t50186),(8,t50187)])
theorem t25669_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,5,2,0,3] [] [] t25669 = true := by
  dsimp only [t25669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50183_ok,t50184_ok,t50185_ok,t50186_ok,t50187_ok]
  decide +kernel
def t25668 : CertTree := (.branch false t50178 [(1,t50179),(4,t50180),(5,t50181),(8,t50182)])
theorem t25668_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,5,2,0,3] [] [] t25668 = true := by
  dsimp only [t25668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50178_ok,t50179_ok,t50180_ok,t50181_ok,t50182_ok]
  decide +kernel
def t25667 : CertTree := (.conflictDup 6 8 8 10)
theorem t25667_ok : checkTreeNode 11 72 8 [1,0,4,0,0,5,7,2,6,3] [] [] t25667 = true := by
  decide +kernel
def t25666 : CertTree := (.advance 7 9 t50177)
theorem t25666_ok : checkTreeNode 11 72 8 [1,0,4,0,7,5,0,2,6,3] [] [] t25666 = true := by
  dsimp only [t25666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50177_ok]
  decide +kernel
def t25665 : CertTree := (.conflictDup 2 4 7 10)
theorem t25665_ok : checkTreeNode 11 72 8 [1,0,4,7,0,5,0,2,6,3] [] [] t25665 = true := by
  decide +kernel
def t25664 : CertTree := (.conflictDup 1 3 7 10)
theorem t25664_ok : checkTreeNode 11 72 8 [1,7,4,0,0,5,0,2,6,3] [] [] t25664 = true := by
  decide +kernel
def t25663 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t25663_ok : checkTreeNode 11 72 8 [1,0,4,0,0,5,0,2,6,3] [7] [] t25663 = true := by
  decide +kernel
def t25662 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t25662_ok : checkTreeNode 11 72 8 [1,0,4,0,0,5,6,2,7,3] [] [] t25662 = true := by
  decide +kernel
def t25661 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t25661_ok : checkTreeNode 11 72 8 [1,0,4,0,7,5,6,2,0,3] [] [] t25661 = true := by
  decide +kernel
def t25660 : CertTree := (.conflictDup 2 4 5 7)
theorem t25660_ok : checkTreeNode 11 72 8 [1,0,4,7,0,5,6,2,0,3] [] [] t25660 = true := by
  decide +kernel
def t25659 : CertTree := (.conflictDup 0 2 6 8)
theorem t25659_ok : checkTreeNode 11 72 8 [1,7,4,0,0,5,6,2,0,3] [] [] t25659 = true := by
  decide +kernel
def t25658 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t25658_ok : checkTreeNode 11 72 8 [1,0,4,0,0,5,6,2,0,3] [7] [] t25658 = true := by
  decide +kernel
def t25657 : CertTree := (.branch false t50173 [(1,t50174),(3,t50175),(6,t50176)])
theorem t25657_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,0,2,7,3] [] [] t25657 = true := by
  dsimp only [t25657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50173_ok,t50174_ok,t50175_ok,t50176_ok]
  decide +kernel
def t25656 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t25656_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,7,2,0,3] [] [] t25656 = true := by
  decide +kernel
def t25655 : CertTree := (.conflictDup 2 4 4 6)
theorem t25655_ok : checkTreeNode 11 72 8 [1,0,4,7,6,5,0,2,0,3] [] [] t25655 = true := by
  decide +kernel
def t25654 : CertTree := (.conflictDup 1 3 4 6)
theorem t25654_ok : checkTreeNode 11 72 8 [1,7,4,0,6,5,0,2,0,3] [] [] t25654 = true := by
  decide +kernel
def t25653 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25653_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,0,2,0,3] [7] [] t25653 = true := by
  decide +kernel
def t25652 : CertTree := (.conflictDup 2 4 8 10)
theorem t25652_ok : checkTreeNode 11 72 8 [1,0,4,6,0,5,0,2,7,3] [] [] t25652 = true := by
  decide +kernel
def t25651 : CertTree := (.branch false t50169 [(1,t50170),(4,t50171),(8,t50172)])
theorem t25651_ok : checkTreeNode 11 72 8 [1,0,4,6,0,5,7,2,0,3] [] [] t25651 = true := by
  dsimp only [t25651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50169_ok,t50170_ok,t50171_ok,t50172_ok]
  decide +kernel
def t25650 : CertTree := (.branch false t50165 [(1,t50166),(6,t50167),(8,t50168)])
theorem t25650_ok : checkTreeNode 11 72 8 [1,0,4,6,7,5,0,2,0,3] [] [] t25650 = true := by
  dsimp only [t25650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50165_ok,t50166_ok,t50167_ok,t50168_ok]
  decide +kernel
def t25649 : CertTree := (.dual 5 [(1,p 0x1529282641cc3462902946)] [])
theorem t25649_ok : checkTreeNode 11 72 8 [1,7,4,6,0,5,0,2,0,3] [] [] t25649 = true := by
  decide +kernel
def t25648 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t25648_ok : checkTreeNode 11 72 8 [1,0,4,6,0,5,0,2,0,3] [7] [] t25648 = true := by
  decide +kernel
def t25647 : CertTree := (.branch false t50160 [(3,t50161),(4,t50162),(6,t50163),(8,t50164)])
theorem t25647_ok : checkTreeNode 11 72 8 [1,6,4,0,0,5,0,2,0,3] [] [] t25647 = true := by
  dsimp only [t25647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50160_ok,t50161_ok,t50162_ok,t50163_ok,t50164_ok]
  decide +kernel
def t25646 : CertTree := (.conflictDup 6 8 8 10)
theorem t25646_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,7,2,6,3] [] [] t25646 = true := by
  decide +kernel
def t25645 : CertTree := (.advance 7 9 t50159)
theorem t25645_ok : checkTreeNode 11 72 8 [1,0,4,0,5,7,0,2,6,3] [] [] t25645 = true := by
  dsimp only [t25645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50159_ok]
  decide +kernel
def t25644 : CertTree := (.conflictDup 2 4 7 10)
theorem t25644_ok : checkTreeNode 11 72 8 [1,0,4,7,5,0,0,2,6,3] [] [] t25644 = true := by
  decide +kernel
def t25643 : CertTree := (.conflictDup 1 3 7 10)
theorem t25643_ok : checkTreeNode 11 72 8 [1,7,4,0,5,0,0,2,6,3] [] [] t25643 = true := by
  decide +kernel
def t25642 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t25642_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,0,2,6,3] [7] [] t25642 = true := by
  decide +kernel
def t25641 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t25641_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,6,2,7,3] [] [] t25641 = true := by
  decide +kernel
def t25640 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t25640_ok : checkTreeNode 11 72 8 [1,0,4,0,5,7,6,2,0,3] [] [] t25640 = true := by
  decide +kernel
def t25639 : CertTree := (.advance 6 8 t50158)
theorem t25639_ok : checkTreeNode 11 72 8 [1,0,4,7,5,0,6,2,0,3] [] [] t25639 = true := by
  dsimp only [t25639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50158_ok]
  decide +kernel
def t25638 : CertTree := (.conflictDup 0 2 6 8)
theorem t25638_ok : checkTreeNode 11 72 8 [1,7,4,0,5,0,6,2,0,3] [] [] t25638 = true := by
  decide +kernel
def t25637 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t25637_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,6,2,0,3] [7] [] t25637 = true := by
  decide +kernel
def t25636 : CertTree := (.branch false t50154 [(1,t50155),(3,t50156),(6,t50157)])
theorem t25636_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,0,2,7,3] [] [] t25636 = true := by
  dsimp only [t25636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50154_ok,t50155_ok,t50156_ok,t50157_ok]
  decide +kernel
def t25635 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t25635_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,7,2,0,3] [] [] t25635 = true := by
  decide +kernel
def t25634 : CertTree := (.conflictDup 2 4 4 6)
theorem t25634_ok : checkTreeNode 11 72 8 [1,0,4,7,5,6,0,2,0,3] [] [] t25634 = true := by
  decide +kernel
def t25633 : CertTree := (.conflictDup 1 3 4 6)
theorem t25633_ok : checkTreeNode 11 72 8 [1,7,4,0,5,6,0,2,0,3] [] [] t25633 = true := by
  decide +kernel
def t25632 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25632_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,0,2,0,3] [7] [] t25632 = true := by
  decide +kernel
def t25631 : CertTree := (.conflictDup 2 4 8 10)
theorem t25631_ok : checkTreeNode 11 72 8 [1,0,4,6,5,0,0,2,7,3] [] [] t25631 = true := by
  decide +kernel
def t25630 : CertTree := (.branch false t50150 [(1,t50151),(5,t50152),(8,t50153)])
theorem t25630_ok : checkTreeNode 11 72 8 [1,0,4,6,5,0,7,2,0,3] [] [] t25630 = true := by
  dsimp only [t25630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50150_ok,t50151_ok,t50152_ok,t50153_ok]
  decide +kernel
def t25629 : CertTree := (.branch false t50146 [(1,t50147),(6,t50148),(8,t50149)])
theorem t25629_ok : checkTreeNode 11 72 8 [1,0,4,6,5,7,0,2,0,3] [] [] t25629 = true := by
  dsimp only [t25629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50146_ok,t50147_ok,t50148_ok,t50149_ok]
  decide +kernel
def t25628 : CertTree := (.conflictDup 1 3 3 5)
theorem t25628_ok : checkTreeNode 11 72 8 [1,7,4,6,5,0,0,2,0,3] [] [] t25628 = true := by
  decide +kernel
def t25627 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t25627_ok : checkTreeNode 11 72 8 [1,0,4,6,5,0,0,2,0,3] [7] [] t25627 = true := by
  decide +kernel
def t25626 : CertTree := (.branch false t50141 [(3,t50142),(5,t50143),(6,t50144),(8,t50145)])
theorem t25626_ok : checkTreeNode 11 72 8 [1,6,4,0,5,0,0,2,0,3] [] [] t25626 = true := by
  dsimp only [t25626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50141_ok,t50142_ok,t50143_ok,t50144_ok,t50145_ok]
  decide +kernel
def t25625 : CertTree := (.conflictDup 2 4 7 9)
theorem t25625_ok : checkTreeNode 11 72 8 [1,0,4,5,0,0,6,2,7,3] [] [] t25625 = true := by
  decide +kernel
def t25624 : CertTree := (.advance 6 8 t50140)
theorem t25624_ok : checkTreeNode 11 72 8 [1,0,4,5,0,7,6,2,0,3] [] [] t25624 = true := by
  dsimp only [t25624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50140_ok]
  decide +kernel
def t25623 : CertTree := (.advance 6 8 t50139)
theorem t25623_ok : checkTreeNode 11 72 8 [1,0,4,5,7,0,6,2,0,3] [] [] t25623 = true := by
  dsimp only [t25623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50139_ok]
  decide +kernel
def t25622 : CertTree := (.conflictDup 0 2 6 8)
theorem t25622_ok : checkTreeNode 11 72 8 [1,7,4,5,0,0,6,2,0,3] [] [] t25622 = true := by
  decide +kernel
def t25621 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t25621_ok : checkTreeNode 11 72 8 [1,0,4,5,0,0,6,2,0,3] [7] [] t25621 = true := by
  decide +kernel
def t25620 : CertTree := (.conflictDup 2 4 7 9)
theorem t25620_ok : checkTreeNode 11 72 8 [1,0,4,5,0,6,0,2,7,3] [] [] t25620 = true := by
  decide +kernel
def t25619 : CertTree := (.conflictDup 2 4 6 8)
theorem t25619_ok : checkTreeNode 11 72 8 [1,0,4,5,0,6,7,2,0,3] [] [] t25619 = true := by
  decide +kernel
def t25618 : CertTree := (.branch false t50135 [(1,t50136),(6,t50137),(8,t50138)])
theorem t25618_ok : checkTreeNode 11 72 8 [1,0,4,5,7,6,0,2,0,3] [] [] t25618 = true := by
  dsimp only [t25618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50135_ok,t50136_ok,t50137_ok,t50138_ok]
  decide +kernel
def t25617 : CertTree := (.dual 5 [(1,p 0x1529282641cc3462902946)] [])
theorem t25617_ok : checkTreeNode 11 72 8 [1,7,4,5,0,6,0,2,0,3] [] [] t25617 = true := by
  decide +kernel
def t25616 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t25616_ok : checkTreeNode 11 72 8 [1,0,4,5,0,6,0,2,0,3] [7] [] t25616 = true := by
  decide +kernel
def t25615 : CertTree := (.conflictDup 2 4 7 9)
theorem t25615_ok : checkTreeNode 11 72 8 [1,0,4,5,6,0,0,2,7,3] [] [] t25615 = true := by
  decide +kernel
def t25614 : CertTree := (.conflictDup 2 4 6 8)
theorem t25614_ok : checkTreeNode 11 72 8 [1,0,4,5,6,0,7,2,0,3] [] [] t25614 = true := by
  decide +kernel
def t25613 : CertTree := (.branch false t50131 [(1,t50132),(6,t50133),(8,t50134)])
theorem t25613_ok : checkTreeNode 11 72 8 [1,0,4,5,6,7,0,2,0,3] [] [] t25613 = true := by
  dsimp only [t25613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50131_ok,t50132_ok,t50133_ok,t50134_ok]
  decide +kernel
def t25612 : CertTree := (.conflictDup 1 3 3 5)
theorem t25612_ok : checkTreeNode 11 72 8 [1,7,4,5,6,0,0,2,0,3] [] [] t25612 = true := by
  decide +kernel
def t25611 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t25611_ok : checkTreeNode 11 72 8 [1,0,4,5,6,0,0,2,0,3] [7] [] t25611 = true := by
  decide +kernel
def t25610 : CertTree := (.conflictDup 0 3 8 10)
theorem t25610_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,0,2,7,3] [] [] t25610 = true := by
  decide +kernel
def t25609 : CertTree := (.conflictDup 1 3 6 8)
theorem t25609_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,7,2,0,3] [] [] t25609 = true := by
  decide +kernel
def t25608 : CertTree := (.branch false t50126 [(3,t50127),(4,t50128),(6,t50129),(8,t50130)])
theorem t25608_ok : checkTreeNode 11 72 8 [1,5,4,0,0,7,0,2,0,3] [] [] t25608 = true := by
  dsimp only [t25608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50126_ok,t50127_ok,t50128_ok,t50129_ok,t50130_ok]
  decide +kernel
def t25607 : CertTree := (.branch false t50121 [(3,t50122),(5,t50123),(6,t50124),(8,t50125)])
theorem t25607_ok : checkTreeNode 11 72 8 [1,5,4,0,7,0,0,2,0,3] [] [] t25607 = true := by
  dsimp only [t25607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50121_ok,t50122_ok,t50123_ok,t50124_ok,t50125_ok]
  decide +kernel
def t25606 : CertTree := (.dual 5 [(1,p 0x2a52504d13462902946)] [])
theorem t25606_ok : checkTreeNode 11 72 8 [1,5,4,7,0,0,0,2,0,3] [] [] t25606 = true := by
  decide +kernel
def t25605 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t25605_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,0,2,0,3] [7] [] t25605 = true := by
  decide +kernel
def t10410 : CertTree := (.conflictDup 6 8 8 10)
theorem t10410_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,6,2,5,3] [] [] t10410 = true := by
  decide +kernel
def t10409 : CertTree := (.advance 7 9 t25672)
theorem t10409_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,0,2,5,3] [] [] t10409 = true := by
  dsimp only [t10409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25672_ok]
  decide +kernel
def t10408 : CertTree := (.advance 7 9 t25671)
theorem t10408_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,0,2,5,3] [] [] t10408 = true := by
  dsimp only [t10408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25671_ok]
  decide +kernel
def t10407 : CertTree := (.conflictDup 2 4 7 10)
theorem t10407_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,0,2,5,3] [] [] t10407 = true := by
  decide +kernel
def t10406 : CertTree := (.conflictDup 1 3 7 10)
theorem t10406_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,0,2,5,3] [] [] t10406 = true := by
  decide +kernel
def t10405 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t10405_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,0,2,5,3] [6] [] t10405 = true := by
  decide +kernel
def t10404 : CertTree := (.dual 10000 [(833,p 0x113cb14830e1882),(834,p 0xf34b10830e1882),(833,p 0xf2cb10830a1082),(833,p 0x3cb14840a1082)] [])
theorem t10404_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,5,2,6,3] [] [] t10404 = true := by
  decide +kernel
def t10403 : CertTree := (.advance 6 8 t25670)
theorem t10403_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,5,2,0,3] [] [] t10403 = true := by
  dsimp only [t10403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25670_ok]
  decide +kernel
def t10402 : CertTree := (.advance 6 8 t25669)
theorem t10402_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,5,2,0,3] [] [] t10402 = true := by
  dsimp only [t10402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25669_ok]
  decide +kernel
def t10401 : CertTree := (.advance 6 8 t25668)
theorem t10401_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,5,2,0,3] [] [] t10401 = true := by
  dsimp only [t10401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25668_ok]
  decide +kernel
def t10400 : CertTree := (.conflictDup 0 2 6 8)
theorem t10400_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,5,2,0,3] [] [] t10400 = true := by
  decide +kernel
def t10399 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t10399_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,5,2,0,3] [6] [] t10399 = true := by
  decide +kernel
def t10398 : CertTree := (.branch false t25663 [(1,t25664),(3,t25665),(4,t25666),(6,t25667)])
theorem t10398_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,0,2,6,3] [] [] t10398 = true := by
  dsimp only [t10398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25663_ok,t25664_ok,t25665_ok,t25666_ok,t25667_ok]
  decide +kernel
def t10397 : CertTree := (.branch false t25658 [(1,t25659),(3,t25660),(4,t25661),(8,t25662)])
theorem t10397_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,6,2,0,3] [] [] t10397 = true := by
  dsimp only [t10397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25658_ok,t25659_ok,t25660_ok,t25661_ok,t25662_ok]
  decide +kernel
def t10396 : CertTree := (.branch false t25653 [(1,t25654),(3,t25655),(6,t25656),(8,t25657)])
theorem t10396_ok : checkTreeNode 11 72 7 [1,0,4,0,6,5,0,2,0,3] [] [] t10396 = true := by
  dsimp only [t10396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25653_ok,t25654_ok,t25655_ok,t25656_ok,t25657_ok]
  decide +kernel
def t10395 : CertTree := (.branch false t25648 [(1,t25649),(4,t25650),(6,t25651),(8,t25652)])
theorem t10395_ok : checkTreeNode 11 72 7 [1,0,4,6,0,5,0,2,0,3] [] [] t10395 = true := by
  dsimp only [t10395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25648_ok,t25649_ok,t25650_ok,t25651_ok,t25652_ok]
  decide +kernel
def t10394 : CertTree := (.advance 0 2 t25647)
theorem t10394_ok : checkTreeNode 11 72 7 [1,6,4,0,0,5,0,2,0,3] [] [] t10394 = true := by
  dsimp only [t10394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25647_ok]
  decide +kernel
def t10393 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t10393_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,0,2,0,3] [6] [] t10393 = true := by
  decide +kernel
def t10392 : CertTree := (.branch false t25642 [(1,t25643),(3,t25644),(5,t25645),(6,t25646)])
theorem t10392_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,0,2,6,3] [] [] t10392 = true := by
  dsimp only [t10392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25642_ok,t25643_ok,t25644_ok,t25645_ok,t25646_ok]
  decide +kernel
def t10391 : CertTree := (.branch false t25637 [(1,t25638),(3,t25639),(5,t25640),(8,t25641)])
theorem t10391_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,6,2,0,3] [] [] t10391 = true := by
  dsimp only [t10391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25637_ok,t25638_ok,t25639_ok,t25640_ok,t25641_ok]
  decide +kernel
def t10390 : CertTree := (.branch false t25632 [(1,t25633),(3,t25634),(6,t25635),(8,t25636)])
theorem t10390_ok : checkTreeNode 11 72 7 [1,0,4,0,5,6,0,2,0,3] [] [] t10390 = true := by
  dsimp only [t10390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25632_ok,t25633_ok,t25634_ok,t25635_ok,t25636_ok]
  decide +kernel
def t10389 : CertTree := (.branch false t25627 [(1,t25628),(5,t25629),(6,t25630),(8,t25631)])
theorem t10389_ok : checkTreeNode 11 72 7 [1,0,4,6,5,0,0,2,0,3] [] [] t10389 = true := by
  dsimp only [t10389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25627_ok,t25628_ok,t25629_ok,t25630_ok,t25631_ok]
  decide +kernel
def t10388 : CertTree := (.advance 0 2 t25626)
theorem t10388_ok : checkTreeNode 11 72 7 [1,6,4,0,5,0,0,2,0,3] [] [] t10388 = true := by
  dsimp only [t10388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25626_ok]
  decide +kernel
def t10387 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t10387_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,0,2,0,3] [6] [] t10387 = true := by
  decide +kernel
def t10386 : CertTree := (.conflictDup 2 4 8 10)
theorem t10386_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,0,2,6,3] [] [] t10386 = true := by
  decide +kernel
def t10385 : CertTree := (.branch false t25621 [(1,t25622),(4,t25623),(5,t25624),(8,t25625)])
theorem t10385_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,6,2,0,3] [] [] t10385 = true := by
  dsimp only [t10385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25621_ok,t25622_ok,t25623_ok,t25624_ok,t25625_ok]
  decide +kernel
def t10384 : CertTree := (.branch false t25616 [(1,t25617),(4,t25618),(6,t25619),(8,t25620)])
theorem t10384_ok : checkTreeNode 11 72 7 [1,0,4,5,0,6,0,2,0,3] [] [] t10384 = true := by
  dsimp only [t10384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25616_ok,t25617_ok,t25618_ok,t25619_ok,t25620_ok]
  decide +kernel
def t10383 : CertTree := (.branch false t25611 [(1,t25612),(5,t25613),(6,t25614),(8,t25615)])
theorem t10383_ok : checkTreeNode 11 72 7 [1,0,4,5,6,0,0,2,0,3] [] [] t10383 = true := by
  dsimp only [t10383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25611_ok,t25612_ok,t25613_ok,t25614_ok,t25615_ok]
  decide +kernel
def t10382 : CertTree := (.dual 4 [(1,p 0x2a52504513452902946)] [])
theorem t10382_ok : checkTreeNode 11 72 7 [1,6,4,5,0,0,0,2,0,3] [] [] t10382 = true := by
  decide +kernel
def t10381 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a3162882),(2,p 0x1529282a89e314814a3122082),(2,p 0xa94940f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t10381_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,0,2,0,3] [6] [] t10381 = true := by
  decide +kernel
def t10380 : CertTree := (.branch false t25605 [(3,t25606),(4,t25607),(5,t25608),(6,t25609),(8,t25610)])
theorem t10380_ok : checkTreeNode 11 72 7 [1,5,4,0,0,0,0,2,0,3] [] [] t10380 = true := by
  dsimp only [t10380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25605_ok,t25606_ok,t25607_ok,t25608_ok,t25609_ok,t25610_ok]
  decide +kernel
def t3268 : CertTree := (.branch false t10405 [(1,t10406),(3,t10407),(4,t10408),(5,t10409),(6,t10410)])
theorem t3268_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,0,2,5,3] [] [] t3268 = true := by
  dsimp only [t3268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10405_ok,t10406_ok,t10407_ok,t10408_ok,t10409_ok,t10410_ok]
  decide +kernel
def t3267 : CertTree := (.branch false t10399 [(1,t10400),(3,t10401),(4,t10402),(5,t10403),(8,t10404)])
theorem t3267_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,5,2,0,3] [] [] t3267 = true := by
  dsimp only [t3267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10399_ok,t10400_ok,t10401_ok,t10402_ok,t10403_ok,t10404_ok]
  decide +kernel
def t3266 : CertTree := (.branch false t10393 [(1,t10394),(3,t10395),(4,t10396),(6,t10397),(8,t10398)])
theorem t3266_ok : checkTreeNode 11 72 6 [1,0,4,0,0,5,0,2,0,3] [] [] t3266 = true := by
  dsimp only [t3266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10393_ok,t10394_ok,t10395_ok,t10396_ok,t10397_ok,t10398_ok]
  decide +kernel
def t3265 : CertTree := (.branch false t10387 [(1,t10388),(3,t10389),(5,t10390),(6,t10391),(8,t10392)])
theorem t3265_ok : checkTreeNode 11 72 6 [1,0,4,0,5,0,0,2,0,3] [] [] t3265 = true := by
  dsimp only [t3265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10387_ok,t10388_ok,t10389_ok,t10390_ok,t10391_ok,t10392_ok]
  decide +kernel
def t3264 : CertTree := (.branch false t10381 [(1,t10382),(4,t10383),(5,t10384),(6,t10385),(8,t10386)])
theorem t3264_ok : checkTreeNode 11 72 6 [1,0,4,5,0,0,0,2,0,3] [] [] t3264 = true := by
  dsimp only [t3264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10381_ok,t10382_ok,t10383_ok,t10384_ok,t10385_ok,t10386_ok]
  decide +kernel
def t3263 : CertTree := (.advance 0 2 t10380)
theorem t3263_ok : checkTreeNode 11 72 6 [1,5,4,0,0,0,0,2,0,3] [] [] t3263 = true := by
  dsimp only [t3263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10380_ok]
  decide +kernel
def t3262 : CertTree := (.dual 30 [(1,p 0x2a525055544f1883162882),(2,p 0x2a52505513cd1483122082),(2,p 0xa94940f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t3262_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,0,2,0,3] [5] [] t3262 = true := by
  decide +kernel
def t727 : CertTree := (.branch false t3262 [(1,t3263),(3,t3264),(4,t3265),(5,t3266),(6,t3267),(8,t3268)])
theorem t727_ok : checkTreeNode 11 72 5 [1,0,4,0,0,0,0,2,0,3] [] [] t727 = true := by
  dsimp only [t727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3262_ok,t3263_ok,t3264_ok,t3265_ok,t3266_ok,t3267_ok,t3268_ok]
  decide +kernel
end Pure11L72
