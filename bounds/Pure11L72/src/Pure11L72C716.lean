import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t222238 : CertTree := (.conflictDup 1 4 6 10)
theorem t222238_ok : checkTreeNode 11 72 15 [1,9,12,4,13,7,14,6,2,3] [] [] t222238 = true := by
  decide +kernel
def t222237 : CertTree := (.dual 1 [] [])
theorem t222237_ok : checkTreeNode 11 72 15 [1,9,12,4,13,7,0,6,2,3] [14] [] t222237 = true := by
  decide +kernel
def t222236 : CertTree := (.conflictDup 2 4 6 9)
theorem t222236_ok : checkTreeNode 11 72 15 [1,8,14,4,7,13,6,10,2,3] [] [] t222236 = true := by
  decide +kernel
def t222235 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t222235_ok : checkTreeNode 11 72 15 [1,8,0,4,7,13,6,10,2,3] [14] [] t222235 = true := by
  decide +kernel
def t222234 : CertTree := (.conflictDup 1 3 6 10)
theorem t222234_ok : checkTreeNode 11 72 15 [1,7,14,4,9,11,6,10,2,3] [] [] t222234 = true := by
  decide +kernel
def t222233 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222233_ok : checkTreeNode 11 72 15 [1,7,0,4,9,11,6,10,2,3] [14] [] t222233 = true := by
  decide +kernel
def t211915 : CertTree := (.conflictDup 4 6 6 9)
theorem t211915_ok : checkTreeNode 11 72 14 [1,9,0,4,13,7,12,6,2,3] [] [] t211915 = true := by
  decide +kernel
def t211914 : CertTree := (.conflictDup 0 3 6 10)
theorem t211914_ok : checkTreeNode 11 72 14 [1,9,13,4,0,7,12,6,2,3] [] [] t211914 = true := by
  decide +kernel
def t211913 : CertTree := (.dual 2 [(2,p 0x294a)] [])
theorem t211913_ok : checkTreeNode 11 72 14 [1,9,0,4,0,7,12,6,2,3] [13] [] t211913 = true := by
  decide +kernel
def t211912 : CertTree := (.conflictDup 4 6 6 8)
theorem t211912_ok : checkTreeNode 11 72 14 [1,9,0,4,12,7,13,6,2,3] [] [] t211912 = true := by
  decide +kernel
def t211911 : CertTree := (.conflictDup 0 3 3 6)
theorem t211911_ok : checkTreeNode 11 72 14 [1,9,13,4,12,7,0,6,2,3] [] [] t211911 = true := by
  decide +kernel
def t211910 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t211910_ok : checkTreeNode 11 72 14 [1,9,0,4,12,7,0,6,2,3] [13] [] t211910 = true := by
  decide +kernel
def t211909 : CertTree := (.conflictDup 1 3 6 9)
theorem t211909_ok : checkTreeNode 11 72 14 [1,9,12,4,0,7,13,6,2,3] [] [] t211909 = true := by
  decide +kernel
def t211908 : CertTree := (.branch false t222237 [(6,t222238)])
theorem t211908_ok : checkTreeNode 11 72 14 [1,9,12,4,13,7,0,6,2,3] [] [] t211908 = true := by
  dsimp only [t211908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222237_ok,t222238_ok]
  decide +kernel
def t211907 : CertTree := (.dual 1 [] [])
theorem t211907_ok : checkTreeNode 11 72 14 [1,9,12,4,0,7,0,6,2,3] [13] [] t211907 = true := by
  decide +kernel
def t211906 : CertTree := (.conflictDup 4 6 7 9)
theorem t211906_ok : checkTreeNode 11 72 14 [1,9,0,4,7,8,6,13,2,3] [12] [] t211906 = true := by
  decide +kernel
def t211905 : CertTree := (.dual 6 [(1,p 0x2a520e)] [])
theorem t211905_ok : checkTreeNode 11 72 14 [1,9,13,4,7,8,6,0,2,3] [12] [] t211905 = true := by
  decide +kernel
def t211904 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211904_ok : checkTreeNode 11 72 14 [1,9,0,4,7,8,6,0,2,3] [13,12] [] t211904 = true := by
  decide +kernel
def t211903 : CertTree := (.conflictDup 0 3 7 10)
theorem t211903_ok : checkTreeNode 11 72 14 [1,9,8,4,7,0,6,13,2,3] [] [] t211903 = true := by
  decide +kernel
def t211902 : CertTree := (.conflictDup 2 5 5 7)
theorem t211902_ok : checkTreeNode 11 72 14 [1,9,8,4,7,13,6,0,2,3] [] [] t211902 = true := by
  decide +kernel
def t211901 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t211901_ok : checkTreeNode 11 72 14 [1,9,8,4,7,0,6,0,2,3] [13] [] t211901 = true := by
  decide +kernel
def t211900 : CertTree := (.branch false t222235 [(2,t222236)])
theorem t211900_ok : checkTreeNode 11 72 14 [1,8,0,4,7,13,6,10,2,3] [] [] t211900 = true := by
  dsimp only [t211900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222235_ok,t222236_ok]
  decide +kernel
def t211899 : CertTree := (.conflictDup 1 3 6 10)
theorem t211899_ok : checkTreeNode 11 72 14 [1,8,13,4,7,0,6,10,2,3] [] [] t211899 = true := by
  decide +kernel
def t211898 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t211898_ok : checkTreeNode 11 72 14 [1,8,0,4,7,0,6,10,2,3] [13] [] t211898 = true := by
  decide +kernel
def t211897 : CertTree := (.conflictDup 3 6 6 9)
theorem t211897_ok : checkTreeNode 11 72 14 [1,8,0,4,7,10,6,13,2,3] [12] [] t211897 = true := by
  decide +kernel
def t211896 : CertTree := (.conflictDup 2 4 4 6)
theorem t211896_ok : checkTreeNode 11 72 14 [1,8,13,4,7,10,6,0,2,3] [12] [] t211896 = true := by
  decide +kernel
def t211895 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211895_ok : checkTreeNode 11 72 14 [1,8,0,4,7,10,6,0,2,3] [13,12] [] t211895 = true := by
  decide +kernel
def t211894 : CertTree := (.conflictDup 0 4 6 9)
theorem t211894_ok : checkTreeNode 11 72 14 [1,9,7,4,8,0,6,13,2,3] [] [] t211894 = true := by
  decide +kernel
def t211893 : CertTree := (.conflictDup 2 5 5 7)
theorem t211893_ok : checkTreeNode 11 72 14 [1,9,7,4,8,13,6,0,2,3] [] [] t211893 = true := by
  decide +kernel
def t211892 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t211892_ok : checkTreeNode 11 72 14 [1,9,7,4,8,0,6,0,2,3] [13] [] t211892 = true := by
  decide +kernel
def t211891 : CertTree := (.conflictDup 5 7 7 10)
theorem t211891_ok : checkTreeNode 11 72 14 [1,8,7,4,10,12,6,13,2,3] [] [] t211891 = true := by
  decide +kernel
def t211890 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211890_ok : checkTreeNode 11 72 14 [1,8,7,4,10,12,6,0,2,3] [13] [] t211890 = true := by
  decide +kernel
def t211889 : CertTree := (.branch false t222233 [(2,t222234)])
theorem t211889_ok : checkTreeNode 11 72 14 [1,7,0,4,9,11,6,10,2,3] [] [] t211889 = true := by
  dsimp only [t211889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222233_ok,t222234_ok]
  decide +kernel
def t191510 : CertTree := (.conflictDup 3 5 5 7)
theorem t191510_ok : checkTreeNode 11 72 13 [1,0,10,4,12,7,9,6,2,3] [] [] t191510 = true := by
  decide +kernel
def t191509 : CertTree := (.conflictDup 0 4 5 10)
theorem t191509_ok : checkTreeNode 11 72 13 [1,12,10,4,0,7,9,6,2,3] [] [] t191509 = true := by
  decide +kernel
def t191508 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t191508_ok : checkTreeNode 11 72 13 [1,0,10,4,0,7,9,6,2,3] [12] [] t191508 = true := by
  decide +kernel
def t191507 : CertTree := (.conflictDup 2 5 6 10)
theorem t191507_ok : checkTreeNode 11 72 13 [1,0,10,4,9,7,12,6,2,3] [] [] t191507 = true := by
  decide +kernel
def t191506 : CertTree := (.conflictDup 0 2 3 5)
theorem t191506_ok : checkTreeNode 11 72 13 [1,12,10,4,9,7,0,6,2,3] [] [] t191506 = true := by
  decide +kernel
def t191505 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t191505_ok : checkTreeNode 11 72 13 [1,0,10,4,9,7,0,6,2,3] [12] [] t191505 = true := by
  decide +kernel
def t191504 : CertTree := (.conflictDup 3 5 6 8)
theorem t191504_ok : checkTreeNode 11 72 13 [1,0,9,4,12,7,10,6,2,3] [] [] t191504 = true := by
  decide +kernel
def t191503 : CertTree := (.conflictDup 1 3 6 10)
theorem t191503_ok : checkTreeNode 11 72 13 [1,12,9,4,0,7,10,6,2,3] [] [] t191503 = true := by
  decide +kernel
def t191502 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t191502_ok : checkTreeNode 11 72 13 [1,0,9,4,0,7,10,6,2,3] [12] [] t191502 = true := by
  decide +kernel
def t191501 : CertTree := (.conflictDup 2 5 6 10)
theorem t191501_ok : checkTreeNode 11 72 13 [1,0,9,4,10,7,12,6,2,3] [] [] t191501 = true := by
  decide +kernel
def t191500 : CertTree := (.conflictDup 1 3 3 6)
theorem t191500_ok : checkTreeNode 11 72 13 [1,12,9,4,10,7,0,6,2,3] [] [] t191500 = true := by
  decide +kernel
def t191499 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t191499_ok : checkTreeNode 11 72 13 [1,0,9,4,10,7,0,6,2,3] [12] [] t191499 = true := by
  decide +kernel
def t191498 : CertTree := (.branch false t211913 [(2,t211914),(4,t211915)])
theorem t191498_ok : checkTreeNode 11 72 13 [1,9,0,4,0,7,12,6,2,3] [] [] t191498 = true := by
  dsimp only [t191498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211913_ok,t211914_ok,t211915_ok]
  decide +kernel
def t191497 : CertTree := (.branch false t211910 [(2,t211911),(6,t211912)])
theorem t191497_ok : checkTreeNode 11 72 13 [1,9,0,4,12,7,0,6,2,3] [] [] t191497 = true := by
  dsimp only [t191497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211910_ok,t211911_ok,t211912_ok]
  decide +kernel
def t191496 : CertTree := (.branch false t211907 [(4,t211908),(6,t211909)])
theorem t191496_ok : checkTreeNode 11 72 13 [1,9,12,4,0,7,0,6,2,3] [] [] t191496 = true := by
  dsimp only [t191496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211907_ok,t211908_ok,t211909_ok]
  decide +kernel
def t191495 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t191495_ok : checkTreeNode 11 72 13 [1,9,0,4,0,7,0,6,2,3] [12] [] t191495 = true := by
  decide +kernel
def t191494 : CertTree := (.conflictDup 4 6 7 10)
theorem t191494_ok : checkTreeNode 11 72 13 [1,8,0,4,10,7,6,12,2,3] [11] [] t191494 = true := by
  decide +kernel
def t191493 : CertTree := (.conflictDup 0 3 3 6)
theorem t191493_ok : checkTreeNode 11 72 13 [1,8,12,4,10,7,6,0,2,3] [11] [] t191493 = true := by
  decide +kernel
def t191492 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191492_ok : checkTreeNode 11 72 13 [1,8,0,4,10,7,6,0,2,3] [12,11] [] t191492 = true := by
  decide +kernel
def t191491 : CertTree := (.conflictDup 2 4 7 9)
theorem t191491_ok : checkTreeNode 11 72 13 [1,8,10,4,0,7,6,12,2,3] [11] [] t191491 = true := by
  decide +kernel
def t191490 : CertTree := (.conflictDup 0 3 4 6)
theorem t191490_ok : checkTreeNode 11 72 13 [1,8,10,4,12,7,6,0,2,3] [11] [] t191490 = true := by
  decide +kernel
def t191489 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191489_ok : checkTreeNode 11 72 13 [1,8,10,4,0,7,6,0,2,3] [12,11] [] t191489 = true := by
  decide +kernel
def t191488 : CertTree := (.conflictDup 5 7 7 9)
theorem t191488_ok : checkTreeNode 11 72 13 [1,9,0,4,7,8,6,12,2,3] [] [] t191488 = true := by
  decide +kernel
def t191487 : CertTree := (.conflictDup 1 3 4 7)
theorem t191487_ok : checkTreeNode 11 72 13 [1,9,12,4,7,8,6,0,2,3] [] [] t191487 = true := by
  decide +kernel
def t191486 : CertTree := (.branch false t211904 [(2,t211905),(7,t211906)])
theorem t191486_ok : checkTreeNode 11 72 13 [1,9,0,4,7,8,6,0,2,3] [12] [] t191486 = true := by
  dsimp only [t191486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211904_ok,t211905_ok,t211906_ok]
  decide +kernel
def t191485 : CertTree := (.branch false t211901 [(5,t211902),(7,t211903)])
theorem t191485_ok : checkTreeNode 11 72 13 [1,9,8,4,7,0,6,0,2,3] [] [] t191485 = true := by
  dsimp only [t191485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211901_ok,t211902_ok,t211903_ok]
  decide +kernel
def t191484 : CertTree := (.branch false t211898 [(2,t211899),(5,t211900)])
theorem t191484_ok : checkTreeNode 11 72 13 [1,8,0,4,7,0,6,10,2,3] [] [] t191484 = true := by
  dsimp only [t191484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211898_ok,t211899_ok,t211900_ok]
  decide +kernel
def t191483 : CertTree := (.conflictDup 4 6 7 10)
theorem t191483_ok : checkTreeNode 11 72 13 [1,8,0,4,7,10,6,12,2,3] [] [] t191483 = true := by
  decide +kernel
def t191482 : CertTree := (.conflictDup 2 4 5 7)
theorem t191482_ok : checkTreeNode 11 72 13 [1,8,12,4,7,10,6,0,2,3] [] [] t191482 = true := by
  decide +kernel
def t191481 : CertTree := (.branch false t211895 [(2,t211896),(7,t211897)])
theorem t191481_ok : checkTreeNode 11 72 13 [1,8,0,4,7,10,6,0,2,3] [12] [] t191481 = true := by
  dsimp only [t191481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211895_ok,t211896_ok,t211897_ok]
  decide +kernel
def t191480 : CertTree := (.conflictDup 2 4 7 9)
theorem t191480_ok : checkTreeNode 11 72 13 [1,8,10,4,7,0,6,12,2,3] [] [] t191480 = true := by
  decide +kernel
def t191479 : CertTree := (.conflictDup 1 3 5 7)
theorem t191479_ok : checkTreeNode 11 72 13 [1,8,10,4,7,12,6,0,2,3] [] [] t191479 = true := by
  decide +kernel
def t191478 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t191478_ok : checkTreeNode 11 72 13 [1,8,10,4,7,0,6,0,2,3] [12] [] t191478 = true := by
  decide +kernel
def t191477 : CertTree := (.conflictDup 3 5 6 9)
theorem t191477_ok : checkTreeNode 11 72 13 [1,0,7,4,12,9,6,8,2,3] [] [] t191477 = true := by
  decide +kernel
def t191476 : CertTree := (.conflictDup 0 2 7 10)
theorem t191476_ok : checkTreeNode 11 72 13 [1,12,7,4,0,9,6,8,2,3] [] [] t191476 = true := by
  decide +kernel
def t191475 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t191475_ok : checkTreeNode 11 72 13 [1,0,7,4,0,9,6,8,2,3] [12] [] t191475 = true := by
  decide +kernel
def t191474 : CertTree := (.conflictDup 0 3 7 10)
theorem t191474_ok : checkTreeNode 11 72 13 [1,9,7,4,0,8,6,12,2,3] [] [] t191474 = true := by
  decide +kernel
def t191473 : CertTree := (.conflictDup 1 4 4 6)
theorem t191473_ok : checkTreeNode 11 72 13 [1,9,7,4,12,8,6,0,2,3] [] [] t191473 = true := by
  decide +kernel
def t191472 : CertTree := (.dual 5 [(1,p 0x2a4a0e3462902946)] [])
theorem t191472_ok : checkTreeNode 11 72 13 [1,9,7,4,0,8,6,0,2,3] [12] [] t191472 = true := by
  decide +kernel
def t191471 : CertTree := (.branch false t211892 [(5,t211893),(7,t211894)])
theorem t191471_ok : checkTreeNode 11 72 13 [1,9,7,4,8,0,6,0,2,3] [] [] t191471 = true := by
  dsimp only [t191471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211892_ok,t211893_ok,t211894_ok]
  decide +kernel
def t191470 : CertTree := (.conflictDup 3 5 7 9)
theorem t191470_ok : checkTreeNode 11 72 13 [1,8,7,4,10,0,6,12,2,3] [] [] t191470 = true := by
  decide +kernel
def t191469 : CertTree := (.branch false t211890 [(7,t211891)])
theorem t191469_ok : checkTreeNode 11 72 13 [1,8,7,4,10,12,6,0,2,3] [] [] t191469 = true := by
  dsimp only [t191469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211890_ok,t211891_ok]
  decide +kernel
def t191468 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191468_ok : checkTreeNode 11 72 13 [1,8,7,4,10,0,6,0,2,3] [12] [] t191468 = true := by
  decide +kernel
def t191467 : CertTree := (.conflictDup 3 5 5 7)
theorem t191467_ok : checkTreeNode 11 72 13 [1,7,0,4,12,10,6,9,2,3] [] [] t191467 = true := by
  decide +kernel
def t191466 : CertTree := (.conflictDup 0 3 6 10)
theorem t191466_ok : checkTreeNode 11 72 13 [1,7,12,4,0,10,6,9,2,3] [] [] t191466 = true := by
  decide +kernel
def t191465 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t191465_ok : checkTreeNode 11 72 13 [1,7,0,4,0,10,6,9,2,3] [12] [] t191465 = true := by
  decide +kernel
def t191464 : CertTree := (.conflictDup 3 5 7 9)
theorem t191464_ok : checkTreeNode 11 72 13 [1,7,0,4,10,9,6,12,2,3] [11] [] t191464 = true := by
  decide +kernel
def t191463 : CertTree := (.conflictDup 1 3 4 6)
theorem t191463_ok : checkTreeNode 11 72 13 [1,7,12,4,10,9,6,0,2,3] [11] [] t191463 = true := by
  decide +kernel
def t191462 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191462_ok : checkTreeNode 11 72 13 [1,7,0,4,10,9,6,0,2,3] [12,11] [] t191462 = true := by
  decide +kernel
def t191461 : CertTree := (.advance 3 5 t211889)
theorem t191461_ok : checkTreeNode 11 72 13 [1,7,0,4,9,11,6,10,2,3] [] [] t191461 = true := by
  dsimp only [t191461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211889_ok]
  decide +kernel
def t191460 : CertTree := (.conflictDup 3 6 6 10)
theorem t191460_ok : checkTreeNode 11 72 13 [1,7,0,4,9,10,6,12,2,3] [11] [] t191460 = true := by
  decide +kernel
def t191459 : CertTree := (.conflictDup 2 4 5 7)
theorem t191459_ok : checkTreeNode 11 72 13 [1,7,12,4,9,10,6,0,2,3] [11] [] t191459 = true := by
  decide +kernel
def t191458 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191458_ok : checkTreeNode 11 72 13 [1,7,0,4,9,10,6,0,2,3] [12,11] [] t191458 = true := by
  decide +kernel
def t191457 : CertTree := (.conflictDup 5 7 7 10)
theorem t191457_ok : checkTreeNode 11 72 13 [1,7,0,4,9,11,6,12,2,3] [10] [] t191457 = true := by
  decide +kernel
def t191456 : CertTree := (.conflictDup 0 3 4 6)
theorem t191456_ok : checkTreeNode 11 72 13 [1,7,12,4,9,11,6,0,2,3] [10] [] t191456 = true := by
  decide +kernel
def t191455 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191455_ok : checkTreeNode 11 72 13 [1,7,0,4,9,11,6,0,2,3] [12,10] [] t191455 = true := by
  decide +kernel
def t162050 : CertTree := (.branch false t191508 [(1,t191509),(4,t191510)])
theorem t162050_ok : checkTreeNode 11 72 12 [1,0,10,4,0,7,9,6,2,3] [] [] t162050 = true := by
  dsimp only [t162050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191508_ok,t191509_ok,t191510_ok]
  decide +kernel
def t162049 : CertTree := (.branch false t191505 [(1,t191506),(6,t191507)])
theorem t162049_ok : checkTreeNode 11 72 12 [1,0,10,4,9,7,0,6,2,3] [] [] t162049 = true := by
  dsimp only [t162049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191505_ok,t191506_ok,t191507_ok]
  decide +kernel
def t162048 : CertTree := (.branch false t191502 [(1,t191503),(4,t191504)])
theorem t162048_ok : checkTreeNode 11 72 12 [1,0,9,4,0,7,10,6,2,3] [] [] t162048 = true := by
  dsimp only [t162048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191502_ok,t191503_ok,t191504_ok]
  decide +kernel
def t162047 : CertTree := (.branch false t191499 [(1,t191500),(6,t191501)])
theorem t162047_ok : checkTreeNode 11 72 12 [1,0,9,4,10,7,0,6,2,3] [] [] t162047 = true := by
  dsimp only [t162047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191499_ok,t191500_ok,t191501_ok]
  decide +kernel
def t162046 : CertTree := (.branch false t191495 [(2,t191496),(4,t191497),(6,t191498)])
theorem t162046_ok : checkTreeNode 11 72 12 [1,9,0,4,0,7,0,6,2,3] [] [] t162046 = true := by
  dsimp only [t162046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191495_ok,t191496_ok,t191497_ok,t191498_ok]
  decide +kernel
def t162045 : CertTree := (.conflictDup 5 7 7 9)
theorem t162045_ok : checkTreeNode 11 72 12 [1,9,0,4,8,7,6,11,2,3] [] [] t162045 = true := by
  decide +kernel
def t162044 : CertTree := (.conflictDup 0 3 4 7)
theorem t162044_ok : checkTreeNode 11 72 12 [1,9,11,4,8,7,6,0,2,3] [] [] t162044 = true := by
  decide +kernel
def t162043 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t162043_ok : checkTreeNode 11 72 12 [1,9,0,4,8,7,6,0,2,3] [11] [] t162043 = true := by
  decide +kernel
def t162042 : CertTree := (.conflictDup 5 7 7 9)
theorem t162042_ok : checkTreeNode 11 72 12 [1,9,8,4,0,7,6,11,2,3] [] [] t162042 = true := by
  decide +kernel
def t162041 : CertTree := (.conflictDup 0 3 4 6)
theorem t162041_ok : checkTreeNode 11 72 12 [1,9,8,4,11,7,6,0,2,3] [] [] t162041 = true := by
  decide +kernel
def t162040 : CertTree := (.dual 6 [(1,p 0x2a520e3c62902946)] [])
theorem t162040_ok : checkTreeNode 11 72 12 [1,9,8,4,0,7,6,0,2,3] [11] [] t162040 = true := by
  decide +kernel
def t162039 : CertTree := (.conflictDup 3 5 7 10)
theorem t162039_ok : checkTreeNode 11 72 12 [1,8,0,4,11,7,6,10,2,3] [] [] t162039 = true := by
  decide +kernel
def t162038 : CertTree := (.conflictDup 2 4 7 10)
theorem t162038_ok : checkTreeNode 11 72 12 [1,8,11,4,0,7,6,10,2,3] [] [] t162038 = true := by
  decide +kernel
def t162037 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162037_ok : checkTreeNode 11 72 12 [1,8,0,4,0,7,6,10,2,3] [11] [] t162037 = true := by
  decide +kernel
def t162036 : CertTree := (.conflictDup 5 7 7 9)
theorem t162036_ok : checkTreeNode 11 72 12 [1,8,0,4,10,7,6,11,2,3] [] [] t162036 = true := by
  decide +kernel
def t162035 : CertTree := (.conflictDup 1 4 4 7)
theorem t162035_ok : checkTreeNode 11 72 12 [1,8,11,4,10,7,6,0,2,3] [] [] t162035 = true := by
  decide +kernel
def t162034 : CertTree := (.branch false t191492 [(2,t191493),(7,t191494)])
theorem t162034_ok : checkTreeNode 11 72 12 [1,8,0,4,10,7,6,0,2,3] [11] [] t162034 = true := by
  dsimp only [t162034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191492_ok,t191493_ok,t191494_ok]
  decide +kernel
def t162033 : CertTree := (.conflictDup 5 7 7 9)
theorem t162033_ok : checkTreeNode 11 72 12 [1,8,10,4,0,7,6,11,2,3] [] [] t162033 = true := by
  decide +kernel
def t162032 : CertTree := (.conflictDup 1 3 4 6)
theorem t162032_ok : checkTreeNode 11 72 12 [1,8,10,4,11,7,6,0,2,3] [] [] t162032 = true := by
  decide +kernel
def t162031 : CertTree := (.branch false t191489 [(4,t191490),(7,t191491)])
theorem t162031_ok : checkTreeNode 11 72 12 [1,8,10,4,0,7,6,0,2,3] [11] [] t162031 = true := by
  dsimp only [t162031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191489_ok,t191490_ok,t191491_ok]
  decide +kernel
def t162030 : CertTree := (.branch false t191486 [(2,t191487),(7,t191488)])
theorem t162030_ok : checkTreeNode 11 72 12 [1,9,0,4,7,8,6,0,2,3] [] [] t162030 = true := by
  dsimp only [t162030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191486_ok,t191487_ok,t191488_ok]
  decide +kernel
def t162029 : CertTree := (.advance 2 4 t191485)
theorem t162029_ok : checkTreeNode 11 72 12 [1,9,8,4,7,0,6,0,2,3] [] [] t162029 = true := by
  dsimp only [t162029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191485_ok]
  decide +kernel
def t162028 : CertTree := (.advance 7 9 t191484)
theorem t162028_ok : checkTreeNode 11 72 12 [1,8,0,4,7,0,6,10,2,3] [] [] t162028 = true := by
  dsimp only [t162028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191484_ok]
  decide +kernel
def t162027 : CertTree := (.branch false t191481 [(2,t191482),(7,t191483)])
theorem t162027_ok : checkTreeNode 11 72 12 [1,8,0,4,7,10,6,0,2,3] [] [] t162027 = true := by
  dsimp only [t162027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191481_ok,t191482_ok,t191483_ok]
  decide +kernel
def t162026 : CertTree := (.branch false t191478 [(5,t191479),(7,t191480)])
theorem t162026_ok : checkTreeNode 11 72 12 [1,8,10,4,7,0,6,0,2,3] [] [] t162026 = true := by
  dsimp only [t162026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191478_ok,t191479_ok,t191480_ok]
  decide +kernel
def t162025 : CertTree := (.branch false t191475 [(1,t191476),(4,t191477)])
theorem t162025_ok : checkTreeNode 11 72 12 [1,0,7,4,0,9,6,8,2,3] [] [] t162025 = true := by
  dsimp only [t162025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191475_ok,t191476_ok,t191477_ok]
  decide +kernel
def t162024 : CertTree := (.branch false t191472 [(4,t191473),(7,t191474)])
theorem t162024_ok : checkTreeNode 11 72 12 [1,9,7,4,0,8,6,0,2,3] [] [] t162024 = true := by
  dsimp only [t162024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191472_ok,t191473_ok,t191474_ok]
  decide +kernel
def t162023 : CertTree := (.advance 3 5 t191471)
theorem t162023_ok : checkTreeNode 11 72 12 [1,9,7,4,8,0,6,0,2,3] [] [] t162023 = true := by
  dsimp only [t162023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191471_ok]
  decide +kernel
def t162022 : CertTree := (.branch false t191468 [(5,t191469),(7,t191470)])
theorem t162022_ok : checkTreeNode 11 72 12 [1,8,7,4,10,0,6,0,2,3] [] [] t162022 = true := by
  dsimp only [t162022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191468_ok,t191469_ok,t191470_ok]
  decide +kernel
def t162021 : CertTree := (.branch false t191465 [(2,t191466),(4,t191467)])
theorem t162021_ok : checkTreeNode 11 72 12 [1,7,0,4,0,10,6,9,2,3] [] [] t162021 = true := by
  dsimp only [t162021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191465_ok,t191466_ok,t191467_ok]
  decide +kernel
def t162020 : CertTree := (.conflictDup 4 6 6 9)
theorem t162020_ok : checkTreeNode 11 72 12 [1,7,0,4,10,9,6,11,2,3] [] [] t162020 = true := by
  decide +kernel
def t162019 : CertTree := (.conflictDup 2 4 5 7)
theorem t162019_ok : checkTreeNode 11 72 12 [1,7,11,4,10,9,6,0,2,3] [] [] t162019 = true := by
  decide +kernel
def t162018 : CertTree := (.branch false t191462 [(2,t191463),(7,t191464)])
theorem t162018_ok : checkTreeNode 11 72 12 [1,7,0,4,10,9,6,0,2,3] [11] [] t162018 = true := by
  dsimp only [t162018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191462_ok,t191463_ok,t191464_ok]
  decide +kernel
def t162017 : CertTree := (.conflictDup 0 4 6 10)
theorem t162017_ok : checkTreeNode 11 72 12 [1,7,10,4,0,9,6,11,2,3] [] [] t162017 = true := by
  decide +kernel
def t162016 : CertTree := (.conflictDup 3 5 5 7)
theorem t162016_ok : checkTreeNode 11 72 12 [1,7,10,4,11,9,6,0,2,3] [] [] t162016 = true := by
  decide +kernel
def t162015 : CertTree := (.dual 6 [(1,p 0x2a520e3c62902946)] [])
theorem t162015_ok : checkTreeNode 11 72 12 [1,7,10,4,0,9,6,0,2,3] [11] [] t162015 = true := by
  decide +kernel
def t162014 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t162014_ok : checkTreeNode 11 72 12 [1,7,0,4,0,9,6,11,2,3] [10] [] t162014 = true := by
  decide +kernel
def t162013 : CertTree := (.conflictDup 3 5 5 7)
theorem t162013_ok : checkTreeNode 11 72 12 [1,7,0,4,11,9,6,0,2,3] [10] [] t162013 = true := by
  decide +kernel
def t162012 : CertTree := (.conflictDup 2 4 5 7)
theorem t162012_ok : checkTreeNode 11 72 12 [1,7,11,4,0,9,6,0,2,3] [10] [] t162012 = true := by
  decide +kernel
def t162011 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t162011_ok : checkTreeNode 11 72 12 [1,7,0,4,0,9,6,0,2,3] [11,10] [] t162011 = true := by
  decide +kernel
def t162010 : CertTree := (.advance 7 9 t191461)
theorem t162010_ok : checkTreeNode 11 72 12 [1,7,0,4,9,11,6,10,2,3] [] [] t162010 = true := by
  dsimp only [t162010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191461_ok]
  decide +kernel
def t162009 : CertTree := (.conflictDup 2 4 7 10)
theorem t162009_ok : checkTreeNode 11 72 12 [1,7,11,4,9,0,6,10,2,3] [] [] t162009 = true := by
  decide +kernel
def t162008 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t162008_ok : checkTreeNode 11 72 12 [1,7,0,4,9,0,6,10,2,3] [11] [] t162008 = true := by
  decide +kernel
def t162007 : CertTree := (.conflictDup 5 7 7 10)
theorem t162007_ok : checkTreeNode 11 72 12 [1,7,0,4,9,10,6,11,2,3] [] [] t162007 = true := by
  decide +kernel
def t162006 : CertTree := (.conflictDup 0 3 4 6)
theorem t162006_ok : checkTreeNode 11 72 12 [1,7,11,4,9,10,6,0,2,3] [] [] t162006 = true := by
  decide +kernel
def t162005 : CertTree := (.branch false t191458 [(2,t191459),(7,t191460)])
theorem t162005_ok : checkTreeNode 11 72 12 [1,7,0,4,9,10,6,0,2,3] [11] [] t162005 = true := by
  dsimp only [t162005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191458_ok,t191459_ok,t191460_ok]
  decide +kernel
def t162004 : CertTree := (.conflictDup 3 5 7 9)
theorem t162004_ok : checkTreeNode 11 72 12 [1,7,10,4,9,0,6,11,2,3] [] [] t162004 = true := by
  decide +kernel
def t162003 : CertTree := (.conflictDup 1 3 5 7)
theorem t162003_ok : checkTreeNode 11 72 12 [1,7,10,4,9,11,6,0,2,3] [] [] t162003 = true := by
  decide +kernel
def t162002 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t162002_ok : checkTreeNode 11 72 12 [1,7,10,4,9,0,6,0,2,3] [11] [] t162002 = true := by
  decide +kernel
def t162001 : CertTree := (.conflictDup 3 5 7 9)
theorem t162001_ok : checkTreeNode 11 72 12 [1,7,0,4,9,0,6,11,2,3] [10] [] t162001 = true := by
  decide +kernel
def t162000 : CertTree := (.branch false t191455 [(2,t191456),(7,t191457)])
theorem t162000_ok : checkTreeNode 11 72 12 [1,7,0,4,9,11,6,0,2,3] [10] [] t162000 = true := by
  dsimp only [t162000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191455_ok,t191456_ok,t191457_ok]
  decide +kernel
def t161999 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t161999_ok : checkTreeNode 11 72 12 [1,7,11,4,9,0,6,0,2,3] [10] [] t161999 = true := by
  decide +kernel
def t161998 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t161998_ok : checkTreeNode 11 72 12 [1,7,0,4,9,0,6,0,2,3] [11,10] [] t161998 = true := by
  decide +kernel
def t161997 : CertTree := (.conflictDup 1 3 7 10)
theorem t161997_ok : checkTreeNode 11 72 12 [1,7,9,4,10,0,6,11,2,3] [] [] t161997 = true := by
  decide +kernel
def t161996 : CertTree := (.conflictDup 0 3 5 7)
theorem t161996_ok : checkTreeNode 11 72 12 [1,7,9,4,10,11,6,0,2,3] [] [] t161996 = true := by
  decide +kernel
def t161995 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t161995_ok : checkTreeNode 11 72 12 [1,7,9,4,10,0,6,0,2,3] [11] [] t161995 = true := by
  decide +kernel
def t125732 : CertTree := (.conflictDup 4 6 6 9)
theorem t125732_ok : checkTreeNode 11 72 11 [1,0,0,4,10,7,9,6,2,3] [] [] t125732 = true := by
  decide +kernel
def t125731 : CertTree := (.advance 7 10 t162050)
theorem t125731_ok : checkTreeNode 11 72 11 [1,0,10,4,0,7,9,6,2,3] [] [] t125731 = true := by
  dsimp only [t125731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162050_ok]
  decide +kernel
def t125730 : CertTree := (.conflictDup 0 2 7 10)
theorem t125730_ok : checkTreeNode 11 72 11 [1,10,0,4,0,7,9,6,2,3] [] [] t125730 = true := by
  decide +kernel
def t125729 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t125729_ok : checkTreeNode 11 72 11 [1,0,0,4,0,7,9,6,2,3] [10] [] t125729 = true := by
  decide +kernel
def t125728 : CertTree := (.conflictDup 4 6 6 8)
theorem t125728_ok : checkTreeNode 11 72 11 [1,0,0,4,9,7,10,6,2,3] [] [] t125728 = true := by
  decide +kernel
def t125727 : CertTree := (.advance 7 10 t162049)
theorem t125727_ok : checkTreeNode 11 72 11 [1,0,10,4,9,7,0,6,2,3] [] [] t125727 = true := by
  dsimp only [t125727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162049_ok]
  decide +kernel
def t125726 : CertTree := (.conflictDup 0 2 7 10)
theorem t125726_ok : checkTreeNode 11 72 11 [1,10,0,4,9,7,0,6,2,3] [] [] t125726 = true := by
  decide +kernel
def t125725 : CertTree := (.dual 10004 [(78,p 0x1528e612728939069a2882),(310,p 0xa9273073945922082),(620,p 0x5493985922082),(310,p 0x5483985922082),(232,p 0x739c48a1082),(698,p 0xa1082)] [])
theorem t125725_ok : checkTreeNode 11 72 11 [1,0,0,4,9,7,0,6,2,3] [10] [] t125725 = true := by
  decide +kernel
def t125724 : CertTree := (.advance 7 10 t162048)
theorem t125724_ok : checkTreeNode 11 72 11 [1,0,9,4,0,7,10,6,2,3] [] [] t125724 = true := by
  dsimp only [t125724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162048_ok]
  decide +kernel
def t125723 : CertTree := (.advance 7 10 t162047)
theorem t125723_ok : checkTreeNode 11 72 11 [1,0,9,4,10,7,0,6,2,3] [] [] t125723 = true := by
  dsimp only [t125723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162047_ok]
  decide +kernel
def t125722 : CertTree := (.conflictDup 0 2 7 10)
theorem t125722_ok : checkTreeNode 11 72 11 [1,10,9,4,0,7,0,6,2,3] [] [] t125722 = true := by
  decide +kernel
def t125721 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t125721_ok : checkTreeNode 11 72 11 [1,0,9,4,0,7,0,6,2,3] [10] [] t125721 = true := by
  decide +kernel
def t125720 : CertTree := (.advance 7 10 t162046)
theorem t125720_ok : checkTreeNode 11 72 11 [1,9,0,4,0,7,0,6,2,3] [] [] t125720 = true := by
  dsimp only [t125720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162046_ok]
  decide +kernel
def t125719 : CertTree := (.branch false t162043 [(2,t162044),(7,t162045)])
theorem t125719_ok : checkTreeNode 11 72 11 [1,9,0,4,8,7,6,0,2,3] [] [] t125719 = true := by
  dsimp only [t125719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162043_ok,t162044_ok,t162045_ok]
  decide +kernel
def t125718 : CertTree := (.conflictDup 3 5 7 10)
theorem t125718_ok : checkTreeNode 11 72 11 [1,0,8,4,10,7,6,9,2,3] [] [] t125718 = true := by
  decide +kernel
def t125717 : CertTree := (.conflictDup 0 2 7 9)
theorem t125717_ok : checkTreeNode 11 72 11 [1,10,8,4,0,7,6,9,2,3] [] [] t125717 = true := by
  decide +kernel
def t125716 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125716_ok : checkTreeNode 11 72 11 [1,0,8,4,0,7,6,9,2,3] [10] [] t125716 = true := by
  decide +kernel
def t125715 : CertTree := (.branch false t162040 [(4,t162041),(7,t162042)])
theorem t125715_ok : checkTreeNode 11 72 11 [1,9,8,4,0,7,6,0,2,3] [] [] t125715 = true := by
  dsimp only [t125715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162040_ok,t162041_ok,t162042_ok]
  decide +kernel
def t125714 : CertTree := (.branch false t162037 [(2,t162038),(4,t162039)])
theorem t125714_ok : checkTreeNode 11 72 11 [1,8,0,4,0,7,6,10,2,3] [] [] t125714 = true := by
  dsimp only [t125714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162037_ok,t162038_ok,t162039_ok]
  decide +kernel
def t125713 : CertTree := (.branch false t162034 [(2,t162035),(7,t162036)])
theorem t125713_ok : checkTreeNode 11 72 11 [1,8,0,4,10,7,6,0,2,3] [] [] t125713 = true := by
  dsimp only [t125713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162034_ok,t162035_ok,t162036_ok]
  decide +kernel
def t125712 : CertTree := (.branch false t162031 [(4,t162032),(7,t162033)])
theorem t125712_ok : checkTreeNode 11 72 11 [1,8,10,4,0,7,6,0,2,3] [] [] t125712 = true := by
  dsimp only [t125712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162031_ok,t162032_ok,t162033_ok]
  decide +kernel
def t125711 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t125711_ok : checkTreeNode 11 72 11 [1,8,0,4,0,7,6,0,2,3] [10] [] t125711 = true := by
  decide +kernel
def t125710 : CertTree := (.conflictDup 4 6 7 10)
theorem t125710_ok : checkTreeNode 11 72 11 [1,0,9,4,7,8,6,10,2,3] [] [] t125710 = true := by
  decide +kernel
def t125709 : CertTree := (.conflictDup 1 3 3 6)
theorem t125709_ok : checkTreeNode 11 72 11 [1,10,9,4,7,8,6,0,2,3] [] [] t125709 = true := by
  decide +kernel
def t125708 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125708_ok : checkTreeNode 11 72 11 [1,0,9,4,7,8,6,0,2,3] [10] [] t125708 = true := by
  decide +kernel
def t125707 : CertTree := (.advance 3 5 t162030)
theorem t125707_ok : checkTreeNode 11 72 11 [1,9,0,4,7,8,6,0,2,3] [] [] t125707 = true := by
  dsimp only [t125707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162030_ok]
  decide +kernel
def t125706 : CertTree := (.conflictDup 5 7 7 10)
theorem t125706_ok : checkTreeNode 11 72 11 [1,0,8,4,7,9,6,10,2,3] [] [] t125706 = true := by
  decide +kernel
def t125705 : CertTree := (.conflictDup 1 4 4 7)
theorem t125705_ok : checkTreeNode 11 72 11 [1,10,8,4,7,9,6,0,2,3] [] [] t125705 = true := by
  decide +kernel
def t125704 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125704_ok : checkTreeNode 11 72 11 [1,0,8,4,7,9,6,0,2,3] [10] [] t125704 = true := by
  decide +kernel
def t125703 : CertTree := (.advance 3 5 t162029)
theorem t125703_ok : checkTreeNode 11 72 11 [1,9,8,4,7,0,6,0,2,3] [] [] t125703 = true := by
  dsimp only [t125703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162029_ok]
  decide +kernel
def t125702 : CertTree := (.advance 3 5 t162028)
theorem t125702_ok : checkTreeNode 11 72 11 [1,8,0,4,7,0,6,10,2,3] [] [] t125702 = true := by
  dsimp only [t125702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162028_ok]
  decide +kernel
def t125701 : CertTree := (.advance 3 5 t162027)
theorem t125701_ok : checkTreeNode 11 72 11 [1,8,0,4,7,10,6,0,2,3] [] [] t125701 = true := by
  dsimp only [t125701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162027_ok]
  decide +kernel
def t125700 : CertTree := (.advance 3 5 t162026)
theorem t125700_ok : checkTreeNode 11 72 11 [1,8,10,4,7,0,6,0,2,3] [] [] t125700 = true := by
  dsimp only [t125700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162026_ok]
  decide +kernel
def t125699 : CertTree := (.dual 10003 [(714,p 0x2a520e4c731439882c418820c2),(715,p 0x2a520e3c731439882c418820c2)] [])
theorem t125699_ok : checkTreeNode 11 72 11 [1,8,0,4,7,0,6,0,2,3] [10] [] t125699 = true := by
  decide +kernel
def t125698 : CertTree := (.advance 2 4 t162025)
theorem t125698_ok : checkTreeNode 11 72 11 [1,0,7,4,0,9,6,8,2,3] [] [] t125698 = true := by
  dsimp only [t125698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162025_ok]
  decide +kernel
def t125697 : CertTree := (.conflictDup 3 6 6 10)
theorem t125697_ok : checkTreeNode 11 72 11 [1,0,7,4,9,8,6,10,2,3] [] [] t125697 = true := by
  decide +kernel
def t125696 : CertTree := (.conflictDup 1 3 4 6)
theorem t125696_ok : checkTreeNode 11 72 11 [1,10,7,4,9,8,6,0,2,3] [] [] t125696 = true := by
  decide +kernel
def t125695 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125695_ok : checkTreeNode 11 72 11 [1,0,7,4,9,8,6,0,2,3] [10] [] t125695 = true := by
  decide +kernel
def t125694 : CertTree := (.advance 2 4 t162024)
theorem t125694_ok : checkTreeNode 11 72 11 [1,9,7,4,0,8,6,0,2,3] [] [] t125694 = true := by
  dsimp only [t125694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162024_ok]
  decide +kernel
def t125693 : CertTree := (.conflictDup 5 7 7 10)
theorem t125693_ok : checkTreeNode 11 72 11 [1,0,7,4,8,9,6,10,2,3] [] [] t125693 = true := by
  decide +kernel
def t125692 : CertTree := (.conflictDup 1 3 4 6)
theorem t125692_ok : checkTreeNode 11 72 11 [1,10,7,4,8,9,6,0,2,3] [] [] t125692 = true := by
  decide +kernel
def t125691 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125691_ok : checkTreeNode 11 72 11 [1,0,7,4,8,9,6,0,2,3] [10] [] t125691 = true := by
  decide +kernel
def t125690 : CertTree := (.advance 2 4 t162023)
theorem t125690_ok : checkTreeNode 11 72 11 [1,9,7,4,8,0,6,0,2,3] [] [] t125690 = true := by
  dsimp only [t125690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162023_ok]
  decide +kernel
def t125689 : CertTree := (.conflictDup 1 3 7 10)
theorem t125689_ok : checkTreeNode 11 72 11 [1,8,7,4,0,0,6,10,2,3] [] [] t125689 = true := by
  decide +kernel
def t125688 : CertTree := (.conflictDup 0 3 5 7)
theorem t125688_ok : checkTreeNode 11 72 11 [1,8,7,4,0,10,6,0,2,3] [] [] t125688 = true := by
  decide +kernel
def t125687 : CertTree := (.advance 2 4 t162022)
theorem t125687_ok : checkTreeNode 11 72 11 [1,8,7,4,10,0,6,0,2,3] [] [] t125687 = true := by
  dsimp only [t125687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162022_ok]
  decide +kernel
def t125686 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t125686_ok : checkTreeNode 11 72 11 [1,8,7,4,0,0,6,0,2,3] [10] [] t125686 = true := by
  decide +kernel
def t125685 : CertTree := (.advance 7 9 t162021)
theorem t125685_ok : checkTreeNode 11 72 11 [1,7,0,4,0,10,6,9,2,3] [] [] t125685 = true := by
  dsimp only [t125685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162021_ok]
  decide +kernel
def t125684 : CertTree := (.conflictDup 3 5 7 10)
theorem t125684_ok : checkTreeNode 11 72 11 [1,7,0,4,10,0,6,9,2,3] [] [] t125684 = true := by
  decide +kernel
def t125683 : CertTree := (.conflictDup 2 4 7 10)
theorem t125683_ok : checkTreeNode 11 72 11 [1,7,10,4,0,0,6,9,2,3] [] [] t125683 = true := by
  decide +kernel
def t125682 : CertTree := (.dual 10004 [(78,p 0xaa6494834618828c2),(310,p 0x99e31482c418820c2),(620,p 0x99a31482c418820c2),(310,p 0x89a31482c418820c2),(232,p 0xd34629020c6),(698,p 0x6962948)] [])
theorem t125682_ok : checkTreeNode 11 72 11 [1,7,0,4,0,0,6,9,2,3] [10] [] t125682 = true := by
  decide +kernel
def t125681 : CertTree := (.conflictDup 5 7 7 10)
theorem t125681_ok : checkTreeNode 11 72 11 [1,7,0,4,0,9,6,10,2,3] [] [] t125681 = true := by
  decide +kernel
def t125680 : CertTree := (.branch false t162018 [(2,t162019),(7,t162020)])
theorem t125680_ok : checkTreeNode 11 72 11 [1,7,0,4,10,9,6,0,2,3] [] [] t125680 = true := by
  dsimp only [t125680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162018_ok,t162019_ok,t162020_ok]
  decide +kernel
def t125679 : CertTree := (.branch false t162015 [(4,t162016),(7,t162017)])
theorem t125679_ok : checkTreeNode 11 72 11 [1,7,10,4,0,9,6,0,2,3] [] [] t125679 = true := by
  dsimp only [t125679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162015_ok,t162016_ok,t162017_ok]
  decide +kernel
def t125678 : CertTree := (.branch false t162011 [(2,t162012),(4,t162013),(7,t162014)])
theorem t125678_ok : checkTreeNode 11 72 11 [1,7,0,4,0,9,6,0,2,3] [10] [] t125678 = true := by
  dsimp only [t125678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162011_ok,t162012_ok,t162013_ok,t162014_ok]
  decide +kernel
def t125677 : CertTree := (.branch false t162008 [(2,t162009),(5,t162010)])
theorem t125677_ok : checkTreeNode 11 72 11 [1,7,0,4,9,0,6,10,2,3] [] [] t125677 = true := by
  dsimp only [t125677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162008_ok,t162009_ok,t162010_ok]
  decide +kernel
def t125676 : CertTree := (.branch false t162005 [(2,t162006),(7,t162007)])
theorem t125676_ok : checkTreeNode 11 72 11 [1,7,0,4,9,10,6,0,2,3] [] [] t125676 = true := by
  dsimp only [t125676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162005_ok,t162006_ok,t162007_ok]
  decide +kernel
def t125675 : CertTree := (.branch false t162002 [(5,t162003),(7,t162004)])
theorem t125675_ok : checkTreeNode 11 72 11 [1,7,10,4,9,0,6,0,2,3] [] [] t125675 = true := by
  dsimp only [t125675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162002_ok,t162003_ok,t162004_ok]
  decide +kernel
def t125674 : CertTree := (.branch false t161998 [(2,t161999),(5,t162000),(7,t162001)])
theorem t125674_ok : checkTreeNode 11 72 11 [1,7,0,4,9,0,6,0,2,3] [10] [] t125674 = true := by
  dsimp only [t125674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161998_ok,t161999_ok,t162000_ok,t162001_ok]
  decide +kernel
def t125673 : CertTree := (.conflictDup 0 4 6 10)
theorem t125673_ok : checkTreeNode 11 72 11 [1,7,9,4,0,0,6,10,2,3] [] [] t125673 = true := by
  decide +kernel
def t125672 : CertTree := (.conflictDup 1 3 5 7)
theorem t125672_ok : checkTreeNode 11 72 11 [1,7,9,4,0,10,6,0,2,3] [] [] t125672 = true := by
  decide +kernel
def t125671 : CertTree := (.branch false t161995 [(5,t161996),(7,t161997)])
theorem t125671_ok : checkTreeNode 11 72 11 [1,7,9,4,10,0,6,0,2,3] [] [] t125671 = true := by
  dsimp only [t125671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161995_ok,t161996_ok,t161997_ok]
  decide +kernel
def t125670 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t125670_ok : checkTreeNode 11 72 11 [1,7,9,4,0,0,6,0,2,3] [10] [] t125670 = true := by
  decide +kernel
def t86748 : CertTree := (.branch false t125729 [(1,t125730),(2,t125731),(4,t125732)])
theorem t86748_ok : checkTreeNode 11 72 10 [1,0,0,4,0,7,9,6,2,3] [] [] t86748 = true := by
  dsimp only [t86748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125729_ok,t125730_ok,t125731_ok,t125732_ok]
  decide +kernel
def t86747 : CertTree := (.branch false t125725 [(1,t125726),(2,t125727),(6,t125728)])
theorem t86747_ok : checkTreeNode 11 72 10 [1,0,0,4,9,7,0,6,2,3] [] [] t86747 = true := by
  dsimp only [t86747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125725_ok,t125726_ok,t125727_ok,t125728_ok]
  decide +kernel
def t86746 : CertTree := (.branch false t125721 [(1,t125722),(4,t125723),(6,t125724)])
theorem t86746_ok : checkTreeNode 11 72 10 [1,0,9,4,0,7,0,6,2,3] [] [] t86746 = true := by
  dsimp only [t86746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125721_ok,t125722_ok,t125723_ok,t125724_ok]
  decide +kernel
def t86745 : CertTree := (.advance 0 2 t125720)
theorem t86745_ok : checkTreeNode 11 72 10 [1,9,0,4,0,7,0,6,2,3] [] [] t86745 = true := by
  dsimp only [t86745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125720_ok]
  decide +kernel
def t86744 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t86744_ok : checkTreeNode 11 72 10 [1,0,0,4,0,7,0,6,2,3] [9] [] t86744 = true := by
  decide +kernel
def t86743 : CertTree := (.conflictDup 4 6 6 8)
theorem t86743_ok : checkTreeNode 11 72 10 [1,0,0,4,8,7,6,9,2,3] [] [] t86743 = true := by
  decide +kernel
def t86742 : CertTree := (.conflictDup 2 4 5 7)
theorem t86742_ok : checkTreeNode 11 72 10 [1,0,9,4,8,7,6,0,2,3] [] [] t86742 = true := by
  decide +kernel
def t86741 : CertTree := (.advance 0 2 t125719)
theorem t86741_ok : checkTreeNode 11 72 10 [1,9,0,4,8,7,6,0,2,3] [] [] t86741 = true := by
  dsimp only [t86741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125719_ok]
  decide +kernel
def t86740 : CertTree := (.dual 9999 [(667,p 0xa9483894185962082),(666,p 0xa9483884185922082),(1334,p 0x1084)] [])
theorem t86740_ok : checkTreeNode 11 72 10 [1,0,0,4,8,7,6,0,2,3] [9] [] t86740 = true := by
  decide +kernel
def t86739 : CertTree := (.branch false t125716 [(1,t125717),(4,t125718)])
theorem t86739_ok : checkTreeNode 11 72 10 [1,0,8,4,0,7,6,9,2,3] [] [] t86739 = true := by
  dsimp only [t86739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125716_ok,t125717_ok,t125718_ok]
  decide +kernel
def t86738 : CertTree := (.conflictDup 3 5 5 7)
theorem t86738_ok : checkTreeNode 11 72 10 [1,0,8,4,9,7,6,0,2,3] [] [] t86738 = true := by
  decide +kernel
def t86737 : CertTree := (.advance 0 2 t125715)
theorem t86737_ok : checkTreeNode 11 72 10 [1,9,8,4,0,7,6,0,2,3] [] [] t86737 = true := by
  dsimp only [t86737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125715_ok]
  decide +kernel
def t86736 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t86736_ok : checkTreeNode 11 72 10 [1,0,8,4,0,7,6,0,2,3] [9] [] t86736 = true := by
  decide +kernel
def t86735 : CertTree := (.branch false t125711 [(2,t125712),(4,t125713),(7,t125714)])
theorem t86735_ok : checkTreeNode 11 72 10 [1,8,0,4,0,7,6,0,2,3] [] [] t86735 = true := by
  dsimp only [t86735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125711_ok,t125712_ok,t125713_ok,t125714_ok]
  decide +kernel
def t86734 : CertTree := (.conflictDup 4 6 6 9)
theorem t86734_ok : checkTreeNode 11 72 10 [1,0,0,4,7,9,6,8,2,3] [] [] t86734 = true := by
  decide +kernel
def t86733 : CertTree := (.conflictDup 2 4 7 10)
theorem t86733_ok : checkTreeNode 11 72 10 [1,0,9,4,7,0,6,8,2,3] [] [] t86733 = true := by
  decide +kernel
def t86732 : CertTree := (.conflictDup 0 2 7 9)
theorem t86732_ok : checkTreeNode 11 72 10 [1,9,0,4,7,0,6,8,2,3] [] [] t86732 = true := by
  decide +kernel
def t86731 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t86731_ok : checkTreeNode 11 72 10 [1,0,0,4,7,0,6,8,2,3] [9] [] t86731 = true := by
  decide +kernel
def t86730 : CertTree := (.conflictDup 5 7 7 10)
theorem t86730_ok : checkTreeNode 11 72 10 [1,0,0,4,7,8,6,9,2,3] [] [] t86730 = true := by
  decide +kernel
def t86729 : CertTree := (.branch false t125708 [(1,t125709),(7,t125710)])
theorem t86729_ok : checkTreeNode 11 72 10 [1,0,9,4,7,8,6,0,2,3] [] [] t86729 = true := by
  dsimp only [t86729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125708_ok,t125709_ok,t125710_ok]
  decide +kernel
def t86728 : CertTree := (.advance 0 2 t125707)
theorem t86728_ok : checkTreeNode 11 72 10 [1,9,0,4,7,8,6,0,2,3] [] [] t86728 = true := by
  dsimp only [t86728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125707_ok]
  decide +kernel
def t86727 : CertTree := (.dual 9999 [(667,p 0xa9483894185962082),(666,p 0xa9483884185922082),(1334,p 0x1084)] [])
theorem t86727_ok : checkTreeNode 11 72 10 [1,0,0,4,7,8,6,0,2,3] [9] [] t86727 = true := by
  decide +kernel
def t86726 : CertTree := (.conflictDup 3 5 7 9)
theorem t86726_ok : checkTreeNode 11 72 10 [1,0,8,4,7,0,6,9,2,3] [] [] t86726 = true := by
  decide +kernel
def t86725 : CertTree := (.branch false t125704 [(1,t125705),(7,t125706)])
theorem t86725_ok : checkTreeNode 11 72 10 [1,0,8,4,7,9,6,0,2,3] [] [] t86725 = true := by
  dsimp only [t86725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125704_ok,t125705_ok,t125706_ok]
  decide +kernel
def t86724 : CertTree := (.advance 0 2 t125703)
theorem t86724_ok : checkTreeNode 11 72 10 [1,9,8,4,7,0,6,0,2,3] [] [] t86724 = true := by
  dsimp only [t86724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125703_ok]
  decide +kernel
def t86723 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86723_ok : checkTreeNode 11 72 10 [1,0,8,4,7,0,6,0,2,3] [9] [] t86723 = true := by
  decide +kernel
def t86722 : CertTree := (.branch false t125699 [(2,t125700),(5,t125701),(7,t125702)])
theorem t86722_ok : checkTreeNode 11 72 10 [1,8,0,4,7,0,6,0,2,3] [] [] t86722 = true := by
  dsimp only [t86722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125699_ok,t125700_ok,t125701_ok,t125702_ok]
  decide +kernel
def t86721 : CertTree := (.advance 7 9 t125698)
theorem t86721_ok : checkTreeNode 11 72 10 [1,0,7,4,0,9,6,8,2,3] [] [] t86721 = true := by
  dsimp only [t86721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125698_ok]
  decide +kernel
def t86720 : CertTree := (.conflictDup 3 5 7 10)
theorem t86720_ok : checkTreeNode 11 72 10 [1,0,7,4,9,0,6,8,2,3] [] [] t86720 = true := by
  decide +kernel
def t86719 : CertTree := (.conflictDup 0 2 7 9)
theorem t86719_ok : checkTreeNode 11 72 10 [1,9,7,4,0,0,6,8,2,3] [] [] t86719 = true := by
  decide +kernel
def t86718 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t86718_ok : checkTreeNode 11 72 10 [1,0,7,4,0,0,6,8,2,3] [9] [] t86718 = true := by
  decide +kernel
def t86717 : CertTree := (.conflictDup 5 7 7 10)
theorem t86717_ok : checkTreeNode 11 72 10 [1,0,7,4,0,8,6,9,2,3] [] [] t86717 = true := by
  decide +kernel
def t86716 : CertTree := (.branch false t125695 [(1,t125696),(7,t125697)])
theorem t86716_ok : checkTreeNode 11 72 10 [1,0,7,4,9,8,6,0,2,3] [] [] t86716 = true := by
  dsimp only [t86716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125695_ok,t125696_ok,t125697_ok]
  decide +kernel
def t86715 : CertTree := (.advance 0 2 t125694)
theorem t86715_ok : checkTreeNode 11 72 10 [1,9,7,4,0,8,6,0,2,3] [] [] t86715 = true := by
  dsimp only [t86715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125694_ok]
  decide +kernel
def t86714 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t86714_ok : checkTreeNode 11 72 10 [1,0,7,4,0,8,6,0,2,3] [9] [] t86714 = true := by
  decide +kernel
def t86713 : CertTree := (.conflictDup 2 4 7 9)
theorem t86713_ok : checkTreeNode 11 72 10 [1,0,7,4,8,0,6,9,2,3] [] [] t86713 = true := by
  decide +kernel
def t86712 : CertTree := (.branch false t125691 [(1,t125692),(7,t125693)])
theorem t86712_ok : checkTreeNode 11 72 10 [1,0,7,4,8,9,6,0,2,3] [] [] t86712 = true := by
  dsimp only [t86712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125691_ok,t125692_ok,t125693_ok]
  decide +kernel
def t86711 : CertTree := (.advance 0 2 t125690)
theorem t86711_ok : checkTreeNode 11 72 10 [1,9,7,4,8,0,6,0,2,3] [] [] t86711 = true := by
  dsimp only [t86711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125690_ok]
  decide +kernel
def t86710 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86710_ok : checkTreeNode 11 72 10 [1,0,7,4,8,0,6,0,2,3] [9] [] t86710 = true := by
  decide +kernel
def t86709 : CertTree := (.branch false t125686 [(4,t125687),(5,t125688),(7,t125689)])
theorem t86709_ok : checkTreeNode 11 72 10 [1,8,7,4,0,0,6,0,2,3] [] [] t86709 = true := by
  dsimp only [t86709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125686_ok,t125687_ok,t125688_ok,t125689_ok]
  decide +kernel
def t86708 : CertTree := (.branch false t125682 [(2,t125683),(4,t125684),(5,t125685)])
theorem t86708_ok : checkTreeNode 11 72 10 [1,7,0,4,0,0,6,9,2,3] [] [] t86708 = true := by
  dsimp only [t86708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125682_ok,t125683_ok,t125684_ok,t125685_ok]
  decide +kernel
def t86707 : CertTree := (.branch false t125678 [(2,t125679),(4,t125680),(7,t125681)])
theorem t86707_ok : checkTreeNode 11 72 10 [1,7,0,4,0,9,6,0,2,3] [] [] t86707 = true := by
  dsimp only [t86707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125678_ok,t125679_ok,t125680_ok,t125681_ok]
  decide +kernel
def t86706 : CertTree := (.branch false t125674 [(2,t125675),(5,t125676),(7,t125677)])
theorem t86706_ok : checkTreeNode 11 72 10 [1,7,0,4,9,0,6,0,2,3] [] [] t86706 = true := by
  dsimp only [t86706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125674_ok,t125675_ok,t125676_ok,t125677_ok]
  decide +kernel
def t86705 : CertTree := (.branch false t125670 [(4,t125671),(5,t125672),(7,t125673)])
theorem t86705_ok : checkTreeNode 11 72 10 [1,7,9,4,0,0,6,0,2,3] [] [] t86705 = true := by
  dsimp only [t86705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125670_ok,t125671_ok,t125672_ok,t125673_ok]
  decide +kernel
def t86704 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t86704_ok : checkTreeNode 11 72 10 [1,7,0,4,0,0,6,0,2,3] [9] [] t86704 = true := by
  decide +kernel
def t52117 : CertTree := (.branch false t86744 [(1,t86745),(2,t86746),(4,t86747),(6,t86748)])
theorem t52117_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,0,6,2,3] [] [] t52117 = true := by
  dsimp only [t52117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86744_ok,t86745_ok,t86746_ok,t86747_ok,t86748_ok]
  decide +kernel
def t52116 : CertTree := (.conflictDup 5 7 7 10)
theorem t52116_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,6,8,2,3] [] [] t52116 = true := by
  decide +kernel
def t52115 : CertTree := (.branch false t86740 [(1,t86741),(2,t86742),(7,t86743)])
theorem t52115_ok : checkTreeNode 11 72 9 [1,0,0,4,8,7,6,0,2,3] [] [] t52115 = true := by
  dsimp only [t52115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86740_ok,t86741_ok,t86742_ok,t86743_ok]
  decide +kernel
def t52114 : CertTree := (.branch false t86736 [(1,t86737),(4,t86738),(7,t86739)])
theorem t52114_ok : checkTreeNode 11 72 9 [1,0,8,4,0,7,6,0,2,3] [] [] t52114 = true := by
  dsimp only [t52114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86736_ok,t86737_ok,t86738_ok,t86739_ok]
  decide +kernel
def t52113 : CertTree := (.advance 0 2 t86735)
theorem t52113_ok : checkTreeNode 11 72 9 [1,8,0,4,0,7,6,0,2,3] [] [] t52113 = true := by
  dsimp only [t52113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86735_ok]
  decide +kernel
def t52112 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t52112_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,6,0,2,3] [8] [] t52112 = true := by
  decide +kernel
def t52111 : CertTree := (.branch false t86731 [(1,t86732),(2,t86733),(5,t86734)])
theorem t52111_ok : checkTreeNode 11 72 9 [1,0,0,4,7,0,6,8,2,3] [] [] t52111 = true := by
  dsimp only [t52111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86731_ok,t86732_ok,t86733_ok,t86734_ok]
  decide +kernel
def t52110 : CertTree := (.branch false t86727 [(1,t86728),(2,t86729),(7,t86730)])
theorem t52110_ok : checkTreeNode 11 72 9 [1,0,0,4,7,8,6,0,2,3] [] [] t52110 = true := by
  dsimp only [t52110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86727_ok,t86728_ok,t86729_ok,t86730_ok]
  decide +kernel
def t52109 : CertTree := (.branch false t86723 [(1,t86724),(5,t86725),(7,t86726)])
theorem t52109_ok : checkTreeNode 11 72 9 [1,0,8,4,7,0,6,0,2,3] [] [] t52109 = true := by
  dsimp only [t52109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86723_ok,t86724_ok,t86725_ok,t86726_ok]
  decide +kernel
def t52108 : CertTree := (.advance 0 2 t86722)
theorem t52108_ok : checkTreeNode 11 72 9 [1,8,0,4,7,0,6,0,2,3] [] [] t52108 = true := by
  dsimp only [t52108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86722_ok]
  decide +kernel
def t52107 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t52107_ok : checkTreeNode 11 72 9 [1,0,0,4,7,0,6,0,2,3] [8] [] t52107 = true := by
  decide +kernel
def t52106 : CertTree := (.branch false t86718 [(1,t86719),(4,t86720),(5,t86721)])
theorem t52106_ok : checkTreeNode 11 72 9 [1,0,7,4,0,0,6,8,2,3] [] [] t52106 = true := by
  dsimp only [t52106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86718_ok,t86719_ok,t86720_ok,t86721_ok]
  decide +kernel
def t52105 : CertTree := (.branch false t86714 [(1,t86715),(4,t86716),(7,t86717)])
theorem t52105_ok : checkTreeNode 11 72 9 [1,0,7,4,0,8,6,0,2,3] [] [] t52105 = true := by
  dsimp only [t52105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86714_ok,t86715_ok,t86716_ok,t86717_ok]
  decide +kernel
def t52104 : CertTree := (.branch false t86710 [(1,t86711),(5,t86712),(7,t86713)])
theorem t52104_ok : checkTreeNode 11 72 9 [1,0,7,4,8,0,6,0,2,3] [] [] t52104 = true := by
  dsimp only [t52104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86710_ok,t86711_ok,t86712_ok,t86713_ok]
  decide +kernel
def t52103 : CertTree := (.advance 0 2 t86709)
theorem t52103_ok : checkTreeNode 11 72 9 [1,8,7,4,0,0,6,0,2,3] [] [] t52103 = true := by
  dsimp only [t52103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86709_ok]
  decide +kernel
def t52102 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t52102_ok : checkTreeNode 11 72 9 [1,0,7,4,0,0,6,0,2,3] [8] [] t52102 = true := by
  decide +kernel
def t52101 : CertTree := (.branch false t86704 [(2,t86705),(4,t86706),(5,t86707),(7,t86708)])
theorem t52101_ok : checkTreeNode 11 72 9 [1,7,0,4,0,0,6,0,2,3] [] [] t52101 = true := by
  dsimp only [t52101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86704_ok,t86705_ok,t86706_ok,t86707_ok,t86708_ok]
  decide +kernel
def t26740 : CertTree := (.dual 8 [(1,p 0xf34529048e1882),(1,p 0xf34529048a1082),(1,p 0xf2c529048a1082)] [])
theorem t26740_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,7,6,2,3] [] [] t26740 = true := by
  decide +kernel
def t26739 : CertTree := (.advance 7 9 t52117)
theorem t26739_ok : checkTreeNode 11 72 8 [1,0,0,4,0,7,0,6,2,3] [] [] t26739 = true := by
  dsimp only [t26739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52117_ok]
  decide +kernel
def t26738 : CertTree := (.conflictDup 3 5 7 10)
theorem t26738_ok : checkTreeNode 11 72 8 [1,0,0,4,7,0,0,6,2,3] [] [] t26738 = true := by
  decide +kernel
def t26737 : CertTree := (.conflictDup 2 4 7 10)
theorem t26737_ok : checkTreeNode 11 72 8 [1,0,7,4,0,0,0,6,2,3] [] [] t26737 = true := by
  decide +kernel
def t26736 : CertTree := (.conflictDup 0 2 7 9)
theorem t26736_ok : checkTreeNode 11 72 8 [1,7,0,4,0,0,0,6,2,3] [] [] t26736 = true := by
  decide +kernel
def t26735 : CertTree := (.dual 10004 [(78,p 0x5554c929069a2882),(310,p 0x5533c62905922082),(620,p 0x5533462905922082),(310,p 0x5513462905922082),(232,p 0x3cd34629048a1082),(698,p 0x34b14a40a1082)] [])
theorem t26735_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,0,6,2,3] [7] [] t26735 = true := by
  decide +kernel
def t26734 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t26734_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,6,7,2,3] [] [] t26734 = true := by
  decide +kernel
def t26733 : CertTree := (.branch false t52112 [(1,t52113),(2,t52114),(4,t52115),(7,t52116)])
theorem t26733_ok : checkTreeNode 11 72 8 [1,0,0,4,0,7,6,0,2,3] [] [] t26733 = true := by
  dsimp only [t26733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52112_ok,t52113_ok,t52114_ok,t52115_ok,t52116_ok]
  decide +kernel
def t26732 : CertTree := (.branch false t52107 [(1,t52108),(2,t52109),(5,t52110),(7,t52111)])
theorem t26732_ok : checkTreeNode 11 72 8 [1,0,0,4,7,0,6,0,2,3] [] [] t26732 = true := by
  dsimp only [t26732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52107_ok,t52108_ok,t52109_ok,t52110_ok,t52111_ok]
  decide +kernel
def t26731 : CertTree := (.branch false t52102 [(1,t52103),(4,t52104),(5,t52105),(7,t52106)])
theorem t26731_ok : checkTreeNode 11 72 8 [1,0,7,4,0,0,6,0,2,3] [] [] t26731 = true := by
  dsimp only [t26731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52102_ok,t52103_ok,t52104_ok,t52105_ok,t52106_ok]
  decide +kernel
def t26730 : CertTree := (.advance 0 2 t52101)
theorem t26730_ok : checkTreeNode 11 72 8 [1,7,0,4,0,0,6,0,2,3] [] [] t26730 = true := by
  dsimp only [t26730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52101_ok]
  decide +kernel
def t26729 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t26729_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,6,0,2,3] [7] [] t26729 = true := by
  decide +kernel
def t11029 : CertTree := (.dual 10002 [(313,p 0x1554f1cc51a5922082),(625,p 0x1554f1cc51a58e1882),(625,p 0x1544f1cc51a48e1882),(312,p 0x1544f18c51648e1882),(312,p 0x133cd18c51638a1082),(626,p 0xf18c61238a1082)] [])
theorem t11029_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,0,0,2,3] [6] [] t11029 = true := by
  decide +kernel
def t11028 : CertTree := (.branch false t26735 [(1,t26736),(2,t26737),(4,t26738),(5,t26739),(6,t26740)])
theorem t11028_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,0,6,2,3] [] [] t11028 = true := by
  dsimp only [t11028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26735_ok,t26736_ok,t26737_ok,t26738_ok,t26739_ok,t26740_ok]
  decide +kernel
def t11027 : CertTree := (.branch false t26729 [(1,t26730),(2,t26731),(4,t26732),(5,t26733),(7,t26734)])
theorem t11027_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,6,0,2,3] [] [] t11027 = true := by
  dsimp only [t11027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26729_ok,t26730_ok,t26731_ok,t26732_ok,t26733_ok,t26734_ok]
  decide +kernel
end Pure11L72
