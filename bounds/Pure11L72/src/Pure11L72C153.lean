import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t159497 : CertTree := (.conflictDup 2 5 6 10)
theorem t159497_ok : checkTreeNode 11 72 12 [1,9,8,7,5,0,4,2,11,3] [] [] t159497 = true := by
  decide +kernel
def t159496 : CertTree := (.conflictDup 1 3 5 8)
theorem t159496_ok : checkTreeNode 11 72 12 [1,9,8,7,5,11,4,2,0,3] [] [] t159496 = true := by
  decide +kernel
def t159495 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159495_ok : checkTreeNode 11 72 12 [1,9,8,7,5,0,4,2,0,3] [11] [] t159495 = true := by
  decide +kernel
def t159494 : CertTree := (.conflictDup 2 4 6 9)
theorem t159494_ok : checkTreeNode 11 72 12 [1,8,10,7,5,0,4,2,11,3] [] [] t159494 = true := by
  decide +kernel
def t159493 : CertTree := (.conflictDup 2 4 5 8)
theorem t159493_ok : checkTreeNode 11 72 12 [1,8,10,7,5,11,4,2,0,3] [] [] t159493 = true := by
  decide +kernel
def t159492 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159492_ok : checkTreeNode 11 72 12 [1,8,10,7,5,0,4,2,0,3] [11] [] t159492 = true := by
  decide +kernel
def t159491 : CertTree := (.conflictDup 1 3 7 10)
theorem t159491_ok : checkTreeNode 11 72 12 [1,9,7,8,5,0,4,2,11,3] [] [] t159491 = true := by
  decide +kernel
def t159490 : CertTree := (.conflictDup 0 3 5 8)
theorem t159490_ok : checkTreeNode 11 72 12 [1,9,7,8,5,11,4,2,0,3] [] [] t159490 = true := by
  decide +kernel
def t159489 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159489_ok : checkTreeNode 11 72 12 [1,9,7,8,5,0,4,2,0,3] [11] [] t159489 = true := by
  decide +kernel
def t159488 : CertTree := (.conflictDup 5 7 7 10)
theorem t159488_ok : checkTreeNode 11 72 12 [1,7,0,9,5,11,4,2,10,3] [] [] t159488 = true := by
  decide +kernel
def t159487 : CertTree := (.conflictDup 0 3 6 10)
theorem t159487_ok : checkTreeNode 11 72 12 [1,7,11,9,5,0,4,2,10,3] [] [] t159487 = true := by
  decide +kernel
def t159486 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159486_ok : checkTreeNode 11 72 12 [1,7,0,9,5,0,4,2,10,3] [11] [] t159486 = true := by
  decide +kernel
def t159485 : CertTree := (.conflictDup 3 5 8 10)
theorem t159485_ok : checkTreeNode 11 72 12 [1,7,10,9,5,0,4,2,11,3] [] [] t159485 = true := by
  decide +kernel
def t159484 : CertTree := (.conflictDup 1 3 5 8)
theorem t159484_ok : checkTreeNode 11 72 12 [1,7,10,9,5,11,4,2,0,3] [] [] t159484 = true := by
  decide +kernel
def t159483 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159483_ok : checkTreeNode 11 72 12 [1,7,10,9,5,0,4,2,0,3] [11] [] t159483 = true := by
  decide +kernel
def t159482 : CertTree := (.conflictDup 1 3 7 10)
theorem t159482_ok : checkTreeNode 11 72 12 [1,7,9,10,5,0,4,2,11,3] [] [] t159482 = true := by
  decide +kernel
def t159481 : CertTree := (.conflictDup 0 3 5 8)
theorem t159481_ok : checkTreeNode 11 72 12 [1,7,9,10,5,11,4,2,0,3] [] [] t159481 = true := by
  decide +kernel
def t159480 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159480_ok : checkTreeNode 11 72 12 [1,7,9,10,5,0,4,2,0,3] [11] [] t159480 = true := by
  decide +kernel
def t159479 : CertTree := (.dual 1 [(1,p 0x318c)] [])
theorem t159479_ok : checkTreeNode 11 72 12 [1,8,10,5,7,0,4,2,11,3] [] [] t159479 = true := by
  decide +kernel
def t159478 : CertTree := (.conflictDup 2 4 5 7)
theorem t159478_ok : checkTreeNode 11 72 12 [1,8,10,5,7,11,4,2,0,3] [] [] t159478 = true := by
  decide +kernel
def t159477 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159477_ok : checkTreeNode 11 72 12 [1,8,10,5,7,0,4,2,0,3] [11] [] t159477 = true := by
  decide +kernel
def t159476 : CertTree := (.conflictDup 5 7 7 10)
theorem t159476_ok : checkTreeNode 11 72 12 [1,7,0,5,9,11,4,2,10,3] [] [] t159476 = true := by
  decide +kernel
def t159475 : CertTree := (.conflictDup 0 3 6 10)
theorem t159475_ok : checkTreeNode 11 72 12 [1,7,11,5,9,0,4,2,10,3] [] [] t159475 = true := by
  decide +kernel
def t159474 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159474_ok : checkTreeNode 11 72 12 [1,7,0,5,9,0,4,2,10,3] [11] [] t159474 = true := by
  decide +kernel
def t159473 : CertTree := (.conflictDup 3 5 8 10)
theorem t159473_ok : checkTreeNode 11 72 12 [1,7,10,5,9,0,4,2,11,3] [] [] t159473 = true := by
  decide +kernel
def t159472 : CertTree := (.conflictDup 1 3 5 8)
theorem t159472_ok : checkTreeNode 11 72 12 [1,7,10,5,9,11,4,2,0,3] [] [] t159472 = true := by
  decide +kernel
def t159471 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159471_ok : checkTreeNode 11 72 12 [1,7,10,5,9,0,4,2,0,3] [11] [] t159471 = true := by
  decide +kernel
def t159470 : CertTree := (.conflictDup 2 4 8 10)
theorem t159470_ok : checkTreeNode 11 72 12 [1,7,9,5,10,0,4,2,11,3] [] [] t159470 = true := by
  decide +kernel
def t159469 : CertTree := (.conflictDup 0 3 5 8)
theorem t159469_ok : checkTreeNode 11 72 12 [1,7,9,5,10,11,4,2,0,3] [] [] t159469 = true := by
  decide +kernel
def t159468 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159468_ok : checkTreeNode 11 72 12 [1,7,9,5,10,0,4,2,0,3] [11] [] t159468 = true := by
  decide +kernel
def t159467 : CertTree := (.conflictDup 0 3 8 10)
theorem t159467_ok : checkTreeNode 11 72 12 [1,8,5,10,7,0,4,2,11,3] [] [] t159467 = true := by
  decide +kernel
def t159466 : CertTree := (.conflictDup 3 5 5 8)
theorem t159466_ok : checkTreeNode 11 72 12 [1,8,5,10,7,11,4,2,0,3] [] [] t159466 = true := by
  decide +kernel
def t159465 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159465_ok : checkTreeNode 11 72 12 [1,8,5,10,7,0,4,2,0,3] [11] [] t159465 = true := by
  decide +kernel
def t159464 : CertTree := (.conflictDup 5 7 8 10)
theorem t159464_ok : checkTreeNode 11 72 12 [1,7,5,0,9,10,4,2,11,3] [] [] t159464 = true := by
  decide +kernel
def t159463 : CertTree := (.conflictDup 2 4 5 8)
theorem t159463_ok : checkTreeNode 11 72 12 [1,7,5,11,9,10,4,2,0,3] [] [] t159463 = true := by
  decide +kernel
def t159462 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t159462_ok : checkTreeNode 11 72 12 [1,7,5,0,9,10,4,2,0,3] [11] [] t159462 = true := by
  decide +kernel
def t159461 : CertTree := (.conflictDup 0 3 7 9)
theorem t159461_ok : checkTreeNode 11 72 12 [1,7,5,10,9,0,4,2,11,3] [] [] t159461 = true := by
  decide +kernel
def t159460 : CertTree := (.conflictDup 2 4 5 7)
theorem t159460_ok : checkTreeNode 11 72 12 [1,7,5,10,9,11,4,2,0,3] [] [] t159460 = true := by
  decide +kernel
def t159459 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159459_ok : checkTreeNode 11 72 12 [1,7,5,10,9,0,4,2,0,3] [11] [] t159459 = true := by
  decide +kernel
def t159458 : CertTree := (.conflictDup 2 4 8 10)
theorem t159458_ok : checkTreeNode 11 72 12 [1,7,5,9,10,0,4,2,11,3] [] [] t159458 = true := by
  decide +kernel
def t159457 : CertTree := (.conflictDup 1 4 4 6)
theorem t159457_ok : checkTreeNode 11 72 12 [1,7,5,9,10,11,4,2,0,3] [] [] t159457 = true := by
  decide +kernel
def t159456 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159456_ok : checkTreeNode 11 72 12 [1,7,5,9,10,0,4,2,0,3] [11] [] t159456 = true := by
  decide +kernel
def t123892 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t123892_ok : checkTreeNode 11 72 11 [1,0,3,4,0,9,5,10,2,6] [] [] t123892 = true := by
  decide +kernel
def t123891 : CertTree := (.conflictDup 3 5 5 7)
theorem t123891_ok : checkTreeNode 11 72 11 [1,0,3,4,10,9,5,0,2,6] [] [] t123891 = true := by
  decide +kernel
def t123890 : CertTree := (.conflictDup 0 3 5 7)
theorem t123890_ok : checkTreeNode 11 72 11 [1,10,3,4,0,9,5,0,2,6] [] [] t123890 = true := by
  decide +kernel
def t123889 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t123889_ok : checkTreeNode 11 72 11 [1,0,3,4,0,9,5,0,2,6] [10] [] t123889 = true := by
  decide +kernel
def t123888 : CertTree := (.dual 10003 [(53,p 0x1e39481ca31a3082),(263,p 0x1e314818a3122082),(1000,p 0x1e314814a3122082),(263,p 0x1a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t123888_ok : checkTreeNode 11 72 11 [1,0,3,4,0,5,9,10,2,6] [] [] t123888 = true := by
  decide +kernel
def t123887 : CertTree := (.conflictDup 3 5 5 7)
theorem t123887_ok : checkTreeNode 11 72 11 [1,0,3,4,10,5,9,0,2,6] [] [] t123887 = true := by
  decide +kernel
def t123886 : CertTree := (.conflictDup 0 3 5 7)
theorem t123886_ok : checkTreeNode 11 72 11 [1,10,3,4,0,5,9,0,2,6] [] [] t123886 = true := by
  decide +kernel
def t123885 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t123885_ok : checkTreeNode 11 72 11 [1,0,3,4,0,5,9,0,2,6] [10] [] t123885 = true := by
  decide +kernel
def t123099 : CertTree := (.branch false t159495 [(5,t159496),(8,t159497)])
theorem t123099_ok : checkTreeNode 11 72 11 [1,9,8,7,5,0,4,2,0,3] [] [] t123099 = true := by
  dsimp only [t123099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159495_ok,t159496_ok,t159497_ok]
  decide +kernel
def t123098 : CertTree := (.conflictDup 3 5 7 9)
theorem t123098_ok : checkTreeNode 11 72 11 [1,8,0,7,5,0,4,2,10,3] [] [] t123098 = true := by
  decide +kernel
def t123097 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t123097_ok : checkTreeNode 11 72 11 [1,8,0,7,5,10,4,2,0,3] [] [] t123097 = true := by
  decide +kernel
def t123096 : CertTree := (.branch false t159492 [(5,t159493),(8,t159494)])
theorem t123096_ok : checkTreeNode 11 72 11 [1,8,10,7,5,0,4,2,0,3] [] [] t123096 = true := by
  dsimp only [t123096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159492_ok,t159493_ok,t159494_ok]
  decide +kernel
def t123095 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t123095_ok : checkTreeNode 11 72 11 [1,8,0,7,5,0,4,2,0,3] [10] [] t123095 = true := by
  decide +kernel
def t123094 : CertTree := (.branch false t159489 [(5,t159490),(8,t159491)])
theorem t123094_ok : checkTreeNode 11 72 11 [1,9,7,8,5,0,4,2,0,3] [] [] t123094 = true := by
  dsimp only [t123094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159489_ok,t159490_ok,t159491_ok]
  decide +kernel
def t123093 : CertTree := (.conflictDup 1 3 7 10)
theorem t123093_ok : checkTreeNode 11 72 11 [1,8,7,0,5,0,4,2,10,3] [] [] t123093 = true := by
  decide +kernel
def t123092 : CertTree := (.conflictDup 0 3 5 8)
theorem t123092_ok : checkTreeNode 11 72 11 [1,8,7,0,5,10,4,2,0,3] [] [] t123092 = true := by
  decide +kernel
def t123091 : CertTree := (.conflictDup 1 3 3 5)
theorem t123091_ok : checkTreeNode 11 72 11 [1,8,7,10,5,0,4,2,0,3] [] [] t123091 = true := by
  decide +kernel
def t123090 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t123090_ok : checkTreeNode 11 72 11 [1,8,7,0,5,0,4,2,0,3] [10] [] t123090 = true := by
  decide +kernel
def t123089 : CertTree := (.conflictDup 5 7 8 10)
theorem t123089_ok : checkTreeNode 11 72 11 [1,7,0,0,5,9,4,2,10,3] [] [] t123089 = true := by
  decide +kernel
def t123088 : CertTree := (.conflictDup 3 5 5 8)
theorem t123088_ok : checkTreeNode 11 72 11 [1,7,0,10,5,9,4,2,0,3] [] [] t123088 = true := by
  decide +kernel
def t123087 : CertTree := (.conflictDup 0 3 4 7)
theorem t123087_ok : checkTreeNode 11 72 11 [1,7,10,0,5,9,4,2,0,3] [] [] t123087 = true := by
  decide +kernel
def t123086 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t123086_ok : checkTreeNode 11 72 11 [1,7,0,0,5,9,4,2,0,3] [10] [] t123086 = true := by
  decide +kernel
def t123085 : CertTree := (.branch false t159486 [(2,t159487),(5,t159488)])
theorem t123085_ok : checkTreeNode 11 72 11 [1,7,0,9,5,0,4,2,10,3] [] [] t123085 = true := by
  dsimp only [t123085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159486_ok,t159487_ok,t159488_ok]
  decide +kernel
def t123084 : CertTree := (.conflictDup 3 5 5 7)
theorem t123084_ok : checkTreeNode 11 72 11 [1,7,0,9,5,10,4,2,0,3] [] [] t123084 = true := by
  decide +kernel
def t123083 : CertTree := (.branch false t159483 [(5,t159484),(8,t159485)])
theorem t123083_ok : checkTreeNode 11 72 11 [1,7,10,9,5,0,4,2,0,3] [] [] t123083 = true := by
  dsimp only [t123083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159483_ok,t159484_ok,t159485_ok]
  decide +kernel
def t123082 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t123082_ok : checkTreeNode 11 72 11 [1,7,0,9,5,0,4,2,0,3] [10] [] t123082 = true := by
  decide +kernel
def t123081 : CertTree := (.conflictDup 1 3 6 9)
theorem t123081_ok : checkTreeNode 11 72 11 [1,7,9,0,5,0,4,2,10,3] [] [] t123081 = true := by
  decide +kernel
def t123080 : CertTree := (.conflictDup 1 3 5 8)
theorem t123080_ok : checkTreeNode 11 72 11 [1,7,9,0,5,10,4,2,0,3] [] [] t123080 = true := by
  decide +kernel
def t123079 : CertTree := (.branch false t159480 [(5,t159481),(8,t159482)])
theorem t123079_ok : checkTreeNode 11 72 11 [1,7,9,10,5,0,4,2,0,3] [] [] t123079 = true := by
  dsimp only [t123079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159480_ok,t159481_ok,t159482_ok]
  decide +kernel
def t123078 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t123078_ok : checkTreeNode 11 72 11 [1,7,9,0,5,0,4,2,0,3] [10] [] t123078 = true := by
  decide +kernel
def t123077 : CertTree := (.conflictDup 3 5 7 9)
theorem t123077_ok : checkTreeNode 11 72 11 [1,8,0,5,7,0,4,2,10,3] [] [] t123077 = true := by
  decide +kernel
def t123076 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t123076_ok : checkTreeNode 11 72 11 [1,8,0,5,7,10,4,2,0,3] [] [] t123076 = true := by
  decide +kernel
def t123075 : CertTree := (.branch false t159477 [(5,t159478),(8,t159479)])
theorem t123075_ok : checkTreeNode 11 72 11 [1,8,10,5,7,0,4,2,0,3] [] [] t123075 = true := by
  dsimp only [t123075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159477_ok,t159478_ok,t159479_ok]
  decide +kernel
def t123074 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t123074_ok : checkTreeNode 11 72 11 [1,8,0,5,7,0,4,2,0,3] [10] [] t123074 = true := by
  decide +kernel
def t123073 : CertTree := (.conflictDup 1 3 7 10)
theorem t123073_ok : checkTreeNode 11 72 11 [1,8,7,5,0,0,4,2,10,3] [] [] t123073 = true := by
  decide +kernel
def t123072 : CertTree := (.conflictDup 0 3 5 8)
theorem t123072_ok : checkTreeNode 11 72 11 [1,8,7,5,0,10,4,2,0,3] [] [] t123072 = true := by
  decide +kernel
def t123071 : CertTree := (.conflictDup 1 3 3 5)
theorem t123071_ok : checkTreeNode 11 72 11 [1,8,7,5,10,0,4,2,0,3] [] [] t123071 = true := by
  decide +kernel
def t123070 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t123070_ok : checkTreeNode 11 72 11 [1,8,7,5,0,0,4,2,0,3] [10] [] t123070 = true := by
  decide +kernel
def t123069 : CertTree := (.conflictDup 5 7 8 10)
theorem t123069_ok : checkTreeNode 11 72 11 [1,7,0,5,0,9,4,2,10,3] [] [] t123069 = true := by
  decide +kernel
def t123068 : CertTree := (.conflictDup 3 5 5 8)
theorem t123068_ok : checkTreeNode 11 72 11 [1,7,0,5,10,9,4,2,0,3] [] [] t123068 = true := by
  decide +kernel
def t123067 : CertTree := (.conflictDup 2 4 5 8)
theorem t123067_ok : checkTreeNode 11 72 11 [1,7,10,5,0,9,4,2,0,3] [] [] t123067 = true := by
  decide +kernel
def t123066 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t123066_ok : checkTreeNode 11 72 11 [1,7,0,5,0,9,4,2,0,3] [10] [] t123066 = true := by
  decide +kernel
def t123065 : CertTree := (.branch false t159474 [(2,t159475),(5,t159476)])
theorem t123065_ok : checkTreeNode 11 72 11 [1,7,0,5,9,0,4,2,10,3] [] [] t123065 = true := by
  dsimp only [t123065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159474_ok,t159475_ok,t159476_ok]
  decide +kernel
def t123064 : CertTree := (.conflictDup 3 5 5 7)
theorem t123064_ok : checkTreeNode 11 72 11 [1,7,0,5,9,10,4,2,0,3] [] [] t123064 = true := by
  decide +kernel
def t123063 : CertTree := (.branch false t159471 [(5,t159472),(8,t159473)])
theorem t123063_ok : checkTreeNode 11 72 11 [1,7,10,5,9,0,4,2,0,3] [] [] t123063 = true := by
  dsimp only [t123063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159471_ok,t159472_ok,t159473_ok]
  decide +kernel
def t123062 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t123062_ok : checkTreeNode 11 72 11 [1,7,0,5,9,0,4,2,0,3] [10] [] t123062 = true := by
  decide +kernel
def t123061 : CertTree := (.conflictDup 1 3 6 9)
theorem t123061_ok : checkTreeNode 11 72 11 [1,7,9,5,0,0,4,2,10,3] [] [] t123061 = true := by
  decide +kernel
def t123060 : CertTree := (.conflictDup 1 3 5 8)
theorem t123060_ok : checkTreeNode 11 72 11 [1,7,9,5,0,10,4,2,0,3] [] [] t123060 = true := by
  decide +kernel
def t123059 : CertTree := (.branch false t159468 [(5,t159469),(8,t159470)])
theorem t123059_ok : checkTreeNode 11 72 11 [1,7,9,5,10,0,4,2,0,3] [] [] t123059 = true := by
  dsimp only [t123059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159468_ok,t159469_ok,t159470_ok]
  decide +kernel
def t123058 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t123058_ok : checkTreeNode 11 72 11 [1,7,9,5,0,0,4,2,0,3] [10] [] t123058 = true := by
  decide +kernel
def t123057 : CertTree := (.conflictDup 1 3 8 10)
theorem t123057_ok : checkTreeNode 11 72 11 [1,8,5,0,7,0,4,2,10,3] [] [] t123057 = true := by
  decide +kernel
def t123056 : CertTree := (.conflictDup 0 3 5 7)
theorem t123056_ok : checkTreeNode 11 72 11 [1,8,5,0,7,10,4,2,0,3] [] [] t123056 = true := by
  decide +kernel
def t123055 : CertTree := (.branch false t159465 [(5,t159466),(8,t159467)])
theorem t123055_ok : checkTreeNode 11 72 11 [1,8,5,10,7,0,4,2,0,3] [] [] t123055 = true := by
  dsimp only [t123055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159465_ok,t159466_ok,t159467_ok]
  decide +kernel
def t123054 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t123054_ok : checkTreeNode 11 72 11 [1,8,5,0,7,0,4,2,0,3] [10] [] t123054 = true := by
  decide +kernel
def t123053 : CertTree := (.conflictDup 1 3 8 10)
theorem t123053_ok : checkTreeNode 11 72 11 [1,8,5,7,0,0,4,2,10,3] [] [] t123053 = true := by
  decide +kernel
def t123052 : CertTree := (.conflictDup 0 3 5 7)
theorem t123052_ok : checkTreeNode 11 72 11 [1,8,5,7,0,10,4,2,0,3] [] [] t123052 = true := by
  decide +kernel
def t123051 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t123051_ok : checkTreeNode 11 72 11 [1,8,5,7,10,0,4,2,0,3] [] [] t123051 = true := by
  decide +kernel
def t123050 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t123050_ok : checkTreeNode 11 72 11 [1,8,5,7,0,0,4,2,0,3] [10] [] t123050 = true := by
  decide +kernel
def t123049 : CertTree := (.conflictDup 0 3 8 10)
theorem t123049_ok : checkTreeNode 11 72 11 [1,7,5,0,9,0,4,2,10,3] [] [] t123049 = true := by
  decide +kernel
def t123048 : CertTree := (.branch false t159462 [(3,t159463),(8,t159464)])
theorem t123048_ok : checkTreeNode 11 72 11 [1,7,5,0,9,10,4,2,0,3] [] [] t123048 = true := by
  dsimp only [t123048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159462_ok,t159463_ok,t159464_ok]
  decide +kernel
def t123047 : CertTree := (.branch false t159459 [(5,t159460),(8,t159461)])
theorem t123047_ok : checkTreeNode 11 72 11 [1,7,5,10,9,0,4,2,0,3] [] [] t123047 = true := by
  dsimp only [t123047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159459_ok,t159460_ok,t159461_ok]
  decide +kernel
def t123046 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t123046_ok : checkTreeNode 11 72 11 [1,7,5,0,9,0,4,2,0,3] [10] [] t123046 = true := by
  decide +kernel
def t123045 : CertTree := (.conflictDup 0 3 8 10)
theorem t123045_ok : checkTreeNode 11 72 11 [1,7,5,9,0,0,4,2,10,3] [] [] t123045 = true := by
  decide +kernel
def t123044 : CertTree := (.conflictDup 2 4 5 7)
theorem t123044_ok : checkTreeNode 11 72 11 [1,7,5,9,0,10,4,2,0,3] [] [] t123044 = true := by
  decide +kernel
def t123043 : CertTree := (.branch false t159456 [(5,t159457),(8,t159458)])
theorem t123043_ok : checkTreeNode 11 72 11 [1,7,5,9,10,0,4,2,0,3] [] [] t123043 = true := by
  dsimp only [t123043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159456_ok,t159457_ok,t159458_ok]
  decide +kernel
def t123042 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t123042_ok : checkTreeNode 11 72 11 [1,7,5,9,0,0,4,2,0,3] [10] [] t123042 = true := by
  decide +kernel
def t85000 : CertTree := (.dual 10002 [(833,p 0x99a314818a3122082),(834,p 0x89a314814a3122082)] [])
theorem t85000_ok : checkTreeNode 11 72 10 [1,0,3,4,0,0,5,9,2,6] [] [] t85000 = true := by
  decide +kernel
def t84999 : CertTree := (.branch false t123889 [(1,t123890),(4,t123891),(7,t123892)])
theorem t84999_ok : checkTreeNode 11 72 10 [1,0,3,4,0,9,5,0,2,6] [] [] t84999 = true := by
  dsimp only [t84999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123889_ok,t123890_ok,t123891_ok,t123892_ok]
  decide +kernel
def t84998 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t84998_ok : checkTreeNode 11 72 10 [1,0,3,4,9,0,5,0,2,6] [] [] t84998 = true := by
  decide +kernel
def t84997 : CertTree := (.dual 10001 [(1667,p 0xa92838f2c52902946),(1666,p 0x10840f2c52902946),(3334,p 0x318c)] [])
theorem t84997_ok : checkTreeNode 11 72 10 [1,9,3,4,0,0,5,0,2,6] [] [] t84997 = true := by
  decide +kernel
def t84996 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t84996_ok : checkTreeNode 11 72 10 [1,0,3,4,0,0,5,0,2,6] [9] [] t84996 = true := by
  decide +kernel
def t84995 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t84995_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,0,9,2,6] [] [] t84995 = true := by
  decide +kernel
def t84994 : CertTree := (.branch false t123885 [(1,t123886),(4,t123887),(7,t123888)])
theorem t84994_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,9,0,2,6] [] [] t84994 = true := by
  dsimp only [t84994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123885_ok,t123886_ok,t123887_ok,t123888_ok]
  decide +kernel
def t84993 : CertTree := (.dual 10000 [(385,p 0x2aa92730739439c81ce3162882),(1153,p 0x55320e6122082),(385,p 0x39ce)] [])
theorem t84993_ok : checkTreeNode 11 72 10 [1,0,3,4,9,5,0,0,2,6] [] [] t84993 = true := by
  decide +kernel
def t84992 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t84992_ok : checkTreeNode 11 72 10 [1,9,3,4,0,5,0,0,2,6] [] [] t84992 = true := by
  decide +kernel
def t84991 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t84991_ok : checkTreeNode 11 72 10 [1,0,3,4,0,5,0,0,2,6] [9] [] t84991 = true := by
  decide +kernel
def t84482 : CertTree := (.conflictDup 3 5 8 10)
theorem t84482_ok : checkTreeNode 11 72 10 [1,0,8,7,5,0,4,2,9,3] [] [] t84482 = true := by
  decide +kernel
def t84481 : CertTree := (.conflictDup 2 4 5 8)
theorem t84481_ok : checkTreeNode 11 72 10 [1,0,8,7,5,9,4,2,0,3] [] [] t84481 = true := by
  decide +kernel
def t84480 : CertTree := (.advance 0 2 t123099)
theorem t84480_ok : checkTreeNode 11 72 10 [1,9,8,7,5,0,4,2,0,3] [] [] t84480 = true := by
  dsimp only [t84480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123099_ok]
  decide +kernel
def t84479 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84479_ok : checkTreeNode 11 72 10 [1,0,8,7,5,0,4,2,0,3] [9] [] t84479 = true := by
  decide +kernel
def t84478 : CertTree := (.branch false t123095 [(2,t123096),(5,t123097),(8,t123098)])
theorem t84478_ok : checkTreeNode 11 72 10 [1,8,0,7,5,0,4,2,0,3] [] [] t84478 = true := by
  dsimp only [t84478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123095_ok,t123096_ok,t123097_ok,t123098_ok]
  decide +kernel
def t84477 : CertTree := (.conflictDup 2 4 6 9)
theorem t84477_ok : checkTreeNode 11 72 10 [1,0,7,8,5,0,4,2,9,3] [] [] t84477 = true := by
  decide +kernel
def t84476 : CertTree := (.conflictDup 2 4 5 8)
theorem t84476_ok : checkTreeNode 11 72 10 [1,0,7,8,5,9,4,2,0,3] [] [] t84476 = true := by
  decide +kernel
def t84475 : CertTree := (.advance 0 2 t123094)
theorem t84475_ok : checkTreeNode 11 72 10 [1,9,7,8,5,0,4,2,0,3] [] [] t84475 = true := by
  dsimp only [t84475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123094_ok]
  decide +kernel
def t84474 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84474_ok : checkTreeNode 11 72 10 [1,0,7,8,5,0,4,2,0,3] [9] [] t84474 = true := by
  decide +kernel
def t84473 : CertTree := (.branch false t123090 [(3,t123091),(5,t123092),(8,t123093)])
theorem t84473_ok : checkTreeNode 11 72 10 [1,8,7,0,5,0,4,2,0,3] [] [] t84473 = true := by
  dsimp only [t84473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123090_ok,t123091_ok,t123092_ok,t123093_ok]
  decide +kernel
def t84472 : CertTree := (.dual 5 [(1,p 0x88c628b24318818c2),(1,p 0x18c61618c6)] [])
theorem t84472_ok : checkTreeNode 11 72 10 [1,7,0,0,5,0,4,2,9,3] [] [] t84472 = true := by
  decide +kernel
def t84471 : CertTree := (.branch false t123086 [(2,t123087),(3,t123088),(8,t123089)])
theorem t84471_ok : checkTreeNode 11 72 10 [1,7,0,0,5,9,4,2,0,3] [] [] t84471 = true := by
  dsimp only [t84471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123086_ok,t123087_ok,t123088_ok,t123089_ok]
  decide +kernel
def t84470 : CertTree := (.branch false t123082 [(2,t123083),(5,t123084),(8,t123085)])
theorem t84470_ok : checkTreeNode 11 72 10 [1,7,0,9,5,0,4,2,0,3] [] [] t84470 = true := by
  dsimp only [t84470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123082_ok,t123083_ok,t123084_ok,t123085_ok]
  decide +kernel
def t84469 : CertTree := (.branch false t123078 [(3,t123079),(5,t123080),(8,t123081)])
theorem t84469_ok : checkTreeNode 11 72 10 [1,7,9,0,5,0,4,2,0,3] [] [] t84469 = true := by
  dsimp only [t84469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123078_ok,t123079_ok,t123080_ok,t123081_ok]
  decide +kernel
def t84468 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t84468_ok : checkTreeNode 11 72 10 [1,7,0,0,5,0,4,2,0,3] [9] [] t84468 = true := by
  decide +kernel
def t84467 : CertTree := (.conflictDup 3 5 8 10)
theorem t84467_ok : checkTreeNode 11 72 10 [1,0,8,5,7,0,4,2,9,3] [] [] t84467 = true := by
  decide +kernel
def t84466 : CertTree := (.conflictDup 2 4 5 7)
theorem t84466_ok : checkTreeNode 11 72 10 [1,0,8,5,7,9,4,2,0,3] [] [] t84466 = true := by
  decide +kernel
def t84465 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e4483143188),(556,p 0x2a5250292722318a)] [])
theorem t84465_ok : checkTreeNode 11 72 10 [1,9,8,5,7,0,4,2,0,3] [] [] t84465 = true := by
  decide +kernel
def t84464 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84464_ok : checkTreeNode 11 72 10 [1,0,8,5,7,0,4,2,0,3] [9] [] t84464 = true := by
  decide +kernel
def t84463 : CertTree := (.branch false t123074 [(2,t123075),(5,t123076),(8,t123077)])
theorem t84463_ok : checkTreeNode 11 72 10 [1,8,0,5,7,0,4,2,0,3] [] [] t84463 = true := by
  dsimp only [t84463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123074_ok,t123075_ok,t123076_ok,t123077_ok]
  decide +kernel
def t84462 : CertTree := (.conflictDup 2 4 8 10)
theorem t84462_ok : checkTreeNode 11 72 10 [1,0,7,5,8,0,4,2,9,3] [] [] t84462 = true := by
  decide +kernel
def t84461 : CertTree := (.conflictDup 3 5 5 7)
theorem t84461_ok : checkTreeNode 11 72 10 [1,0,7,5,8,9,4,2,0,3] [] [] t84461 = true := by
  decide +kernel
def t84460 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t84460_ok : checkTreeNode 11 72 10 [1,9,7,5,8,0,4,2,0,3] [] [] t84460 = true := by
  decide +kernel
def t84459 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84459_ok : checkTreeNode 11 72 10 [1,0,7,5,8,0,4,2,0,3] [9] [] t84459 = true := by
  decide +kernel
def t84458 : CertTree := (.branch false t123070 [(4,t123071),(5,t123072),(8,t123073)])
theorem t84458_ok : checkTreeNode 11 72 10 [1,8,7,5,0,0,4,2,0,3] [] [] t84458 = true := by
  dsimp only [t84458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123070_ok,t123071_ok,t123072_ok,t123073_ok]
  decide +kernel
def t84457 : CertTree := (.dual 9 [(2,p 0x896294824318818c2),(1,p 0x112c529018c6)] [])
theorem t84457_ok : checkTreeNode 11 72 10 [1,7,0,5,0,0,4,2,9,3] [] [] t84457 = true := by
  decide +kernel
def t84456 : CertTree := (.branch false t123066 [(2,t123067),(4,t123068),(8,t123069)])
theorem t84456_ok : checkTreeNode 11 72 10 [1,7,0,5,0,9,4,2,0,3] [] [] t84456 = true := by
  dsimp only [t84456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123066_ok,t123067_ok,t123068_ok,t123069_ok]
  decide +kernel
def t84455 : CertTree := (.branch false t123062 [(2,t123063),(5,t123064),(8,t123065)])
theorem t84455_ok : checkTreeNode 11 72 10 [1,7,0,5,9,0,4,2,0,3] [] [] t84455 = true := by
  dsimp only [t84455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123062_ok,t123063_ok,t123064_ok,t123065_ok]
  decide +kernel
def t84454 : CertTree := (.branch false t123058 [(4,t123059),(5,t123060),(8,t123061)])
theorem t84454_ok : checkTreeNode 11 72 10 [1,7,9,5,0,0,4,2,0,3] [] [] t84454 = true := by
  dsimp only [t84454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123058_ok,t123059_ok,t123060_ok,t123061_ok]
  decide +kernel
def t84453 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t84453_ok : checkTreeNode 11 72 10 [1,7,0,5,0,0,4,2,0,3] [9] [] t84453 = true := by
  decide +kernel
def t84452 : CertTree := (.conflictDup 3 5 6 9)
theorem t84452_ok : checkTreeNode 11 72 10 [1,0,5,8,7,0,4,2,9,3] [] [] t84452 = true := by
  decide +kernel
def t84451 : CertTree := (.conflictDup 3 5 5 8)
theorem t84451_ok : checkTreeNode 11 72 10 [1,0,5,8,7,9,4,2,0,3] [] [] t84451 = true := by
  decide +kernel
def t84450 : CertTree := (.conflictDup 0 3 3 5)
theorem t84450_ok : checkTreeNode 11 72 10 [1,9,5,8,7,0,4,2,0,3] [] [] t84450 = true := by
  decide +kernel
def t84449 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84449_ok : checkTreeNode 11 72 10 [1,0,5,8,7,0,4,2,0,3] [9] [] t84449 = true := by
  decide +kernel
def t84448 : CertTree := (.branch false t123054 [(3,t123055),(5,t123056),(8,t123057)])
theorem t84448_ok : checkTreeNode 11 72 10 [1,8,5,0,7,0,4,2,0,3] [] [] t84448 = true := by
  dsimp only [t84448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123054_ok,t123055_ok,t123056_ok,t123057_ok]
  decide +kernel
def t84447 : CertTree := (.conflictDup 2 4 8 10)
theorem t84447_ok : checkTreeNode 11 72 10 [1,0,5,7,8,0,4,2,9,3] [] [] t84447 = true := by
  decide +kernel
def t84446 : CertTree := (.conflictDup 3 5 5 8)
theorem t84446_ok : checkTreeNode 11 72 10 [1,0,5,7,8,9,4,2,0,3] [] [] t84446 = true := by
  decide +kernel
def t84445 : CertTree := (.conflictDup 0 3 3 5)
theorem t84445_ok : checkTreeNode 11 72 10 [1,9,5,7,8,0,4,2,0,3] [] [] t84445 = true := by
  decide +kernel
def t84444 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84444_ok : checkTreeNode 11 72 10 [1,0,5,7,8,0,4,2,0,3] [9] [] t84444 = true := by
  decide +kernel
def t84443 : CertTree := (.branch false t123050 [(4,t123051),(5,t123052),(8,t123053)])
theorem t84443_ok : checkTreeNode 11 72 10 [1,8,5,7,0,0,4,2,0,3] [] [] t84443 = true := by
  dsimp only [t84443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123050_ok,t123051_ok,t123052_ok,t123053_ok]
  decide +kernel
def t84442 : CertTree := (.conflictDup 1 3 8 10)
theorem t84442_ok : checkTreeNode 11 72 10 [1,7,5,0,0,0,4,2,9,3] [] [] t84442 = true := by
  decide +kernel
def t84441 : CertTree := (.conflictDup 0 3 5 7)
theorem t84441_ok : checkTreeNode 11 72 10 [1,7,5,0,0,9,4,2,0,3] [] [] t84441 = true := by
  decide +kernel
def t84440 : CertTree := (.branch false t123046 [(3,t123047),(5,t123048),(8,t123049)])
theorem t84440_ok : checkTreeNode 11 72 10 [1,7,5,0,9,0,4,2,0,3] [] [] t84440 = true := by
  dsimp only [t84440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123046_ok,t123047_ok,t123048_ok,t123049_ok]
  decide +kernel
def t84439 : CertTree := (.branch false t123042 [(4,t123043),(5,t123044),(8,t123045)])
theorem t84439_ok : checkTreeNode 11 72 10 [1,7,5,9,0,0,4,2,0,3] [] [] t84439 = true := by
  dsimp only [t84439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123042_ok,t123043_ok,t123044_ok,t123045_ok]
  decide +kernel
def t84438 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t84438_ok : checkTreeNode 11 72 10 [1,7,5,0,0,0,4,2,0,3] [9] [] t84438 = true := by
  decide +kernel
def t50790 : CertTree := (.branch false t84996 [(1,t84997),(4,t84998),(5,t84999),(7,t85000)])
theorem t50790_ok : checkTreeNode 11 72 9 [1,0,3,4,0,0,5,0,2,6] [] [] t50790 = true := by
  dsimp only [t50790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84996_ok,t84997_ok,t84998_ok,t84999_ok,t85000_ok]
  decide +kernel
def t50789 : CertTree := (.branch false t84991 [(1,t84992),(4,t84993),(6,t84994),(7,t84995)])
theorem t50789_ok : checkTreeNode 11 72 9 [1,0,3,4,0,5,0,0,2,6] [] [] t50789 = true := by
  dsimp only [t50789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84991_ok,t84992_ok,t84993_ok,t84994_ok,t84995_ok]
  decide +kernel
def t50447 : CertTree := (.dual 2 [(1,p 0x34631448a1082)] [])
theorem t50447_ok : checkTreeNode 11 72 9 [1,0,0,7,5,0,4,2,8,3] [] [] t50447 = true := by
  decide +kernel
def t50446 : CertTree := (.conflictDup 3 5 5 7)
theorem t50446_ok : checkTreeNode 11 72 9 [1,0,0,7,5,8,4,2,0,3] [] [] t50446 = true := by
  decide +kernel
def t50445 : CertTree := (.branch false t84479 [(1,t84480),(5,t84481),(8,t84482)])
theorem t50445_ok : checkTreeNode 11 72 9 [1,0,8,7,5,0,4,2,0,3] [] [] t50445 = true := by
  dsimp only [t50445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84479_ok,t84480_ok,t84481_ok,t84482_ok]
  decide +kernel
def t50444 : CertTree := (.advance 0 2 t84478)
theorem t50444_ok : checkTreeNode 11 72 9 [1,8,0,7,5,0,4,2,0,3] [] [] t50444 = true := by
  dsimp only [t50444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84478_ok]
  decide +kernel
def t50443 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t50443_ok : checkTreeNode 11 72 9 [1,0,0,7,5,0,4,2,0,3] [8] [] t50443 = true := by
  decide +kernel
def t50442 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t50442_ok : checkTreeNode 11 72 9 [1,0,7,0,5,0,4,2,8,3] [] [] t50442 = true := by
  decide +kernel
def t50441 : CertTree := (.dual 10001 [(1176,p 0x15292814938d1483122082),(589,p 0x15292812938b10830e1882)] [])
theorem t50441_ok : checkTreeNode 11 72 9 [1,0,7,0,5,8,4,2,0,3] [] [] t50441 = true := by
  decide +kernel
def t50440 : CertTree := (.branch false t84474 [(1,t84475),(5,t84476),(8,t84477)])
theorem t50440_ok : checkTreeNode 11 72 9 [1,0,7,8,5,0,4,2,0,3] [] [] t50440 = true := by
  dsimp only [t50440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84474_ok,t84475_ok,t84476_ok,t84477_ok]
  decide +kernel
def t50439 : CertTree := (.advance 0 2 t84473)
theorem t50439_ok : checkTreeNode 11 72 9 [1,8,7,0,5,0,4,2,0,3] [] [] t50439 = true := by
  dsimp only [t50439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84473_ok]
  decide +kernel
def t50438 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t50438_ok : checkTreeNode 11 72 9 [1,0,7,0,5,0,4,2,0,3] [8] [] t50438 = true := by
  decide +kernel
def t50437 : CertTree := (.branch false t84468 [(2,t84469),(3,t84470),(5,t84471),(8,t84472)])
theorem t50437_ok : checkTreeNode 11 72 9 [1,7,0,0,5,0,4,2,0,3] [] [] t50437 = true := by
  dsimp only [t50437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84468_ok,t84469_ok,t84470_ok,t84471_ok,t84472_ok]
  decide +kernel
def t50436 : CertTree := (.dual 2 [(1,p 0x34631448a1082)] [])
theorem t50436_ok : checkTreeNode 11 72 9 [1,0,0,5,7,0,4,2,8,3] [] [] t50436 = true := by
  decide +kernel
def t50435 : CertTree := (.conflictDup 3 5 5 7)
theorem t50435_ok : checkTreeNode 11 72 9 [1,0,0,5,7,8,4,2,0,3] [] [] t50435 = true := by
  decide +kernel
def t50434 : CertTree := (.branch false t84464 [(1,t84465),(5,t84466),(8,t84467)])
theorem t50434_ok : checkTreeNode 11 72 9 [1,0,8,5,7,0,4,2,0,3] [] [] t50434 = true := by
  dsimp only [t50434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84464_ok,t84465_ok,t84466_ok,t84467_ok]
  decide +kernel
def t50433 : CertTree := (.advance 0 2 t84463)
theorem t50433_ok : checkTreeNode 11 72 9 [1,8,0,5,7,0,4,2,0,3] [] [] t50433 = true := by
  dsimp only [t50433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84463_ok]
  decide +kernel
def t50432 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t50432_ok : checkTreeNode 11 72 9 [1,0,0,5,7,0,4,2,0,3] [8] [] t50432 = true := by
  decide +kernel
def t50431 : CertTree := (.dual 2 [(1,p 0x3cb14a40a1082)] [])
theorem t50431_ok : checkTreeNode 11 72 9 [1,0,7,5,0,0,4,2,8,3] [] [] t50431 = true := by
  decide +kernel
def t50430 : CertTree := (.conflictDup 2 4 5 7)
theorem t50430_ok : checkTreeNode 11 72 9 [1,0,7,5,0,8,4,2,0,3] [] [] t50430 = true := by
  decide +kernel
def t50429 : CertTree := (.branch false t84459 [(1,t84460),(5,t84461),(8,t84462)])
theorem t50429_ok : checkTreeNode 11 72 9 [1,0,7,5,8,0,4,2,0,3] [] [] t50429 = true := by
  dsimp only [t50429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84459_ok,t84460_ok,t84461_ok,t84462_ok]
  decide +kernel
def t50428 : CertTree := (.advance 0 2 t84458)
theorem t50428_ok : checkTreeNode 11 72 9 [1,8,7,5,0,0,4,2,0,3] [] [] t50428 = true := by
  dsimp only [t50428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84458_ok]
  decide +kernel
def t50427 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t50427_ok : checkTreeNode 11 72 9 [1,0,7,5,0,0,4,2,0,3] [8] [] t50427 = true := by
  decide +kernel
def t50426 : CertTree := (.branch false t84453 [(2,t84454),(4,t84455),(5,t84456),(8,t84457)])
theorem t50426_ok : checkTreeNode 11 72 9 [1,7,0,5,0,0,4,2,0,3] [] [] t50426 = true := by
  dsimp only [t50426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84453_ok,t84454_ok,t84455_ok,t84456_ok,t84457_ok]
  decide +kernel
def t50425 : CertTree := (.conflictDup 5 7 8 10)
theorem t50425_ok : checkTreeNode 11 72 9 [1,0,5,0,0,7,4,2,8,3] [] [] t50425 = true := by
  decide +kernel
def t50424 : CertTree := (.dual 10001 [(1176,p 0x15292814938d1483122082),(589,p 0x15292812938b10830e1882)] [])
theorem t50424_ok : checkTreeNode 11 72 9 [1,0,5,0,8,7,4,2,0,3] [] [] t50424 = true := by
  decide +kernel
def t50423 : CertTree := (.conflictDup 2 4 5 8)
theorem t50423_ok : checkTreeNode 11 72 9 [1,0,5,8,0,7,4,2,0,3] [] [] t50423 = true := by
  decide +kernel
def t50422 : CertTree := (.conflictDup 1 3 5 8)
theorem t50422_ok : checkTreeNode 11 72 9 [1,8,5,0,0,7,4,2,0,3] [] [] t50422 = true := by
  decide +kernel
def t50421 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t50421_ok : checkTreeNode 11 72 9 [1,0,5,0,0,7,4,2,0,3] [8] [] t50421 = true := by
  decide +kernel
def t50420 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t50420_ok : checkTreeNode 11 72 9 [1,0,5,0,7,0,4,2,8,3] [] [] t50420 = true := by
  decide +kernel
def t50419 : CertTree := (.dual 10001 [(1176,p 0x15292814938d1483122082),(589,p 0x15292812938b10830e1882)] [])
theorem t50419_ok : checkTreeNode 11 72 9 [1,0,5,0,7,8,4,2,0,3] [] [] t50419 = true := by
  decide +kernel
def t50418 : CertTree := (.branch false t84449 [(1,t84450),(5,t84451),(8,t84452)])
theorem t50418_ok : checkTreeNode 11 72 9 [1,0,5,8,7,0,4,2,0,3] [] [] t50418 = true := by
  dsimp only [t50418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84449_ok,t84450_ok,t84451_ok,t84452_ok]
  decide +kernel
def t50417 : CertTree := (.advance 0 2 t84448)
theorem t50417_ok : checkTreeNode 11 72 9 [1,8,5,0,7,0,4,2,0,3] [] [] t50417 = true := by
  dsimp only [t50417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84448_ok]
  decide +kernel
def t50416 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t50416_ok : checkTreeNode 11 72 9 [1,0,5,0,7,0,4,2,0,3] [8] [] t50416 = true := by
  decide +kernel
def t50415 : CertTree := (.dual 2 [(1,p 0x3cb14a40a1082)] [])
theorem t50415_ok : checkTreeNode 11 72 9 [1,0,5,7,0,0,4,2,8,3] [] [] t50415 = true := by
  decide +kernel
def t50414 : CertTree := (.conflictDup 2 4 5 7)
theorem t50414_ok : checkTreeNode 11 72 9 [1,0,5,7,0,8,4,2,0,3] [] [] t50414 = true := by
  decide +kernel
def t50413 : CertTree := (.branch false t84444 [(1,t84445),(5,t84446),(8,t84447)])
theorem t50413_ok : checkTreeNode 11 72 9 [1,0,5,7,8,0,4,2,0,3] [] [] t50413 = true := by
  dsimp only [t50413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84444_ok,t84445_ok,t84446_ok,t84447_ok]
  decide +kernel
def t50412 : CertTree := (.advance 0 2 t84443)
theorem t50412_ok : checkTreeNode 11 72 9 [1,8,5,7,0,0,4,2,0,3] [] [] t50412 = true := by
  dsimp only [t50412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84443_ok]
  decide +kernel
def t50411 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t50411_ok : checkTreeNode 11 72 9 [1,0,5,7,0,0,4,2,0,3] [8] [] t50411 = true := by
  decide +kernel
def t50410 : CertTree := (.branch false t84438 [(3,t84439),(4,t84440),(5,t84441),(8,t84442)])
theorem t50410_ok : checkTreeNode 11 72 9 [1,7,5,0,0,0,4,2,0,3] [] [] t50410 = true := by
  dsimp only [t50410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84438_ok,t84439_ok,t84440_ok,t84441_ok,t84442_ok]
  decide +kernel
def t26003 : CertTree := (.advance 8 10 t50790)
theorem t26003_ok : checkTreeNode 11 72 8 [1,0,3,4,0,0,5,0,2,6] [] [] t26003 = true := by
  dsimp only [t26003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50790_ok]
  decide +kernel
def t26002 : CertTree := (.advance 8 10 t50789)
theorem t26002_ok : checkTreeNode 11 72 8 [1,0,3,4,0,5,0,0,2,6] [] [] t26002 = true := by
  dsimp only [t26002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50789_ok]
  decide +kernel
def t25864 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(555,p 0xf18c51638a1082),(1111,p 0x1638a1082)] [])
theorem t25864_ok : checkTreeNode 11 72 8 [1,0,0,0,5,0,4,2,7,3] [] [] t25864 = true := by
  decide +kernel
def t25863 : CertTree := (.dual 10000 [(98,p 0xa94940a49c524c2925226962882),(588,p 0x54a4a0524e29261e6962882),(98,p 0x54a4a0524e29261e58e1882),(883,p 0x1529281638e1882)] [])
theorem t25863_ok : checkTreeNode 11 72 8 [1,0,0,0,5,7,4,2,0,3] [] [] t25863 = true := by
  decide +kernel
def t25862 : CertTree := (.branch false t50443 [(1,t50444),(2,t50445),(5,t50446),(8,t50447)])
theorem t25862_ok : checkTreeNode 11 72 8 [1,0,0,7,5,0,4,2,0,3] [] [] t25862 = true := by
  dsimp only [t25862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50443_ok,t50444_ok,t50445_ok,t50446_ok,t50447_ok]
  decide +kernel
def t25861 : CertTree := (.branch false t50438 [(1,t50439),(3,t50440),(5,t50441),(8,t50442)])
theorem t25861_ok : checkTreeNode 11 72 8 [1,0,7,0,5,0,4,2,0,3] [] [] t25861 = true := by
  dsimp only [t25861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50438_ok,t50439_ok,t50440_ok,t50441_ok,t50442_ok]
  decide +kernel
def t25860 : CertTree := (.advance 0 2 t50437)
theorem t25860_ok : checkTreeNode 11 72 8 [1,7,0,0,5,0,4,2,0,3] [] [] t25860 = true := by
  dsimp only [t25860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50437_ok]
  decide +kernel
def t25859 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t25859_ok : checkTreeNode 11 72 8 [1,0,0,0,5,0,4,2,0,3] [7] [] t25859 = true := by
  decide +kernel
def t25858 : CertTree := (.dual 9999 [(769,p 0x133c62905922082),(769,p 0x1134529048a1082),(1539,p 0xd2c529048a1082)] [])
theorem t25858_ok : checkTreeNode 11 72 8 [1,0,0,5,0,0,4,2,7,3] [] [] t25858 = true := by
  decide +kernel
def t25857 : CertTree := (.dual 5001 [(521,p 0xa94940a49c524c4482905922082),(104,p 0xa94940a49c524c3452904922082),(625,p 0x38a1082)] [])
theorem t25857_ok : checkTreeNode 11 72 8 [1,0,0,5,0,7,4,2,0,3] [] [] t25857 = true := by
  decide +kernel
def t25856 : CertTree := (.branch false t50432 [(1,t50433),(2,t50434),(5,t50435),(8,t50436)])
theorem t25856_ok : checkTreeNode 11 72 8 [1,0,0,5,7,0,4,2,0,3] [] [] t25856 = true := by
  dsimp only [t25856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50432_ok,t50433_ok,t50434_ok,t50435_ok,t50436_ok]
  decide +kernel
def t25855 : CertTree := (.branch false t50427 [(1,t50428),(4,t50429),(5,t50430),(8,t50431)])
theorem t25855_ok : checkTreeNode 11 72 8 [1,0,7,5,0,0,4,2,0,3] [] [] t25855 = true := by
  dsimp only [t25855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50427_ok,t50428_ok,t50429_ok,t50430_ok,t50431_ok]
  decide +kernel
def t25854 : CertTree := (.advance 0 2 t50426)
theorem t25854_ok : checkTreeNode 11 72 8 [1,7,0,5,0,0,4,2,0,3] [] [] t25854 = true := by
  dsimp only [t25854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50426_ok]
  decide +kernel
def t25853 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t25853_ok : checkTreeNode 11 72 8 [1,0,0,5,0,0,4,2,0,3] [7] [] t25853 = true := by
  decide +kernel
def t25852 : CertTree := (.dual 4 [(1,p 0x1134b14830e1882)] [])
theorem t25852_ok : checkTreeNode 11 72 8 [1,0,5,0,0,0,4,2,7,3] [] [] t25852 = true := by
  decide +kernel
def t25851 : CertTree := (.branch false t50421 [(1,t50422),(3,t50423),(4,t50424),(8,t50425)])
theorem t25851_ok : checkTreeNode 11 72 8 [1,0,5,0,0,7,4,2,0,3] [] [] t25851 = true := by
  dsimp only [t25851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50421_ok,t50422_ok,t50423_ok,t50424_ok,t50425_ok]
  decide +kernel
def t25850 : CertTree := (.branch false t50416 [(1,t50417),(3,t50418),(5,t50419),(8,t50420)])
theorem t25850_ok : checkTreeNode 11 72 8 [1,0,5,0,7,0,4,2,0,3] [] [] t25850 = true := by
  dsimp only [t25850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50416_ok,t50417_ok,t50418_ok,t50419_ok,t50420_ok]
  decide +kernel
def t25849 : CertTree := (.branch false t50411 [(1,t50412),(4,t50413),(5,t50414),(8,t50415)])
theorem t25849_ok : checkTreeNode 11 72 8 [1,0,5,7,0,0,4,2,0,3] [] [] t25849 = true := by
  dsimp only [t25849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50411_ok,t50412_ok,t50413_ok,t50414_ok,t50415_ok]
  decide +kernel
def t25848 : CertTree := (.advance 0 2 t50410)
theorem t25848_ok : checkTreeNode 11 72 8 [1,7,5,0,0,0,4,2,0,3] [] [] t25848 = true := by
  dsimp only [t25848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50410_ok]
  decide +kernel
def t25847 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t25847_ok : checkTreeNode 11 72 8 [1,0,5,0,0,0,4,2,0,3] [7] [] t25847 = true := by
  decide +kernel
def t10558 : CertTree := (.advance 2 4 t26003)
theorem t10558_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,5,0,2,6] [] [] t10558 = true := by
  dsimp only [t10558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26003_ok]
  decide +kernel
def t10557 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394818a3162882),(2,p 0x15294914a40a51c89e314814a3122082),(2,p 0x54a52452903cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t10557_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,5,6,2,0] [] [] t10557 = true := by
  decide +kernel
def t10556 : CertTree := (.dual 10000 [(385,p 0x1529492a520e25061e39481ca3162882),(1153,p 0x1529492a4a0e21061a314814a3122082),(5000,p 0x5294)] [])
theorem t10556_ok : checkTreeNode 11 72 7 [1,0,3,4,0,6,5,0,2,0] [] [] t10556 = true := by
  decide +kernel
def t10555 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10555_ok : checkTreeNode 11 72 7 [1,0,3,4,6,0,5,0,2,0] [] [] t10555 = true := by
  decide +kernel
def t10554 : CertTree := (.conflictDup 0 2 2 4)
theorem t10554_ok : checkTreeNode 11 72 7 [1,6,3,4,0,0,5,0,2,0] [] [] t10554 = true := by
  decide +kernel
def t10553 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t10553_ok : checkTreeNode 11 72 7 [1,0,3,4,0,0,5,0,2,0] [6] [] t10553 = true := by
  decide +kernel
def t10552 : CertTree := (.advance 2 4 t26002)
theorem t10552_ok : checkTreeNode 11 72 7 [1,0,3,4,0,5,0,0,2,6] [] [] t10552 = true := by
  dsimp only [t10552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26002_ok]
  decide +kernel
def t10551 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t10551_ok : checkTreeNode 11 72 7 [1,0,3,4,0,5,0,6,2,0] [] [] t10551 = true := by
  decide +kernel
def t10550 : CertTree := (.dual 10000 [(385,p 0x1529492a520e25061e39481ca3162882),(1153,p 0x1529492a4a0e21061a314814a3122082),(5000,p 0x5294)] [])
theorem t10550_ok : checkTreeNode 11 72 7 [1,0,3,4,0,5,6,0,2,0] [] [] t10550 = true := by
  decide +kernel
def t10549 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t10549_ok : checkTreeNode 11 72 7 [1,0,3,4,6,5,0,0,2,0] [] [] t10549 = true := by
  decide +kernel
def t10548 : CertTree := (.conflictDup 0 2 2 4)
theorem t10548_ok : checkTreeNode 11 72 7 [1,6,3,4,0,5,0,0,2,0] [] [] t10548 = true := by
  decide +kernel
def t10547 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t10547_ok : checkTreeNode 11 72 7 [1,0,3,4,0,5,0,0,2,0] [6] [] t10547 = true := by
  decide +kernel
def t10500 : CertTree := (.branch false t25859 [(1,t25860),(2,t25861),(3,t25862),(5,t25863),(8,t25864)])
theorem t10500_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,4,2,0,3] [] [] t10500 = true := by
  dsimp only [t10500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25859_ok,t25860_ok,t25861_ok,t25862_ok,t25863_ok,t25864_ok]
  decide +kernel
def t10499 : CertTree := (.branch false t25853 [(1,t25854),(2,t25855),(4,t25856),(5,t25857),(8,t25858)])
theorem t10499_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,4,2,0,3] [] [] t10499 = true := by
  dsimp only [t10499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25853_ok,t25854_ok,t25855_ok,t25856_ok,t25857_ok,t25858_ok]
  decide +kernel
def t10498 : CertTree := (.branch false t25847 [(1,t25848),(3,t25849),(4,t25850),(5,t25851),(8,t25852)])
theorem t10498_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,4,2,0,3] [] [] t10498 = true := by
  dsimp only [t10498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25847_ok,t25848_ok,t25849_ok,t25850_ok,t25851_ok,t25852_ok]
  decide +kernel
def t3318 : CertTree := (.conflictDup 2 4 8 10)
theorem t3318_ok : checkTreeNode 11 72 6 [1,0,3,4,0,0,0,0,2,5] [] [] t3318 = true := by
  decide +kernel
def t3317 : CertTree := (.conflictDup 2 4 7 9)
theorem t3317_ok : checkTreeNode 11 72 6 [1,0,3,4,0,0,0,5,2,0] [] [] t3317 = true := by
  decide +kernel
def t3316 : CertTree := (.branch false t10553 [(1,t10554),(4,t10555),(5,t10556),(7,t10557),(9,t10558)])
theorem t3316_ok : checkTreeNode 11 72 6 [1,0,3,4,0,0,5,0,2,0] [] [] t3316 = true := by
  dsimp only [t3316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10553_ok,t10554_ok,t10555_ok,t10556_ok,t10557_ok,t10558_ok]
  decide +kernel
def t3315 : CertTree := (.branch false t10547 [(1,t10548),(4,t10549),(6,t10550),(7,t10551),(9,t10552)])
theorem t3315_ok : checkTreeNode 11 72 6 [1,0,3,4,0,5,0,0,2,0] [] [] t3315 = true := by
  dsimp only [t3315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10547_ok,t10548_ok,t10549_ok,t10550_ok,t10551_ok,t10552_ok]
  decide +kernel
def t3314 : CertTree := (.dual 10001 [(313,p 0x2a52925554c7314398818c3162882),(937,p 0x2a52925553c7314398818c3162882),(625,p 0x54a524a9e318c)] [])
theorem t3314_ok : checkTreeNode 11 72 6 [1,0,3,4,5,0,0,0,2,0] [] [] t3314 = true := by
  decide +kernel
def t3313 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t3313_ok : checkTreeNode 11 72 6 [1,5,3,4,0,0,0,0,2,0] [] [] t3313 = true := by
  decide +kernel
def t3312 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394818a3162882),(2,p 0x54a524aaa89e314814a3122082),(2,p 0x2a529254f3cd14a40e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t3312_ok : checkTreeNode 11 72 6 [1,0,3,4,0,0,0,0,2,0] [5] [] t3312 = true := by
  decide +kernel
def t3296 : CertTree := (.dual 40 [(1,p 0x2a79648e1882),(4,p 0x1e69648e1882),(1,p 0x1e69648a1082),(4,p 0x1e59648a1082),(5,p 0x1e59638a1082)] [])
theorem t3296_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,4,2,5,3] [] [] t3296 = true := by
  decide +kernel
def t3295 : CertTree := (.dual 10001 [(435,p 0x15292814938a4988a26922082),(652,p 0x15292814938a49889a4922082),(435,p 0x5494a069248e1882),(869,p 0x59238a1082)] [])
theorem t3295_ok : checkTreeNode 11 72 6 [1,0,0,0,0,5,4,2,0,3] [] [] t3295 = true := by
  decide +kernel
def t3294 : CertTree := (.advance 6 8 t10500)
theorem t3294_ok : checkTreeNode 11 72 6 [1,0,0,0,5,0,4,2,0,3] [] [] t3294 = true := by
  dsimp only [t3294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10500_ok]
  decide +kernel
def t3293 : CertTree := (.advance 6 8 t10499)
theorem t3293_ok : checkTreeNode 11 72 6 [1,0,0,5,0,0,4,2,0,3] [] [] t3293 = true := by
  dsimp only [t3293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10499_ok]
  decide +kernel
def t3292 : CertTree := (.advance 6 8 t10498)
theorem t3292_ok : checkTreeNode 11 72 6 [1,0,5,0,0,0,4,2,0,3] [] [] t3292 = true := by
  dsimp only [t3292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10498_ok]
  decide +kernel
def t3291 : CertTree := (.conflictDup 0 2 6 8)
theorem t3291_ok : checkTreeNode 11 72 6 [1,5,0,0,0,0,4,2,0,3] [] [] t3291 = true := by
  decide +kernel
def t3290 : CertTree := (.dual 30 [(1,p 0x2a525029272a89e6962882),(2,p 0x2a525029272279a5922082),(2,p 0x1529281e69638e1882),(1,p 0x525234b10840a1082)] [])
theorem t3290_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,4,2,0,3] [5] [] t3290 = true := by
  decide +kernel
def t736 : CertTree := (.branch false t3312 [(1,t3313),(4,t3314),(5,t3315),(6,t3316),(7,t3317),(9,t3318)])
theorem t736_ok : checkTreeNode 11 72 5 [1,0,3,4,0,0,0,0,2,0] [] [] t736 = true := by
  dsimp only [t736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3312_ok,t3313_ok,t3314_ok,t3315_ok,t3316_ok,t3317_ok,t3318_ok]
  decide +kernel
def t735 : CertTree := (.dual 9 [(1,p 0x54a524aa679e58a41842082102),(1,p 0x1529492679e6922106),(1,p 0x54a52499e6962108),(1,p 0x54a52479a294a)] [])
theorem t735_ok : checkTreeNode 11 72 5 [1,4,3,0,0,0,0,0,2,0] [] [] t735 = true := by
  decide +kernel
def t734 : CertTree := (.dual 30 [(1,p 0xa94a49555544f1883162882),(2,p 0xa94a4955513cd1483122082),(2,p 0x2a529254f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t734_ok : checkTreeNode 11 72 5 [1,0,3,0,0,0,0,0,2,0] [4] [] t734 = true := by
  decide +kernel
def t731 : CertTree := (.branch false t3290 [(1,t3291),(2,t3292),(3,t3293),(4,t3294),(5,t3295),(8,t3296)])
theorem t731_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,4,2,0,3] [] [] t731 = true := by
  dsimp only [t731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3290_ok,t3291_ok,t3292_ok,t3293_ok,t3294_ok,t3295_ok,t3296_ok]
  decide +kernel
end Pure11L72
