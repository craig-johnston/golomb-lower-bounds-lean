import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225765 : CertTree := (.conflictDup 0 3 4 7)
theorem t225765_ok : checkTreeNode 11 72 15 [5,4,12,0,1,6,14,3,8,2] [] [] t225765 = true := by
  decide +kernel
def t225764 : CertTree := (.conflictDup 0 3 3 6)
theorem t225764_ok : checkTreeNode 11 72 15 [5,4,12,14,1,6,0,3,8,2] [] [] t225764 = true := by
  decide +kernel
def t225763 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t225763_ok : checkTreeNode 11 72 15 [5,4,12,0,1,6,0,3,8,2] [14] [] t225763 = true := by
  decide +kernel
def t225762 : CertTree := (.conflictDup 4 6 6 8)
theorem t225762_ok : checkTreeNode 11 72 15 [5,4,0,6,1,14,12,3,8,2] [] [] t225762 = true := by
  decide +kernel
def t225761 : CertTree := (.conflictDup 1 5 6 10)
theorem t225761_ok : checkTreeNode 11 72 15 [5,4,14,6,1,0,12,3,8,2] [] [] t225761 = true := by
  decide +kernel
def t225760 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225760_ok : checkTreeNode 11 72 15 [5,4,0,6,1,0,12,3,8,2] [14] [] t225760 = true := by
  decide +kernel
def t225759 : CertTree := (.conflictDup 4 6 7 10)
theorem t225759_ok : checkTreeNode 11 72 15 [5,4,0,6,1,14,8,3,10,2] [] [] t225759 = true := by
  decide +kernel
def t225758 : CertTree := (.conflictDup 0 3 6 10)
theorem t225758_ok : checkTreeNode 11 72 15 [5,4,14,6,1,0,8,3,10,2] [] [] t225758 = true := by
  decide +kernel
def t225757 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225757_ok : checkTreeNode 11 72 15 [5,4,0,6,1,0,8,3,10,2] [14] [] t225757 = true := by
  decide +kernel
def t220196 : CertTree := (.branch false t225763 [(3,t225764),(6,t225765)])
theorem t220196_ok : checkTreeNode 11 72 14 [5,4,12,0,1,6,0,3,8,2] [] [] t220196 = true := by
  dsimp only [t220196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225763_ok,t225764_ok,t225765_ok]
  decide +kernel
def t220195 : CertTree := (.branch false t225760 [(2,t225761),(5,t225762)])
theorem t220195_ok : checkTreeNode 11 72 14 [5,4,0,6,1,0,12,3,8,2] [] [] t220195 = true := by
  dsimp only [t220195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225760_ok,t225761_ok,t225762_ok]
  decide +kernel
def t220194 : CertTree := (.branch false t225757 [(2,t225758),(5,t225759)])
theorem t220194_ok : checkTreeNode 11 72 14 [5,4,0,6,1,0,8,3,10,2] [] [] t220194 = true := by
  dsimp only [t220194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225757_ok,t225758_ok,t225759_ok]
  decide +kernel
def t207416 : CertTree := (.conflictDup 0 3 6 8)
theorem t207416_ok : checkTreeNode 11 72 13 [6,4,5,0,1,7,12,3,11,2] [] [] t207416 = true := by
  decide +kernel
def t207415 : CertTree := (.conflictDup 3 5 8 10)
theorem t207415_ok : checkTreeNode 11 72 13 [6,4,5,12,1,7,0,3,11,2] [] [] t207415 = true := by
  decide +kernel
def t207414 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t207414_ok : checkTreeNode 11 72 13 [6,4,5,0,1,7,0,3,11,2] [12] [] t207414 = true := by
  decide +kernel
def t207413 : CertTree := (.conflictDup 6 8 8 10)
theorem t207413_ok : checkTreeNode 11 72 13 [6,4,5,0,1,7,11,3,12,2] [] [] t207413 = true := by
  decide +kernel
def t207412 : CertTree := (.conflictDup 1 4 5 8)
theorem t207412_ok : checkTreeNode 11 72 13 [6,4,5,12,1,7,11,3,0,2] [] [] t207412 = true := by
  decide +kernel
def t207411 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207411_ok : checkTreeNode 11 72 13 [6,4,5,0,1,7,11,3,0,2] [12] [] t207411 = true := by
  decide +kernel
def t207410 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t207410_ok : checkTreeNode 11 72 13 [5,4,0,0,1,6,12,3,8,2] [] [] t207410 = true := by
  decide +kernel
def t207409 : CertTree := (.conflictDup 3 5 7 10)
theorem t207409_ok : checkTreeNode 11 72 13 [5,4,0,12,1,6,0,3,8,2] [] [] t207409 = true := by
  decide +kernel
def t207408 : CertTree := (.advance 7 10 t220196)
theorem t207408_ok : checkTreeNode 11 72 13 [5,4,12,0,1,6,0,3,8,2] [] [] t207408 = true := by
  dsimp only [t207408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220196_ok]
  decide +kernel
def t207407 : CertTree := (.dual 16 [(1,p 0x1524e612728d34518828c2),(2,p 0x939c58e18c4),(1,p 0x1618c6),(1,p 0x18c6)] [])
theorem t207407_ok : checkTreeNode 11 72 13 [5,4,0,0,1,6,0,3,8,2] [12] [] t207407 = true := by
  decide +kernel
def t207406 : CertTree := (.advance 7 10 t220195)
theorem t207406_ok : checkTreeNode 11 72 13 [5,4,0,6,1,0,12,3,8,2] [] [] t207406 = true := by
  dsimp only [t207406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220195_ok]
  decide +kernel
def t207405 : CertTree := (.conflictDup 4 6 7 10)
theorem t207405_ok : checkTreeNode 11 72 13 [5,4,0,6,1,12,0,3,8,2] [] [] t207405 = true := by
  decide +kernel
def t207404 : CertTree := (.dual 3 [(1,p 0x133463143188)] [])
theorem t207404_ok : checkTreeNode 11 72 13 [5,4,12,6,1,0,0,3,8,2] [] [] t207404 = true := by
  decide +kernel
def t207403 : CertTree := (.dual 16 [(1,p 0x154c9314318834518828c2),(2,p 0x4cd18c50e18c4),(1,p 0x34631418c6),(1,p 0x18c6)] [])
theorem t207403_ok : checkTreeNode 11 72 13 [5,4,0,6,1,0,0,3,8,2] [12] [] t207403 = true := by
  decide +kernel
def t207402 : CertTree := (.advance 7 9 t220194)
theorem t207402_ok : checkTreeNode 11 72 13 [5,4,0,6,1,0,8,3,10,2] [] [] t207402 = true := by
  dsimp only [t207402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220194_ok]
  decide +kernel
def t207401 : CertTree := (.conflictDup 0 3 6 8)
theorem t207401_ok : checkTreeNode 11 72 13 [5,4,6,0,1,7,12,3,11,2] [] [] t207401 = true := by
  decide +kernel
def t207400 : CertTree := (.conflictDup 3 5 8 10)
theorem t207400_ok : checkTreeNode 11 72 13 [5,4,6,12,1,7,0,3,11,2] [] [] t207400 = true := by
  decide +kernel
def t207399 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t207399_ok : checkTreeNode 11 72 13 [5,4,6,0,1,7,0,3,11,2] [12] [] t207399 = true := by
  decide +kernel
def t207398 : CertTree := (.conflictDup 6 8 8 10)
theorem t207398_ok : checkTreeNode 11 72 13 [5,4,6,0,1,7,11,3,12,2] [] [] t207398 = true := by
  decide +kernel
def t207397 : CertTree := (.conflictDup 2 4 5 7)
theorem t207397_ok : checkTreeNode 11 72 13 [5,4,6,12,1,7,11,3,0,2] [] [] t207397 = true := by
  decide +kernel
def t207396 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207396_ok : checkTreeNode 11 72 13 [5,4,6,0,1,7,11,3,0,2] [12] [] t207396 = true := by
  decide +kernel
def t182976 : CertTree := (.branch false t207414 [(3,t207415),(6,t207416)])
theorem t182976_ok : checkTreeNode 11 72 12 [6,4,5,0,1,7,0,3,11,2] [] [] t182976 = true := by
  dsimp only [t182976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207414_ok,t207415_ok,t207416_ok]
  decide +kernel
def t182975 : CertTree := (.branch false t207411 [(3,t207412),(8,t207413)])
theorem t182975_ok : checkTreeNode 11 72 12 [6,4,5,0,1,7,11,3,0,2] [] [] t182975 = true := by
  dsimp only [t182975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207411_ok,t207412_ok,t207413_ok]
  decide +kernel
def t182974 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t182974_ok : checkTreeNode 11 72 12 [6,4,5,11,1,7,0,3,0,2] [] [] t182974 = true := by
  decide +kernel
def t182973 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t182973_ok : checkTreeNode 11 72 12 [6,4,5,0,1,7,0,3,0,2] [11] [] t182973 = true := by
  decide +kernel
def t182972 : CertTree := (.branch false t207407 [(2,t207408),(3,t207409),(6,t207410)])
theorem t182972_ok : checkTreeNode 11 72 12 [5,4,0,0,1,6,0,3,8,2] [] [] t182972 = true := by
  dsimp only [t182972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207407_ok,t207408_ok,t207409_ok,t207410_ok]
  decide +kernel
def t182971 : CertTree := (.branch false t207403 [(2,t207404),(5,t207405),(6,t207406)])
theorem t182971_ok : checkTreeNode 11 72 12 [5,4,0,6,1,0,0,3,8,2] [] [] t182971 = true := by
  dsimp only [t182971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207403_ok,t207404_ok,t207405_ok,t207406_ok]
  decide +kernel
def t182970 : CertTree := (.advance 8 10 t207402)
theorem t182970_ok : checkTreeNode 11 72 12 [5,4,0,6,1,0,8,3,10,2] [] [] t182970 = true := by
  dsimp only [t182970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207402_ok]
  decide +kernel
def t182969 : CertTree := (.branch false t207399 [(3,t207400),(6,t207401)])
theorem t182969_ok : checkTreeNode 11 72 12 [5,4,6,0,1,7,0,3,11,2] [] [] t182969 = true := by
  dsimp only [t182969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207399_ok,t207400_ok,t207401_ok]
  decide +kernel
def t182968 : CertTree := (.branch false t207396 [(3,t207397),(8,t207398)])
theorem t182968_ok : checkTreeNode 11 72 12 [5,4,6,0,1,7,11,3,0,2] [] [] t182968 = true := by
  dsimp only [t182968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207396_ok,t207397_ok,t207398_ok]
  decide +kernel
def t182967 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t182967_ok : checkTreeNode 11 72 12 [5,4,6,11,1,7,0,3,0,2] [] [] t182967 = true := by
  decide +kernel
def t182966 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t182966_ok : checkTreeNode 11 72 12 [5,4,6,0,1,7,0,3,0,2] [11] [] t182966 = true := by
  decide +kernel
def t150087 : CertTree := (.conflictDup 0 3 7 10)
theorem t150087_ok : checkTreeNode 11 72 11 [6,5,4,0,1,7,0,3,10,2] [] [] t150087 = true := by
  decide +kernel
def t150086 : CertTree := (.dual 4 [(1,p 0x152928162906)] [])
theorem t150086_ok : checkTreeNode 11 72 11 [6,5,4,0,1,7,10,3,0,2] [] [] t150086 = true := by
  decide +kernel
def t150085 : CertTree := (.conflictDup 0 2 3 5)
theorem t150085_ok : checkTreeNode 11 72 11 [6,5,4,10,1,7,0,3,0,2] [] [] t150085 = true := by
  decide +kernel
def t150084 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t150084_ok : checkTreeNode 11 72 11 [6,5,4,0,1,7,0,3,0,2] [10] [] t150084 = true := by
  decide +kernel
def t150083 : CertTree := (.branch false t182973 [(3,t182974),(6,t182975),(8,t182976)])
theorem t150083_ok : checkTreeNode 11 72 11 [6,4,5,0,1,7,0,3,0,2] [] [] t150083 = true := by
  dsimp only [t150083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182973_ok,t182974_ok,t182975_ok,t182976_ok]
  decide +kernel
def t150082 : CertTree := (.advance 7 9 t182972)
theorem t150082_ok : checkTreeNode 11 72 11 [5,4,0,0,1,6,0,3,8,2] [] [] t150082 = true := by
  dsimp only [t150082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182972_ok]
  decide +kernel
def t150081 : CertTree := (.conflictDup 1 3 8 10)
theorem t150081_ok : checkTreeNode 11 72 11 [5,4,8,0,1,6,0,3,10,2] [] [] t150081 = true := by
  decide +kernel
def t150080 : CertTree := (.conflictDup 0 3 4 7)
theorem t150080_ok : checkTreeNode 11 72 11 [5,4,8,0,1,6,10,3,0,2] [] [] t150080 = true := by
  decide +kernel
def t150079 : CertTree := (.conflictDup 0 3 3 6)
theorem t150079_ok : checkTreeNode 11 72 11 [5,4,8,10,1,6,0,3,0,2] [] [] t150079 = true := by
  decide +kernel
def t150078 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t150078_ok : checkTreeNode 11 72 11 [5,4,8,0,1,6,0,3,0,2] [10] [] t150078 = true := by
  decide +kernel
def t150077 : CertTree := (.advance 7 9 t182971)
theorem t150077_ok : checkTreeNode 11 72 11 [5,4,0,6,1,0,0,3,8,2] [] [] t150077 = true := by
  dsimp only [t150077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182971_ok]
  decide +kernel
def t150076 : CertTree := (.advance 6 8 t182970)
theorem t150076_ok : checkTreeNode 11 72 11 [5,4,0,6,1,0,8,3,10,2] [] [] t150076 = true := by
  dsimp only [t150076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182970_ok]
  decide +kernel
def t150075 : CertTree := (.conflictDup 4 6 6 8)
theorem t150075_ok : checkTreeNode 11 72 11 [5,4,0,6,1,10,8,3,0,2] [] [] t150075 = true := by
  decide +kernel
def t150074 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t150074_ok : checkTreeNode 11 72 11 [5,4,10,6,1,0,8,3,0,2] [] [] t150074 = true := by
  decide +kernel
def t150073 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t150073_ok : checkTreeNode 11 72 11 [5,4,0,6,1,0,8,3,0,2] [10] [] t150073 = true := by
  decide +kernel
def t150072 : CertTree := (.branch false t182966 [(3,t182967),(6,t182968),(8,t182969)])
theorem t150072_ok : checkTreeNode 11 72 11 [5,4,6,0,1,7,0,3,0,2] [] [] t150072 = true := by
  dsimp only [t150072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182966_ok,t182967_ok,t182968_ok,t182969_ok]
  decide +kernel
def t110914 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t110914_ok : checkTreeNode 11 72 10 [6,0,4,0,1,0,9,3,5,2] [] [] t110914 = true := by
  decide +kernel
def t110913 : CertTree := (.conflictDup 4 6 7 10)
theorem t110913_ok : checkTreeNode 11 72 10 [6,0,4,0,1,9,0,3,5,2] [] [] t110913 = true := by
  decide +kernel
def t110912 : CertTree := (.conflictDup 3 5 7 10)
theorem t110912_ok : checkTreeNode 11 72 10 [6,0,4,9,1,0,0,3,5,2] [] [] t110912 = true := by
  decide +kernel
def t110911 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t110911_ok : checkTreeNode 11 72 10 [6,9,4,0,1,0,0,3,5,2] [] [] t110911 = true := by
  decide +kernel
def t110910 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t110910_ok : checkTreeNode 11 72 10 [6,0,4,0,1,0,0,3,5,2] [9] [] t110910 = true := by
  decide +kernel
def t110909 : CertTree := (.branch false t150084 [(3,t150085),(6,t150086),(8,t150087)])
theorem t110909_ok : checkTreeNode 11 72 10 [6,5,4,0,1,7,0,3,0,2] [] [] t110909 = true := by
  dsimp only [t110909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150084_ok,t150085_ok,t150086_ok,t150087_ok]
  decide +kernel
def t110908 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t110908_ok : checkTreeNode 11 72 10 [5,0,4,0,1,6,9,3,8,2] [] [] t110908 = true := by
  decide +kernel
def t110907 : CertTree := (.conflictDup 3 5 8 10)
theorem t110907_ok : checkTreeNode 11 72 10 [5,0,4,9,1,6,0,3,8,2] [] [] t110907 = true := by
  decide +kernel
def t110906 : CertTree := (.conflictDup 1 3 7 10)
theorem t110906_ok : checkTreeNode 11 72 10 [5,9,4,0,1,6,0,3,8,2] [] [] t110906 = true := by
  decide +kernel
def t110905 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110905_ok : checkTreeNode 11 72 10 [5,0,4,0,1,6,0,3,8,2] [9] [] t110905 = true := by
  decide +kernel
def t110904 : CertTree := (.conflictDup 1 3 7 9)
theorem t110904_ok : checkTreeNode 11 72 10 [5,8,4,0,1,6,0,3,9,2] [] [] t110904 = true := by
  decide +kernel
def t110903 : CertTree := (.conflictDup 1 3 6 8)
theorem t110903_ok : checkTreeNode 11 72 10 [5,8,4,0,1,6,9,3,0,2] [] [] t110903 = true := by
  decide +kernel
def t110902 : CertTree := (.conflictDup 0 2 2 4)
theorem t110902_ok : checkTreeNode 11 72 10 [5,8,4,9,1,6,0,3,0,2] [] [] t110902 = true := by
  decide +kernel
def t110901 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110901_ok : checkTreeNode 11 72 10 [5,8,4,0,1,6,0,3,0,2] [9] [] t110901 = true := by
  decide +kernel
def t110900 : CertTree := (.conflictDup 0 2 8 10)
theorem t110900_ok : checkTreeNode 11 72 10 [5,6,4,0,1,7,0,3,9,2] [] [] t110900 = true := by
  decide +kernel
def t110899 : CertTree := (.dual 10001 [(1667,p 0x1529281a2906),(833,p 0x54a4a02908)] [])
theorem t110899_ok : checkTreeNode 11 72 10 [5,6,4,0,1,7,9,3,0,2] [] [] t110899 = true := by
  decide +kernel
def t110898 : CertTree := (.conflictDup 1 3 3 5)
theorem t110898_ok : checkTreeNode 11 72 10 [5,6,4,9,1,7,0,3,0,2] [] [] t110898 = true := by
  decide +kernel
def t110897 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110897_ok : checkTreeNode 11 72 10 [5,6,4,0,1,7,0,3,0,2] [9] [] t110897 = true := by
  decide +kernel
def t110896 : CertTree := (.conflictDup 0 2 8 10)
theorem t110896_ok : checkTreeNode 11 72 10 [7,4,8,0,1,5,0,3,9,2] [] [] t110896 = true := by
  decide +kernel
def t110895 : CertTree := (.conflictDup 1 3 6 8)
theorem t110895_ok : checkTreeNode 11 72 10 [7,4,8,0,1,5,9,3,0,2] [] [] t110895 = true := by
  decide +kernel
def t110894 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t110894_ok : checkTreeNode 11 72 10 [7,4,8,9,1,5,0,3,0,2] [] [] t110894 = true := by
  decide +kernel
def t110893 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110893_ok : checkTreeNode 11 72 10 [7,4,8,0,1,5,0,3,0,2] [9] [] t110893 = true := by
  decide +kernel
def t110892 : CertTree := (.advance 0 2 t150083)
theorem t110892_ok : checkTreeNode 11 72 10 [6,4,5,0,1,7,0,3,0,2] [] [] t110892 = true := by
  dsimp only [t110892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150083_ok]
  decide +kernel
def t110891 : CertTree := (.advance 8 10 t150082)
theorem t110891_ok : checkTreeNode 11 72 10 [5,4,0,0,1,6,0,3,8,2] [] [] t110891 = true := by
  dsimp only [t110891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150082_ok]
  decide +kernel
def t110890 : CertTree := (.branch false t150078 [(3,t150079),(6,t150080),(8,t150081)])
theorem t110890_ok : checkTreeNode 11 72 10 [5,4,8,0,1,6,0,3,0,2] [] [] t110890 = true := by
  dsimp only [t110890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150078_ok,t150079_ok,t150080_ok,t150081_ok]
  decide +kernel
def t110889 : CertTree := (.advance 8 10 t150077)
theorem t110889_ok : checkTreeNode 11 72 10 [5,4,0,6,1,0,0,3,8,2] [] [] t110889 = true := by
  dsimp only [t110889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150077_ok]
  decide +kernel
def t110888 : CertTree := (.branch false t150073 [(2,t150074),(5,t150075),(8,t150076)])
theorem t110888_ok : checkTreeNode 11 72 10 [5,4,0,6,1,0,8,3,0,2] [] [] t110888 = true := by
  dsimp only [t110888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150073_ok,t150074_ok,t150075_ok,t150076_ok]
  decide +kernel
def t110887 : CertTree := (.advance 1 3 t150072)
theorem t110887_ok : checkTreeNode 11 72 10 [5,4,6,0,1,7,0,3,0,2] [] [] t110887 = true := by
  dsimp only [t110887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150072_ok]
  decide +kernel
def t71229 : CertTree := (.branch false t110910 [(1,t110911),(3,t110912),(5,t110913),(6,t110914)])
theorem t71229_ok : checkTreeNode 11 72 9 [6,0,4,0,1,0,0,3,5,2] [] [] t71229 = true := by
  dsimp only [t71229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110910_ok,t110911_ok,t110912_ok,t110913_ok,t110914_ok]
  decide +kernel
def t71228 : CertTree := (.advance 1 3 t110909)
theorem t71228_ok : checkTreeNode 11 72 9 [6,5,4,0,1,7,0,3,0,2] [] [] t71228 = true := by
  dsimp only [t71228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110909_ok]
  decide +kernel
def t71227 : CertTree := (.branch false t110905 [(1,t110906),(3,t110907),(6,t110908)])
theorem t71227_ok : checkTreeNode 11 72 9 [5,0,4,0,1,6,0,3,8,2] [] [] t71227 = true := by
  dsimp only [t71227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110905_ok,t110906_ok,t110907_ok,t110908_ok]
  decide +kernel
def t71226 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t71226_ok : checkTreeNode 11 72 9 [5,0,4,0,1,6,8,3,0,2] [] [] t71226 = true := by
  decide +kernel
def t71225 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t71225_ok : checkTreeNode 11 72 9 [5,0,4,8,1,6,0,3,0,2] [] [] t71225 = true := by
  decide +kernel
def t71224 : CertTree := (.branch false t110901 [(3,t110902),(6,t110903),(8,t110904)])
theorem t71224_ok : checkTreeNode 11 72 9 [5,8,4,0,1,6,0,3,0,2] [] [] t71224 = true := by
  dsimp only [t71224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110901_ok,t110902_ok,t110903_ok,t110904_ok]
  decide +kernel
def t71223 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t71223_ok : checkTreeNode 11 72 9 [5,0,4,0,1,6,0,3,0,2] [8] [] t71223 = true := by
  decide +kernel
def t71222 : CertTree := (.branch false t110897 [(3,t110898),(6,t110899),(8,t110900)])
theorem t71222_ok : checkTreeNode 11 72 9 [5,6,4,0,1,7,0,3,0,2] [] [] t71222 = true := by
  dsimp only [t71222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110897_ok,t110898_ok,t110899_ok,t110900_ok]
  decide +kernel
def t71221 : CertTree := (.conflictDup 0 2 7 9)
theorem t71221_ok : checkTreeNode 11 72 9 [7,4,0,0,1,5,0,3,8,2] [] [] t71221 = true := by
  decide +kernel
def t71220 : CertTree := (.conflictDup 0 2 6 8)
theorem t71220_ok : checkTreeNode 11 72 9 [7,4,0,0,1,5,8,3,0,2] [] [] t71220 = true := by
  decide +kernel
def t71219 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730a39441c834618830c2),(1429,p 0xa4a418c6)] [])
theorem t71219_ok : checkTreeNode 11 72 9 [7,4,0,8,1,5,0,3,0,2] [] [] t71219 = true := by
  decide +kernel
def t71218 : CertTree := (.branch false t110893 [(3,t110894),(6,t110895),(8,t110896)])
theorem t71218_ok : checkTreeNode 11 72 9 [7,4,8,0,1,5,0,3,0,2] [] [] t71218 = true := by
  dsimp only [t71218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110893_ok,t110894_ok,t110895_ok,t110896_ok]
  decide +kernel
def t71217 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t71217_ok : checkTreeNode 11 72 9 [7,4,0,0,1,5,0,3,0,2] [8] [] t71217 = true := by
  decide +kernel
def t71216 : CertTree := (.conflictDup 0 2 7 9)
theorem t71216_ok : checkTreeNode 11 72 9 [7,4,0,5,1,0,0,3,8,2] [] [] t71216 = true := by
  decide +kernel
def t71215 : CertTree := (.conflictDup 0 2 6 8)
theorem t71215_ok : checkTreeNode 11 72 9 [7,4,0,5,1,0,8,3,0,2] [] [] t71215 = true := by
  decide +kernel
def t71214 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730a39441c834618830c2),(1429,p 0xa4a418c6)] [])
theorem t71214_ok : checkTreeNode 11 72 9 [7,4,0,5,1,8,0,3,0,2] [] [] t71214 = true := by
  decide +kernel
def t71213 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t71213_ok : checkTreeNode 11 72 9 [7,4,8,5,1,0,0,3,0,2] [] [] t71213 = true := by
  decide +kernel
def t71212 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t71212_ok : checkTreeNode 11 72 9 [7,4,0,5,1,0,0,3,0,2] [8] [] t71212 = true := by
  decide +kernel
def t71211 : CertTree := (.advance 1 3 t110892)
theorem t71211_ok : checkTreeNode 11 72 9 [6,4,5,0,1,7,0,3,0,2] [] [] t71211 = true := by
  dsimp only [t71211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110892_ok]
  decide +kernel
def t71210 : CertTree := (.advance 0 2 t110891)
theorem t71210_ok : checkTreeNode 11 72 9 [5,4,0,0,1,6,0,3,8,2] [] [] t71210 = true := by
  dsimp only [t71210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110891_ok]
  decide +kernel
def t71209 : CertTree := (.dual 10000 [(588,p 0x54a4a0524e292614929134618828c2),(883,p 0xa94940b1c318818c2),(294,p 0x14948b1c318818c2)] [])
theorem t71209_ok : checkTreeNode 11 72 9 [5,4,0,0,1,6,8,3,0,2] [] [] t71209 = true := by
  decide +kernel
def t71208 : CertTree := (.conflictDup 0 2 3 5)
theorem t71208_ok : checkTreeNode 11 72 9 [5,4,0,8,1,6,0,3,0,2] [] [] t71208 = true := by
  decide +kernel
def t71207 : CertTree := (.advance 0 2 t110890)
theorem t71207_ok : checkTreeNode 11 72 9 [5,4,8,0,1,6,0,3,0,2] [] [] t71207 = true := by
  dsimp only [t71207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110890_ok]
  decide +kernel
def t71206 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t71206_ok : checkTreeNode 11 72 9 [5,4,0,0,1,6,0,3,0,2] [8] [] t71206 = true := by
  decide +kernel
def t71205 : CertTree := (.advance 0 2 t110889)
theorem t71205_ok : checkTreeNode 11 72 9 [5,4,0,6,1,0,0,3,8,2] [] [] t71205 = true := by
  dsimp only [t71205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110889_ok]
  decide +kernel
def t71204 : CertTree := (.advance 0 2 t110888)
theorem t71204_ok : checkTreeNode 11 72 9 [5,4,0,6,1,0,8,3,0,2] [] [] t71204 = true := by
  dsimp only [t71204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110888_ok]
  decide +kernel
def t71203 : CertTree := (.conflictDup 0 2 4 6)
theorem t71203_ok : checkTreeNode 11 72 9 [5,4,0,6,1,8,0,3,0,2] [] [] t71203 = true := by
  decide +kernel
def t71202 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t71202_ok : checkTreeNode 11 72 9 [5,4,8,6,1,0,0,3,0,2] [] [] t71202 = true := by
  decide +kernel
def t71201 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t71201_ok : checkTreeNode 11 72 9 [5,4,0,6,1,0,0,3,0,2] [8] [] t71201 = true := by
  decide +kernel
def t71200 : CertTree := (.advance 0 2 t110887)
theorem t71200_ok : checkTreeNode 11 72 9 [5,4,6,0,1,7,0,3,0,2] [] [] t71200 = true := by
  dsimp only [t71200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110887_ok]
  decide +kernel
def t39265 : CertTree := (.advance 7 9 t71229)
theorem t39265_ok : checkTreeNode 11 72 8 [6,0,4,0,1,0,0,3,5,2] [] [] t39265 = true := by
  dsimp only [t39265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71229_ok]
  decide +kernel
def t39264 : CertTree := (.conflictDup 1 3 8 10)
theorem t39264_ok : checkTreeNode 11 72 8 [6,5,4,0,1,0,0,3,7,2] [] [] t39264 = true := by
  decide +kernel
def t39263 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t39263_ok : checkTreeNode 11 72 8 [6,5,4,0,1,0,7,3,0,2] [] [] t39263 = true := by
  decide +kernel
def t39262 : CertTree := (.advance 4 6 t71228)
theorem t39262_ok : checkTreeNode 11 72 8 [6,5,4,0,1,7,0,3,0,2] [] [] t39262 = true := by
  dsimp only [t39262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71228_ok]
  decide +kernel
def t39261 : CertTree := (.conflictDup 0 2 2 4)
theorem t39261_ok : checkTreeNode 11 72 8 [6,5,4,7,1,0,0,3,0,2] [] [] t39261 = true := by
  decide +kernel
def t39260 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t39260_ok : checkTreeNode 11 72 8 [6,5,4,0,1,0,0,3,0,2] [7] [] t39260 = true := by
  decide +kernel
def t39259 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t39259_ok : checkTreeNode 11 72 8 [5,0,4,0,1,0,7,3,6,2] [] [] t39259 = true := by
  decide +kernel
def t39258 : CertTree := (.conflictDup 4 6 8 10)
theorem t39258_ok : checkTreeNode 11 72 8 [5,0,4,0,1,7,0,3,6,2] [] [] t39258 = true := by
  decide +kernel
def t39257 : CertTree := (.conflictDup 3 5 8 10)
theorem t39257_ok : checkTreeNode 11 72 8 [5,0,4,7,1,0,0,3,6,2] [] [] t39257 = true := by
  decide +kernel
def t39256 : CertTree := (.conflictDup 1 3 7 10)
theorem t39256_ok : checkTreeNode 11 72 8 [5,7,4,0,1,0,0,3,6,2] [] [] t39256 = true := by
  decide +kernel
def t39255 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t39255_ok : checkTreeNode 11 72 8 [5,0,4,0,1,0,0,3,6,2] [7] [] t39255 = true := by
  decide +kernel
def t39254 : CertTree := (.branch false t71223 [(1,t71224),(3,t71225),(6,t71226),(8,t71227)])
theorem t39254_ok : checkTreeNode 11 72 8 [5,0,4,0,1,6,0,3,0,2] [] [] t39254 = true := by
  dsimp only [t39254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71223_ok,t71224_ok,t71225_ok,t71226_ok,t71227_ok]
  decide +kernel
def t39253 : CertTree := (.conflictDup 1 3 7 9)
theorem t39253_ok : checkTreeNode 11 72 8 [5,6,4,0,1,0,0,3,7,2] [] [] t39253 = true := by
  decide +kernel
def t39252 : CertTree := (.conflictDup 1 3 6 8)
theorem t39252_ok : checkTreeNode 11 72 8 [5,6,4,0,1,0,7,3,0,2] [] [] t39252 = true := by
  decide +kernel
def t39251 : CertTree := (.advance 4 6 t71222)
theorem t39251_ok : checkTreeNode 11 72 8 [5,6,4,0,1,7,0,3,0,2] [] [] t39251 = true := by
  dsimp only [t39251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71222_ok]
  decide +kernel
def t39250 : CertTree := (.conflictDup 0 2 2 4)
theorem t39250_ok : checkTreeNode 11 72 8 [5,6,4,7,1,0,0,3,0,2] [] [] t39250 = true := by
  decide +kernel
def t39249 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t39249_ok : checkTreeNode 11 72 8 [5,6,4,0,1,0,0,3,0,2] [7] [] t39249 = true := by
  decide +kernel
def t39248 : CertTree := (.dual 10004 [(725,p 0x2a51cc28e51e68c310b),(434,p 0x1ce71a3863105),(145,p 0x739c3863105),(435,p 0x3863105)] [])
theorem t39248_ok : checkTreeNode 11 72 8 [0,4,0,0,1,5,0,3,7,2] [] [] t39248 = true := by
  decide +kernel
def t39247 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t39247_ok : checkTreeNode 11 72 8 [0,4,0,0,1,5,7,3,0,2] [] [] t39247 = true := by
  decide +kernel
def t39246 : CertTree := (.dual 11 [(1,p 0xa94941520e610728839068c310b),(1,p 0x29290e7385),(3,p 0x129483)] [])
theorem t39246_ok : checkTreeNode 11 72 8 [0,4,0,7,1,5,0,3,0,2] [] [] t39246 = true := by
  decide +kernel
def t39245 : CertTree := (.dual 13 [(1,p 0xa94941528e614728f18830c410d),(1,p 0xa929405)] [])
theorem t39245_ok : checkTreeNode 11 72 8 [0,4,7,0,1,5,0,3,0,2] [] [] t39245 = true := by
  decide +kernel
def t39244 : CertTree := (.branch false t71217 [(2,t71218),(3,t71219),(6,t71220),(8,t71221)])
theorem t39244_ok : checkTreeNode 11 72 8 [7,4,0,0,1,5,0,3,0,2] [] [] t39244 = true := by
  dsimp only [t39244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71217_ok,t71218_ok,t71219_ok,t71220_ok,t71221_ok]
  decide +kernel
def t39243 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t39243_ok : checkTreeNode 11 72 8 [0,4,0,0,1,5,0,3,0,2] [7] [] t39243 = true := by
  decide +kernel
def t39242 : CertTree := (.dual 20 [(1,p 0x2a78e628631058a3107),(1,p 0x2268c628631058a3107),(6,p 0x44d18c5063185)] [])
theorem t39242_ok : checkTreeNode 11 72 8 [0,4,0,5,1,0,0,3,7,2] [] [] t39242 = true := by
  decide +kernel
def t39241 : CertTree := (.dual 9 [(1,p 0xa94940a49c890628731058a310b),(1,p 0x29290c6305),(1,p 0x129483)] [])
theorem t39241_ok : checkTreeNode 11 72 8 [0,4,0,5,1,0,7,3,0,2] [] [] t39241 = true := by
  decide +kernel
def t39240 : CertTree := (.dual 11 [(1,p 0xa94941520e610728839068c310b),(1,p 0x29290e7385),(3,p 0x129483)] [])
theorem t39240_ok : checkTreeNode 11 72 8 [0,4,0,5,1,7,0,3,0,2] [] [] t39240 = true := by
  decide +kernel
def t39239 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t39239_ok : checkTreeNode 11 72 8 [0,4,7,5,1,0,0,3,0,2] [] [] t39239 = true := by
  decide +kernel
def t39238 : CertTree := (.branch false t71212 [(2,t71213),(5,t71214),(6,t71215),(8,t71216)])
theorem t39238_ok : checkTreeNode 11 72 8 [7,4,0,5,1,0,0,3,0,2] [] [] t39238 = true := by
  dsimp only [t39238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71212_ok,t71213_ok,t71214_ok,t71215_ok,t71216_ok]
  decide +kernel
def t39237 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t39237_ok : checkTreeNode 11 72 8 [0,4,0,5,1,0,0,3,0,2] [7] [] t39237 = true := by
  decide +kernel
def t39236 : CertTree := (.conflictDup 1 3 8 10)
theorem t39236_ok : checkTreeNode 11 72 8 [6,4,5,0,1,0,0,3,7,2] [] [] t39236 = true := by
  decide +kernel
def t39235 : CertTree := (.conflictDup 0 2 6 8)
theorem t39235_ok : checkTreeNode 11 72 8 [6,4,5,0,1,0,7,3,0,2] [] [] t39235 = true := by
  decide +kernel
def t39234 : CertTree := (.advance 4 6 t71211)
theorem t39234_ok : checkTreeNode 11 72 8 [6,4,5,0,1,7,0,3,0,2] [] [] t39234 = true := by
  dsimp only [t39234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71211_ok]
  decide +kernel
def t39233 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t39233_ok : checkTreeNode 11 72 8 [6,4,5,7,1,0,0,3,0,2] [] [] t39233 = true := by
  decide +kernel
def t39232 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t39232_ok : checkTreeNode 11 72 8 [6,4,5,0,1,0,0,3,0,2] [7] [] t39232 = true := by
  decide +kernel
def t39231 : CertTree := (.branch false t71206 [(2,t71207),(3,t71208),(6,t71209),(8,t71210)])
theorem t39231_ok : checkTreeNode 11 72 8 [5,4,0,0,1,6,0,3,0,2] [] [] t39231 = true := by
  dsimp only [t39231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71206_ok,t71207_ok,t71208_ok,t71209_ok,t71210_ok]
  decide +kernel
def t39230 : CertTree := (.branch false t71201 [(2,t71202),(5,t71203),(6,t71204),(8,t71205)])
theorem t39230_ok : checkTreeNode 11 72 8 [5,4,0,6,1,0,0,3,0,2] [] [] t39230 = true := by
  dsimp only [t39230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71201_ok,t71202_ok,t71203_ok,t71204_ok,t71205_ok]
  decide +kernel
def t39229 : CertTree := (.conflictDup 0 2 8 10)
theorem t39229_ok : checkTreeNode 11 72 8 [5,4,6,0,1,0,0,3,7,2] [] [] t39229 = true := by
  decide +kernel
def t39228 : CertTree := (.conflictDup 1 3 6 8)
theorem t39228_ok : checkTreeNode 11 72 8 [5,4,6,0,1,0,7,3,0,2] [] [] t39228 = true := by
  decide +kernel
def t39227 : CertTree := (.advance 4 6 t71200)
theorem t39227_ok : checkTreeNode 11 72 8 [5,4,6,0,1,7,0,3,0,2] [] [] t39227 = true := by
  dsimp only [t39227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71200_ok]
  decide +kernel
def t39226 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t39226_ok : checkTreeNode 11 72 8 [5,4,6,7,1,0,0,3,0,2] [] [] t39226 = true := by
  decide +kernel
def t39225 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t39225_ok : checkTreeNode 11 72 8 [5,4,6,0,1,0,0,3,0,2] [7] [] t39225 = true := by
  decide +kernel
def t18961 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t18961_ok : checkTreeNode 11 72 7 [0,0,4,0,1,0,6,3,5,2] [] [] t18961 = true := by
  decide +kernel
def t18960 : CertTree := (.conflictDup 4 6 8 10)
theorem t18960_ok : checkTreeNode 11 72 7 [0,0,4,0,1,6,0,3,5,2] [] [] t18960 = true := by
  decide +kernel
def t18959 : CertTree := (.conflictDup 3 5 8 10)
theorem t18959_ok : checkTreeNode 11 72 7 [0,0,4,6,1,0,0,3,5,2] [] [] t18959 = true := by
  decide +kernel
def t18958 : CertTree := (.conflictDup 1 3 7 10)
theorem t18958_ok : checkTreeNode 11 72 7 [0,6,4,0,1,0,0,3,5,2] [] [] t18958 = true := by
  decide +kernel
def t18957 : CertTree := (.advance 8 10 t39265)
theorem t18957_ok : checkTreeNode 11 72 7 [6,0,4,0,1,0,0,3,5,2] [] [] t18957 = true := by
  dsimp only [t18957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39265_ok]
  decide +kernel
def t18956 : CertTree := (.dual 30 [(1,p 0x55520c51e31062cb),(2,p 0x5511cc51a2906249),(2,p 0xf3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t18956_ok : checkTreeNode 11 72 7 [0,0,4,0,1,0,0,3,5,2] [6] [] t18956 = true := by
  decide +kernel
def t18955 : CertTree := (.conflictDup 1 3 7 9)
theorem t18955_ok : checkTreeNode 11 72 7 [0,5,4,0,1,0,0,3,6,2] [] [] t18955 = true := by
  decide +kernel
def t18954 : CertTree := (.conflictDup 1 3 6 8)
theorem t18954_ok : checkTreeNode 11 72 7 [0,5,4,0,1,0,6,3,0,2] [] [] t18954 = true := by
  decide +kernel
def t18953 : CertTree := (.dual 10000 [(530,p 0xa94941528e614728d18830c410b),(379,p 0xa94941520e610728d18830c410b),(606,p 0x1529280e7385),(4243,p 0x3)] [])
theorem t18953_ok : checkTreeNode 11 72 7 [0,5,4,0,1,6,0,3,0,2] [] [] t18953 = true := by
  decide +kernel
def t18952 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t18952_ok : checkTreeNode 11 72 7 [0,5,4,6,1,0,0,3,0,2] [] [] t18952 = true := by
  decide +kernel
def t18951 : CertTree := (.branch false t39260 [(3,t39261),(5,t39262),(6,t39263),(8,t39264)])
theorem t18951_ok : checkTreeNode 11 72 7 [6,5,4,0,1,0,0,3,0,2] [] [] t18951 = true := by
  dsimp only [t18951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39260_ok,t39261_ok,t39262_ok,t39263_ok,t39264_ok]
  decide +kernel
def t18950 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t18950_ok : checkTreeNode 11 72 7 [0,5,4,0,1,0,0,3,0,2] [6] [] t18950 = true := by
  decide +kernel
def t18949 : CertTree := (.branch false t39255 [(1,t39256),(3,t39257),(5,t39258),(6,t39259)])
theorem t18949_ok : checkTreeNode 11 72 7 [5,0,4,0,1,0,0,3,6,2] [] [] t18949 = true := by
  dsimp only [t18949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39255_ok,t39256_ok,t39257_ok,t39258_ok,t39259_ok]
  decide +kernel
def t18948 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18948_ok : checkTreeNode 11 72 7 [5,0,4,0,1,0,6,3,0,2] [] [] t18948 = true := by
  decide +kernel
def t18947 : CertTree := (.advance 4 6 t39254)
theorem t18947_ok : checkTreeNode 11 72 7 [5,0,4,0,1,6,0,3,0,2] [] [] t18947 = true := by
  dsimp only [t18947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39254_ok]
  decide +kernel
def t18946 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t18946_ok : checkTreeNode 11 72 7 [5,0,4,6,1,0,0,3,0,2] [] [] t18946 = true := by
  decide +kernel
def t18945 : CertTree := (.branch false t39249 [(3,t39250),(5,t39251),(6,t39252),(8,t39253)])
theorem t18945_ok : checkTreeNode 11 72 7 [5,6,4,0,1,0,0,3,0,2] [] [] t18945 = true := by
  dsimp only [t18945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39249_ok,t39250_ok,t39251_ok,t39252_ok,t39253_ok]
  decide +kernel
def t18944 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t18944_ok : checkTreeNode 11 72 7 [5,0,4,0,1,0,0,3,0,2] [6] [] t18944 = true := by
  decide +kernel
def t18943 : CertTree := (.branch false t39243 [(0,t39244),(2,t39245),(3,t39246),(6,t39247),(8,t39248)])
theorem t18943_ok : checkTreeNode 11 72 7 [0,4,0,0,1,5,0,3,0,2] [] [] t18943 = true := by
  dsimp only [t18943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39243_ok,t39244_ok,t39245_ok,t39246_ok,t39247_ok,t39248_ok]
  decide +kernel
def t18942 : CertTree := (.branch false t39237 [(0,t39238),(2,t39239),(5,t39240),(6,t39241),(8,t39242)])
theorem t18942_ok : checkTreeNode 11 72 7 [0,4,0,5,1,0,0,3,0,2] [] [] t18942 = true := by
  dsimp only [t18942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39237_ok,t39238_ok,t39239_ok,t39240_ok,t39241_ok,t39242_ok]
  decide +kernel
def t18941 : CertTree := (.conflictDup 1 3 7 9)
theorem t18941_ok : checkTreeNode 11 72 7 [0,4,5,0,1,0,0,3,6,2] [] [] t18941 = true := by
  decide +kernel
def t18940 : CertTree := (.conflictDup 1 3 6 8)
theorem t18940_ok : checkTreeNode 11 72 7 [0,4,5,0,1,0,6,3,0,2] [] [] t18940 = true := by
  decide +kernel
def t18939 : CertTree := (.dual 10000 [(530,p 0xa94941528e614728d18830c410b),(379,p 0xa94941520e610728d18830c410b),(606,p 0x1529280e7385),(4243,p 0x3)] [])
theorem t18939_ok : checkTreeNode 11 72 7 [0,4,5,0,1,6,0,3,0,2] [] [] t18939 = true := by
  decide +kernel
def t18938 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t18938_ok : checkTreeNode 11 72 7 [0,4,5,6,1,0,0,3,0,2] [] [] t18938 = true := by
  decide +kernel
def t18937 : CertTree := (.branch false t39232 [(3,t39233),(5,t39234),(6,t39235),(8,t39236)])
theorem t18937_ok : checkTreeNode 11 72 7 [6,4,5,0,1,0,0,3,0,2] [] [] t18937 = true := by
  dsimp only [t18937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39232_ok,t39233_ok,t39234_ok,t39235_ok,t39236_ok]
  decide +kernel
def t18936 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t18936_ok : checkTreeNode 11 72 7 [0,4,5,0,1,0,0,3,0,2] [6] [] t18936 = true := by
  decide +kernel
def t18935 : CertTree := (.conflictDup 0 2 7 9)
theorem t18935_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,0,3,6,2] [] [] t18935 = true := by
  decide +kernel
def t18934 : CertTree := (.conflictDup 0 2 6 8)
theorem t18934_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,6,3,0,2] [] [] t18934 = true := by
  decide +kernel
def t18933 : CertTree := (.advance 4 6 t39231)
theorem t18933_ok : checkTreeNode 11 72 7 [5,4,0,0,1,6,0,3,0,2] [] [] t18933 = true := by
  dsimp only [t18933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39231_ok]
  decide +kernel
def t18932 : CertTree := (.advance 3 5 t39230)
theorem t18932_ok : checkTreeNode 11 72 7 [5,4,0,6,1,0,0,3,0,2] [] [] t18932 = true := by
  dsimp only [t18932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39230_ok]
  decide +kernel
def t18931 : CertTree := (.branch false t39225 [(3,t39226),(5,t39227),(6,t39228),(8,t39229)])
theorem t18931_ok : checkTreeNode 11 72 7 [5,4,6,0,1,0,0,3,0,2] [] [] t18931 = true := by
  dsimp only [t18931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39225_ok,t39226_ok,t39227_ok,t39228_ok,t39229_ok]
  decide +kernel
def t18930 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t18930_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,0,3,0,2] [6] [] t18930 = true := by
  decide +kernel
def t6914 : CertTree := (.branch false t18956 [(0,t18957),(1,t18958),(3,t18959),(5,t18960),(6,t18961)])
theorem t6914_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,0,3,5,2] [] [] t6914 = true := by
  dsimp only [t6914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18956_ok,t18957_ok,t18958_ok,t18959_ok,t18960_ok,t18961_ok]
  decide +kernel
def t6913 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t6913_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,5,3,0,2] [] [] t6913 = true := by
  decide +kernel
def t6912 : CertTree := (.dual 10002 [(526,p 0x1529282a51cc28e51a310634b),(527,p 0x1529282641cc20e51a31062c7),(1052,p 0x52521c3),(4737,p 0x3)] [])
theorem t6912_ok : checkTreeNode 11 72 6 [0,0,4,0,1,5,0,3,0,2] [] [] t6912 = true := by
  decide +kernel
def t6911 : CertTree := (.dual 10000 [(588,p 0x1529282a990628831031862cb),(294,p 0xa94941544731439882cb),(491,p 0xa9494113463143188145),(196,p 0xa4a439ce143),(1764,p 0x4a52143)] [])
theorem t6911_ok : checkTreeNode 11 72 6 [0,0,4,5,1,0,0,3,0,2] [] [] t6911 = true := by
  decide +kernel
def t6910 : CertTree := (.branch false t18950 [(0,t18951),(3,t18952),(5,t18953),(6,t18954),(8,t18955)])
theorem t6910_ok : checkTreeNode 11 72 6 [0,5,4,0,1,0,0,3,0,2] [] [] t6910 = true := by
  dsimp only [t6910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18950_ok,t18951_ok,t18952_ok,t18953_ok,t18954_ok,t18955_ok]
  decide +kernel
def t6909 : CertTree := (.branch false t18944 [(1,t18945),(3,t18946),(5,t18947),(6,t18948),(8,t18949)])
theorem t6909_ok : checkTreeNode 11 72 6 [5,0,4,0,1,0,0,3,0,2] [] [] t6909 = true := by
  dsimp only [t6909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18944_ok,t18945_ok,t18946_ok,t18947_ok,t18948_ok,t18949_ok]
  decide +kernel
def t6908 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e31062cb),(2,p 0x2a52505511cc51a2906249),(2,p 0xa94940f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t6908_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,0,3,0,2] [5] [] t6908 = true := by
  decide +kernel
def t6907 : CertTree := (.dual 10000 [(714,p 0x54f1cc5163863105),(715,p 0x4cd18c5163863105),(2857,p 0x3cd18c5163863105),(714,p 0x1ce7163863105)] [])
theorem t6907_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,0,3,5,2] [] [] t6907 = true := by
  decide +kernel
def t6906 : CertTree := (.dual 10002 [(1333,p 0x15292814939120c51a58a3107),(334,p 0x15292814938d18c5163863105)] [])
theorem t6906_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,5,3,0,2] [] [] t6906 = true := by
  decide +kernel
def t6905 : CertTree := (.advance 4 6 t18943)
theorem t6905_ok : checkTreeNode 11 72 6 [0,4,0,0,1,5,0,3,0,2] [] [] t6905 = true := by
  dsimp only [t6905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18943_ok]
  decide +kernel
def t6904 : CertTree := (.advance 3 5 t18942)
theorem t6904_ok : checkTreeNode 11 72 6 [0,4,0,5,1,0,0,3,0,2] [] [] t6904 = true := by
  dsimp only [t6904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18942_ok]
  decide +kernel
def t6903 : CertTree := (.branch false t18936 [(0,t18937),(3,t18938),(5,t18939),(6,t18940),(8,t18941)])
theorem t6903_ok : checkTreeNode 11 72 6 [0,4,5,0,1,0,0,3,0,2] [] [] t6903 = true := by
  dsimp only [t6903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18936_ok,t18937_ok,t18938_ok,t18939_ok,t18940_ok,t18941_ok]
  decide +kernel
def t6902 : CertTree := (.branch false t18930 [(2,t18931),(3,t18932),(5,t18933),(6,t18934),(8,t18935)])
theorem t6902_ok : checkTreeNode 11 72 6 [5,4,0,0,1,0,0,3,0,2] [] [] t6902 = true := by
  dsimp only [t6902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18930_ok,t18931_ok,t18932_ok,t18933_ok,t18934_ok,t18935_ok]
  decide +kernel
def t6901 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e68a310b),(2,p 0x2a52505511cc51a5883109),(2,p 0x2a52503cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t6901_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,0,3,0,2] [5] [] t6901 = true := by
  decide +kernel
def t1967 : CertTree := (.dual 30 [(1,p 0x2aaaa418a3cd2cb),(2,p 0x2aaa2398a34b249),(2,p 0x2a79e318a2c71c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t1967_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,0,0,3,2] [4] [] t1967 = true := by
  decide +kernel
def t1966 : CertTree := (.dual 10002 [(385,p 0xaa2418a2cb1c7),(384,p 0xa9a318a2cb1c5),(1923,p 0x89a318a2c71c5),(1539,p 0x79a318a2c7143),(1154,p 0x63183)] [])
theorem t1966_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,0,3,4,2] [] [] t1966 = true := by
  decide +kernel
def t1965 : CertTree := (.dual 10002 [(1176,p 0x2a5250292722418a34b2c7),(295,p 0x2a5250292722418a2cb1c7),(294,p 0x2a52502c7145),(1176,p 0x143)] [])
theorem t1965_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,4,3,0,2] [] [] t1965 = true := by
  decide +kernel
def t1964 : CertTree := (.dual 9999 [(714,p 0x2a525054a39851ca44d34d),(715,p 0xa929407143),(714,p 0x129487143),(1428,p 0x143),(2858,p 0x3)] [])
theorem t1964_ok : checkTreeNode 11 72 5 [0,0,0,0,1,4,0,3,0,2] [] [] t1964 = true := by
  decide +kernel
def t1963 : CertTree := (.dual 9999 [(500,p 0x2a525055120c510620d2cb),(333,p 0x2a525055120c50e620b2cb),(334,p 0x2a525044d18c50c620b1c5),(666,p 0x1529282268c6287145),(1000,p 0x4a52143),(2834,p 0x3)] [])
theorem t1963_ok : checkTreeNode 11 72 5 [0,0,0,4,1,0,0,3,0,2] [] [] t1963 = true := by
  decide +kernel
def t1962 : CertTree := (.branch false t6908 [(0,t6909),(1,t6910),(3,t6911),(5,t6912),(6,t6913),(8,t6914)])
theorem t1962_ok : checkTreeNode 11 72 5 [0,0,4,0,1,0,0,3,0,2] [] [] t1962 = true := by
  dsimp only [t1962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6908_ok,t6909_ok,t6910_ok,t6911_ok,t6912_ok,t6913_ok,t6914_ok]
  decide +kernel
def t1961 : CertTree := (.branch false t6901 [(0,t6902),(2,t6903),(3,t6904),(5,t6905),(6,t6906),(8,t6907)])
theorem t1961_ok : checkTreeNode 11 72 5 [0,4,0,0,1,0,0,3,0,2] [] [] t1961 = true := by
  dsimp only [t1961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6901_ok,t6902_ok,t6903_ok,t6904_ok,t6905_ok,t6906_ok,t6907_ok]
  decide +kernel
end Pure11L72
