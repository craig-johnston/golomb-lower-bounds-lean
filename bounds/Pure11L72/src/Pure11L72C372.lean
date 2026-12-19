import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225756 : CertTree := (.conflictDup 1 3 6 8)
theorem t225756_ok : checkTreeNode 11 72 15 [4,5,12,0,1,6,14,3,8,2] [] [] t225756 = true := by
  decide +kernel
def t225755 : CertTree := (.conflictDup 0 3 3 6)
theorem t225755_ok : checkTreeNode 11 72 15 [4,5,12,14,1,6,0,3,8,2] [] [] t225755 = true := by
  decide +kernel
def t225754 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t225754_ok : checkTreeNode 11 72 15 [4,5,12,0,1,6,0,3,8,2] [14] [] t225754 = true := by
  decide +kernel
def t225753 : CertTree := (.conflictDup 4 6 6 8)
theorem t225753_ok : checkTreeNode 11 72 15 [4,5,0,6,1,14,12,3,8,2] [] [] t225753 = true := by
  decide +kernel
def t225752 : CertTree := (.conflictDup 1 4 6 10)
theorem t225752_ok : checkTreeNode 11 72 15 [4,5,14,6,1,0,12,3,8,2] [] [] t225752 = true := by
  decide +kernel
def t225751 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t225751_ok : checkTreeNode 11 72 15 [4,5,0,6,1,0,12,3,8,2] [14] [] t225751 = true := by
  decide +kernel
def t225750 : CertTree := (.conflictDup 4 6 7 10)
theorem t225750_ok : checkTreeNode 11 72 15 [4,5,0,6,1,14,8,3,10,2] [] [] t225750 = true := by
  decide +kernel
def t225749 : CertTree := (.conflictDup 0 3 6 10)
theorem t225749_ok : checkTreeNode 11 72 15 [4,5,14,6,1,0,8,3,10,2] [] [] t225749 = true := by
  decide +kernel
def t225748 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225748_ok : checkTreeNode 11 72 15 [4,5,0,6,1,0,8,3,10,2] [14] [] t225748 = true := by
  decide +kernel
def t220193 : CertTree := (.conflictDup 0 3 6 9)
theorem t220193_ok : checkTreeNode 11 72 14 [4,11,8,0,1,5,13,3,7,2] [] [] t220193 = true := by
  decide +kernel
def t220192 : CertTree := (.conflictDup 1 3 3 6)
theorem t220192_ok : checkTreeNode 11 72 14 [4,11,8,13,1,5,0,3,7,2] [] [] t220192 = true := by
  decide +kernel
def t220191 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t220191_ok : checkTreeNode 11 72 14 [4,11,8,0,1,5,0,3,7,2] [13] [] t220191 = true := by
  decide +kernel
def t220190 : CertTree := (.branch false t225754 [(3,t225755),(6,t225756)])
theorem t220190_ok : checkTreeNode 11 72 14 [4,5,12,0,1,6,0,3,8,2] [] [] t220190 = true := by
  dsimp only [t220190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225754_ok,t225755_ok,t225756_ok]
  decide +kernel
def t220189 : CertTree := (.branch false t225751 [(2,t225752),(5,t225753)])
theorem t220189_ok : checkTreeNode 11 72 14 [4,5,0,6,1,0,12,3,8,2] [] [] t220189 = true := by
  dsimp only [t220189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225751_ok,t225752_ok,t225753_ok]
  decide +kernel
def t220188 : CertTree := (.branch false t225748 [(2,t225749),(5,t225750)])
theorem t220188_ok : checkTreeNode 11 72 14 [4,5,0,6,1,0,8,3,10,2] [] [] t220188 = true := by
  dsimp only [t220188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225748_ok,t225749_ok,t225750_ok]
  decide +kernel
def t207395 : CertTree := (.branch false t220191 [(3,t220192),(6,t220193)])
theorem t207395_ok : checkTreeNode 11 72 13 [4,11,8,0,1,5,0,3,7,2] [] [] t207395 = true := by
  dsimp only [t207395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220191_ok,t220192_ok,t220193_ok]
  decide +kernel
def t207394 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t207394_ok : checkTreeNode 11 72 13 [4,5,0,0,1,6,12,3,8,2] [] [] t207394 = true := by
  decide +kernel
def t207393 : CertTree := (.conflictDup 3 5 7 10)
theorem t207393_ok : checkTreeNode 11 72 13 [4,5,0,12,1,6,0,3,8,2] [] [] t207393 = true := by
  decide +kernel
def t207392 : CertTree := (.advance 7 10 t220190)
theorem t207392_ok : checkTreeNode 11 72 13 [4,5,12,0,1,6,0,3,8,2] [] [] t207392 = true := by
  dsimp only [t207392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220190_ok]
  decide +kernel
def t207391 : CertTree := (.dual 16 [(1,p 0x1524e612728d34518828c2),(2,p 0x939c58e18c4),(1,p 0x1618c6),(1,p 0x18c6)] [])
theorem t207391_ok : checkTreeNode 11 72 13 [4,5,0,0,1,6,0,3,8,2] [12] [] t207391 = true := by
  decide +kernel
def t207390 : CertTree := (.advance 7 10 t220189)
theorem t207390_ok : checkTreeNode 11 72 13 [4,5,0,6,1,0,12,3,8,2] [] [] t207390 = true := by
  dsimp only [t207390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220189_ok]
  decide +kernel
def t207389 : CertTree := (.conflictDup 4 6 7 10)
theorem t207389_ok : checkTreeNode 11 72 13 [4,5,0,6,1,12,0,3,8,2] [] [] t207389 = true := by
  decide +kernel
def t207388 : CertTree := (.dual 2 [(1,p 0x89a318a)] [])
theorem t207388_ok : checkTreeNode 11 72 13 [4,5,12,6,1,0,0,3,8,2] [] [] t207388 = true := by
  decide +kernel
def t207387 : CertTree := (.dual 16 [(1,p 0x154c9314318834518828c2),(2,p 0x4cd18c50e18c4),(1,p 0x34631418c6),(1,p 0x18c6)] [])
theorem t207387_ok : checkTreeNode 11 72 13 [4,5,0,6,1,0,0,3,8,2] [12] [] t207387 = true := by
  decide +kernel
def t207386 : CertTree := (.advance 7 9 t220188)
theorem t207386_ok : checkTreeNode 11 72 13 [4,5,0,6,1,0,8,3,10,2] [] [] t207386 = true := by
  dsimp only [t207386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220188_ok]
  decide +kernel
def t207385 : CertTree := (.conflictDup 5 7 7 10)
theorem t207385_ok : checkTreeNode 11 72 13 [4,5,6,0,1,7,10,3,12,2] [] [] t207385 = true := by
  decide +kernel
def t207384 : CertTree := (.conflictDup 3 5 6 8)
theorem t207384_ok : checkTreeNode 11 72 13 [4,5,6,12,1,7,10,3,0,2] [] [] t207384 = true := by
  decide +kernel
def t207383 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207383_ok : checkTreeNode 11 72 13 [4,5,6,0,1,7,10,3,0,2] [12] [] t207383 = true := by
  decide +kernel
def t182965 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t182965_ok : checkTreeNode 11 72 12 [4,0,8,0,1,5,11,3,7,2] [] [] t182965 = true := by
  decide +kernel
def t182964 : CertTree := (.conflictDup 3 5 7 10)
theorem t182964_ok : checkTreeNode 11 72 12 [4,0,8,11,1,5,0,3,7,2] [] [] t182964 = true := by
  decide +kernel
def t182963 : CertTree := (.advance 7 10 t207395)
theorem t182963_ok : checkTreeNode 11 72 12 [4,11,8,0,1,5,0,3,7,2] [] [] t182963 = true := by
  dsimp only [t182963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207395_ok]
  decide +kernel
def t182962 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t182962_ok : checkTreeNode 11 72 12 [4,0,8,0,1,5,0,3,7,2] [11] [] t182962 = true := by
  decide +kernel
def t182961 : CertTree := (.branch false t207391 [(2,t207392),(3,t207393),(6,t207394)])
theorem t182961_ok : checkTreeNode 11 72 12 [4,5,0,0,1,6,0,3,8,2] [] [] t182961 = true := by
  dsimp only [t182961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207391_ok,t207392_ok,t207393_ok,t207394_ok]
  decide +kernel
def t182960 : CertTree := (.branch false t207387 [(2,t207388),(5,t207389),(6,t207390)])
theorem t182960_ok : checkTreeNode 11 72 12 [4,5,0,6,1,0,0,3,8,2] [] [] t182960 = true := by
  dsimp only [t182960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207387_ok,t207388_ok,t207389_ok,t207390_ok]
  decide +kernel
def t182959 : CertTree := (.advance 8 10 t207386)
theorem t182959_ok : checkTreeNode 11 72 12 [4,5,0,6,1,0,8,3,10,2] [] [] t182959 = true := by
  dsimp only [t182959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207386_ok]
  decide +kernel
def t182958 : CertTree := (.branch false t207383 [(3,t207384),(8,t207385)])
theorem t182958_ok : checkTreeNode 11 72 12 [4,5,6,0,1,7,10,3,0,2] [] [] t182958 = true := by
  dsimp only [t182958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207383_ok,t207384_ok,t207385_ok]
  decide +kernel
def t150071 : CertTree := (.branch false t182962 [(1,t182963),(3,t182964),(6,t182965)])
theorem t150071_ok : checkTreeNode 11 72 11 [4,0,8,0,1,5,0,3,7,2] [] [] t150071 = true := by
  dsimp only [t150071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182962_ok,t182963_ok,t182964_ok,t182965_ok]
  decide +kernel
def t150070 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t150070_ok : checkTreeNode 11 72 11 [4,7,0,5,1,8,0,3,10,2] [] [] t150070 = true := by
  decide +kernel
def t150069 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150069_ok : checkTreeNode 11 72 11 [4,7,0,5,1,8,10,3,0,2] [] [] t150069 = true := by
  decide +kernel
def t150068 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t150068_ok : checkTreeNode 11 72 11 [4,7,10,5,1,8,0,3,0,2] [] [] t150068 = true := by
  decide +kernel
def t150067 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t150067_ok : checkTreeNode 11 72 11 [4,7,0,5,1,8,0,3,0,2] [10] [] t150067 = true := by
  decide +kernel
def t150066 : CertTree := (.advance 7 9 t182961)
theorem t150066_ok : checkTreeNode 11 72 11 [4,5,0,0,1,6,0,3,8,2] [] [] t150066 = true := by
  dsimp only [t150066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182961_ok]
  decide +kernel
def t150065 : CertTree := (.conflictDup 1 3 7 9)
theorem t150065_ok : checkTreeNode 11 72 11 [4,5,8,0,1,6,0,3,10,2] [] [] t150065 = true := by
  decide +kernel
def t150064 : CertTree := (.conflictDup 1 3 6 8)
theorem t150064_ok : checkTreeNode 11 72 11 [4,5,8,0,1,6,10,3,0,2] [] [] t150064 = true := by
  decide +kernel
def t150063 : CertTree := (.conflictDup 0 3 3 6)
theorem t150063_ok : checkTreeNode 11 72 11 [4,5,8,10,1,6,0,3,0,2] [] [] t150063 = true := by
  decide +kernel
def t150062 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t150062_ok : checkTreeNode 11 72 11 [4,5,8,0,1,6,0,3,0,2] [10] [] t150062 = true := by
  decide +kernel
def t150061 : CertTree := (.advance 7 9 t182960)
theorem t150061_ok : checkTreeNode 11 72 11 [4,5,0,6,1,0,0,3,8,2] [] [] t150061 = true := by
  dsimp only [t150061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182960_ok]
  decide +kernel
def t150060 : CertTree := (.advance 6 8 t182959)
theorem t150060_ok : checkTreeNode 11 72 11 [4,5,0,6,1,0,8,3,10,2] [] [] t150060 = true := by
  dsimp only [t150060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182959_ok]
  decide +kernel
def t150059 : CertTree := (.conflictDup 4 6 6 8)
theorem t150059_ok : checkTreeNode 11 72 11 [4,5,0,6,1,10,8,3,0,2] [] [] t150059 = true := by
  decide +kernel
def t150058 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t150058_ok : checkTreeNode 11 72 11 [4,5,10,6,1,0,8,3,0,2] [] [] t150058 = true := by
  decide +kernel
def t150057 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t150057_ok : checkTreeNode 11 72 11 [4,5,0,6,1,0,8,3,0,2] [10] [] t150057 = true := by
  decide +kernel
def t150056 : CertTree := (.conflictDup 0 3 7 10)
theorem t150056_ok : checkTreeNode 11 72 11 [4,5,6,0,1,7,0,3,10,2] [] [] t150056 = true := by
  decide +kernel
def t150055 : CertTree := (.advance 1 3 t182958)
theorem t150055_ok : checkTreeNode 11 72 11 [4,5,6,0,1,7,10,3,0,2] [] [] t150055 = true := by
  dsimp only [t150055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182958_ok]
  decide +kernel
def t150054 : CertTree := (.conflictDup 1 3 3 5)
theorem t150054_ok : checkTreeNode 11 72 11 [4,5,6,10,1,7,0,3,0,2] [] [] t150054 = true := by
  decide +kernel
def t150053 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t150053_ok : checkTreeNode 11 72 11 [4,5,6,0,1,7,0,3,0,2] [10] [] t150053 = true := by
  decide +kernel
def t110886 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t110886_ok : checkTreeNode 11 72 10 [4,0,6,0,1,0,9,3,5,2] [] [] t110886 = true := by
  decide +kernel
def t110885 : CertTree := (.conflictDup 4 6 7 10)
theorem t110885_ok : checkTreeNode 11 72 10 [4,0,6,0,1,9,0,3,5,2] [] [] t110885 = true := by
  decide +kernel
def t110884 : CertTree := (.conflictDup 3 5 7 10)
theorem t110884_ok : checkTreeNode 11 72 10 [4,0,6,9,1,0,0,3,5,2] [] [] t110884 = true := by
  decide +kernel
def t110883 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t110883_ok : checkTreeNode 11 72 10 [4,9,6,0,1,0,0,3,5,2] [] [] t110883 = true := by
  decide +kernel
def t110882 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t110882_ok : checkTreeNode 11 72 10 [4,0,6,0,1,0,0,3,5,2] [9] [] t110882 = true := by
  decide +kernel
def t110881 : CertTree := (.advance 7 9 t150071)
theorem t110881_ok : checkTreeNode 11 72 10 [4,0,8,0,1,5,0,3,7,2] [] [] t110881 = true := by
  dsimp only [t110881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150071_ok]
  decide +kernel
def t110880 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t110880_ok : checkTreeNode 11 72 10 [4,0,7,0,1,5,9,3,8,2] [] [] t110880 = true := by
  decide +kernel
def t110879 : CertTree := (.conflictDup 3 5 8 10)
theorem t110879_ok : checkTreeNode 11 72 10 [4,0,7,9,1,5,0,3,8,2] [] [] t110879 = true := by
  decide +kernel
def t110878 : CertTree := (.conflictDup 0 2 7 10)
theorem t110878_ok : checkTreeNode 11 72 10 [4,9,7,0,1,5,0,3,8,2] [] [] t110878 = true := by
  decide +kernel
def t110877 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110877_ok : checkTreeNode 11 72 10 [4,0,7,0,1,5,0,3,8,2] [9] [] t110877 = true := by
  decide +kernel
def t110876 : CertTree := (.conflictDup 0 2 7 9)
theorem t110876_ok : checkTreeNode 11 72 10 [4,8,7,0,1,5,0,3,9,2] [] [] t110876 = true := by
  decide +kernel
def t110875 : CertTree := (.conflictDup 0 2 6 8)
theorem t110875_ok : checkTreeNode 11 72 10 [4,8,7,0,1,5,9,3,0,2] [] [] t110875 = true := by
  decide +kernel
def t110874 : CertTree := (.conflictDup 1 3 3 6)
theorem t110874_ok : checkTreeNode 11 72 10 [4,8,7,9,1,5,0,3,0,2] [] [] t110874 = true := by
  decide +kernel
def t110873 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110873_ok : checkTreeNode 11 72 10 [4,8,7,0,1,5,0,3,0,2] [9] [] t110873 = true := by
  decide +kernel
def t110872 : CertTree := (.conflictDup 0 2 8 10)
theorem t110872_ok : checkTreeNode 11 72 10 [4,7,8,0,1,5,0,3,9,2] [] [] t110872 = true := by
  decide +kernel
def t110871 : CertTree := (.conflictDup 1 3 4 7)
theorem t110871_ok : checkTreeNode 11 72 10 [4,7,8,0,1,5,9,3,0,2] [] [] t110871 = true := by
  decide +kernel
def t110870 : CertTree := (.conflictDup 1 3 3 6)
theorem t110870_ok : checkTreeNode 11 72 10 [4,7,8,9,1,5,0,3,0,2] [] [] t110870 = true := by
  decide +kernel
def t110869 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110869_ok : checkTreeNode 11 72 10 [4,7,8,0,1,5,0,3,0,2] [9] [] t110869 = true := by
  decide +kernel
def t110868 : CertTree := (.conflictDup 0 2 7 9)
theorem t110868_ok : checkTreeNode 11 72 10 [4,8,0,5,1,0,7,3,9,2] [] [] t110868 = true := by
  decide +kernel
def t110867 : CertTree := (.conflictDup 4 6 6 8)
theorem t110867_ok : checkTreeNode 11 72 10 [4,8,0,5,1,9,7,3,0,2] [] [] t110867 = true := by
  decide +kernel
def t110866 : CertTree := (.dual 10002 [(556,p 0xa94940a49c88e62863103186),(555,p 0x54a4a0524e4473143188),(556,p 0x2a52503c73143188)] [])
theorem t110866_ok : checkTreeNode 11 72 10 [4,8,9,5,1,0,7,3,0,2] [] [] t110866 = true := by
  decide +kernel
def t110865 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t110865_ok : checkTreeNode 11 72 10 [4,8,0,5,1,0,7,3,0,2] [9] [] t110865 = true := by
  decide +kernel
def t110864 : CertTree := (.branch false t150067 [(2,t150068),(6,t150069),(8,t150070)])
theorem t110864_ok : checkTreeNode 11 72 10 [4,7,0,5,1,8,0,3,0,2] [] [] t110864 = true := by
  dsimp only [t110864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150067_ok,t150068_ok,t150069_ok,t150070_ok]
  decide +kernel
def t110863 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t110863_ok : checkTreeNode 11 72 10 [4,0,5,0,1,6,9,3,8,2] [] [] t110863 = true := by
  decide +kernel
def t110862 : CertTree := (.conflictDup 3 5 8 10)
theorem t110862_ok : checkTreeNode 11 72 10 [4,0,5,9,1,6,0,3,8,2] [] [] t110862 = true := by
  decide +kernel
def t110861 : CertTree := (.conflictDup 0 2 7 10)
theorem t110861_ok : checkTreeNode 11 72 10 [4,9,5,0,1,6,0,3,8,2] [] [] t110861 = true := by
  decide +kernel
def t110860 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110860_ok : checkTreeNode 11 72 10 [4,0,5,0,1,6,0,3,8,2] [9] [] t110860 = true := by
  decide +kernel
def t110859 : CertTree := (.conflictDup 0 2 7 9)
theorem t110859_ok : checkTreeNode 11 72 10 [4,8,5,0,1,6,0,3,9,2] [] [] t110859 = true := by
  decide +kernel
def t110858 : CertTree := (.conflictDup 0 2 6 8)
theorem t110858_ok : checkTreeNode 11 72 10 [4,8,5,0,1,6,9,3,0,2] [] [] t110858 = true := by
  decide +kernel
def t110857 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t110857_ok : checkTreeNode 11 72 10 [4,8,5,9,1,6,0,3,0,2] [] [] t110857 = true := by
  decide +kernel
def t110856 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110856_ok : checkTreeNode 11 72 10 [4,8,5,0,1,6,0,3,0,2] [9] [] t110856 = true := by
  decide +kernel
def t110855 : CertTree := (.conflictDup 1 3 8 10)
theorem t110855_ok : checkTreeNode 11 72 10 [4,6,5,0,1,7,0,3,9,2] [] [] t110855 = true := by
  decide +kernel
def t110854 : CertTree := (.dual 10001 [(1667,p 0x1529281a2906),(833,p 0x54a4a02908)] [])
theorem t110854_ok : checkTreeNode 11 72 10 [4,6,5,0,1,7,9,3,0,2] [] [] t110854 = true := by
  decide +kernel
def t110853 : CertTree := (.conflictDup 0 2 3 5)
theorem t110853_ok : checkTreeNode 11 72 10 [4,6,5,9,1,7,0,3,0,2] [] [] t110853 = true := by
  decide +kernel
def t110852 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110852_ok : checkTreeNode 11 72 10 [4,6,5,0,1,7,0,3,0,2] [9] [] t110852 = true := by
  decide +kernel
def t110851 : CertTree := (.advance 8 10 t150066)
theorem t110851_ok : checkTreeNode 11 72 10 [4,5,0,0,1,6,0,3,8,2] [] [] t110851 = true := by
  dsimp only [t110851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150066_ok]
  decide +kernel
def t110850 : CertTree := (.branch false t150062 [(3,t150063),(6,t150064),(8,t150065)])
theorem t110850_ok : checkTreeNode 11 72 10 [4,5,8,0,1,6,0,3,0,2] [] [] t110850 = true := by
  dsimp only [t110850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150062_ok,t150063_ok,t150064_ok,t150065_ok]
  decide +kernel
def t110849 : CertTree := (.advance 8 10 t150061)
theorem t110849_ok : checkTreeNode 11 72 10 [4,5,0,6,1,0,0,3,8,2] [] [] t110849 = true := by
  dsimp only [t110849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150061_ok]
  decide +kernel
def t110848 : CertTree := (.branch false t150057 [(2,t150058),(5,t150059),(8,t150060)])
theorem t110848_ok : checkTreeNode 11 72 10 [4,5,0,6,1,0,8,3,0,2] [] [] t110848 = true := by
  dsimp only [t110848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150057_ok,t150058_ok,t150059_ok,t150060_ok]
  decide +kernel
def t110847 : CertTree := (.branch false t150053 [(3,t150054),(6,t150055),(8,t150056)])
theorem t110847_ok : checkTreeNode 11 72 10 [4,5,6,0,1,7,0,3,0,2] [] [] t110847 = true := by
  dsimp only [t110847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150053_ok,t150054_ok,t150055_ok,t150056_ok]
  decide +kernel
def t71199 : CertTree := (.branch false t110882 [(1,t110883),(3,t110884),(5,t110885),(6,t110886)])
theorem t71199_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,0,3,5,2] [] [] t71199 = true := by
  dsimp only [t71199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110882_ok,t110883_ok,t110884_ok,t110885_ok,t110886_ok]
  decide +kernel
def t71198 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t71198_ok : checkTreeNode 11 72 9 [4,0,0,0,1,5,8,3,7,2] [] [] t71198 = true := by
  decide +kernel
def t71197 : CertTree := (.conflictDup 3 5 8 10)
theorem t71197_ok : checkTreeNode 11 72 9 [4,0,0,8,1,5,0,3,7,2] [] [] t71197 = true := by
  decide +kernel
def t71196 : CertTree := (.advance 8 10 t110881)
theorem t71196_ok : checkTreeNode 11 72 9 [4,0,8,0,1,5,0,3,7,2] [] [] t71196 = true := by
  dsimp only [t71196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110881_ok]
  decide +kernel
def t71195 : CertTree := (.conflictDup 0 2 7 10)
theorem t71195_ok : checkTreeNode 11 72 9 [4,8,0,0,1,5,0,3,7,2] [] [] t71195 = true := by
  decide +kernel
def t71194 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t71194_ok : checkTreeNode 11 72 9 [4,0,0,0,1,5,0,3,7,2] [8] [] t71194 = true := by
  decide +kernel
def t71193 : CertTree := (.branch false t110877 [(1,t110878),(3,t110879),(6,t110880)])
theorem t71193_ok : checkTreeNode 11 72 9 [4,0,7,0,1,5,0,3,8,2] [] [] t71193 = true := by
  dsimp only [t71193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110877_ok,t110878_ok,t110879_ok,t110880_ok]
  decide +kernel
def t71192 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t71192_ok : checkTreeNode 11 72 9 [4,0,7,0,1,5,8,3,0,2] [] [] t71192 = true := by
  decide +kernel
def t71191 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t71191_ok : checkTreeNode 11 72 9 [4,0,7,8,1,5,0,3,0,2] [] [] t71191 = true := by
  decide +kernel
def t71190 : CertTree := (.branch false t110873 [(3,t110874),(6,t110875),(8,t110876)])
theorem t71190_ok : checkTreeNode 11 72 9 [4,8,7,0,1,5,0,3,0,2] [] [] t71190 = true := by
  dsimp only [t71190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110873_ok,t110874_ok,t110875_ok,t110876_ok]
  decide +kernel
def t71189 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t71189_ok : checkTreeNode 11 72 9 [4,0,7,0,1,5,0,3,0,2] [8] [] t71189 = true := by
  decide +kernel
def t71188 : CertTree := (.conflictDup 0 2 7 9)
theorem t71188_ok : checkTreeNode 11 72 9 [4,7,0,0,1,5,0,3,8,2] [] [] t71188 = true := by
  decide +kernel
def t71187 : CertTree := (.conflictDup 0 2 6 8)
theorem t71187_ok : checkTreeNode 11 72 9 [4,7,0,0,1,5,8,3,0,2] [] [] t71187 = true := by
  decide +kernel
def t71186 : CertTree := (.dual 9998 [(385,p 0x54a4a0a94730a39441c834618830c2),(384,p 0x54a4a0a92730939441c834618830c2),(769,p 0x54a4a018c6)] [])
theorem t71186_ok : checkTreeNode 11 72 9 [4,7,0,8,1,5,0,3,0,2] [] [] t71186 = true := by
  decide +kernel
def t71185 : CertTree := (.branch false t110869 [(3,t110870),(6,t110871),(8,t110872)])
theorem t71185_ok : checkTreeNode 11 72 9 [4,7,8,0,1,5,0,3,0,2] [] [] t71185 = true := by
  dsimp only [t71185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110869_ok,t110870_ok,t110871_ok,t110872_ok]
  decide +kernel
def t71184 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t71184_ok : checkTreeNode 11 72 9 [4,7,0,0,1,5,0,3,0,2] [8] [] t71184 = true := by
  decide +kernel
def t71183 : CertTree := (.conflictDup 6 8 8 10)
theorem t71183_ok : checkTreeNode 11 72 9 [4,0,0,5,1,0,7,3,8,2] [] [] t71183 = true := by
  decide +kernel
def t71182 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t71182_ok : checkTreeNode 11 72 9 [4,0,0,5,1,8,7,3,0,2] [] [] t71182 = true := by
  decide +kernel
def t71181 : CertTree := (.dual 10000 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x29290a1082)] [])
theorem t71181_ok : checkTreeNode 11 72 9 [4,0,8,5,1,0,7,3,0,2] [] [] t71181 = true := by
  decide +kernel
def t71180 : CertTree := (.branch false t110865 [(2,t110866),(5,t110867),(8,t110868)])
theorem t71180_ok : checkTreeNode 11 72 9 [4,8,0,5,1,0,7,3,0,2] [] [] t71180 = true := by
  dsimp only [t71180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110865_ok,t110866_ok,t110867_ok,t110868_ok]
  decide +kernel
def t71179 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t71179_ok : checkTreeNode 11 72 9 [4,0,0,5,1,0,7,3,0,2] [8] [] t71179 = true := by
  decide +kernel
def t71178 : CertTree := (.conflictDup 0 2 7 9)
theorem t71178_ok : checkTreeNode 11 72 9 [4,7,0,5,1,0,0,3,8,2] [] [] t71178 = true := by
  decide +kernel
def t71177 : CertTree := (.conflictDup 0 2 6 8)
theorem t71177_ok : checkTreeNode 11 72 9 [4,7,0,5,1,0,8,3,0,2] [] [] t71177 = true := by
  decide +kernel
def t71176 : CertTree := (.advance 4 6 t110864)
theorem t71176_ok : checkTreeNode 11 72 9 [4,7,0,5,1,8,0,3,0,2] [] [] t71176 = true := by
  dsimp only [t71176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110864_ok]
  decide +kernel
def t71175 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t71175_ok : checkTreeNode 11 72 9 [4,7,8,5,1,0,0,3,0,2] [] [] t71175 = true := by
  decide +kernel
def t71174 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t71174_ok : checkTreeNode 11 72 9 [4,7,0,5,1,0,0,3,0,2] [8] [] t71174 = true := by
  decide +kernel
def t71173 : CertTree := (.branch false t110860 [(1,t110861),(3,t110862),(6,t110863)])
theorem t71173_ok : checkTreeNode 11 72 9 [4,0,5,0,1,6,0,3,8,2] [] [] t71173 = true := by
  dsimp only [t71173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110860_ok,t110861_ok,t110862_ok,t110863_ok]
  decide +kernel
def t71172 : CertTree := (.dual 5 [(1,p 0x15292812938d14830e1882)] [])
theorem t71172_ok : checkTreeNode 11 72 9 [4,0,5,0,1,6,8,3,0,2] [] [] t71172 = true := by
  decide +kernel
def t71171 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t71171_ok : checkTreeNode 11 72 9 [4,0,5,8,1,6,0,3,0,2] [] [] t71171 = true := by
  decide +kernel
def t71170 : CertTree := (.branch false t110856 [(3,t110857),(6,t110858),(8,t110859)])
theorem t71170_ok : checkTreeNode 11 72 9 [4,8,5,0,1,6,0,3,0,2] [] [] t71170 = true := by
  dsimp only [t71170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110856_ok,t110857_ok,t110858_ok,t110859_ok]
  decide +kernel
def t71169 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t71169_ok : checkTreeNode 11 72 9 [4,0,5,0,1,6,0,3,0,2] [8] [] t71169 = true := by
  decide +kernel
def t71168 : CertTree := (.branch false t110852 [(3,t110853),(6,t110854),(8,t110855)])
theorem t71168_ok : checkTreeNode 11 72 9 [4,6,5,0,1,7,0,3,0,2] [] [] t71168 = true := by
  dsimp only [t71168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110852_ok,t110853_ok,t110854_ok,t110855_ok]
  decide +kernel
def t71167 : CertTree := (.advance 0 2 t110851)
theorem t71167_ok : checkTreeNode 11 72 9 [4,5,0,0,1,6,0,3,8,2] [] [] t71167 = true := by
  dsimp only [t71167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110851_ok]
  decide +kernel
def t71166 : CertTree := (.dual 10000 [(588,p 0x54a4a0524e292614929134618828c2),(883,p 0xa94940b1c318818c2),(294,p 0x14948b1c318818c2)] [])
theorem t71166_ok : checkTreeNode 11 72 9 [4,5,0,0,1,6,8,3,0,2] [] [] t71166 = true := by
  decide +kernel
def t71165 : CertTree := (.conflictDup 0 2 3 5)
theorem t71165_ok : checkTreeNode 11 72 9 [4,5,0,8,1,6,0,3,0,2] [] [] t71165 = true := by
  decide +kernel
def t71164 : CertTree := (.advance 0 2 t110850)
theorem t71164_ok : checkTreeNode 11 72 9 [4,5,8,0,1,6,0,3,0,2] [] [] t71164 = true := by
  dsimp only [t71164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110850_ok]
  decide +kernel
def t71163 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t71163_ok : checkTreeNode 11 72 9 [4,5,0,0,1,6,0,3,0,2] [8] [] t71163 = true := by
  decide +kernel
def t71162 : CertTree := (.advance 0 2 t110849)
theorem t71162_ok : checkTreeNode 11 72 9 [4,5,0,6,1,0,0,3,8,2] [] [] t71162 = true := by
  dsimp only [t71162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110849_ok]
  decide +kernel
def t71161 : CertTree := (.advance 0 2 t110848)
theorem t71161_ok : checkTreeNode 11 72 9 [4,5,0,6,1,0,8,3,0,2] [] [] t71161 = true := by
  dsimp only [t71161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110848_ok]
  decide +kernel
def t71160 : CertTree := (.conflictDup 0 2 4 6)
theorem t71160_ok : checkTreeNode 11 72 9 [4,5,0,6,1,8,0,3,0,2] [] [] t71160 = true := by
  decide +kernel
def t71159 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t71159_ok : checkTreeNode 11 72 9 [4,5,8,6,1,0,0,3,0,2] [] [] t71159 = true := by
  decide +kernel
def t71158 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t71158_ok : checkTreeNode 11 72 9 [4,5,0,6,1,0,0,3,0,2] [8] [] t71158 = true := by
  decide +kernel
def t71157 : CertTree := (.conflictDup 6 8 8 10)
theorem t71157_ok : checkTreeNode 11 72 9 [4,5,6,0,1,0,7,3,8,2] [] [] t71157 = true := by
  decide +kernel
def t71156 : CertTree := (.conflictDup 0 3 5 7)
theorem t71156_ok : checkTreeNode 11 72 9 [4,5,6,0,1,8,7,3,0,2] [] [] t71156 = true := by
  decide +kernel
def t71155 : CertTree := (.conflictDup 0 2 3 5)
theorem t71155_ok : checkTreeNode 11 72 9 [4,5,6,8,1,0,7,3,0,2] [] [] t71155 = true := by
  decide +kernel
def t71154 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t71154_ok : checkTreeNode 11 72 9 [4,5,6,0,1,0,7,3,0,2] [8] [] t71154 = true := by
  decide +kernel
def t71153 : CertTree := (.advance 0 2 t110847)
theorem t71153_ok : checkTreeNode 11 72 9 [4,5,6,0,1,7,0,3,0,2] [] [] t71153 = true := by
  dsimp only [t71153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110847_ok]
  decide +kernel
def t39224 : CertTree := (.advance 7 9 t71199)
theorem t39224_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,0,3,5,2] [] [] t39224 = true := by
  dsimp only [t39224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71199_ok]
  decide +kernel
def t39223 : CertTree := (.conflictDup 0 2 7 9)
theorem t39223_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,5,3,7,2] [] [] t39223 = true := by
  decide +kernel
def t39222 : CertTree := (.conflictDup 4 6 6 8)
theorem t39222_ok : checkTreeNode 11 72 8 [4,6,0,0,1,7,5,3,0,2] [] [] t39222 = true := by
  decide +kernel
def t39221 : CertTree := (.conflictDup 3 5 6 8)
theorem t39221_ok : checkTreeNode 11 72 8 [4,6,0,7,1,0,5,3,0,2] [] [] t39221 = true := by
  decide +kernel
def t39220 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t39220_ok : checkTreeNode 11 72 8 [4,6,7,0,1,0,5,3,0,2] [] [] t39220 = true := by
  decide +kernel
def t39219 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t39219_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,5,3,0,2] [7] [] t39219 = true := by
  decide +kernel
def t39218 : CertTree := (.branch false t71194 [(1,t71195),(2,t71196),(3,t71197),(6,t71198)])
theorem t39218_ok : checkTreeNode 11 72 8 [4,0,0,0,1,5,0,3,7,2] [] [] t39218 = true := by
  dsimp only [t39218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71194_ok,t71195_ok,t71196_ok,t71197_ok,t71198_ok]
  decide +kernel
def t39217 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t39217_ok : checkTreeNode 11 72 8 [4,0,0,0,1,5,7,3,0,2] [] [] t39217 = true := by
  decide +kernel
def t39216 : CertTree := (.dual 9998 [(714,p 0xa94941528e614728839069a3082),(1429,p 0xa4a438a1082)] [])
theorem t39216_ok : checkTreeNode 11 72 8 [4,0,0,7,1,5,0,3,0,2] [] [] t39216 = true := by
  decide +kernel
def t39215 : CertTree := (.branch false t71189 [(1,t71190),(3,t71191),(6,t71192),(8,t71193)])
theorem t39215_ok : checkTreeNode 11 72 8 [4,0,7,0,1,5,0,3,0,2] [] [] t39215 = true := by
  dsimp only [t39215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71189_ok,t71190_ok,t71191_ok,t71192_ok,t71193_ok]
  decide +kernel
def t39214 : CertTree := (.branch false t71184 [(2,t71185),(3,t71186),(6,t71187),(8,t71188)])
theorem t39214_ok : checkTreeNode 11 72 8 [4,7,0,0,1,5,0,3,0,2] [] [] t39214 = true := by
  dsimp only [t39214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71184_ok,t71185_ok,t71186_ok,t71187_ok,t71188_ok]
  decide +kernel
def t39213 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t39213_ok : checkTreeNode 11 72 8 [4,0,0,0,1,5,0,3,0,2] [7] [] t39213 = true := by
  decide +kernel
def t39212 : CertTree := (.dual 9 [(1,p 0x2668c628631058e1082),(1,p 0x1134631458a1082),(2,p 0x1134631438a1082)] [])
theorem t39212_ok : checkTreeNode 11 72 8 [4,0,0,5,1,0,0,3,7,2] [] [] t39212 = true := by
  decide +kernel
def t39211 : CertTree := (.branch false t71179 [(1,t71180),(2,t71181),(5,t71182),(8,t71183)])
theorem t39211_ok : checkTreeNode 11 72 8 [4,0,0,5,1,0,7,3,0,2] [] [] t39211 = true := by
  dsimp only [t39211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71179_ok,t71180_ok,t71181_ok,t71182_ok,t71183_ok]
  decide +kernel
def t39210 : CertTree := (.dual 9998 [(714,p 0xa94941528e614728839069a3082),(1429,p 0xa4a438a1082)] [])
theorem t39210_ok : checkTreeNode 11 72 8 [4,0,0,5,1,7,0,3,0,2] [] [] t39210 = true := by
  decide +kernel
def t39209 : CertTree := (.dual 10001 [(667,p 0xa949415448314398818c3162882),(333,p 0xa9494153c7314318818c3162882),(1000,p 0x2a525044d18c50a1082)] [])
theorem t39209_ok : checkTreeNode 11 72 8 [4,0,7,5,1,0,0,3,0,2] [] [] t39209 = true := by
  decide +kernel
def t39208 : CertTree := (.branch false t71174 [(2,t71175),(5,t71176),(6,t71177),(8,t71178)])
theorem t39208_ok : checkTreeNode 11 72 8 [4,7,0,5,1,0,0,3,0,2] [] [] t39208 = true := by
  dsimp only [t39208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71174_ok,t71175_ok,t71176_ok,t71177_ok,t71178_ok]
  decide +kernel
def t39207 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t39207_ok : checkTreeNode 11 72 8 [4,0,0,5,1,0,0,3,0,2] [7] [] t39207 = true := by
  decide +kernel
def t39206 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t39206_ok : checkTreeNode 11 72 8 [4,0,5,0,1,0,7,3,6,2] [] [] t39206 = true := by
  decide +kernel
def t39205 : CertTree := (.conflictDup 4 6 8 10)
theorem t39205_ok : checkTreeNode 11 72 8 [4,0,5,0,1,7,0,3,6,2] [] [] t39205 = true := by
  decide +kernel
def t39204 : CertTree := (.conflictDup 3 5 8 10)
theorem t39204_ok : checkTreeNode 11 72 8 [4,0,5,7,1,0,0,3,6,2] [] [] t39204 = true := by
  decide +kernel
def t39203 : CertTree := (.conflictDup 0 2 7 10)
theorem t39203_ok : checkTreeNode 11 72 8 [4,7,5,0,1,0,0,3,6,2] [] [] t39203 = true := by
  decide +kernel
def t39202 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t39202_ok : checkTreeNode 11 72 8 [4,0,5,0,1,0,0,3,6,2] [7] [] t39202 = true := by
  decide +kernel
def t39201 : CertTree := (.branch false t71169 [(1,t71170),(3,t71171),(6,t71172),(8,t71173)])
theorem t39201_ok : checkTreeNode 11 72 8 [4,0,5,0,1,6,0,3,0,2] [] [] t39201 = true := by
  dsimp only [t39201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71169_ok,t71170_ok,t71171_ok,t71172_ok,t71173_ok]
  decide +kernel
def t39200 : CertTree := (.conflictDup 0 2 7 9)
theorem t39200_ok : checkTreeNode 11 72 8 [4,6,5,0,1,0,0,3,7,2] [] [] t39200 = true := by
  decide +kernel
def t39199 : CertTree := (.conflictDup 0 2 6 8)
theorem t39199_ok : checkTreeNode 11 72 8 [4,6,5,0,1,0,7,3,0,2] [] [] t39199 = true := by
  decide +kernel
def t39198 : CertTree := (.advance 4 6 t71168)
theorem t39198_ok : checkTreeNode 11 72 8 [4,6,5,0,1,7,0,3,0,2] [] [] t39198 = true := by
  dsimp only [t39198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71168_ok]
  decide +kernel
def t39197 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t39197_ok : checkTreeNode 11 72 8 [4,6,5,7,1,0,0,3,0,2] [] [] t39197 = true := by
  decide +kernel
def t39196 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t39196_ok : checkTreeNode 11 72 8 [4,6,5,0,1,0,0,3,0,2] [7] [] t39196 = true := by
  decide +kernel
def t39195 : CertTree := (.branch false t71163 [(2,t71164),(3,t71165),(6,t71166),(8,t71167)])
theorem t39195_ok : checkTreeNode 11 72 8 [4,5,0,0,1,6,0,3,0,2] [] [] t39195 = true := by
  dsimp only [t39195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71163_ok,t71164_ok,t71165_ok,t71166_ok,t71167_ok]
  decide +kernel
def t39194 : CertTree := (.branch false t71158 [(2,t71159),(5,t71160),(6,t71161),(8,t71162)])
theorem t39194_ok : checkTreeNode 11 72 8 [4,5,0,6,1,0,0,3,0,2] [] [] t39194 = true := by
  dsimp only [t39194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71158_ok,t71159_ok,t71160_ok,t71161_ok,t71162_ok]
  decide +kernel
def t39193 : CertTree := (.conflictDup 0 2 8 10)
theorem t39193_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,0,3,7,2] [] [] t39193 = true := by
  decide +kernel
def t39192 : CertTree := (.branch false t71154 [(3,t71155),(5,t71156),(8,t71157)])
theorem t39192_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,7,3,0,2] [] [] t39192 = true := by
  dsimp only [t39192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71154_ok,t71155_ok,t71156_ok,t71157_ok]
  decide +kernel
def t39191 : CertTree := (.advance 4 6 t71153)
theorem t39191_ok : checkTreeNode 11 72 8 [4,5,6,0,1,7,0,3,0,2] [] [] t39191 = true := by
  dsimp only [t39191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71153_ok]
  decide +kernel
def t39190 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t39190_ok : checkTreeNode 11 72 8 [4,5,6,7,1,0,0,3,0,2] [] [] t39190 = true := by
  decide +kernel
def t39189 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t39189_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,0,3,0,2] [7] [] t39189 = true := by
  decide +kernel
def t18929 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18929_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,6,3,5,2] [] [] t18929 = true := by
  decide +kernel
def t18928 : CertTree := (.conflictDup 4 6 8 10)
theorem t18928_ok : checkTreeNode 11 72 7 [4,0,0,0,1,6,0,3,5,2] [] [] t18928 = true := by
  decide +kernel
def t18927 : CertTree := (.conflictDup 3 5 8 10)
theorem t18927_ok : checkTreeNode 11 72 7 [4,0,0,6,1,0,0,3,5,2] [] [] t18927 = true := by
  decide +kernel
def t18926 : CertTree := (.advance 8 10 t39224)
theorem t18926_ok : checkTreeNode 11 72 7 [4,0,6,0,1,0,0,3,5,2] [] [] t18926 = true := by
  dsimp only [t18926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39224_ok]
  decide +kernel
def t18925 : CertTree := (.conflictDup 0 2 7 10)
theorem t18925_ok : checkTreeNode 11 72 7 [4,6,0,0,1,0,0,3,5,2] [] [] t18925 = true := by
  decide +kernel
def t18924 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t18924_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,0,3,5,2] [6] [] t18924 = true := by
  decide +kernel
def t18923 : CertTree := (.conflictDup 6 8 8 10)
theorem t18923_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,5,3,6,2] [] [] t18923 = true := by
  decide +kernel
def t18922 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t18922_ok : checkTreeNode 11 72 7 [4,0,0,0,1,6,5,3,0,2] [] [] t18922 = true := by
  decide +kernel
def t18921 : CertTree := (.dual 33 [(1,p 0xa94940a49c89062883105962882),(3,p 0xa94940a49c89062873105961882),(3,p 0x5494a038a1082),(1,p 0x1084)] [])
theorem t18921_ok : checkTreeNode 11 72 7 [4,0,0,6,1,0,5,3,0,2] [] [] t18921 = true := by
  decide +kernel
def t18920 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18920_ok : checkTreeNode 11 72 7 [4,0,6,0,1,0,5,3,0,2] [] [] t18920 = true := by
  decide +kernel
def t18919 : CertTree := (.branch false t39219 [(2,t39220),(3,t39221),(5,t39222),(8,t39223)])
theorem t18919_ok : checkTreeNode 11 72 7 [4,6,0,0,1,0,5,3,0,2] [] [] t18919 = true := by
  dsimp only [t18919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39219_ok,t39220_ok,t39221_ok,t39222_ok,t39223_ok]
  decide +kernel
def t18918 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18918_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,5,3,0,2] [6] [] t18918 = true := by
  decide +kernel
def t18917 : CertTree := (.branch false t39213 [(1,t39214),(2,t39215),(3,t39216),(6,t39217),(8,t39218)])
theorem t18917_ok : checkTreeNode 11 72 7 [4,0,0,0,1,5,0,3,0,2] [] [] t18917 = true := by
  dsimp only [t18917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39213_ok,t39214_ok,t39215_ok,t39216_ok,t39217_ok,t39218_ok]
  decide +kernel
def t18916 : CertTree := (.branch false t39207 [(1,t39208),(2,t39209),(5,t39210),(6,t39211),(8,t39212)])
theorem t18916_ok : checkTreeNode 11 72 7 [4,0,0,5,1,0,0,3,0,2] [] [] t18916 = true := by
  dsimp only [t18916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39207_ok,t39208_ok,t39209_ok,t39210_ok,t39211_ok,t39212_ok]
  decide +kernel
def t18915 : CertTree := (.branch false t39202 [(1,t39203),(3,t39204),(5,t39205),(6,t39206)])
theorem t18915_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,0,3,6,2] [] [] t18915 = true := by
  dsimp only [t18915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39202_ok,t39203_ok,t39204_ok,t39205_ok,t39206_ok]
  decide +kernel
def t18914 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18914_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,6,3,0,2] [] [] t18914 = true := by
  decide +kernel
def t18913 : CertTree := (.advance 4 6 t39201)
theorem t18913_ok : checkTreeNode 11 72 7 [4,0,5,0,1,6,0,3,0,2] [] [] t18913 = true := by
  dsimp only [t18913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39201_ok]
  decide +kernel
def t18912 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t18912_ok : checkTreeNode 11 72 7 [4,0,5,6,1,0,0,3,0,2] [] [] t18912 = true := by
  decide +kernel
def t18911 : CertTree := (.branch false t39196 [(3,t39197),(5,t39198),(6,t39199),(8,t39200)])
theorem t18911_ok : checkTreeNode 11 72 7 [4,6,5,0,1,0,0,3,0,2] [] [] t18911 = true := by
  dsimp only [t18911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39196_ok,t39197_ok,t39198_ok,t39199_ok,t39200_ok]
  decide +kernel
def t18910 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t18910_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,0,3,0,2] [6] [] t18910 = true := by
  decide +kernel
def t18909 : CertTree := (.conflictDup 0 2 7 9)
theorem t18909_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,0,3,6,2] [] [] t18909 = true := by
  decide +kernel
def t18908 : CertTree := (.conflictDup 0 2 6 8)
theorem t18908_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,6,3,0,2] [] [] t18908 = true := by
  decide +kernel
def t18907 : CertTree := (.advance 4 6 t39195)
theorem t18907_ok : checkTreeNode 11 72 7 [4,5,0,0,1,6,0,3,0,2] [] [] t18907 = true := by
  dsimp only [t18907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39195_ok]
  decide +kernel
def t18906 : CertTree := (.advance 3 5 t39194)
theorem t18906_ok : checkTreeNode 11 72 7 [4,5,0,6,1,0,0,3,0,2] [] [] t18906 = true := by
  dsimp only [t18906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39194_ok]
  decide +kernel
def t18905 : CertTree := (.branch false t39189 [(3,t39190),(5,t39191),(6,t39192),(8,t39193)])
theorem t18905_ok : checkTreeNode 11 72 7 [4,5,6,0,1,0,0,3,0,2] [] [] t18905 = true := by
  dsimp only [t18905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39189_ok,t39190_ok,t39191_ok,t39192_ok,t39193_ok]
  decide +kernel
def t18904 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t18904_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,0,3,0,2] [6] [] t18904 = true := by
  decide +kernel
def t6900 : CertTree := (.branch false t18924 [(1,t18925),(2,t18926),(3,t18927),(5,t18928),(6,t18929)])
theorem t6900_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,0,3,5,2] [] [] t6900 = true := by
  dsimp only [t6900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18924_ok,t18925_ok,t18926_ok,t18927_ok,t18928_ok,t18929_ok]
  decide +kernel
def t6899 : CertTree := (.branch false t18918 [(1,t18919),(2,t18920),(3,t18921),(5,t18922),(8,t18923)])
theorem t6899_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,5,3,0,2] [] [] t6899 = true := by
  dsimp only [t6899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18918_ok,t18919_ok,t18920_ok,t18921_ok,t18922_ok,t18923_ok]
  decide +kernel
def t6898 : CertTree := (.advance 4 6 t18917)
theorem t6898_ok : checkTreeNode 11 72 6 [4,0,0,0,1,5,0,3,0,2] [] [] t6898 = true := by
  dsimp only [t6898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18917_ok]
  decide +kernel
def t6897 : CertTree := (.advance 3 5 t18916)
theorem t6897_ok : checkTreeNode 11 72 6 [4,0,0,5,1,0,0,3,0,2] [] [] t6897 = true := by
  dsimp only [t6897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18916_ok]
  decide +kernel
def t6896 : CertTree := (.branch false t18910 [(1,t18911),(3,t18912),(5,t18913),(6,t18914),(8,t18915)])
theorem t6896_ok : checkTreeNode 11 72 6 [4,0,5,0,1,0,0,3,0,2] [] [] t6896 = true := by
  dsimp only [t6896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18910_ok,t18911_ok,t18912_ok,t18913_ok,t18914_ok,t18915_ok]
  decide +kernel
def t6895 : CertTree := (.branch false t18904 [(2,t18905),(3,t18906),(5,t18907),(6,t18908),(8,t18909)])
theorem t6895_ok : checkTreeNode 11 72 6 [4,5,0,0,1,0,0,3,0,2] [] [] t6895 = true := by
  dsimp only [t6895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18904_ok,t18905_ok,t18906_ok,t18907_ok,t18908_ok,t18909_ok]
  decide +kernel
def t6894 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e6962882),(2,p 0x2a52505511cc51a5922082),(2,p 0x2a52503cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t6894_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,0,3,0,2] [5] [] t6894 = true := by
  decide +kernel
def t1960 : CertTree := (.branch false t6894 [(1,t6895),(2,t6896),(3,t6897),(5,t6898),(6,t6899),(8,t6900)])
theorem t1960_ok : checkTreeNode 11 72 5 [4,0,0,0,1,0,0,3,0,2] [] [] t1960 = true := by
  dsimp only [t1960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6894_ok,t6895_ok,t6896_ok,t6897_ok,t6898_ok,t6899_ok,t6900_ok]
  decide +kernel
end Pure11L72
