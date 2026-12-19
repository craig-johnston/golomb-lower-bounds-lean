import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230275 : CertTree := (.conflictDup 2 4 6 9)
theorem t230275_ok : checkTreeNode 11 72 18 [2,6,5,17,1,14,10,9,3,4] [] [] t230275 = true := by
  decide +kernel
def t230274 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t230274_ok : checkTreeNode 11 72 18 [2,6,5,0,1,14,10,9,3,4] [17] [] t230274 = true := by
  decide +kernel
def t229738 : CertTree := (.conflictDup 0 4 5 9)
theorem t229738_ok : checkTreeNode 11 72 17 [2,10,16,5,1,13,9,8,3,4] [] [] t229738 = true := by
  decide +kernel
def t229737 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229737_ok : checkTreeNode 11 72 17 [2,10,0,5,1,13,9,8,3,4] [16] [] t229737 = true := by
  decide +kernel
def t229736 : CertTree := (.branch false t230274 [(3,t230275)])
theorem t229736_ok : checkTreeNode 11 72 17 [2,6,5,0,1,14,10,9,3,4] [] [] t229736 = true := by
  dsimp only [t229736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230274_ok,t230275_ok]
  decide +kernel
def t228308 : CertTree := (.branch false t229737 [(2,t229738)])
theorem t228308_ok : checkTreeNode 11 72 16 [2,10,0,5,1,13,9,8,3,4] [] [] t228308 = true := by
  dsimp only [t228308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229737_ok,t229738_ok]
  decide +kernel
def t228307 : CertTree := (.conflictDup 1 3 6 9)
theorem t228307_ok : checkTreeNode 11 72 16 [2,8,15,5,1,13,11,9,3,4] [] [] t228307 = true := by
  decide +kernel
def t228306 : CertTree := (.dual 1 [] [])
theorem t228306_ok : checkTreeNode 11 72 16 [2,8,0,5,1,13,11,9,3,4] [15] [] t228306 = true := by
  decide +kernel
def t228305 : CertTree := (.advance 7 10 t229736)
theorem t228305_ok : checkTreeNode 11 72 16 [2,6,5,0,1,14,10,9,3,4] [] [] t228305 = true := by
  dsimp only [t228305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229736_ok]
  decide +kernel
def t228217 : CertTree := (.conflictDup 2 5 6 9)
theorem t228217_ok : checkTreeNode 11 72 16 [4,3,15,1,9,12,14,5,6,2] [] [] t228217 = true := by
  decide +kernel
def t228216 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228216_ok : checkTreeNode 11 72 16 [4,3,0,1,9,12,14,5,6,2] [15] [] t228216 = true := by
  decide +kernel
def t225407 : CertTree := (.advance 7 10 t228308)
theorem t225407_ok : checkTreeNode 11 72 15 [2,10,0,5,1,13,9,8,3,4] [] [] t225407 = true := by
  dsimp only [t225407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228308_ok]
  decide +kernel
def t225406 : CertTree := (.conflictDup 4 6 7 10)
theorem t225406_ok : checkTreeNode 11 72 15 [2,10,13,5,1,14,9,8,3,4] [] [] t225406 = true := by
  decide +kernel
def t225405 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t225405_ok : checkTreeNode 11 72 15 [2,10,13,5,1,0,9,8,3,4] [14] [] t225405 = true := by
  decide +kernel
def t225404 : CertTree := (.branch false t228306 [(2,t228307)])
theorem t225404_ok : checkTreeNode 11 72 15 [2,8,0,5,1,13,11,9,3,4] [] [] t225404 = true := by
  dsimp only [t225404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228306_ok,t228307_ok]
  decide +kernel
def t225403 : CertTree := (.advance 4 6 t228305)
theorem t225403_ok : checkTreeNode 11 72 15 [2,6,5,0,1,14,10,9,3,4] [] [] t225403 = true := by
  dsimp only [t225403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228305_ok]
  decide +kernel
def t225402 : CertTree := (.conflictDup 1 5 6 10)
theorem t225402_ok : checkTreeNode 11 72 15 [2,6,5,14,1,0,10,9,3,4] [] [] t225402 = true := by
  decide +kernel
def t225401 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t225401_ok : checkTreeNode 11 72 15 [2,6,5,0,1,0,10,9,3,4] [14] [] t225401 = true := by
  decide +kernel
def t225400 : CertTree := (.conflictDup 5 7 7 10)
theorem t225400_ok : checkTreeNode 11 72 15 [2,6,5,0,1,9,12,14,3,4] [] [] t225400 = true := by
  decide +kernel
def t225399 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t225399_ok : checkTreeNode 11 72 15 [2,6,5,14,1,9,12,0,3,4] [] [] t225399 = true := by
  decide +kernel
def t225398 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t225398_ok : checkTreeNode 11 72 15 [2,6,5,0,1,9,12,0,3,4] [14] [] t225398 = true := by
  decide +kernel
def t225243 : CertTree := (.conflictDup 4 6 6 9)
theorem t225243_ok : checkTreeNode 11 72 15 [4,3,0,1,9,14,12,5,6,2] [] [] t225243 = true := by
  decide +kernel
def t225242 : CertTree := (.conflictDup 1 3 6 8)
theorem t225242_ok : checkTreeNode 11 72 15 [4,3,14,1,9,0,12,5,6,2] [] [] t225242 = true := by
  decide +kernel
def t225241 : CertTree := (.dual 1 [] [])
theorem t225241_ok : checkTreeNode 11 72 15 [4,3,0,1,9,0,12,5,6,2] [14] [] t225241 = true := by
  decide +kernel
def t225240 : CertTree := (.branch false t228216 [(2,t228217)])
theorem t225240_ok : checkTreeNode 11 72 15 [4,3,0,1,9,12,14,5,6,2] [] [] t225240 = true := by
  dsimp only [t225240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228216_ok,t228217_ok]
  decide +kernel
def t225239 : CertTree := (.conflictDup 0 3 4 6)
theorem t225239_ok : checkTreeNode 11 72 15 [4,3,14,1,9,12,0,5,6,2] [] [] t225239 = true := by
  decide +kernel
def t225238 : CertTree := (.dual 7 [(1,p 0x2a41cc2c418820c2)] [])
theorem t225238_ok : checkTreeNode 11 72 15 [4,3,0,1,9,12,0,5,6,2] [14] [] t225238 = true := by
  decide +kernel
def t219392 : CertTree := (.advance 4 6 t225407)
theorem t219392_ok : checkTreeNode 11 72 14 [2,10,0,5,1,13,9,8,3,4] [] [] t219392 = true := by
  dsimp only [t219392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225407_ok]
  decide +kernel
def t219391 : CertTree := (.branch false t225405 [(5,t225406)])
theorem t219391_ok : checkTreeNode 11 72 14 [2,10,13,5,1,0,9,8,3,4] [] [] t219391 = true := by
  dsimp only [t219391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225405_ok,t225406_ok]
  decide +kernel
def t219390 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219390_ok : checkTreeNode 11 72 14 [2,10,0,5,1,0,9,8,3,4] [13] [] t219390 = true := by
  decide +kernel
def t219389 : CertTree := (.advance 4 6 t225404)
theorem t219389_ok : checkTreeNode 11 72 14 [2,8,0,5,1,13,11,9,3,4] [] [] t219389 = true := by
  dsimp only [t219389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225404_ok]
  decide +kernel
def t219388 : CertTree := (.conflictDup 1 5 6 10)
theorem t219388_ok : checkTreeNode 11 72 14 [2,8,13,5,1,0,11,9,3,4] [] [] t219388 = true := by
  decide +kernel
def t219387 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219387_ok : checkTreeNode 11 72 14 [2,8,0,5,1,0,11,9,3,4] [13] [] t219387 = true := by
  decide +kernel
def t219386 : CertTree := (.conflictDup 5 7 7 10)
theorem t219386_ok : checkTreeNode 11 72 14 [2,8,0,5,1,11,9,13,3,4] [] [] t219386 = true := by
  decide +kernel
def t219385 : CertTree := (.conflictDup 1 3 4 7)
theorem t219385_ok : checkTreeNode 11 72 14 [2,8,13,5,1,11,9,0,3,4] [] [] t219385 = true := by
  decide +kernel
def t219384 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t219384_ok : checkTreeNode 11 72 14 [2,8,0,5,1,11,9,0,3,4] [13] [] t219384 = true := by
  decide +kernel
def t219383 : CertTree := (.branch false t225401 [(3,t225402),(5,t225403)])
theorem t219383_ok : checkTreeNode 11 72 14 [2,6,5,0,1,0,10,9,3,4] [] [] t219383 = true := by
  dsimp only [t219383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225401_ok,t225402_ok,t225403_ok]
  decide +kernel
def t219382 : CertTree := (.branch false t225398 [(3,t225399),(7,t225400)])
theorem t219382_ok : checkTreeNode 11 72 14 [2,6,5,0,1,9,12,0,3,4] [] [] t219382 = true := by
  dsimp only [t219382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225398_ok,t225399_ok,t225400_ok]
  decide +kernel
def t219015 : CertTree := (.branch false t225241 [(2,t225242),(5,t225243)])
theorem t219015_ok : checkTreeNode 11 72 14 [4,3,0,1,9,0,12,5,6,2] [] [] t219015 = true := by
  dsimp only [t219015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225241_ok,t225242_ok,t225243_ok]
  decide +kernel
def t219014 : CertTree := (.branch false t225238 [(2,t225239),(6,t225240)])
theorem t219014_ok : checkTreeNode 11 72 14 [4,3,0,1,9,12,0,5,6,2] [] [] t219014 = true := by
  dsimp only [t219014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225238_ok,t225239_ok,t225240_ok]
  decide +kernel
def t219013 : CertTree := (.conflictDup 4 6 6 9)
theorem t219013_ok : checkTreeNode 11 72 14 [4,3,0,1,8,13,6,5,10,2] [] [] t219013 = true := by
  decide +kernel
def t219012 : CertTree := (.conflictDup 1 4 7 10)
theorem t219012_ok : checkTreeNode 11 72 14 [4,3,13,1,8,0,6,5,10,2] [] [] t219012 = true := by
  decide +kernel
def t219011 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219011_ok : checkTreeNode 11 72 14 [4,3,0,1,8,0,6,5,10,2] [13] [] t219011 = true := by
  decide +kernel
def t206076 : CertTree := (.branch false t219390 [(2,t219391),(5,t219392)])
theorem t206076_ok : checkTreeNode 11 72 13 [2,10,0,5,1,0,9,8,3,4] [] [] t206076 = true := by
  dsimp only [t206076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219390_ok,t219391_ok,t219392_ok]
  decide +kernel
def t206075 : CertTree := (.conflictDup 3 6 7 9)
theorem t206075_ok : checkTreeNode 11 72 13 [2,11,0,5,1,9,8,12,3,4] [] [] t206075 = true := by
  decide +kernel
def t206074 : CertTree := (.conflictDup 2 4 5 7)
theorem t206074_ok : checkTreeNode 11 72 13 [2,11,12,5,1,9,8,0,3,4] [] [] t206074 = true := by
  decide +kernel
def t206073 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206073_ok : checkTreeNode 11 72 13 [2,11,0,5,1,9,8,0,3,4] [12] [] t206073 = true := by
  decide +kernel
def t206072 : CertTree := (.conflictDup 4 6 7 9)
theorem t206072_ok : checkTreeNode 11 72 13 [2,9,0,5,1,12,8,10,3,4] [] [] t206072 = true := by
  decide +kernel
def t206071 : CertTree := (.conflictDup 2 4 7 10)
theorem t206071_ok : checkTreeNode 11 72 13 [2,9,12,5,1,0,8,10,3,4] [] [] t206071 = true := by
  decide +kernel
def t206070 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t206070_ok : checkTreeNode 11 72 13 [2,9,0,5,1,0,8,10,3,4] [12] [] t206070 = true := by
  decide +kernel
def t206069 : CertTree := (.conflictDup 4 7 7 10)
theorem t206069_ok : checkTreeNode 11 72 13 [2,11,0,5,1,8,10,12,3,4] [] [] t206069 = true := by
  decide +kernel
def t206068 : CertTree := (.conflictDup 2 5 5 7)
theorem t206068_ok : checkTreeNode 11 72 13 [2,11,12,5,1,8,10,0,3,4] [] [] t206068 = true := by
  decide +kernel
def t206067 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206067_ok : checkTreeNode 11 72 13 [2,11,0,5,1,8,10,0,3,4] [12] [] t206067 = true := by
  decide +kernel
def t206066 : CertTree := (.branch false t219387 [(2,t219388),(5,t219389)])
theorem t206066_ok : checkTreeNode 11 72 13 [2,8,0,5,1,0,11,9,3,4] [] [] t206066 = true := by
  dsimp only [t206066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219387_ok,t219388_ok,t219389_ok]
  decide +kernel
def t206065 : CertTree := (.conflictDup 3 6 7 10)
theorem t206065_ok : checkTreeNode 11 72 13 [2,8,0,5,1,12,9,11,3,4] [] [] t206065 = true := by
  decide +kernel
def t206064 : CertTree := (.conflictDup 2 5 7 10)
theorem t206064_ok : checkTreeNode 11 72 13 [2,8,12,5,1,0,9,11,3,4] [] [] t206064 = true := by
  decide +kernel
def t206063 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206063_ok : checkTreeNode 11 72 13 [2,8,0,5,1,0,9,11,3,4] [12] [] t206063 = true := by
  decide +kernel
def t206062 : CertTree := (.branch false t219384 [(2,t219385),(7,t219386)])
theorem t206062_ok : checkTreeNode 11 72 13 [2,8,0,5,1,11,9,0,3,4] [] [] t206062 = true := by
  dsimp only [t206062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219384_ok,t219385_ok,t219386_ok]
  decide +kernel
def t206061 : CertTree := (.conflictDup 1 3 7 10)
theorem t206061_ok : checkTreeNode 11 72 13 [2,8,11,5,1,0,9,12,3,4] [] [] t206061 = true := by
  decide +kernel
def t206060 : CertTree := (.conflictDup 0 3 5 7)
theorem t206060_ok : checkTreeNode 11 72 13 [2,8,11,5,1,12,9,0,3,4] [] [] t206060 = true := by
  decide +kernel
def t206059 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206059_ok : checkTreeNode 11 72 13 [2,8,11,5,1,0,9,0,3,4] [12] [] t206059 = true := by
  decide +kernel
def t206058 : CertTree := (.advance 0 3 t219383)
theorem t206058_ok : checkTreeNode 11 72 13 [2,6,5,0,1,0,10,9,3,4] [] [] t206058 = true := by
  dsimp only [t206058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219383_ok]
  decide +kernel
def t206057 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t206057_ok : checkTreeNode 11 72 13 [2,6,5,0,1,9,0,12,3,4] [] [] t206057 = true := by
  decide +kernel
def t206056 : CertTree := (.advance 0 3 t219382)
theorem t206056_ok : checkTreeNode 11 72 13 [2,6,5,0,1,9,12,0,3,4] [] [] t206056 = true := by
  dsimp only [t206056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219382_ok]
  decide +kernel
def t206055 : CertTree := (.conflictDup 0 3 3 5)
theorem t206055_ok : checkTreeNode 11 72 13 [2,6,5,12,1,9,0,0,3,4] [] [] t206055 = true := by
  decide +kernel
def t206054 : CertTree := (.dual 10000 [(667,p 0x2aa90730839468a41852082902),(666,p 0x154c739839ca2c520c2904),(1334,p 0x2239ce)] [])
theorem t206054_ok : checkTreeNode 11 72 13 [2,6,5,0,1,9,0,0,3,4] [12] [] t206054 = true := by
  decide +kernel
def t205367 : CertTree := (.conflictDup 3 5 7 10)
theorem t205367_ok : checkTreeNode 11 72 13 [4,3,0,1,12,10,9,5,6,2] [] [] t205367 = true := by
  decide +kernel
def t205366 : CertTree := (.conflictDup 2 4 7 10)
theorem t205366_ok : checkTreeNode 11 72 13 [4,3,12,1,0,10,9,5,6,2] [] [] t205366 = true := by
  decide +kernel
def t205365 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205365_ok : checkTreeNode 11 72 13 [4,3,0,1,0,10,9,5,6,2] [12] [] t205365 = true := by
  decide +kernel
def t205364 : CertTree := (.conflictDup 3 5 7 10)
theorem t205364_ok : checkTreeNode 11 72 13 [4,3,0,1,12,9,10,5,6,2] [] [] t205364 = true := by
  decide +kernel
def t205363 : CertTree := (.conflictDup 2 4 7 10)
theorem t205363_ok : checkTreeNode 11 72 13 [4,3,12,1,0,9,10,5,6,2] [] [] t205363 = true := by
  decide +kernel
def t205362 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t205362_ok : checkTreeNode 11 72 13 [4,3,0,1,0,9,10,5,6,2] [12] [] t205362 = true := by
  decide +kernel
def t205361 : CertTree := (.advance 7 10 t219015)
theorem t205361_ok : checkTreeNode 11 72 13 [4,3,0,1,9,0,12,5,6,2] [] [] t205361 = true := by
  dsimp only [t205361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219015_ok]
  decide +kernel
def t205360 : CertTree := (.advance 7 10 t219014)
theorem t205360_ok : checkTreeNode 11 72 13 [4,3,0,1,9,12,0,5,6,2] [] [] t205360 = true := by
  dsimp only [t205360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219014_ok]
  decide +kernel
def t205359 : CertTree := (.conflictDup 2 4 7 10)
theorem t205359_ok : checkTreeNode 11 72 13 [4,3,12,1,9,0,0,5,6,2] [] [] t205359 = true := by
  decide +kernel
def t205358 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t205358_ok : checkTreeNode 11 72 13 [4,3,0,1,9,0,0,5,6,2] [12] [] t205358 = true := by
  decide +kernel
def t205357 : CertTree := (.branch false t219011 [(2,t219012),(5,t219013)])
theorem t205357_ok : checkTreeNode 11 72 13 [4,3,0,1,8,0,6,5,10,2] [] [] t205357 = true := by
  dsimp only [t205357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219011_ok,t219012_ok,t219013_ok]
  decide +kernel
def t205356 : CertTree := (.conflictDup 3 6 7 10)
theorem t205356_ok : checkTreeNode 11 72 13 [4,3,0,1,8,10,6,5,12,2] [] [] t205356 = true := by
  decide +kernel
def t205355 : CertTree := (.conflictDup 2 5 5 8)
theorem t205355_ok : checkTreeNode 11 72 13 [4,3,12,1,8,10,6,5,0,2] [] [] t205355 = true := by
  decide +kernel
def t205354 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t205354_ok : checkTreeNode 11 72 13 [4,3,0,1,8,10,6,5,0,2] [12] [] t205354 = true := by
  decide +kernel
def t181297 : CertTree := (.advance 0 2 t206076)
theorem t181297_ok : checkTreeNode 11 72 12 [2,10,0,5,1,0,9,8,3,4] [] [] t181297 = true := by
  dsimp only [t181297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206076_ok]
  decide +kernel
def t181296 : CertTree := (.conflictDup 4 7 7 10)
theorem t181296_ok : checkTreeNode 11 72 12 [2,0,0,5,1,9,8,11,3,4] [] [] t181296 = true := by
  decide +kernel
def t181295 : CertTree := (.conflictDup 2 5 5 7)
theorem t181295_ok : checkTreeNode 11 72 12 [2,0,11,5,1,9,8,0,3,4] [] [] t181295 = true := by
  decide +kernel
def t181294 : CertTree := (.branch false t206073 [(2,t206074),(7,t206075)])
theorem t181294_ok : checkTreeNode 11 72 12 [2,11,0,5,1,9,8,0,3,4] [] [] t181294 = true := by
  dsimp only [t181294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206073_ok,t206074_ok,t206075_ok]
  decide +kernel
def t181293 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t181293_ok : checkTreeNode 11 72 12 [2,0,0,5,1,9,8,0,3,4] [11] [] t181293 = true := by
  decide +kernel
def t181292 : CertTree := (.conflictDup 3 6 7 10)
theorem t181292_ok : checkTreeNode 11 72 12 [2,0,9,5,1,11,8,10,3,4] [] [] t181292 = true := by
  decide +kernel
def t181291 : CertTree := (.conflictDup 0 2 7 9)
theorem t181291_ok : checkTreeNode 11 72 12 [2,11,9,5,1,0,8,10,3,4] [] [] t181291 = true := by
  decide +kernel
def t181290 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t181290_ok : checkTreeNode 11 72 12 [2,0,9,5,1,0,8,10,3,4] [11] [] t181290 = true := by
  decide +kernel
def t181289 : CertTree := (.branch false t206070 [(2,t206071),(5,t206072)])
theorem t181289_ok : checkTreeNode 11 72 12 [2,9,0,5,1,0,8,10,3,4] [] [] t181289 = true := by
  dsimp only [t181289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206070_ok,t206071_ok,t206072_ok]
  decide +kernel
def t181288 : CertTree := (.conflictDup 5 7 7 10)
theorem t181288_ok : checkTreeNode 11 72 12 [2,0,0,5,1,8,10,11,3,4] [] [] t181288 = true := by
  decide +kernel
def t181287 : CertTree := (.dual 2 [(1,p 0x25080a1082)] [])
theorem t181287_ok : checkTreeNode 11 72 12 [2,0,11,5,1,8,10,0,3,4] [] [] t181287 = true := by
  decide +kernel
def t181286 : CertTree := (.branch false t206067 [(2,t206068),(7,t206069)])
theorem t181286_ok : checkTreeNode 11 72 12 [2,11,0,5,1,8,10,0,3,4] [] [] t181286 = true := by
  dsimp only [t181286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206067_ok,t206068_ok,t206069_ok]
  decide +kernel
def t181285 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t181285_ok : checkTreeNode 11 72 12 [2,0,0,5,1,8,10,0,3,4] [11] [] t181285 = true := by
  decide +kernel
def t181284 : CertTree := (.conflictDup 4 6 7 9)
theorem t181284_ok : checkTreeNode 11 72 12 [2,0,8,5,1,11,10,9,3,4] [] [] t181284 = true := by
  decide +kernel
def t181283 : CertTree := (.conflictDup 0 4 6 10)
theorem t181283_ok : checkTreeNode 11 72 12 [2,11,8,5,1,0,10,9,3,4] [] [] t181283 = true := by
  decide +kernel
def t181282 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t181282_ok : checkTreeNode 11 72 12 [2,0,8,5,1,0,10,9,3,4] [11] [] t181282 = true := by
  decide +kernel
def t181281 : CertTree := (.advance 7 9 t206066)
theorem t181281_ok : checkTreeNode 11 72 12 [2,8,0,5,1,0,11,9,3,4] [] [] t181281 = true := by
  dsimp only [t181281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206066_ok]
  decide +kernel
def t181280 : CertTree := (.conflictDup 4 6 7 9)
theorem t181280_ok : checkTreeNode 11 72 12 [2,8,0,5,1,11,0,9,3,4] [] [] t181280 = true := by
  decide +kernel
def t181279 : CertTree := (.conflictDup 2 4 7 10)
theorem t181279_ok : checkTreeNode 11 72 12 [2,8,11,5,1,0,0,9,3,4] [] [] t181279 = true := by
  decide +kernel
def t181278 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t181278_ok : checkTreeNode 11 72 12 [2,8,0,5,1,0,0,9,3,4] [11] [] t181278 = true := by
  decide +kernel
def t181277 : CertTree := (.branch false t206063 [(2,t206064),(5,t206065)])
theorem t181277_ok : checkTreeNode 11 72 12 [2,8,0,5,1,0,9,11,3,4] [] [] t181277 = true := by
  dsimp only [t181277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206063_ok,t206064_ok,t206065_ok]
  decide +kernel
def t181276 : CertTree := (.advance 4 6 t206062)
theorem t181276_ok : checkTreeNode 11 72 12 [2,8,0,5,1,11,9,0,3,4] [] [] t181276 = true := by
  dsimp only [t181276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206062_ok]
  decide +kernel
def t181275 : CertTree := (.branch false t206059 [(5,t206060),(7,t206061)])
theorem t181275_ok : checkTreeNode 11 72 12 [2,8,11,5,1,0,9,0,3,4] [] [] t181275 = true := by
  dsimp only [t181275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206059_ok,t206060_ok,t206061_ok]
  decide +kernel
def t181274 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t181274_ok : checkTreeNode 11 72 12 [2,8,0,5,1,0,9,0,3,4] [11] [] t181274 = true := by
  decide +kernel
def t181273 : CertTree := (.advance 7 9 t206058)
theorem t181273_ok : checkTreeNode 11 72 12 [2,6,5,0,1,0,10,9,3,4] [] [] t181273 = true := by
  dsimp only [t181273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206058_ok]
  decide +kernel
def t181272 : CertTree := (.branch false t206054 [(3,t206055),(6,t206056),(7,t206057)])
theorem t181272_ok : checkTreeNode 11 72 12 [2,6,5,0,1,9,0,0,3,4] [] [] t181272 = true := by
  dsimp only [t181272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206054_ok,t206055_ok,t206056_ok,t206057_ok]
  decide +kernel
def t180362 : CertTree := (.branch false t205365 [(2,t205366),(4,t205367)])
theorem t180362_ok : checkTreeNode 11 72 12 [4,3,0,1,0,10,9,5,6,2] [] [] t180362 = true := by
  dsimp only [t180362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205365_ok,t205366_ok,t205367_ok]
  decide +kernel
def t180361 : CertTree := (.branch false t205362 [(2,t205363),(4,t205364)])
theorem t180361_ok : checkTreeNode 11 72 12 [4,3,0,1,0,9,10,5,6,2] [] [] t180361 = true := by
  dsimp only [t180361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205362_ok,t205363_ok,t205364_ok]
  decide +kernel
def t180360 : CertTree := (.branch false t205358 [(2,t205359),(5,t205360),(6,t205361)])
theorem t180360_ok : checkTreeNode 11 72 12 [4,3,0,1,9,0,0,5,6,2] [] [] t180360 = true := by
  dsimp only [t180360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205358_ok,t205359_ok,t205360_ok,t205361_ok]
  decide +kernel
def t180359 : CertTree := (.advance 8 10 t205357)
theorem t180359_ok : checkTreeNode 11 72 12 [4,3,0,1,8,0,6,5,10,2] [] [] t180359 = true := by
  dsimp only [t180359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205357_ok]
  decide +kernel
def t180358 : CertTree := (.branch false t205354 [(2,t205355),(8,t205356)])
theorem t180358_ok : checkTreeNode 11 72 12 [4,3,0,1,8,10,6,5,0,2] [] [] t180358 = true := by
  dsimp only [t180358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205354_ok,t205355_ok,t205356_ok]
  decide +kernel
def t147783 : CertTree := (.conflictDup 4 6 7 9)
theorem t147783_ok : checkTreeNode 11 72 11 [2,0,0,5,1,10,9,8,3,4] [] [] t147783 = true := by
  decide +kernel
def t147782 : CertTree := (.conflictDup 2 4 7 10)
theorem t147782_ok : checkTreeNode 11 72 11 [2,0,10,5,1,0,9,8,3,4] [] [] t147782 = true := by
  decide +kernel
def t147781 : CertTree := (.advance 7 9 t181297)
theorem t147781_ok : checkTreeNode 11 72 11 [2,10,0,5,1,0,9,8,3,4] [] [] t147781 = true := by
  dsimp only [t147781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181297_ok]
  decide +kernel
def t147780 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t147780_ok : checkTreeNode 11 72 11 [2,0,0,5,1,0,9,8,3,4] [10] [] t147780 = true := by
  decide +kernel
def t147779 : CertTree := (.conflictDup 3 6 7 10)
theorem t147779_ok : checkTreeNode 11 72 11 [2,0,0,5,1,10,8,9,3,4] [] [] t147779 = true := by
  decide +kernel
def t147778 : CertTree := (.conflictDup 2 5 7 10)
theorem t147778_ok : checkTreeNode 11 72 11 [2,0,10,5,1,0,8,9,3,4] [] [] t147778 = true := by
  decide +kernel
def t147777 : CertTree := (.conflictDup 0 2 7 9)
theorem t147777_ok : checkTreeNode 11 72 11 [2,10,0,5,1,0,8,9,3,4] [] [] t147777 = true := by
  decide +kernel
def t147776 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t147776_ok : checkTreeNode 11 72 11 [2,0,0,5,1,0,8,9,3,4] [10] [] t147776 = true := by
  decide +kernel
def t147775 : CertTree := (.branch false t181293 [(1,t181294),(2,t181295),(7,t181296)])
theorem t147775_ok : checkTreeNode 11 72 11 [2,0,0,5,1,9,8,0,3,4] [] [] t147775 = true := by
  dsimp only [t147775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181293_ok,t181294_ok,t181295_ok,t181296_ok]
  decide +kernel
def t147774 : CertTree := (.branch false t181290 [(1,t181291),(5,t181292)])
theorem t147774_ok : checkTreeNode 11 72 11 [2,0,9,5,1,0,8,10,3,4] [] [] t147774 = true := by
  dsimp only [t147774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181290_ok,t181291_ok,t181292_ok]
  decide +kernel
def t147773 : CertTree := (.dual 16 [(1,p 0x54a41c520c2105162882),(1,p 0x152907162882)] [])
theorem t147773_ok : checkTreeNode 11 72 11 [2,0,9,5,1,10,8,0,3,4] [] [] t147773 = true := by
  decide +kernel
def t147772 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t147772_ok : checkTreeNode 11 72 11 [2,10,9,5,1,0,8,0,3,4] [] [] t147772 = true := by
  decide +kernel
def t147771 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t147771_ok : checkTreeNode 11 72 11 [2,0,9,5,1,0,8,0,3,4] [10] [] t147771 = true := by
  decide +kernel
def t147770 : CertTree := (.advance 0 2 t181289)
theorem t147770_ok : checkTreeNode 11 72 11 [2,9,0,5,1,0,8,10,3,4] [] [] t147770 = true := by
  dsimp only [t147770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181289_ok]
  decide +kernel
def t147769 : CertTree := (.conflictDup 0 2 4 6)
theorem t147769_ok : checkTreeNode 11 72 11 [2,9,0,5,1,10,8,0,3,4] [] [] t147769 = true := by
  decide +kernel
def t147768 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t147768_ok : checkTreeNode 11 72 11 [2,9,10,5,1,0,8,0,3,4] [] [] t147768 = true := by
  decide +kernel
def t147767 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t147767_ok : checkTreeNode 11 72 11 [2,9,0,5,1,0,8,0,3,4] [10] [] t147767 = true := by
  decide +kernel
def t147766 : CertTree := (.dual 10007 [(455,p 0x1528e614728939079a3082),(1363,p 0x739c58a1082),(1364,p 0x1ce70a1082)] [])
theorem t147766_ok : checkTreeNode 11 72 11 [2,0,0,5,1,8,0,10,3,4] [] [] t147766 = true := by
  decide +kernel
def t147765 : CertTree := (.branch false t181285 [(1,t181286),(2,t181287),(7,t181288)])
theorem t147765_ok : checkTreeNode 11 72 11 [2,0,0,5,1,8,10,0,3,4] [] [] t147765 = true := by
  dsimp only [t147765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181285_ok,t181286_ok,t181287_ok,t181288_ok]
  decide +kernel
def t147764 : CertTree := (.dual 2 [(1,p 0x131ce70a1082)] [])
theorem t147764_ok : checkTreeNode 11 72 11 [2,0,10,5,1,8,0,0,3,4] [] [] t147764 = true := by
  decide +kernel
def t147763 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t147763_ok : checkTreeNode 11 72 11 [2,10,0,5,1,8,0,0,3,4] [] [] t147763 = true := by
  decide +kernel
def t147762 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t147762_ok : checkTreeNode 11 72 11 [2,0,0,5,1,8,0,0,3,4] [10] [] t147762 = true := by
  decide +kernel
def t147761 : CertTree := (.branch false t181282 [(1,t181283),(5,t181284)])
theorem t147761_ok : checkTreeNode 11 72 11 [2,0,8,5,1,0,10,9,3,4] [] [] t147761 = true := by
  dsimp only [t147761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181282_ok,t181283_ok,t181284_ok]
  decide +kernel
def t147760 : CertTree := (.conflictDup 3 6 7 10)
theorem t147760_ok : checkTreeNode 11 72 11 [2,0,8,5,1,10,0,9,3,4] [] [] t147760 = true := by
  decide +kernel
def t147759 : CertTree := (.conflictDup 0 2 7 9)
theorem t147759_ok : checkTreeNode 11 72 11 [2,10,8,5,1,0,0,9,3,4] [] [] t147759 = true := by
  decide +kernel
def t147758 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t147758_ok : checkTreeNode 11 72 11 [2,0,8,5,1,0,0,9,3,4] [10] [] t147758 = true := by
  decide +kernel
def t147757 : CertTree := (.conflictDup 2 4 7 9)
theorem t147757_ok : checkTreeNode 11 72 11 [2,0,8,5,1,0,9,10,3,4] [] [] t147757 = true := by
  decide +kernel
def t147756 : CertTree := (.dual 16 [(1,p 0x54a41c520c2105162882),(1,p 0x152907162882)] [])
theorem t147756_ok : checkTreeNode 11 72 11 [2,0,8,5,1,10,9,0,3,4] [] [] t147756 = true := by
  decide +kernel
def t147755 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t147755_ok : checkTreeNode 11 72 11 [2,10,8,5,1,0,9,0,3,4] [] [] t147755 = true := by
  decide +kernel
def t147754 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t147754_ok : checkTreeNode 11 72 11 [2,0,8,5,1,0,9,0,3,4] [10] [] t147754 = true := by
  decide +kernel
def t147753 : CertTree := (.branch false t181278 [(2,t181279),(5,t181280),(6,t181281)])
theorem t147753_ok : checkTreeNode 11 72 11 [2,8,0,5,1,0,0,9,3,4] [] [] t147753 = true := by
  dsimp only [t147753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181278_ok,t181279_ok,t181280_ok,t181281_ok]
  decide +kernel
def t147752 : CertTree := (.branch false t181274 [(2,t181275),(5,t181276),(7,t181277)])
theorem t147752_ok : checkTreeNode 11 72 11 [2,8,0,5,1,0,9,0,3,4] [] [] t147752 = true := by
  dsimp only [t147752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181274_ok,t181275_ok,t181276_ok,t181277_ok]
  decide +kernel
def t147751 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t147751_ok : checkTreeNode 11 72 11 [2,0,5,0,1,8,6,10,3,4] [] [] t147751 = true := by
  decide +kernel
def t147750 : CertTree := (.conflictDup 2 4 4 7)
theorem t147750_ok : checkTreeNode 11 72 11 [2,0,5,10,1,8,6,0,3,4] [] [] t147750 = true := by
  decide +kernel
def t147749 : CertTree := (.conflictDup 1 3 4 7)
theorem t147749_ok : checkTreeNode 11 72 11 [2,10,5,0,1,8,6,0,3,4] [] [] t147749 = true := by
  decide +kernel
def t147748 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t147748_ok : checkTreeNode 11 72 11 [2,0,5,0,1,8,6,0,3,4] [10] [] t147748 = true := by
  decide +kernel
def t147747 : CertTree := (.conflictDup 2 4 7 9)
theorem t147747_ok : checkTreeNode 11 72 11 [2,0,5,8,1,0,6,10,3,4] [] [] t147747 = true := by
  decide +kernel
def t147746 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t147746_ok : checkTreeNode 11 72 11 [2,0,5,8,1,10,6,0,3,4] [] [] t147746 = true := by
  decide +kernel
def t147745 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t147745_ok : checkTreeNode 11 72 11 [2,10,5,8,1,0,6,0,3,4] [] [] t147745 = true := by
  decide +kernel
def t147744 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t147744_ok : checkTreeNode 11 72 11 [2,0,5,8,1,0,6,0,3,4] [10] [] t147744 = true := by
  decide +kernel
def t147743 : CertTree := (.advance 1 3 t181273)
theorem t147743_ok : checkTreeNode 11 72 11 [2,6,5,0,1,0,10,9,3,4] [] [] t147743 = true := by
  dsimp only [t147743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181273_ok]
  decide +kernel
def t147742 : CertTree := (.conflictDup 1 3 4 6)
theorem t147742_ok : checkTreeNode 11 72 11 [2,6,5,0,1,10,0,9,3,4] [] [] t147742 = true := by
  decide +kernel
def t147741 : CertTree := (.conflictDup 2 5 7 10)
theorem t147741_ok : checkTreeNode 11 72 11 [2,6,5,10,1,0,0,9,3,4] [] [] t147741 = true := by
  decide +kernel
def t147740 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t147740_ok : checkTreeNode 11 72 11 [2,6,5,0,1,0,0,9,3,4] [10] [] t147740 = true := by
  decide +kernel
def t147739 : CertTree := (.conflictDup 0 3 7 9)
theorem t147739_ok : checkTreeNode 11 72 11 [2,6,5,0,1,0,9,10,3,4] [] [] t147739 = true := by
  decide +kernel
def t147738 : CertTree := (.conflictDup 1 3 4 6)
theorem t147738_ok : checkTreeNode 11 72 11 [2,6,5,0,1,10,9,0,3,4] [] [] t147738 = true := by
  decide +kernel
def t147737 : CertTree := (.conflictDup 1 3 3 5)
theorem t147737_ok : checkTreeNode 11 72 11 [2,6,5,10,1,0,9,0,3,4] [] [] t147737 = true := by
  decide +kernel
def t147736 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t147736_ok : checkTreeNode 11 72 11 [2,6,5,0,1,0,9,0,3,4] [10] [] t147736 = true := by
  decide +kernel
def t147735 : CertTree := (.advance 1 3 t181272)
theorem t147735_ok : checkTreeNode 11 72 11 [2,6,5,0,1,9,0,0,3,4] [] [] t147735 = true := by
  dsimp only [t147735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181272_ok]
  decide +kernel
def t146682 : CertTree := (.advance 7 9 t180362)
theorem t146682_ok : checkTreeNode 11 72 11 [4,3,0,1,0,10,9,5,6,2] [] [] t146682 = true := by
  dsimp only [t146682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180362_ok]
  decide +kernel
def t146681 : CertTree := (.conflictDup 3 5 7 9)
theorem t146681_ok : checkTreeNode 11 72 11 [4,3,0,1,10,0,9,5,6,2] [] [] t146681 = true := by
  decide +kernel
def t146680 : CertTree := (.conflictDup 1 3 7 10)
theorem t146680_ok : checkTreeNode 11 72 11 [4,3,10,1,0,0,9,5,6,2] [] [] t146680 = true := by
  decide +kernel
def t146679 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t146679_ok : checkTreeNode 11 72 11 [4,3,0,1,0,0,9,5,6,2] [10] [] t146679 = true := by
  decide +kernel
def t146678 : CertTree := (.advance 7 9 t180361)
theorem t146678_ok : checkTreeNode 11 72 11 [4,3,0,1,0,9,10,5,6,2] [] [] t146678 = true := by
  dsimp only [t146678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180361_ok]
  decide +kernel
def t146677 : CertTree := (.conflictDup 3 5 7 9)
theorem t146677_ok : checkTreeNode 11 72 11 [4,3,0,1,10,9,0,5,6,2] [] [] t146677 = true := by
  decide +kernel
def t146676 : CertTree := (.conflictDup 1 3 7 10)
theorem t146676_ok : checkTreeNode 11 72 11 [4,3,10,1,0,9,0,5,6,2] [] [] t146676 = true := by
  decide +kernel
def t146675 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146675_ok : checkTreeNode 11 72 11 [4,3,0,1,0,9,0,5,6,2] [10] [] t146675 = true := by
  decide +kernel
def t146674 : CertTree := (.advance 7 9 t180360)
theorem t146674_ok : checkTreeNode 11 72 11 [4,3,0,1,9,0,0,5,6,2] [] [] t146674 = true := by
  dsimp only [t146674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180360_ok]
  decide +kernel
def t146673 : CertTree := (.advance 6 8 t180359)
theorem t146673_ok : checkTreeNode 11 72 11 [4,3,0,1,8,0,6,5,10,2] [] [] t146673 = true := by
  dsimp only [t146673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180359_ok]
  decide +kernel
def t146672 : CertTree := (.advance 6 8 t180358)
theorem t146672_ok : checkTreeNode 11 72 11 [4,3,0,1,8,10,6,5,0,2] [] [] t146672 = true := by
  dsimp only [t146672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180358_ok]
  decide +kernel
def t146671 : CertTree := (.conflictDup 2 4 6 8)
theorem t146671_ok : checkTreeNode 11 72 11 [4,3,10,1,8,0,6,5,0,2] [] [] t146671 = true := by
  decide +kernel
def t146670 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146670_ok : checkTreeNode 11 72 11 [4,3,0,1,8,0,6,5,0,2] [10] [] t146670 = true := by
  decide +kernel
def t146669 : CertTree := (.conflictDup 3 6 7 9)
theorem t146669_ok : checkTreeNode 11 72 11 [4,3,0,1,8,6,0,5,10,2] [] [] t146669 = true := by
  decide +kernel
def t146668 : CertTree := (.conflictDup 3 6 6 8)
theorem t146668_ok : checkTreeNode 11 72 11 [4,3,0,1,8,6,10,5,0,2] [] [] t146668 = true := by
  decide +kernel
def t146667 : CertTree := (.conflictDup 1 4 4 6)
theorem t146667_ok : checkTreeNode 11 72 11 [4,3,10,1,8,6,0,5,0,2] [] [] t146667 = true := by
  decide +kernel
def t146666 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t146666_ok : checkTreeNode 11 72 11 [4,3,0,1,8,6,0,5,0,2] [10] [] t146666 = true := by
  decide +kernel
def t108519 : CertTree := (.branch false t147780 [(1,t147781),(2,t147782),(5,t147783)])
theorem t108519_ok : checkTreeNode 11 72 10 [2,0,0,5,1,0,9,8,3,4] [] [] t108519 = true := by
  dsimp only [t108519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147780_ok,t147781_ok,t147782_ok,t147783_ok]
  decide +kernel
def t108518 : CertTree := (.conflictDup 3 6 7 10)
theorem t108518_ok : checkTreeNode 11 72 10 [2,0,0,5,1,9,0,8,3,4] [] [] t108518 = true := by
  decide +kernel
def t108517 : CertTree := (.conflictDup 2 5 7 10)
theorem t108517_ok : checkTreeNode 11 72 10 [2,0,9,5,1,0,0,8,3,4] [] [] t108517 = true := by
  decide +kernel
def t108516 : CertTree := (.conflictDup 0 2 7 9)
theorem t108516_ok : checkTreeNode 11 72 10 [2,9,0,5,1,0,0,8,3,4] [] [] t108516 = true := by
  decide +kernel
def t108515 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t108515_ok : checkTreeNode 11 72 10 [2,0,0,5,1,0,0,8,3,4] [9] [] t108515 = true := by
  decide +kernel
def t108514 : CertTree := (.branch false t147776 [(1,t147777),(2,t147778),(5,t147779)])
theorem t108514_ok : checkTreeNode 11 72 10 [2,0,0,5,1,0,8,9,3,4] [] [] t108514 = true := by
  dsimp only [t108514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147776_ok,t147777_ok,t147778_ok,t147779_ok]
  decide +kernel
def t108513 : CertTree := (.advance 4 6 t147775)
theorem t108513_ok : checkTreeNode 11 72 10 [2,0,0,5,1,9,8,0,3,4] [] [] t108513 = true := by
  dsimp only [t108513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147775_ok]
  decide +kernel
def t108512 : CertTree := (.branch false t147771 [(1,t147772),(5,t147773),(7,t147774)])
theorem t108512_ok : checkTreeNode 11 72 10 [2,0,9,5,1,0,8,0,3,4] [] [] t108512 = true := by
  dsimp only [t108512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147771_ok,t147772_ok,t147773_ok,t147774_ok]
  decide +kernel
def t108511 : CertTree := (.branch false t147767 [(2,t147768),(5,t147769),(7,t147770)])
theorem t108511_ok : checkTreeNode 11 72 10 [2,9,0,5,1,0,8,0,3,4] [] [] t108511 = true := by
  dsimp only [t108511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147767_ok,t147768_ok,t147769_ok,t147770_ok]
  decide +kernel
def t108510 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t108510_ok : checkTreeNode 11 72 10 [2,0,0,5,1,0,8,0,3,4] [9] [] t108510 = true := by
  decide +kernel
def t108509 : CertTree := (.branch false t147762 [(1,t147763),(2,t147764),(6,t147765),(7,t147766)])
theorem t108509_ok : checkTreeNode 11 72 10 [2,0,0,5,1,8,0,0,3,4] [] [] t108509 = true := by
  dsimp only [t108509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147762_ok,t147763_ok,t147764_ok,t147765_ok,t147766_ok]
  decide +kernel
def t108508 : CertTree := (.branch false t147758 [(1,t147759),(5,t147760),(6,t147761)])
theorem t108508_ok : checkTreeNode 11 72 10 [2,0,8,5,1,0,0,9,3,4] [] [] t108508 = true := by
  dsimp only [t108508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147758_ok,t147759_ok,t147760_ok,t147761_ok]
  decide +kernel
def t108507 : CertTree := (.branch false t147754 [(1,t147755),(5,t147756),(7,t147757)])
theorem t108507_ok : checkTreeNode 11 72 10 [2,0,8,5,1,0,9,0,3,4] [] [] t108507 = true := by
  dsimp only [t108507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147754_ok,t147755_ok,t147756_ok,t147757_ok]
  decide +kernel
def t108506 : CertTree := (.dual 9 [(1,p 0x1554739839ca1ce4162082),(1,p 0x54f1ce60a1082)] [])
theorem t108506_ok : checkTreeNode 11 72 10 [2,0,8,5,1,9,0,0,3,4] [] [] t108506 = true := by
  decide +kernel
def t108505 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t108505_ok : checkTreeNode 11 72 10 [2,9,8,5,1,0,0,0,3,4] [] [] t108505 = true := by
  decide +kernel
def t108504 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t108504_ok : checkTreeNode 11 72 10 [2,0,8,5,1,0,0,0,3,4] [9] [] t108504 = true := by
  decide +kernel
def t108503 : CertTree := (.advance 0 2 t147753)
theorem t108503_ok : checkTreeNode 11 72 10 [2,8,0,5,1,0,0,9,3,4] [] [] t108503 = true := by
  dsimp only [t108503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147753_ok]
  decide +kernel
def t108502 : CertTree := (.advance 0 2 t147752)
theorem t108502_ok : checkTreeNode 11 72 10 [2,8,0,5,1,0,9,0,3,4] [] [] t108502 = true := by
  dsimp only [t108502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147752_ok]
  decide +kernel
def t108501 : CertTree := (.conflictDup 0 2 4 6)
theorem t108501_ok : checkTreeNode 11 72 10 [2,8,0,5,1,9,0,0,3,4] [] [] t108501 = true := by
  decide +kernel
def t108500 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t108500_ok : checkTreeNode 11 72 10 [2,8,9,5,1,0,0,0,3,4] [] [] t108500 = true := by
  decide +kernel
def t108499 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t108499_ok : checkTreeNode 11 72 10 [2,8,0,5,1,0,0,0,3,4] [9] [] t108499 = true := by
  decide +kernel
def t108498 : CertTree := (.branch false t147748 [(1,t147749),(3,t147750),(7,t147751)])
theorem t108498_ok : checkTreeNode 11 72 10 [2,0,5,0,1,8,6,0,3,4] [] [] t108498 = true := by
  dsimp only [t108498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147748_ok,t147749_ok,t147750_ok,t147751_ok]
  decide +kernel
def t108497 : CertTree := (.branch false t147744 [(1,t147745),(5,t147746),(7,t147747)])
theorem t108497_ok : checkTreeNode 11 72 10 [2,0,5,8,1,0,6,0,3,4] [] [] t108497 = true := by
  dsimp only [t108497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147744_ok,t147745_ok,t147746_ok,t147747_ok]
  decide +kernel
def t108496 : CertTree := (.conflictDup 0 3 6 8)
theorem t108496_ok : checkTreeNode 11 72 10 [2,8,5,0,1,0,6,9,3,4] [] [] t108496 = true := by
  decide +kernel
def t108495 : CertTree := (.conflictDup 0 3 5 7)
theorem t108495_ok : checkTreeNode 11 72 10 [2,8,5,0,1,9,6,0,3,4] [] [] t108495 = true := by
  decide +kernel
def t108494 : CertTree := (.conflictDup 0 2 3 5)
theorem t108494_ok : checkTreeNode 11 72 10 [2,8,5,9,1,0,6,0,3,4] [] [] t108494 = true := by
  decide +kernel
def t108493 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t108493_ok : checkTreeNode 11 72 10 [2,8,5,0,1,0,6,0,3,4] [9] [] t108493 = true := by
  decide +kernel
def t108492 : CertTree := (.branch false t147740 [(3,t147741),(5,t147742),(6,t147743)])
theorem t108492_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,0,9,3,4] [] [] t108492 = true := by
  dsimp only [t108492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147740_ok,t147741_ok,t147742_ok,t147743_ok]
  decide +kernel
def t108491 : CertTree := (.branch false t147736 [(3,t147737),(5,t147738),(7,t147739)])
theorem t108491_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,9,0,3,4] [] [] t108491 = true := by
  dsimp only [t108491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147736_ok,t147737_ok,t147738_ok,t147739_ok]
  decide +kernel
def t108490 : CertTree := (.advance 4 6 t147735)
theorem t108490_ok : checkTreeNode 11 72 10 [2,6,5,0,1,9,0,0,3,4] [] [] t108490 = true := by
  dsimp only [t108490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147735_ok]
  decide +kernel
def t108489 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t108489_ok : checkTreeNode 11 72 10 [2,6,5,9,1,0,0,0,3,4] [] [] t108489 = true := by
  decide +kernel
def t108488 : CertTree := (.dual 10001 [(667,p 0x55544831468a41852082902),(666,p 0x2a99e398a2c520c2904),(1334,p 0x2279a318a)] [])
theorem t108488_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,0,0,3,4] [9] [] t108488 = true := by
  decide +kernel
def t107480 : CertTree := (.branch false t146679 [(2,t146680),(4,t146681),(5,t146682)])
theorem t107480_ok : checkTreeNode 11 72 10 [4,3,0,1,0,0,9,5,6,2] [] [] t107480 = true := by
  dsimp only [t107480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146679_ok,t146680_ok,t146681_ok,t146682_ok]
  decide +kernel
def t107479 : CertTree := (.branch false t146675 [(2,t146676),(4,t146677),(6,t146678)])
theorem t107479_ok : checkTreeNode 11 72 10 [4,3,0,1,0,9,0,5,6,2] [] [] t107479 = true := by
  dsimp only [t107479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146675_ok,t146676_ok,t146677_ok,t146678_ok]
  decide +kernel
def t107478 : CertTree := (.advance 3 5 t146674)
theorem t107478_ok : checkTreeNode 11 72 10 [4,3,0,1,9,0,0,5,6,2] [] [] t107478 = true := by
  dsimp only [t107478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146674_ok]
  decide +kernel
def t107477 : CertTree := (.conflictDup 1 4 7 10)
theorem t107477_ok : checkTreeNode 11 72 10 [4,3,9,1,0,0,0,5,6,2] [] [] t107477 = true := by
  decide +kernel
def t107476 : CertTree := (.dual 10 [(1,p 0x2a89e31482c418820c2),(1,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t107476_ok : checkTreeNode 11 72 10 [4,3,0,1,0,0,0,5,6,2] [9] [] t107476 = true := by
  decide +kernel
def t107475 : CertTree := (.conflictDup 5 7 7 10)
theorem t107475_ok : checkTreeNode 11 72 10 [4,3,0,1,0,9,6,5,8,2] [] [] t107475 = true := by
  decide +kernel
def t107474 : CertTree := (.conflictDup 3 5 8 10)
theorem t107474_ok : checkTreeNode 11 72 10 [4,3,0,1,9,0,6,5,8,2] [] [] t107474 = true := by
  decide +kernel
def t107473 : CertTree := (.conflictDup 2 4 8 10)
theorem t107473_ok : checkTreeNode 11 72 10 [4,3,9,1,0,0,6,5,8,2] [] [] t107473 = true := by
  decide +kernel
def t107472 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t107472_ok : checkTreeNode 11 72 10 [4,3,0,1,0,0,6,5,8,2] [9] [] t107472 = true := by
  decide +kernel
def t107471 : CertTree := (.conflictDup 6 8 8 10)
theorem t107471_ok : checkTreeNode 11 72 10 [4,3,0,1,0,8,6,5,9,2] [] [] t107471 = true := by
  decide +kernel
def t107470 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t107470_ok : checkTreeNode 11 72 10 [4,3,0,1,9,8,6,5,0,2] [] [] t107470 = true := by
  decide +kernel
def t107469 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t107469_ok : checkTreeNode 11 72 10 [4,3,9,1,0,8,6,5,0,2] [] [] t107469 = true := by
  decide +kernel
def t107468 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107468_ok : checkTreeNode 11 72 10 [4,3,0,1,0,8,6,5,0,2] [9] [] t107468 = true := by
  decide +kernel
def t107467 : CertTree := (.branch false t146670 [(2,t146671),(5,t146672),(8,t146673)])
theorem t107467_ok : checkTreeNode 11 72 10 [4,3,0,1,8,0,6,5,0,2] [] [] t107467 = true := by
  dsimp only [t107467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146670_ok,t146671_ok,t146672_ok,t146673_ok]
  decide +kernel
def t107466 : CertTree := (.conflictDup 5 7 7 10)
theorem t107466_ok : checkTreeNode 11 72 10 [4,3,0,1,0,6,9,5,8,2] [] [] t107466 = true := by
  decide +kernel
def t107465 : CertTree := (.conflictDup 3 5 8 10)
theorem t107465_ok : checkTreeNode 11 72 10 [4,3,0,1,9,6,0,5,8,2] [] [] t107465 = true := by
  decide +kernel
def t107464 : CertTree := (.conflictDup 2 4 8 10)
theorem t107464_ok : checkTreeNode 11 72 10 [4,3,9,1,0,6,0,5,8,2] [] [] t107464 = true := by
  decide +kernel
def t107463 : CertTree := (.dual 9998 [(1034,p 0x1520e61e39482c418820c2),(345,p 0x111ce61a314824418820c2),(345,p 0x1e39cc34629020c6)] [])
theorem t107463_ok : checkTreeNode 11 72 10 [4,3,0,1,0,6,0,5,8,2] [9] [] t107463 = true := by
  decide +kernel
def t107462 : CertTree := (.conflictDup 5 7 7 9)
theorem t107462_ok : checkTreeNode 11 72 10 [4,3,0,1,0,6,8,5,9,2] [] [] t107462 = true := by
  decide +kernel
def t107461 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t107461_ok : checkTreeNode 11 72 10 [4,3,0,1,9,6,8,5,0,2] [] [] t107461 = true := by
  decide +kernel
def t107460 : CertTree := (.conflictDup 1 4 6 8)
theorem t107460_ok : checkTreeNode 11 72 10 [4,3,9,1,0,6,8,5,0,2] [] [] t107460 = true := by
  decide +kernel
def t107459 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107459_ok : checkTreeNode 11 72 10 [4,3,0,1,0,6,8,5,0,2] [9] [] t107459 = true := by
  decide +kernel
def t107458 : CertTree := (.branch false t146666 [(2,t146667),(6,t146668),(8,t146669)])
theorem t107458_ok : checkTreeNode 11 72 10 [4,3,0,1,8,6,0,5,0,2] [] [] t107458 = true := by
  dsimp only [t107458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146666_ok,t146667_ok,t146668_ok,t146669_ok]
  decide +kernel
def t69049 : CertTree := (.branch false t108515 [(1,t108516),(2,t108517),(5,t108518),(6,t108519)])
theorem t69049_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,0,8,3,4] [] [] t69049 = true := by
  dsimp only [t69049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108515_ok,t108516_ok,t108517_ok,t108518_ok,t108519_ok]
  decide +kernel
def t69048 : CertTree := (.branch false t108510 [(1,t108511),(2,t108512),(5,t108513),(7,t108514)])
theorem t69048_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,8,0,3,4] [] [] t69048 = true := by
  dsimp only [t69048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108510_ok,t108511_ok,t108512_ok,t108513_ok,t108514_ok]
  decide +kernel
def t69047 : CertTree := (.advance 4 6 t108509)
theorem t69047_ok : checkTreeNode 11 72 9 [2,0,0,5,1,8,0,0,3,4] [] [] t69047 = true := by
  dsimp only [t69047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108509_ok]
  decide +kernel
def t69046 : CertTree := (.branch false t108504 [(1,t108505),(5,t108506),(6,t108507),(7,t108508)])
theorem t69046_ok : checkTreeNode 11 72 9 [2,0,8,5,1,0,0,0,3,4] [] [] t69046 = true := by
  dsimp only [t69046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108504_ok,t108505_ok,t108506_ok,t108507_ok,t108508_ok]
  decide +kernel
def t69045 : CertTree := (.branch false t108499 [(2,t108500),(5,t108501),(6,t108502),(7,t108503)])
theorem t69045_ok : checkTreeNode 11 72 9 [2,8,0,5,1,0,0,0,3,4] [] [] t69045 = true := by
  dsimp only [t69045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108499_ok,t108500_ok,t108501_ok,t108502_ok,t108503_ok]
  decide +kernel
def t69044 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t69044_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,0,0,3,4] [8] [] t69044 = true := by
  decide +kernel
def t69043 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69043_ok : checkTreeNode 11 72 9 [2,0,5,0,1,0,8,6,3,4] [] [] t69043 = true := by
  decide +kernel
def t69042 : CertTree := (.conflictDup 4 6 7 9)
theorem t69042_ok : checkTreeNode 11 72 9 [2,0,5,0,1,8,0,6,3,4] [] [] t69042 = true := by
  decide +kernel
def t69041 : CertTree := (.conflictDup 2 4 7 10)
theorem t69041_ok : checkTreeNode 11 72 9 [2,0,5,8,1,0,0,6,3,4] [] [] t69041 = true := by
  decide +kernel
def t69040 : CertTree := (.conflictDup 1 3 7 10)
theorem t69040_ok : checkTreeNode 11 72 9 [2,8,5,0,1,0,0,6,3,4] [] [] t69040 = true := by
  decide +kernel
def t69039 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t69039_ok : checkTreeNode 11 72 9 [2,0,5,0,1,0,0,6,3,4] [8] [] t69039 = true := by
  decide +kernel
def t69038 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69038_ok : checkTreeNode 11 72 9 [2,0,5,0,1,0,6,8,3,4] [] [] t69038 = true := by
  decide +kernel
def t69037 : CertTree := (.advance 4 6 t108498)
theorem t69037_ok : checkTreeNode 11 72 9 [2,0,5,0,1,8,6,0,3,4] [] [] t69037 = true := by
  dsimp only [t69037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108498_ok]
  decide +kernel
def t69036 : CertTree := (.advance 3 5 t108497)
theorem t69036_ok : checkTreeNode 11 72 9 [2,0,5,8,1,0,6,0,3,4] [] [] t69036 = true := by
  dsimp only [t69036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108497_ok]
  decide +kernel
def t69035 : CertTree := (.branch false t108493 [(3,t108494),(5,t108495),(7,t108496)])
theorem t69035_ok : checkTreeNode 11 72 9 [2,8,5,0,1,0,6,0,3,4] [] [] t69035 = true := by
  dsimp only [t69035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108493_ok,t108494_ok,t108495_ok,t108496_ok]
  decide +kernel
def t69034 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69034_ok : checkTreeNode 11 72 9 [2,0,5,0,1,0,6,0,3,4] [8] [] t69034 = true := by
  decide +kernel
def t69033 : CertTree := (.branch false t108488 [(3,t108489),(5,t108490),(6,t108491),(7,t108492)])
theorem t69033_ok : checkTreeNode 11 72 9 [2,6,5,0,1,0,0,0,3,4] [] [] t69033 = true := by
  dsimp only [t69033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108488_ok,t108489_ok,t108490_ok,t108491_ok,t108492_ok]
  decide +kernel
def t68028 : CertTree := (.branch false t107476 [(2,t107477),(4,t107478),(5,t107479),(6,t107480)])
theorem t68028_ok : checkTreeNode 11 72 9 [4,3,0,1,0,0,0,5,6,2] [] [] t68028 = true := by
  dsimp only [t68028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107476_ok,t107477_ok,t107478_ok,t107479_ok,t107480_ok]
  decide +kernel
def t68027 : CertTree := (.branch false t107472 [(2,t107473),(4,t107474),(5,t107475)])
theorem t68027_ok : checkTreeNode 11 72 9 [4,3,0,1,0,0,6,5,8,2] [] [] t68027 = true := by
  dsimp only [t68027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107472_ok,t107473_ok,t107474_ok,t107475_ok]
  decide +kernel
def t68026 : CertTree := (.branch false t107468 [(2,t107469),(4,t107470),(8,t107471)])
theorem t68026_ok : checkTreeNode 11 72 9 [4,3,0,1,0,8,6,5,0,2] [] [] t68026 = true := by
  dsimp only [t68026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107468_ok,t107469_ok,t107470_ok,t107471_ok]
  decide +kernel
def t68025 : CertTree := (.advance 3 5 t107467)
theorem t68025_ok : checkTreeNode 11 72 9 [4,3,0,1,8,0,6,5,0,2] [] [] t68025 = true := by
  dsimp only [t68025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107467_ok]
  decide +kernel
def t68024 : CertTree := (.conflictDup 1 3 6 8)
theorem t68024_ok : checkTreeNode 11 72 9 [4,3,8,1,0,0,6,5,0,2] [] [] t68024 = true := by
  decide +kernel
def t68023 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t68023_ok : checkTreeNode 11 72 9 [4,3,0,1,0,0,6,5,0,2] [8] [] t68023 = true := by
  decide +kernel
def t68022 : CertTree := (.branch false t107463 [(2,t107464),(4,t107465),(6,t107466)])
theorem t68022_ok : checkTreeNode 11 72 9 [4,3,0,1,0,6,0,5,8,2] [] [] t68022 = true := by
  dsimp only [t68022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107463_ok,t107464_ok,t107465_ok,t107466_ok]
  decide +kernel
def t68021 : CertTree := (.branch false t107459 [(2,t107460),(4,t107461),(8,t107462)])
theorem t68021_ok : checkTreeNode 11 72 9 [4,3,0,1,0,6,8,5,0,2] [] [] t68021 = true := by
  dsimp only [t68021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107459_ok,t107460_ok,t107461_ok,t107462_ok]
  decide +kernel
def t68020 : CertTree := (.advance 3 5 t107458)
theorem t68020_ok : checkTreeNode 11 72 9 [4,3,0,1,8,6,0,5,0,2] [] [] t68020 = true := by
  dsimp only [t68020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107458_ok]
  decide +kernel
def t68019 : CertTree := (.dual 8 [(1,p 0x2a525044839868c520528c2944),(1,p 0xa94941120e6162948)] [])
theorem t68019_ok : checkTreeNode 11 72 9 [4,3,8,1,0,6,0,5,0,2] [] [] t68019 = true := by
  decide +kernel
def t68018 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t68018_ok : checkTreeNode 11 72 9 [4,3,0,1,0,6,0,5,0,2] [8] [] t68018 = true := by
  decide +kernel
def t37371 : CertTree := (.branch false t69044 [(1,t69045),(2,t69046),(5,t69047),(6,t69048),(7,t69049)])
theorem t37371_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,0,0,3,4] [] [] t37371 = true := by
  dsimp only [t37371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69044_ok,t69045_ok,t69046_ok,t69047_ok,t69048_ok,t69049_ok]
  decide +kernel
def t37370 : CertTree := (.branch false t69039 [(1,t69040),(3,t69041),(5,t69042),(6,t69043)])
theorem t37370_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,0,6,3,4] [] [] t37370 = true := by
  dsimp only [t37370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69039_ok,t69040_ok,t69041_ok,t69042_ok,t69043_ok]
  decide +kernel
def t37369 : CertTree := (.branch false t69034 [(1,t69035),(3,t69036),(5,t69037),(7,t69038)])
theorem t37369_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,6,0,3,4] [] [] t37369 = true := by
  dsimp only [t37369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69034_ok,t69035_ok,t69036_ok,t69037_ok,t69038_ok]
  decide +kernel
def t37368 : CertTree := (.advance 0 2 t69033)
theorem t37368_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,0,0,3,4] [] [] t37368 = true := by
  dsimp only [t37368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69033_ok]
  decide +kernel
def t36406 : CertTree := (.advance 8 10 t68028)
theorem t36406_ok : checkTreeNode 11 72 8 [4,3,0,1,0,0,0,5,6,2] [] [] t36406 = true := by
  dsimp only [t36406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68028_ok]
  decide +kernel
def t36405 : CertTree := (.branch false t68023 [(2,t68024),(4,t68025),(5,t68026),(8,t68027)])
theorem t36405_ok : checkTreeNode 11 72 8 [4,3,0,1,0,0,6,5,0,2] [] [] t36405 = true := by
  dsimp only [t36405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68023_ok,t68024_ok,t68025_ok,t68026_ok,t68027_ok]
  decide +kernel
def t36404 : CertTree := (.branch false t68018 [(2,t68019),(4,t68020),(6,t68021),(8,t68022)])
theorem t36404_ok : checkTreeNode 11 72 8 [4,3,0,1,0,6,0,5,0,2] [] [] t36404 = true := by
  dsimp only [t36404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68018_ok,t68019_ok,t68020_ok,t68021_ok,t68022_ok]
  decide +kernel
def t17513 : CertTree := (.advance 8 10 t37371)
theorem t17513_ok : checkTreeNode 11 72 7 [2,0,0,5,1,0,0,0,3,4] [] [] t17513 = true := by
  dsimp only [t17513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37371_ok]
  decide +kernel
def t17512 : CertTree := (.advance 8 10 t37370)
theorem t17512_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,0,6,3,4] [] [] t17512 = true := by
  dsimp only [t17512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37370_ok]
  decide +kernel
def t17511 : CertTree := (.advance 8 10 t37369)
theorem t17511_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,6,0,3,4] [] [] t17511 = true := by
  dsimp only [t17511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37369_ok]
  decide +kernel
def t17510 : CertTree := (.conflictDup 4 6 8 10)
theorem t17510_ok : checkTreeNode 11 72 7 [2,0,5,0,1,6,0,0,3,4] [] [] t17510 = true := by
  decide +kernel
def t17509 : CertTree := (.conflictDup 3 5 8 10)
theorem t17509_ok : checkTreeNode 11 72 7 [2,0,5,6,1,0,0,0,3,4] [] [] t17509 = true := by
  decide +kernel
def t17508 : CertTree := (.advance 8 10 t37368)
theorem t17508_ok : checkTreeNode 11 72 7 [2,6,5,0,1,0,0,0,3,4] [] [] t17508 = true := by
  dsimp only [t17508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37368_ok]
  decide +kernel
def t17507 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17507_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,0,0,3,4] [6] [] t17507 = true := by
  decide +kernel
def t16847 : CertTree := (.advance 0 2 t36406)
theorem t16847_ok : checkTreeNode 11 72 7 [4,3,0,1,0,0,0,5,6,2] [] [] t16847 = true := by
  dsimp only [t16847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36406_ok]
  decide +kernel
def t16846 : CertTree := (.advance 0 2 t36405)
theorem t16846_ok : checkTreeNode 11 72 7 [4,3,0,1,0,0,6,5,0,2] [] [] t16846 = true := by
  dsimp only [t16846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36405_ok]
  decide +kernel
def t16845 : CertTree := (.advance 0 2 t36404)
theorem t16845_ok : checkTreeNode 11 72 7 [4,3,0,1,0,6,0,5,0,2] [] [] t16845 = true := by
  dsimp only [t16845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36404_ok]
  decide +kernel
def t16844 : CertTree := (.conflictDup 0 2 3 5)
theorem t16844_ok : checkTreeNode 11 72 7 [4,3,0,1,6,0,0,5,0,2] [] [] t16844 = true := by
  decide +kernel
def t16843 : CertTree := (.conflictDup 0 2 2 4)
theorem t16843_ok : checkTreeNode 11 72 7 [4,3,6,1,0,0,0,5,0,2] [] [] t16843 = true := by
  decide +kernel
def t16842 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t16842_ok : checkTreeNode 11 72 7 [4,3,0,1,0,0,0,5,0,2] [6] [] t16842 = true := by
  decide +kernel
def t6213 : CertTree := (.advance 3 5 t17513)
theorem t6213_ok : checkTreeNode 11 72 6 [2,0,0,5,1,0,0,0,3,4] [] [] t6213 = true := by
  dsimp only [t6213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17513_ok]
  decide +kernel
def t6212 : CertTree := (.branch false t17507 [(1,t17508),(3,t17509),(5,t17510),(6,t17511),(7,t17512)])
theorem t6212_ok : checkTreeNode 11 72 6 [2,0,5,0,1,0,0,0,3,4] [] [] t6212 = true := by
  dsimp only [t6212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17507_ok,t17508_ok,t17509_ok,t17510_ok,t17511_ok,t17512_ok]
  decide +kernel
def t6211 : CertTree := (.conflictDup 0 2 8 10)
theorem t6211_ok : checkTreeNode 11 72 6 [2,5,0,0,1,0,0,0,3,4] [] [] t6211 = true := by
  decide +kernel
def t6210 : CertTree := (.dual 30 [(1,p 0x1555520c51e6962882),(2,p 0x155511cc51a5922082),(2,p 0x153cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6210_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,0,0,3,4] [5] [] t6210 = true := by
  decide +kernel
def t5950 : CertTree := (.conflictDup 0 2 8 10)
theorem t5950_ok : checkTreeNode 11 72 6 [4,3,0,1,0,0,0,0,5,2] [] [] t5950 = true := by
  decide +kernel
def t5949 : CertTree := (.branch false t16842 [(2,t16843),(4,t16844),(5,t16845),(6,t16846),(8,t16847)])
theorem t5949_ok : checkTreeNode 11 72 6 [4,3,0,1,0,0,0,5,0,2] [] [] t5949 = true := by
  dsimp only [t5949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16842_ok,t16843_ok,t16844_ok,t16845_ok,t16846_ok,t16847_ok]
  decide +kernel
end Pure11L72
