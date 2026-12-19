import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209674 : CertTree := (.conflictDup 4 7 8 11)
theorem t209674_ok : checkTreeNode 12 85 16 [1,7,5,0,6,4,15,3,14,9,2] [] [] t209674 = true := by
  decide +kernel
def t209673 : CertTree := (.conflictDup 3 6 8 11)
theorem t209673_ok : checkTreeNode 12 85 16 [1,7,5,15,6,4,0,3,14,9,2] [] [] t209673 = true := by
  decide +kernel
def t209672 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209672_ok : checkTreeNode 12 85 16 [1,7,5,0,6,4,0,3,14,9,2] [15] [] t209672 = true := by
  decide +kernel
def t209671 : CertTree := (.conflictDup 4 7 8 10)
theorem t209671_ok : checkTreeNode 12 85 16 [1,7,5,0,6,4,14,3,15,9,2] [] [] t209671 = true := by
  decide +kernel
def t209670 : CertTree := (.conflictDup 3 5 5 8)
theorem t209670_ok : checkTreeNode 12 85 16 [1,7,5,15,6,4,14,3,0,9,2] [] [] t209670 = true := by
  decide +kernel
def t209669 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209669_ok : checkTreeNode 12 85 16 [1,7,5,0,6,4,14,3,0,9,2] [15] [] t209669 = true := by
  decide +kernel
def t209668 : CertTree := (.conflictDup 5 8 8 10)
theorem t209668_ok : checkTreeNode 12 85 16 [1,6,5,0,9,4,15,3,14,8,2] [] [] t209668 = true := by
  decide +kernel
def t209667 : CertTree := (.conflictDup 3 5 8 11)
theorem t209667_ok : checkTreeNode 12 85 16 [1,6,5,15,9,4,0,3,14,8,2] [] [] t209667 = true := by
  decide +kernel
def t209666 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209666_ok : checkTreeNode 12 85 16 [1,6,5,0,9,4,0,3,14,8,2] [15] [] t209666 = true := by
  decide +kernel
def t209665 : CertTree := (.conflictDup 5 7 7 9)
theorem t209665_ok : checkTreeNode 12 85 16 [1,6,5,0,9,4,14,3,15,8,2] [] [] t209665 = true := by
  decide +kernel
def t209664 : CertTree := (.conflictDup 0 4 4 7)
theorem t209664_ok : checkTreeNode 12 85 16 [1,6,5,15,9,4,14,3,0,8,2] [] [] t209664 = true := by
  decide +kernel
def t209663 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209663_ok : checkTreeNode 12 85 16 [1,6,5,0,9,4,14,3,0,8,2] [15] [] t209663 = true := by
  decide +kernel
def t209662 : CertTree := (.conflictDup 1 4 8 11)
theorem t209662_ok : checkTreeNode 12 85 16 [1,6,5,14,9,4,0,3,15,8,2] [] [] t209662 = true := by
  decide +kernel
def t209661 : CertTree := (.conflictDup 2 4 5 7)
theorem t209661_ok : checkTreeNode 12 85 16 [1,6,5,14,9,4,15,3,0,8,2] [] [] t209661 = true := by
  decide +kernel
def t209660 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t209660_ok : checkTreeNode 12 85 16 [1,6,5,14,9,4,0,3,0,8,2] [15] [] t209660 = true := by
  decide +kernel
def t206077 : CertTree := (.branch false t209672 [(3,t209673),(6,t209674)])
theorem t206077_ok : checkTreeNode 12 85 15 [1,7,5,0,6,4,0,3,14,9,2] [] [] t206077 = true := by
  dsimp only [t206077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209672_ok,t209673_ok,t209674_ok]
  decide +kernel
def t206076 : CertTree := (.branch false t209669 [(3,t209670),(8,t209671)])
theorem t206076_ok : checkTreeNode 12 85 15 [1,7,5,0,6,4,14,3,0,9,2] [] [] t206076 = true := by
  dsimp only [t206076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209669_ok,t209670_ok,t209671_ok]
  decide +kernel
def t206075 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t206075_ok : checkTreeNode 12 85 15 [1,7,5,14,6,4,0,3,0,9,2] [] [] t206075 = true := by
  decide +kernel
def t206074 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t206074_ok : checkTreeNode 12 85 15 [1,7,5,0,6,4,0,3,0,9,2] [14] [] t206074 = true := by
  decide +kernel
def t206073 : CertTree := (.branch false t209666 [(3,t209667),(6,t209668)])
theorem t206073_ok : checkTreeNode 12 85 15 [1,6,5,0,9,4,0,3,14,8,2] [] [] t206073 = true := by
  dsimp only [t206073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209666_ok,t209667_ok,t209668_ok]
  decide +kernel
def t206072 : CertTree := (.branch false t209663 [(3,t209664),(8,t209665)])
theorem t206072_ok : checkTreeNode 12 85 15 [1,6,5,0,9,4,14,3,0,8,2] [] [] t206072 = true := by
  dsimp only [t206072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209663_ok,t209664_ok,t209665_ok]
  decide +kernel
def t206071 : CertTree := (.branch false t209660 [(6,t209661),(8,t209662)])
theorem t206071_ok : checkTreeNode 12 85 15 [1,6,5,14,9,4,0,3,0,8,2] [] [] t206071 = true := by
  dsimp only [t206071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209660_ok,t209661_ok,t209662_ok]
  decide +kernel
def t206070 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t206070_ok : checkTreeNode 12 85 15 [1,6,5,0,9,4,0,3,0,8,2] [14] [] t206070 = true := by
  decide +kernel
def t206058 : CertTree := (.conflictDup 5 8 8 11)
theorem t206058_ok : checkTreeNode 12 85 15 [1,8,11,13,4,6,12,3,14,5,2] [] [] t206058 = true := by
  decide +kernel
def t206057 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206057_ok : checkTreeNode 12 85 15 [1,8,11,13,4,6,12,3,0,5,2] [14] [] t206057 = true := by
  decide +kernel
def t196432 : CertTree := (.branch false t206074 [(3,t206075),(6,t206076),(8,t206077)])
theorem t196432_ok : checkTreeNode 12 85 14 [1,7,5,0,6,4,0,3,0,9,2] [] [] t196432 = true := by
  dsimp only [t196432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206074_ok,t206075_ok,t206076_ok,t206077_ok]
  decide +kernel
def t196431 : CertTree := (.branch false t206070 [(3,t206071),(6,t206072),(8,t206073)])
theorem t196431_ok : checkTreeNode 12 85 14 [1,6,5,0,9,4,0,3,0,8,2] [] [] t196431 = true := by
  dsimp only [t196431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206070_ok,t206071_ok,t206072_ok,t206073_ok]
  decide +kernel
def t196404 : CertTree := (.conflictDup 5 8 8 11)
theorem t196404_ok : checkTreeNode 12 85 14 [1,8,0,12,4,6,11,3,13,5,2] [] [] t196404 = true := by
  decide +kernel
def t196403 : CertTree := (.conflictDup 1 3 4 7)
theorem t196403_ok : checkTreeNode 12 85 14 [1,8,13,12,4,6,11,3,0,5,2] [] [] t196403 = true := by
  decide +kernel
def t196402 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196402_ok : checkTreeNode 12 85 14 [1,8,0,12,4,6,11,3,0,5,2] [13] [] t196402 = true := by
  decide +kernel
def t196401 : CertTree := (.conflictDup 0 3 8 11)
theorem t196401_ok : checkTreeNode 12 85 14 [1,8,11,0,4,6,12,3,13,5,2] [] [] t196401 = true := by
  decide +kernel
def t196400 : CertTree := (.branch false t206057 [(8,t206058)])
theorem t196400_ok : checkTreeNode 12 85 14 [1,8,11,13,4,6,12,3,0,5,2] [] [] t196400 = true := by
  dsimp only [t196400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206057_ok,t206058_ok]
  decide +kernel
def t196399 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196399_ok : checkTreeNode 12 85 14 [1,8,11,0,4,6,12,3,0,5,2] [13] [] t196399 = true := by
  decide +kernel
def t196398 : CertTree := (.conflictDup 0 3 8 11)
theorem t196398_ok : checkTreeNode 12 85 14 [1,8,11,12,4,6,0,3,13,5,2] [] [] t196398 = true := by
  decide +kernel
def t196397 : CertTree := (.conflictDup 3 5 6 8)
theorem t196397_ok : checkTreeNode 12 85 14 [1,8,11,12,4,6,13,3,0,5,2] [] [] t196397 = true := by
  decide +kernel
def t196396 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196396_ok : checkTreeNode 12 85 14 [1,8,11,12,4,6,0,3,0,5,2] [13] [] t196396 = true := by
  decide +kernel
def t196395 : CertTree := (.dual 11 [(1,p 0x2c518828c2),(2,p 0x18c6)] [])
theorem t196395_ok : checkTreeNode 12 85 14 [1,8,0,6,4,13,12,3,11,5,2] [] [] t196395 = true := by
  decide +kernel
def t196394 : CertTree := (.conflictDup 1 3 7 11)
theorem t196394_ok : checkTreeNode 12 85 14 [1,8,13,6,4,0,12,3,11,5,2] [] [] t196394 = true := by
  decide +kernel
def t196393 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t196393_ok : checkTreeNode 12 85 14 [1,8,0,6,4,0,12,3,11,5,2] [13] [] t196393 = true := by
  decide +kernel
def t196392 : CertTree := (.conflictDup 4 7 7 11)
theorem t196392_ok : checkTreeNode 12 85 14 [1,9,6,0,4,8,11,3,13,5,2] [] [] t196392 = true := by
  decide +kernel
def t196391 : CertTree := (.conflictDup 2 4 5 7)
theorem t196391_ok : checkTreeNode 12 85 14 [1,9,6,13,4,8,11,3,0,5,2] [] [] t196391 = true := by
  decide +kernel
def t196390 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196390_ok : checkTreeNode 12 85 14 [1,9,6,0,4,8,11,3,0,5,2] [13] [] t196390 = true := by
  decide +kernel
def t176280 : CertTree := (.conflictDup 0 3 7 9)
theorem t176280_ok : checkTreeNode 12 85 13 [1,9,5,0,7,4,0,3,12,6,2] [] [] t176280 = true := by
  decide +kernel
def t176279 : CertTree := (.conflictDup 0 3 6 8)
theorem t176279_ok : checkTreeNode 12 85 13 [1,9,5,0,7,4,12,3,0,6,2] [] [] t176279 = true := by
  decide +kernel
def t176278 : CertTree := (.dual 20 [(1,p 0x5cb4a0992730839441c8),(2,p 0x2e5a5044839839ca)] [])
theorem t176278_ok : checkTreeNode 12 85 13 [1,9,5,12,7,4,0,3,0,6,2] [] [] t176278 = true := by
  decide +kernel
def t176277 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t176277_ok : checkTreeNode 12 85 13 [1,9,5,0,7,4,0,3,0,6,2] [12] [] t176277 = true := by
  decide +kernel
def t176276 : CertTree := (.advance 0 3 t196432)
theorem t176276_ok : checkTreeNode 12 85 13 [1,7,5,0,6,4,0,3,0,9,2] [] [] t176276 = true := by
  dsimp only [t176276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196432_ok]
  decide +kernel
def t176275 : CertTree := (.advance 4 6 t196431)
theorem t176275_ok : checkTreeNode 12 85 13 [1,6,5,0,9,4,0,3,0,8,2] [] [] t176275 = true := by
  dsimp only [t176275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196431_ok]
  decide +kernel
def t176243 : CertTree := (.conflictDup 0 3 8 11)
theorem t176243_ok : checkTreeNode 12 85 13 [1,10,8,0,4,0,6,3,12,5,2] [] [] t176243 = true := by
  decide +kernel
def t176242 : CertTree := (.conflictDup 1 3 5 7)
theorem t176242_ok : checkTreeNode 12 85 13 [1,10,8,0,4,12,6,3,0,5,2] [] [] t176242 = true := by
  decide +kernel
def t176241 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883103186),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t176241_ok : checkTreeNode 12 85 13 [1,10,8,12,4,0,6,3,0,5,2] [] [] t176241 = true := by
  decide +kernel
def t176240 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176240_ok : checkTreeNode 12 85 13 [1,10,8,0,4,0,6,3,0,5,2] [12] [] t176240 = true := by
  decide +kernel
def t176239 : CertTree := (.conflictDup 5 7 8 11)
theorem t176239_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,12,3,11,5,2] [] [] t176239 = true := by
  decide +kernel
def t176238 : CertTree := (.conflictDup 3 5 8 10)
theorem t176238_ok : checkTreeNode 12 85 13 [1,8,0,12,4,6,0,3,11,5,2] [] [] t176238 = true := by
  decide +kernel
def t176237 : CertTree := (.conflictDup 0 3 7 11)
theorem t176237_ok : checkTreeNode 12 85 13 [1,8,12,0,4,6,0,3,11,5,2] [] [] t176237 = true := by
  decide +kernel
def t176236 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t176236_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,0,3,11,5,2] [12] [] t176236 = true := by
  decide +kernel
def t176235 : CertTree := (.conflictDup 5 7 8 10)
theorem t176235_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,11,3,12,5,2] [] [] t176235 = true := by
  decide +kernel
def t176234 : CertTree := (.branch false t196402 [(2,t196403),(8,t196404)])
theorem t176234_ok : checkTreeNode 12 85 13 [1,8,0,12,4,6,11,3,0,5,2] [] [] t176234 = true := by
  dsimp only [t176234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196402_ok,t196403_ok,t196404_ok]
  decide +kernel
def t176233 : CertTree := (.conflictDup 1 3 5 8)
theorem t176233_ok : checkTreeNode 12 85 13 [1,8,12,0,4,6,11,3,0,5,2] [] [] t176233 = true := by
  decide +kernel
def t176232 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t176232_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,11,3,0,5,2] [12] [] t176232 = true := by
  decide +kernel
def t176231 : CertTree := (.conflictDup 3 5 7 9)
theorem t176231_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,0,3,12,5,2] [] [] t176231 = true := by
  decide +kernel
def t176230 : CertTree := (.conflictDup 3 5 6 8)
theorem t176230_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,12,3,0,5,2] [] [] t176230 = true := by
  decide +kernel
def t176229 : CertTree := (.conflictDup 0 3 3 6)
theorem t176229_ok : checkTreeNode 12 85 13 [1,8,12,11,4,6,0,3,0,5,2] [] [] t176229 = true := by
  decide +kernel
def t176228 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176228_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,0,3,0,5,2] [12] [] t176228 = true := by
  decide +kernel
def t176227 : CertTree := (.conflictDup 1 3 8 11)
theorem t176227_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,0,3,12,5,2] [] [] t176227 = true := by
  decide +kernel
def t176226 : CertTree := (.branch false t196399 [(3,t196400),(8,t196401)])
theorem t176226_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,12,3,0,5,2] [] [] t176226 = true := by
  dsimp only [t176226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196399_ok,t196400_ok,t196401_ok]
  decide +kernel
def t176225 : CertTree := (.branch false t196396 [(6,t196397),(8,t196398)])
theorem t176225_ok : checkTreeNode 12 85 13 [1,8,11,12,4,6,0,3,0,5,2] [] [] t176225 = true := by
  dsimp only [t176225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196396_ok,t196397_ok,t196398_ok]
  decide +kernel
def t176224 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t176224_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,0,3,0,5,2] [12] [] t176224 = true := by
  decide +kernel
def t176223 : CertTree := (.branch false t196393 [(2,t196394),(5,t196395)])
theorem t176223_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,12,3,11,5,2] [] [] t176223 = true := by
  dsimp only [t176223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196393_ok,t196394_ok,t196395_ok]
  decide +kernel
def t176222 : CertTree := (.conflictDup 4 6 8 10)
theorem t176222_ok : checkTreeNode 12 85 13 [1,8,0,6,4,12,0,3,11,5,2] [] [] t176222 = true := by
  decide +kernel
def t176221 : CertTree := (.conflictDup 2 4 8 11)
theorem t176221_ok : checkTreeNode 12 85 13 [1,8,12,6,4,0,0,3,11,5,2] [] [] t176221 = true := by
  decide +kernel
def t176220 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t176220_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,0,3,11,5,2] [12] [] t176220 = true := by
  decide +kernel
def t176219 : CertTree := (.conflictDup 4 6 7 9)
theorem t176219_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,0,3,12,5,2] [] [] t176219 = true := by
  decide +kernel
def t176218 : CertTree := (.conflictDup 4 6 6 8)
theorem t176218_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,12,3,0,5,2] [] [] t176218 = true := by
  decide +kernel
def t176217 : CertTree := (.conflictDup 0 3 3 6)
theorem t176217_ok : checkTreeNode 12 85 13 [1,8,12,6,4,11,0,3,0,5,2] [] [] t176217 = true := by
  decide +kernel
def t176216 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176216_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,0,3,0,5,2] [12] [] t176216 = true := by
  decide +kernel
def t176215 : CertTree := (.conflictDup 1 3 7 9)
theorem t176215_ok : checkTreeNode 12 85 13 [1,9,6,0,4,0,8,3,12,5,2] [] [] t176215 = true := by
  decide +kernel
def t176214 : CertTree := (.conflictDup 0 3 4 6)
theorem t176214_ok : checkTreeNode 12 85 13 [1,9,6,0,4,12,8,3,0,5,2] [] [] t176214 = true := by
  decide +kernel
def t176213 : CertTree := (.conflictDup 0 3 3 5)
theorem t176213_ok : checkTreeNode 12 85 13 [1,9,6,12,4,0,8,3,0,5,2] [] [] t176213 = true := by
  decide +kernel
def t176212 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176212_ok : checkTreeNode 12 85 13 [1,9,6,0,4,0,8,3,0,5,2] [12] [] t176212 = true := by
  decide +kernel
def t176211 : CertTree := (.branch false t196390 [(3,t196391),(8,t196392)])
theorem t176211_ok : checkTreeNode 12 85 13 [1,9,6,0,4,8,11,3,0,5,2] [] [] t176211 = true := by
  dsimp only [t176211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196390_ok,t196391_ok,t196392_ok]
  decide +kernel
def t142842 : CertTree := (.branch false t176277 [(3,t176278),(6,t176279),(8,t176280)])
theorem t142842_ok : checkTreeNode 12 85 12 [1,9,5,0,7,4,0,3,0,6,2] [] [] t142842 = true := by
  dsimp only [t142842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176277_ok,t176278_ok,t176279_ok,t176280_ok]
  decide +kernel
def t142841 : CertTree := (.conflictDup 0 4 7 11)
theorem t142841_ok : checkTreeNode 12 85 12 [1,9,5,7,0,4,0,3,11,6,2] [] [] t142841 = true := by
  decide +kernel
def t142840 : CertTree := (.conflictDup 1 3 6 8)
theorem t142840_ok : checkTreeNode 12 85 12 [1,9,5,7,0,4,11,3,0,6,2] [] [] t142840 = true := by
  decide +kernel
def t142839 : CertTree := (.conflictDup 0 3 4 6)
theorem t142839_ok : checkTreeNode 12 85 12 [1,9,5,7,11,4,0,3,0,6,2] [] [] t142839 = true := by
  decide +kernel
def t142838 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142838_ok : checkTreeNode 12 85 12 [1,9,5,7,0,4,0,3,0,6,2] [11] [] t142838 = true := by
  decide +kernel
def t142837 : CertTree := (.advance 1 3 t176276)
theorem t142837_ok : checkTreeNode 12 85 12 [1,7,5,0,6,4,0,3,0,9,2] [] [] t142837 = true := by
  dsimp only [t142837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176276_ok]
  decide +kernel
def t142836 : CertTree := (.advance 0 3 t176275)
theorem t142836_ok : checkTreeNode 12 85 12 [1,6,5,0,9,4,0,3,0,8,2] [] [] t142836 = true := by
  dsimp only [t142836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176275_ok]
  decide +kernel
def t142763 : CertTree := (.branch false t176240 [(3,t176241),(5,t176242),(8,t176243)])
theorem t142763_ok : checkTreeNode 12 85 12 [1,10,8,0,4,0,6,3,0,5,2] [] [] t142763 = true := by
  dsimp only [t142763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176240_ok,t176241_ok,t176242_ok,t176243_ok]
  decide +kernel
def t142762 : CertTree := (.branch false t176236 [(2,t176237),(3,t176238),(6,t176239)])
theorem t142762_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,0,3,11,5,2] [] [] t142762 = true := by
  dsimp only [t142762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176236_ok,t176237_ok,t176238_ok,t176239_ok]
  decide +kernel
def t142761 : CertTree := (.branch false t176232 [(2,t176233),(3,t176234),(8,t176235)])
theorem t142761_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,11,3,0,5,2] [] [] t142761 = true := by
  dsimp only [t142761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176232_ok,t176233_ok,t176234_ok,t176235_ok]
  decide +kernel
def t142760 : CertTree := (.branch false t176228 [(2,t176229),(6,t176230),(8,t176231)])
theorem t142760_ok : checkTreeNode 12 85 12 [1,8,0,11,4,6,0,3,0,5,2] [] [] t142760 = true := by
  dsimp only [t142760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176228_ok,t176229_ok,t176230_ok,t176231_ok]
  decide +kernel
def t142759 : CertTree := (.branch false t176224 [(3,t176225),(6,t176226),(8,t176227)])
theorem t142759_ok : checkTreeNode 12 85 12 [1,8,11,0,4,6,0,3,0,5,2] [] [] t142759 = true := by
  dsimp only [t142759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176224_ok,t176225_ok,t176226_ok,t176227_ok]
  decide +kernel
def t142758 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t142758_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,0,3,0,5,2] [11] [] t142758 = true := by
  decide +kernel
def t142757 : CertTree := (.branch false t176220 [(2,t176221),(5,t176222),(6,t176223)])
theorem t142757_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,0,3,11,5,2] [] [] t142757 = true := by
  dsimp only [t142757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176220_ok,t176221_ok,t176222_ok,t176223_ok]
  decide +kernel
def t142756 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t142756_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,11,3,0,5,2] [] [] t142756 = true := by
  decide +kernel
def t142755 : CertTree := (.branch false t176216 [(2,t176217),(6,t176218),(8,t176219)])
theorem t142755_ok : checkTreeNode 12 85 12 [1,8,0,6,4,11,0,3,0,5,2] [] [] t142755 = true := by
  dsimp only [t142755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176216_ok,t176217_ok,t176218_ok,t176219_ok]
  decide +kernel
def t142754 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t142754_ok : checkTreeNode 12 85 12 [1,8,11,6,4,0,0,3,0,5,2] [] [] t142754 = true := by
  decide +kernel
def t142753 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t142753_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,0,3,0,5,2] [11] [] t142753 = true := by
  decide +kernel
def t142752 : CertTree := (.branch false t176212 [(3,t176213),(5,t176214),(8,t176215)])
theorem t142752_ok : checkTreeNode 12 85 12 [1,9,6,0,4,0,8,3,0,5,2] [] [] t142752 = true := by
  dsimp only [t142752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176212_ok,t176213_ok,t176214_ok,t176215_ok]
  decide +kernel
def t142751 : CertTree := (.conflictDup 0 3 8 10)
theorem t142751_ok : checkTreeNode 12 85 12 [1,9,6,0,4,8,0,3,11,5,2] [] [] t142751 = true := by
  decide +kernel
def t142750 : CertTree := (.advance 4 6 t176211)
theorem t142750_ok : checkTreeNode 12 85 12 [1,9,6,0,4,8,11,3,0,5,2] [] [] t142750 = true := by
  dsimp only [t142750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176211_ok]
  decide +kernel
def t142749 : CertTree := (.conflictDup 1 3 3 5)
theorem t142749_ok : checkTreeNode 12 85 12 [1,9,6,11,4,8,0,3,0,5,2] [] [] t142749 = true := by
  decide +kernel
def t142748 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142748_ok : checkTreeNode 12 85 12 [1,9,6,0,4,8,0,3,0,5,2] [11] [] t142748 = true := by
  decide +kernel
def t142747 : CertTree := (.conflictDup 1 3 7 9)
theorem t142747_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,10,3,11,5,2] [] [] t142747 = true := by
  decide +kernel
def t142746 : CertTree := (.conflictDup 0 3 4 6)
theorem t142746_ok : checkTreeNode 12 85 12 [1,8,6,0,4,11,10,3,0,5,2] [] [] t142746 = true := by
  decide +kernel
def t142745 : CertTree := (.conflictDup 0 3 3 5)
theorem t142745_ok : checkTreeNode 12 85 12 [1,8,6,11,4,0,10,3,0,5,2] [] [] t142745 = true := by
  decide +kernel
def t142744 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t142744_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,10,3,0,5,2] [11] [] t142744 = true := by
  decide +kernel
def t103706 : CertTree := (.advance 4 6 t142842)
theorem t103706_ok : checkTreeNode 12 85 11 [1,9,5,0,7,4,0,3,0,6,2] [] [] t103706 = true := by
  dsimp only [t103706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142842_ok]
  decide +kernel
def t103705 : CertTree := (.branch false t142838 [(4,t142839),(6,t142840),(8,t142841)])
theorem t103705_ok : checkTreeNode 12 85 11 [1,9,5,7,0,4,0,3,0,6,2] [] [] t103705 = true := by
  dsimp only [t103705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142838_ok,t142839_ok,t142840_ok,t142841_ok]
  decide +kernel
def t103704 : CertTree := (.advance 9 11 t142837)
theorem t103704_ok : checkTreeNode 12 85 11 [1,7,5,0,6,4,0,3,0,9,2] [] [] t103704 = true := by
  dsimp only [t103704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142837_ok]
  decide +kernel
def t103703 : CertTree := (.advance 1 3 t142836)
theorem t103703_ok : checkTreeNode 12 85 11 [1,6,5,0,9,4,0,3,0,8,2] [] [] t103703 = true := by
  dsimp only [t103703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142836_ok]
  decide +kernel
def t103647 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103647_ok : checkTreeNode 12 85 11 [1,0,8,0,4,0,6,3,10,5,2] [] [] t103647 = true := by
  decide +kernel
def t103646 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d261292911c83162882)] [])
theorem t103646_ok : checkTreeNode 12 85 11 [1,0,8,0,4,10,6,3,0,5,2] [] [] t103646 = true := by
  decide +kernel
def t103645 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162082)] [])
theorem t103645_ok : checkTreeNode 12 85 11 [1,0,8,10,4,0,6,3,0,5,2] [] [] t103645 = true := by
  decide +kernel
def t103644 : CertTree := (.advance 0 2 t142763)
theorem t103644_ok : checkTreeNode 12 85 11 [1,10,8,0,4,0,6,3,0,5,2] [] [] t103644 = true := by
  dsimp only [t103644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142763_ok]
  decide +kernel
def t103643 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t103643_ok : checkTreeNode 12 85 11 [1,0,8,0,4,0,6,3,0,5,2] [10] [] t103643 = true := by
  decide +kernel
def t103642 : CertTree := (.branch false t142758 [(2,t142759),(3,t142760),(6,t142761),(8,t142762)])
theorem t103642_ok : checkTreeNode 12 85 11 [1,8,0,0,4,6,0,3,0,5,2] [] [] t103642 = true := by
  dsimp only [t103642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142758_ok,t142759_ok,t142760_ok,t142761_ok,t142762_ok]
  decide +kernel
def t103641 : CertTree := (.branch false t142753 [(2,t142754),(5,t142755),(6,t142756),(8,t142757)])
theorem t103641_ok : checkTreeNode 12 85 11 [1,8,0,6,4,0,0,3,0,5,2] [] [] t103641 = true := by
  dsimp only [t103641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142753_ok,t142754_ok,t142755_ok,t142756_ok,t142757_ok]
  decide +kernel
def t103640 : CertTree := (.conflictDup 5 7 8 11)
theorem t103640_ok : checkTreeNode 12 85 11 [1,0,6,0,4,9,8,3,10,5,2] [] [] t103640 = true := by
  decide +kernel
def t103639 : CertTree := (.conflictDup 2 5 5 8)
theorem t103639_ok : checkTreeNode 12 85 11 [1,0,6,10,4,9,8,3,0,5,2] [] [] t103639 = true := by
  decide +kernel
def t103638 : CertTree := (.conflictDup 0 2 6 8)
theorem t103638_ok : checkTreeNode 12 85 11 [1,10,6,0,4,9,8,3,0,5,2] [] [] t103638 = true := by
  decide +kernel
def t103637 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t103637_ok : checkTreeNode 12 85 11 [1,0,6,0,4,9,8,3,0,5,2] [10] [] t103637 = true := by
  decide +kernel
def t103636 : CertTree := (.advance 6 8 t142752)
theorem t103636_ok : checkTreeNode 12 85 11 [1,9,6,0,4,0,8,3,0,5,2] [] [] t103636 = true := by
  dsimp only [t103636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142752_ok]
  decide +kernel
def t103635 : CertTree := (.branch false t142748 [(3,t142749),(6,t142750),(8,t142751)])
theorem t103635_ok : checkTreeNode 12 85 11 [1,9,6,0,4,8,0,3,0,5,2] [] [] t103635 = true := by
  dsimp only [t103635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142748_ok,t142749_ok,t142750_ok,t142751_ok]
  decide +kernel
def t103634 : CertTree := (.conflictDup 0 3 8 10)
theorem t103634_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,0,3,10,5,2] [] [] t103634 = true := by
  decide +kernel
def t103633 : CertTree := (.branch false t142744 [(3,t142745),(5,t142746),(8,t142747)])
theorem t103633_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,10,3,0,5,2] [] [] t103633 = true := by
  dsimp only [t103633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142744_ok,t142745_ok,t142746_ok,t142747_ok]
  decide +kernel
def t103632 : CertTree := (.conflictDup 1 3 4 6)
theorem t103632_ok : checkTreeNode 12 85 11 [1,8,6,0,4,10,0,3,0,5,2] [] [] t103632 = true := by
  decide +kernel
def t103631 : CertTree := (.conflictDup 1 3 3 5)
theorem t103631_ok : checkTreeNode 12 85 11 [1,8,6,10,4,0,0,3,0,5,2] [] [] t103631 = true := by
  decide +kernel
def t103630 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t103630_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,0,3,0,5,2] [10] [] t103630 = true := by
  decide +kernel
def t65808 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t65808_ok : checkTreeNode 12 85 10 [1,0,5,0,7,4,0,3,9,6,2] [] [] t65808 = true := by
  decide +kernel
def t65807 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t65807_ok : checkTreeNode 12 85 10 [1,0,5,0,7,4,9,3,0,6,2] [] [] t65807 = true := by
  decide +kernel
def t65806 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65806_ok : checkTreeNode 12 85 10 [1,0,5,9,7,4,0,3,0,6,2] [] [] t65806 = true := by
  decide +kernel
def t65805 : CertTree := (.advance 0 2 t103706)
theorem t65805_ok : checkTreeNode 12 85 10 [1,9,5,0,7,4,0,3,0,6,2] [] [] t65805 = true := by
  dsimp only [t65805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103706_ok]
  decide +kernel
def t65804 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65804_ok : checkTreeNode 12 85 10 [1,0,5,0,7,4,0,3,0,6,2] [9] [] t65804 = true := by
  decide +kernel
def t65803 : CertTree := (.conflictDup 2 4 7 9)
theorem t65803_ok : checkTreeNode 12 85 10 [1,0,5,7,0,4,0,3,9,6,2] [] [] t65803 = true := by
  decide +kernel
def t65802 : CertTree := (.conflictDup 2 4 6 8)
theorem t65802_ok : checkTreeNode 12 85 10 [1,0,5,7,0,4,9,3,0,6,2] [] [] t65802 = true := by
  decide +kernel
def t65801 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65801_ok : checkTreeNode 12 85 10 [1,0,5,7,9,4,0,3,0,6,2] [] [] t65801 = true := by
  decide +kernel
def t65800 : CertTree := (.advance 0 2 t103705)
theorem t65800_ok : checkTreeNode 12 85 10 [1,9,5,7,0,4,0,3,0,6,2] [] [] t65800 = true := by
  dsimp only [t65800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103705_ok]
  decide +kernel
def t65799 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65799_ok : checkTreeNode 12 85 10 [1,0,5,7,0,4,0,3,0,6,2] [9] [] t65799 = true := by
  decide +kernel
def t65798 : CertTree := (.advance 4 6 t103704)
theorem t65798_ok : checkTreeNode 12 85 10 [1,7,5,0,6,4,0,3,0,9,2] [] [] t65798 = true := by
  dsimp only [t65798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103704_ok]
  decide +kernel
def t65797 : CertTree := (.conflictDup 1 3 7 9)
theorem t65797_ok : checkTreeNode 12 85 10 [1,7,5,0,6,4,0,3,9,0,2] [] [] t65797 = true := by
  decide +kernel
def t65796 : CertTree := (.conflictDup 1 3 6 8)
theorem t65796_ok : checkTreeNode 12 85 10 [1,7,5,0,6,4,9,3,0,0,2] [] [] t65796 = true := by
  decide +kernel
def t65795 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t65795_ok : checkTreeNode 12 85 10 [1,7,5,9,6,4,0,3,0,0,2] [] [] t65795 = true := by
  decide +kernel
def t65794 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t65794_ok : checkTreeNode 12 85 10 [1,7,5,0,6,4,0,3,0,0,2] [9] [] t65794 = true := by
  decide +kernel
def t65793 : CertTree := (.conflictDup 0 3 7 9)
theorem t65793_ok : checkTreeNode 12 85 10 [1,6,5,0,0,4,0,3,9,8,2] [] [] t65793 = true := by
  decide +kernel
def t65792 : CertTree := (.conflictDup 0 3 6 8)
theorem t65792_ok : checkTreeNode 12 85 10 [1,6,5,0,0,4,9,3,0,8,2] [] [] t65792 = true := by
  decide +kernel
def t65791 : CertTree := (.advance 9 11 t103703)
theorem t65791_ok : checkTreeNode 12 85 10 [1,6,5,0,9,4,0,3,0,8,2] [] [] t65791 = true := by
  dsimp only [t65791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103703_ok]
  decide +kernel
def t65790 : CertTree := (.dual 10001 [(476,p 0x172d282641cc3462902946),(953,p 0x1729282241cc3462902946),(952,p 0x992941120e61a2948)] [])
theorem t65790_ok : checkTreeNode 12 85 10 [1,6,5,9,0,4,0,3,0,8,2] [] [] t65790 = true := by
  decide +kernel
def t65789 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t65789_ok : checkTreeNode 12 85 10 [1,6,5,0,0,4,0,3,0,8,2] [9] [] t65789 = true := by
  decide +kernel
def t65709 : CertTree := (.branch false t103643 [(1,t103644),(3,t103645),(5,t103646),(8,t103647)])
theorem t65709_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,6,3,0,5,2] [] [] t65709 = true := by
  dsimp only [t65709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103643_ok,t103644_ok,t103645_ok,t103646_ok,t103647_ok]
  decide +kernel
def t65708 : CertTree := (.conflictDup 3 5 7 9)
theorem t65708_ok : checkTreeNode 12 85 10 [1,0,0,8,4,6,0,3,9,5,2] [] [] t65708 = true := by
  decide +kernel
def t65707 : CertTree := (.conflictDup 3 5 6 8)
theorem t65707_ok : checkTreeNode 12 85 10 [1,0,0,8,4,6,9,3,0,5,2] [] [] t65707 = true := by
  decide +kernel
def t65706 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65706_ok : checkTreeNode 12 85 10 [1,0,9,8,4,6,0,3,0,5,2] [] [] t65706 = true := by
  decide +kernel
def t65705 : CertTree := (.conflictDup 0 2 4 6)
theorem t65705_ok : checkTreeNode 12 85 10 [1,9,0,8,4,6,0,3,0,5,2] [] [] t65705 = true := by
  decide +kernel
def t65704 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t65704_ok : checkTreeNode 12 85 10 [1,0,0,8,4,6,0,3,0,5,2] [9] [] t65704 = true := by
  decide +kernel
def t65703 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t65703_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,0,3,9,5,2] [] [] t65703 = true := by
  decide +kernel
def t65702 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t65702_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,9,3,0,5,2] [] [] t65702 = true := by
  decide +kernel
def t65701 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65701_ok : checkTreeNode 12 85 10 [1,0,8,9,4,6,0,3,0,5,2] [] [] t65701 = true := by
  decide +kernel
def t65700 : CertTree := (.conflictDup 0 2 4 6)
theorem t65700_ok : checkTreeNode 12 85 10 [1,9,8,0,4,6,0,3,0,5,2] [] [] t65700 = true := by
  decide +kernel
def t65699 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65699_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,0,3,0,5,2] [9] [] t65699 = true := by
  decide +kernel
def t65698 : CertTree := (.advance 4 6 t103642)
theorem t65698_ok : checkTreeNode 12 85 10 [1,8,0,0,4,6,0,3,0,5,2] [] [] t65698 = true := by
  dsimp only [t65698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103642_ok]
  decide +kernel
def t65697 : CertTree := (.conflictDup 4 6 7 9)
theorem t65697_ok : checkTreeNode 12 85 10 [1,0,0,6,4,8,0,3,9,5,2] [] [] t65697 = true := by
  decide +kernel
def t65696 : CertTree := (.conflictDup 4 6 6 8)
theorem t65696_ok : checkTreeNode 12 85 10 [1,0,0,6,4,8,9,3,0,5,2] [] [] t65696 = true := by
  decide +kernel
def t65695 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65695_ok : checkTreeNode 12 85 10 [1,0,9,6,4,8,0,3,0,5,2] [] [] t65695 = true := by
  decide +kernel
def t65694 : CertTree := (.conflictDup 0 2 3 5)
theorem t65694_ok : checkTreeNode 12 85 10 [1,9,0,6,4,8,0,3,0,5,2] [] [] t65694 = true := by
  decide +kernel
def t65693 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t65693_ok : checkTreeNode 12 85 10 [1,0,0,6,4,8,0,3,0,5,2] [9] [] t65693 = true := by
  decide +kernel
def t65692 : CertTree := (.advance 3 5 t103641)
theorem t65692_ok : checkTreeNode 12 85 10 [1,8,0,6,4,0,0,3,0,5,2] [] [] t65692 = true := by
  dsimp only [t65692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103641_ok]
  decide +kernel
def t65691 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65691_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,8,3,9,5,2] [] [] t65691 = true := by
  decide +kernel
def t65690 : CertTree := (.branch false t103637 [(1,t103638),(3,t103639),(8,t103640)])
theorem t65690_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,8,3,0,5,2] [] [] t65690 = true := by
  dsimp only [t65690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103637_ok,t103638_ok,t103639_ok,t103640_ok]
  decide +kernel
def t65689 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t65689_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,8,3,0,5,2] [] [] t65689 = true := by
  decide +kernel
def t65688 : CertTree := (.advance 0 2 t103636)
theorem t65688_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,8,3,0,5,2] [] [] t65688 = true := by
  dsimp only [t65688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103636_ok]
  decide +kernel
def t65687 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65687_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,8,3,0,5,2] [9] [] t65687 = true := by
  decide +kernel
def t65686 : CertTree := (.conflictDup 4 6 7 9)
theorem t65686_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,0,3,9,5,2] [] [] t65686 = true := by
  decide +kernel
def t65685 : CertTree := (.conflictDup 4 6 6 8)
theorem t65685_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,9,3,0,5,2] [] [] t65685 = true := by
  decide +kernel
def t65684 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65684_ok : checkTreeNode 12 85 10 [1,0,6,9,4,8,0,3,0,5,2] [] [] t65684 = true := by
  decide +kernel
def t65683 : CertTree := (.advance 0 2 t103635)
theorem t65683_ok : checkTreeNode 12 85 10 [1,9,6,0,4,8,0,3,0,5,2] [] [] t65683 = true := by
  dsimp only [t65683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103635_ok]
  decide +kernel
def t65682 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65682_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,0,3,0,5,2] [9] [] t65682 = true := by
  decide +kernel
def t65681 : CertTree := (.branch false t103630 [(3,t103631),(5,t103632),(6,t103633),(8,t103634)])
theorem t65681_ok : checkTreeNode 12 85 10 [1,8,6,0,4,0,0,3,0,5,2] [] [] t65681 = true := by
  dsimp only [t65681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103630_ok,t103631_ok,t103632_ok,t103633_ok,t103634_ok]
  decide +kernel
def t35338 : CertTree := (.branch false t65804 [(1,t65805),(3,t65806),(6,t65807),(8,t65808)])
theorem t35338_ok : checkTreeNode 12 85 9 [1,0,5,0,7,4,0,3,0,6,2] [] [] t35338 = true := by
  dsimp only [t35338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65804_ok,t65805_ok,t65806_ok,t65807_ok,t65808_ok]
  decide +kernel
def t35337 : CertTree := (.branch false t65799 [(1,t65800),(4,t65801),(6,t65802),(8,t65803)])
theorem t35337_ok : checkTreeNode 12 85 9 [1,0,5,7,0,4,0,3,0,6,2] [] [] t35337 = true := by
  dsimp only [t35337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65799_ok,t65800_ok,t65801_ok,t65802_ok,t65803_ok]
  decide +kernel
def t35336 : CertTree := (.dual 10001 [(213,p 0x1728e610728d1883122082),(319,p 0x1320e60e728d1883122082),(319,p 0x1120e60e728d14830e1882),(1383,p 0x88e730b10830e1882)] [])
theorem t35336_ok : checkTreeNode 12 85 9 [1,0,5,0,6,4,0,3,8,7,2] [] [] t35336 = true := by
  decide +kernel
def t35335 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2616929120831a3082),(277,p 0x17292812938b14830e1882),(834,p 0xe1882)] [])
theorem t35335_ok : checkTreeNode 12 85 9 [1,0,5,0,6,4,8,3,0,7,2] [] [] t35335 = true := by
  decide +kernel
def t35334 : CertTree := (.dual 10000 [(263,p 0x5cb4a0b92730839441c81ce3162882),(790,p 0xb96941120e6122082),(526,p 0xb94941120e6122082),(1316,p 0x39ce)] [])
theorem t35334_ok : checkTreeNode 12 85 9 [1,0,5,8,6,4,0,3,0,7,2] [] [] t35334 = true := by
  decide +kernel
def t35333 : CertTree := (.conflictDup 0 2 9 11)
theorem t35333_ok : checkTreeNode 12 85 9 [1,8,5,0,6,4,0,3,0,7,2] [] [] t35333 = true := by
  decide +kernel
def t35332 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t35332_ok : checkTreeNode 12 85 9 [1,0,5,0,6,4,0,3,0,7,2] [8] [] t35332 = true := by
  decide +kernel
def t35331 : CertTree := (.branch false t65794 [(3,t65795),(6,t65796),(8,t65797),(9,t65798)])
theorem t35331_ok : checkTreeNode 12 85 9 [1,7,5,0,6,4,0,3,0,0,2] [] [] t35331 = true := by
  dsimp only [t35331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65794_ok,t65795_ok,t65796_ok,t65797_ok,t65798_ok]
  decide +kernel
def t35330 : CertTree := (.conflictDup 2 4 7 9)
theorem t35330_ok : checkTreeNode 12 85 9 [1,0,5,6,0,4,0,3,8,7,2] [] [] t35330 = true := by
  decide +kernel
def t35329 : CertTree := (.conflictDup 2 4 6 8)
theorem t35329_ok : checkTreeNode 12 85 9 [1,0,5,6,0,4,8,3,0,7,2] [] [] t35329 = true := by
  decide +kernel
def t35328 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t35328_ok : checkTreeNode 12 85 9 [1,0,5,6,8,4,0,3,0,7,2] [] [] t35328 = true := by
  decide +kernel
def t35327 : CertTree := (.conflictDup 0 2 9 11)
theorem t35327_ok : checkTreeNode 12 85 9 [1,8,5,6,0,4,0,3,0,7,2] [] [] t35327 = true := by
  decide +kernel
def t35326 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35326_ok : checkTreeNode 12 85 9 [1,0,5,6,0,4,0,3,0,7,2] [8] [] t35326 = true := by
  decide +kernel
def t35325 : CertTree := (.branch false t65789 [(3,t65790),(4,t65791),(6,t65792),(8,t65793)])
theorem t35325_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,0,3,0,8,2] [] [] t35325 = true := by
  dsimp only [t35325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65789_ok,t65790_ok,t65791_ok,t65792_ok,t65793_ok]
  decide +kernel
def t35324 : CertTree := (.conflictDup 1 3 7 9)
theorem t35324_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,0,3,8,0,2] [] [] t35324 = true := by
  decide +kernel
def t35323 : CertTree := (.conflictDup 1 3 6 8)
theorem t35323_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,8,3,0,0,2] [] [] t35323 = true := by
  decide +kernel
def t35322 : CertTree := (.conflictDup 0 3 4 6)
theorem t35322_ok : checkTreeNode 12 85 9 [1,6,5,0,8,4,0,3,0,0,2] [] [] t35322 = true := by
  decide +kernel
def t35321 : CertTree := (.dual 8 [(1,p 0x5d72d282241cc3462902946),(1,p 0x2e992941120e61a2948)] [])
theorem t35321_ok : checkTreeNode 12 85 9 [1,6,5,8,0,4,0,3,0,0,2] [] [] t35321 = true := by
  decide +kernel
def t35320 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t35320_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,0,3,0,0,2] [8] [] t35320 = true := by
  decide +kernel
def t35283 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t35283_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,6,3,8,5,2] [] [] t35283 = true := by
  decide +kernel
def t35282 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t35282_ok : checkTreeNode 12 85 9 [1,0,0,0,4,8,6,3,0,5,2] [] [] t35282 = true := by
  decide +kernel
def t35281 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t35281_ok : checkTreeNode 12 85 9 [1,0,0,8,4,0,6,3,0,5,2] [] [] t35281 = true := by
  decide +kernel
def t35280 : CertTree := (.advance 6 8 t65709)
theorem t35280_ok : checkTreeNode 12 85 9 [1,0,8,0,4,0,6,3,0,5,2] [] [] t35280 = true := by
  dsimp only [t35280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65709_ok]
  decide +kernel
def t35279 : CertTree := (.conflictDup 0 2 6 8)
theorem t35279_ok : checkTreeNode 12 85 9 [1,8,0,0,4,0,6,3,0,5,2] [] [] t35279 = true := by
  decide +kernel
def t35278 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t35278_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,6,3,0,5,2] [8] [] t35278 = true := by
  decide +kernel
def t35277 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a48e1882)] [])
theorem t35277_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,0,3,8,5,2] [] [] t35277 = true := by
  decide +kernel
def t35276 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t35276_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,8,3,0,5,2] [] [] t35276 = true := by
  decide +kernel
def t35275 : CertTree := (.branch false t65704 [(1,t65705),(2,t65706),(6,t65707),(8,t65708)])
theorem t35275_ok : checkTreeNode 12 85 9 [1,0,0,8,4,6,0,3,0,5,2] [] [] t35275 = true := by
  dsimp only [t35275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65704_ok,t65705_ok,t65706_ok,t65707_ok,t65708_ok]
  decide +kernel
def t35274 : CertTree := (.branch false t65699 [(1,t65700),(3,t65701),(6,t65702),(8,t65703)])
theorem t35274_ok : checkTreeNode 12 85 9 [1,0,8,0,4,6,0,3,0,5,2] [] [] t35274 = true := by
  dsimp only [t35274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65699_ok,t65700_ok,t65701_ok,t65702_ok,t65703_ok]
  decide +kernel
def t35273 : CertTree := (.advance 0 2 t65698)
theorem t35273_ok : checkTreeNode 12 85 9 [1,8,0,0,4,6,0,3,0,5,2] [] [] t35273 = true := by
  dsimp only [t35273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65698_ok]
  decide +kernel
def t35272 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t35272_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,0,3,0,5,2] [8] [] t35272 = true := by
  decide +kernel
def t35271 : CertTree := (.dual 4 [(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082)] [])
theorem t35271_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,0,3,8,5,2] [] [] t35271 = true := by
  decide +kernel
def t35270 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t35270_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,8,3,0,5,2] [] [] t35270 = true := by
  decide +kernel
def t35269 : CertTree := (.branch false t65693 [(1,t65694),(2,t65695),(6,t65696),(8,t65697)])
theorem t35269_ok : checkTreeNode 12 85 9 [1,0,0,6,4,8,0,3,0,5,2] [] [] t35269 = true := by
  dsimp only [t35269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65693_ok,t65694_ok,t65695_ok,t65696_ok,t65697_ok]
  decide +kernel
def t35268 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t35268_ok : checkTreeNode 12 85 9 [1,0,8,6,4,0,0,3,0,5,2] [] [] t35268 = true := by
  decide +kernel
def t35267 : CertTree := (.advance 0 2 t65692)
theorem t35267_ok : checkTreeNode 12 85 9 [1,8,0,6,4,0,0,3,0,5,2] [] [] t35267 = true := by
  dsimp only [t35267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65692_ok]
  decide +kernel
def t35266 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t35266_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,0,3,0,5,2] [8] [] t35266 = true := by
  decide +kernel
def t35265 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t35265_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,3,8,5,2] [] [] t35265 = true := by
  decide +kernel
def t35264 : CertTree := (.branch false t65687 [(1,t65688),(3,t65689),(5,t65690),(8,t65691)])
theorem t35264_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,8,3,0,5,2] [] [] t35264 = true := by
  dsimp only [t35264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65687_ok,t65688_ok,t65689_ok,t65690_ok,t65691_ok]
  decide +kernel
def t35263 : CertTree := (.branch false t65682 [(1,t65683),(3,t65684),(6,t65685),(8,t65686)])
theorem t35263_ok : checkTreeNode 12 85 9 [1,0,6,0,4,8,0,3,0,5,2] [] [] t35263 = true := by
  dsimp only [t35263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65682_ok,t65683_ok,t65684_ok,t65685_ok,t65686_ok]
  decide +kernel
def t35262 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t35262_ok : checkTreeNode 12 85 9 [1,0,6,8,4,0,0,3,0,5,2] [] [] t35262 = true := by
  decide +kernel
def t35261 : CertTree := (.advance 0 2 t65681)
theorem t35261_ok : checkTreeNode 12 85 9 [1,8,6,0,4,0,0,3,0,5,2] [] [] t35261 = true := by
  dsimp only [t35261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65681_ok]
  decide +kernel
def t35260 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t35260_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,3,0,5,2] [8] [] t35260 = true := by
  decide +kernel
def t17893 : CertTree := (.dual 10001 [(1667,p 0x2641cc34d10830e1882),(833,p 0x1e39cc34d10830e1882)] [])
theorem t17893_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,0,3,7,6,2] [] [] t17893 = true := by
  decide +kernel
def t17892 : CertTree := (.dual 9998 [(312,p 0xb96940b49c5a4c44f1c83162882),(417,p 0xb96940b49c5a4c44f1883122082),(1250,p 0x4a5234910830e1882)] [])
theorem t17892_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,7,3,0,6,2] [] [] t17892 = true := by
  decide +kernel
def t17891 : CertTree := (.advance 9 11 t35338)
theorem t17891_ok : checkTreeNode 12 85 8 [1,0,5,0,7,4,0,3,0,6,2] [] [] t17891 = true := by
  dsimp only [t17891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35338_ok]
  decide +kernel
def t17890 : CertTree := (.advance 9 11 t35337)
theorem t17890_ok : checkTreeNode 12 85 8 [1,0,5,7,0,4,0,3,0,6,2] [] [] t17890 = true := by
  dsimp only [t17890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35337_ok]
  decide +kernel
def t17889 : CertTree := (.conflictDup 0 2 9 11)
theorem t17889_ok : checkTreeNode 12 85 8 [1,7,5,0,0,4,0,3,0,6,2] [] [] t17889 = true := by
  decide +kernel
def t17888 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t17888_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,0,3,0,6,2] [7] [] t17888 = true := by
  decide +kernel
def t17887 : CertTree := (.branch false t35332 [(1,t35333),(3,t35334),(6,t35335),(8,t35336)])
theorem t17887_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,0,3,0,7,2] [] [] t17887 = true := by
  dsimp only [t17887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35332_ok,t35333_ok,t35334_ok,t35335_ok,t35336_ok]
  decide +kernel
def t17886 : CertTree := (.conflictDup 4 6 7 9)
theorem t17886_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,0,3,7,0,2] [] [] t17886 = true := by
  decide +kernel
def t17885 : CertTree := (.conflictDup 4 6 6 8)
theorem t17885_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,7,3,0,0,2] [] [] t17885 = true := by
  decide +kernel
def t17884 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t17884_ok : checkTreeNode 12 85 8 [1,0,5,7,6,4,0,3,0,0,2] [] [] t17884 = true := by
  decide +kernel
def t17883 : CertTree := (.advance 0 2 t35331)
theorem t17883_ok : checkTreeNode 12 85 8 [1,7,5,0,6,4,0,3,0,0,2] [] [] t17883 = true := by
  dsimp only [t17883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35331_ok]
  decide +kernel
def t17882 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t17882_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,0,3,0,0,2] [7] [] t17882 = true := by
  decide +kernel
def t17881 : CertTree := (.branch false t35326 [(1,t35327),(4,t35328),(6,t35329),(8,t35330)])
theorem t17881_ok : checkTreeNode 12 85 8 [1,0,5,6,0,4,0,3,0,7,2] [] [] t17881 = true := by
  dsimp only [t17881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35326_ok,t35327_ok,t35328_ok,t35329_ok,t35330_ok]
  decide +kernel
def t17880 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314814a3122082)] [])
theorem t17880_ok : checkTreeNode 12 85 8 [1,0,5,6,0,4,0,3,7,0,2] [] [] t17880 = true := by
  decide +kernel
def t17879 : CertTree := (.conflictDup 2 4 5 7)
theorem t17879_ok : checkTreeNode 12 85 8 [1,0,5,6,0,4,7,3,0,0,2] [] [] t17879 = true := by
  decide +kernel
def t17878 : CertTree := (.conflictDup 2 4 4 6)
theorem t17878_ok : checkTreeNode 12 85 8 [1,0,5,6,7,4,0,3,0,0,2] [] [] t17878 = true := by
  decide +kernel
def t17877 : CertTree := (.dual 10001 [(1667,p 0x5d725282241cc3462902946),(833,p 0xbae4a50448398314a)] [])
theorem t17877_ok : checkTreeNode 12 85 8 [1,7,5,6,0,4,0,3,0,0,2] [] [] t17877 = true := by
  decide +kernel
def t17876 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394818a3162882),(1,p 0x2eb96941320e61e314814a3122082),(2,p 0x175cb4a0890730f18a4122082),(3,p 0x5cb4a488e730d14a40e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t17876_ok : checkTreeNode 12 85 8 [1,0,5,6,0,4,0,3,0,0,2] [7] [] t17876 = true := by
  decide +kernel
def t17875 : CertTree := (.branch false t35320 [(3,t35321),(4,t35322),(6,t35323),(8,t35324),(9,t35325)])
theorem t17875_ok : checkTreeNode 12 85 8 [1,6,5,0,0,4,0,3,0,0,2] [] [] t17875 = true := by
  dsimp only [t17875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35320_ok,t35321_ok,t35322_ok,t35323_ok,t35324_ok,t35325_ok]
  decide +kernel
def t17867 : CertTree := (.branch false t35278 [(1,t35279),(2,t35280),(3,t35281),(5,t35282),(8,t35283)])
theorem t17867_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,6,3,0,5,2] [] [] t17867 = true := by
  dsimp only [t17867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35278_ok,t35279_ok,t35280_ok,t35281_ok,t35282_ok,t35283_ok]
  decide +kernel
def t17866 : CertTree := (.branch false t35272 [(1,t35273),(2,t35274),(3,t35275),(6,t35276),(8,t35277)])
theorem t17866_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,3,0,5,2] [] [] t17866 = true := by
  dsimp only [t17866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35272_ok,t35273_ok,t35274_ok,t35275_ok,t35276_ok,t35277_ok]
  decide +kernel
def t17865 : CertTree := (.branch false t35266 [(1,t35267),(2,t35268),(5,t35269),(6,t35270),(8,t35271)])
theorem t17865_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,0,3,0,5,2] [] [] t17865 = true := by
  dsimp only [t17865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35266_ok,t35267_ok,t35268_ok,t35269_ok,t35270_ok,t35271_ok]
  decide +kernel
def t17864 : CertTree := (.branch false t35260 [(1,t35261),(3,t35262),(5,t35263),(6,t35264),(8,t35265)])
theorem t17864_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,0,3,0,5,2] [] [] t17864 = true := by
  dsimp only [t17864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35260_ok,t35261_ok,t35262_ok,t35263_ok,t35264_ok,t35265_ok]
  decide +kernel
def t8367 : CertTree := (.branch false t17888 [(1,t17889),(3,t17890),(4,t17891),(6,t17892),(8,t17893)])
theorem t8367_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,0,3,0,6,2] [] [] t8367 = true := by
  dsimp only [t8367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17888_ok,t17889_ok,t17890_ok,t17891_ok,t17892_ok,t17893_ok]
  decide +kernel
def t8366 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t8366_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,0,3,6,0,2] [] [] t8366 = true := by
  decide +kernel
def t8365 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t8365_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,6,3,0,0,2] [] [] t8365 = true := by
  decide +kernel
def t8364 : CertTree := (.branch false t17882 [(1,t17883),(3,t17884),(6,t17885),(8,t17886),(9,t17887)])
theorem t8364_ok : checkTreeNode 12 85 7 [1,0,5,0,6,4,0,3,0,0,2] [] [] t8364 = true := by
  dsimp only [t8364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17882_ok,t17883_ok,t17884_ok,t17885_ok,t17886_ok,t17887_ok]
  decide +kernel
def t8363 : CertTree := (.branch false t17876 [(1,t17877),(4,t17878),(6,t17879),(8,t17880),(9,t17881)])
theorem t8363_ok : checkTreeNode 12 85 7 [1,0,5,6,0,4,0,3,0,0,2] [] [] t8363 = true := by
  dsimp only [t8363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17876_ok,t17877_ok,t17878_ok,t17879_ok,t17880_ok,t17881_ok]
  decide +kernel
def t8362 : CertTree := (.advance 0 2 t17875)
theorem t8362_ok : checkTreeNode 12 85 7 [1,6,5,0,0,4,0,3,0,0,2] [] [] t8362 = true := by
  dsimp only [t8362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17875_ok]
  decide +kernel
def t8361 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t8361_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,0,3,0,0,2] [6] [] t8361 = true := by
  decide +kernel
def t8359 : CertTree := (.dual 50 [(2,p 0x5d320c51e6962882),(2,p 0x4d11cc51a5922082),(1,p 0x44f18c51a38e1882),(4,p 0x44f18c51638e1882),(1,p 0x3cd18c51638a1082)] [])
theorem t8359_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,3,6,5,2] [] [] t8359 = true := by
  decide +kernel
def t8358 : CertTree := (.advance 9 11 t17867)
theorem t8358_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,6,3,0,5,2] [] [] t8358 = true := by
  dsimp only [t8358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17867_ok]
  decide +kernel
def t8357 : CertTree := (.advance 9 11 t17866)
theorem t8357_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,0,3,0,5,2] [] [] t8357 = true := by
  dsimp only [t8357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17866_ok]
  decide +kernel
def t8356 : CertTree := (.advance 9 11 t17865)
theorem t8356_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,0,3,0,5,2] [] [] t8356 = true := by
  dsimp only [t8356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17865_ok]
  decide +kernel
def t8355 : CertTree := (.advance 9 11 t17864)
theorem t8355_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,0,3,0,5,2] [] [] t8355 = true := by
  dsimp only [t8355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17864_ok]
  decide +kernel
def t8354 : CertTree := (.conflictDup 0 2 9 11)
theorem t8354_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,0,3,0,5,2] [] [] t8354 = true := by
  decide +kernel
def t8353 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t8353_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,3,0,5,2] [6] [] t8353 = true := by
  decide +kernel
def t3151 : CertTree := (.branch false t8361 [(1,t8362),(3,t8363),(4,t8364),(6,t8365),(8,t8366),(9,t8367)])
theorem t3151_ok : checkTreeNode 12 85 6 [1,0,5,0,0,4,0,3,0,0,2] [] [] t3151 = true := by
  dsimp only [t3151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8361_ok,t8362_ok,t8363_ok,t8364_ok,t8365_ok,t8366_ok,t8367_ok]
  decide +kernel
def t3149 : CertTree := (.dual 48 [(2,p 0xbae5a505c939889e6962882),(1,p 0xbae5a504c839879a5922082),(2,p 0xbae5a5044839879a4922082),(3,p 0x2e5a5244739869638e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t3149_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,3,0,0,2] [5] [] t3149 = true := by
  decide +kernel
def t3148 : CertTree := (.branch false t8353 [(1,t8354),(2,t8355),(3,t8356),(5,t8357),(6,t8358),(8,t8359)])
theorem t3148_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,3,0,5,2] [] [] t3148 = true := by
  dsimp only [t3148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8353_ok,t8354_ok,t8355_ok,t8356_ok,t8357_ok,t8358_ok,t8359_ok]
  decide +kernel
end Pure12L85
