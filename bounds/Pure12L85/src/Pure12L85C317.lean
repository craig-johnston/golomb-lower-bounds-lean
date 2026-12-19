import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210621 : CertTree := (.conflictDup 0 4 7 10)
theorem t210621_ok : checkTreeNode 12 85 17 [1,5,8,16,4,3,15,11,9,10,2] [] [] t210621 = true := by
  decide +kernel
def t210620 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210620_ok : checkTreeNode 12 85 17 [1,5,8,0,4,3,15,11,9,10,2] [16] [] t210620 = true := by
  decide +kernel
def t210619 : CertTree := (.conflictDup 3 6 8 11)
theorem t210619_ok : checkTreeNode 12 85 17 [1,5,8,16,4,3,15,9,11,10,2] [] [] t210619 = true := by
  decide +kernel
def t210618 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210618_ok : checkTreeNode 12 85 17 [1,5,8,0,4,3,15,9,11,10,2] [16] [] t210618 = true := by
  decide +kernel
def t209430 : CertTree := (.conflictDup 1 3 8 11)
theorem t209430_ok : checkTreeNode 12 85 16 [1,5,15,9,4,3,14,11,8,10,2] [] [] t209430 = true := by
  decide +kernel
def t209429 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209429_ok : checkTreeNode 12 85 16 [1,5,0,9,4,3,14,11,8,10,2] [15] [] t209429 = true := by
  decide +kernel
def t209428 : CertTree := (.branch false t210620 [(3,t210621)])
theorem t209428_ok : checkTreeNode 12 85 16 [1,5,8,0,4,3,15,11,9,10,2] [] [] t209428 = true := by
  dsimp only [t209428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210620_ok,t210621_ok]
  decide +kernel
def t209427 : CertTree := (.conflictDup 3 5 8 10)
theorem t209427_ok : checkTreeNode 12 85 16 [1,5,8,15,4,3,0,11,9,10,2] [] [] t209427 = true := by
  decide +kernel
def t209426 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209426_ok : checkTreeNode 12 85 16 [1,5,8,0,4,3,0,11,9,10,2] [15] [] t209426 = true := by
  decide +kernel
def t209425 : CertTree := (.branch false t210618 [(3,t210619)])
theorem t209425_ok : checkTreeNode 12 85 16 [1,5,8,0,4,3,15,9,11,10,2] [] [] t209425 = true := by
  dsimp only [t209425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210618_ok,t210619_ok]
  decide +kernel
def t209424 : CertTree := (.conflictDup 2 4 8 11)
theorem t209424_ok : checkTreeNode 12 85 16 [1,5,8,15,4,3,0,9,11,10,2] [] [] t209424 = true := by
  decide +kernel
def t209423 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209423_ok : checkTreeNode 12 85 16 [1,5,8,0,4,3,0,9,11,10,2] [15] [] t209423 = true := by
  decide +kernel
def t205517 : CertTree := (.branch false t209429 [(2,t209430)])
theorem t205517_ok : checkTreeNode 12 85 15 [1,5,0,9,4,3,14,11,8,10,2] [] [] t205517 = true := by
  dsimp only [t205517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209429_ok,t209430_ok]
  decide +kernel
def t205516 : CertTree := (.conflictDup 0 3 8 11)
theorem t205516_ok : checkTreeNode 12 85 15 [1,5,14,9,4,3,0,11,8,10,2] [] [] t205516 = true := by
  decide +kernel
def t205515 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205515_ok : checkTreeNode 12 85 15 [1,5,0,9,4,3,0,11,8,10,2] [14] [] t205515 = true := by
  decide +kernel
def t205514 : CertTree := (.branch false t209426 [(3,t209427),(6,t209428)])
theorem t205514_ok : checkTreeNode 12 85 15 [1,5,8,0,4,3,0,11,9,10,2] [] [] t205514 = true := by
  dsimp only [t205514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209426_ok,t209427_ok,t209428_ok]
  decide +kernel
def t205513 : CertTree := (.branch false t209423 [(3,t209424),(6,t209425)])
theorem t205513_ok : checkTreeNode 12 85 15 [1,5,8,0,4,3,0,9,11,10,2] [] [] t205513 = true := by
  dsimp only [t205513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209423_ok,t209424_ok,t209425_ok]
  decide +kernel
def t195227 : CertTree := (.conflictDup 3 7 7 11)
theorem t195227_ok : checkTreeNode 12 85 14 [1,5,0,11,4,3,13,12,9,8,2] [] [] t195227 = true := by
  decide +kernel
def t195226 : CertTree := (.conflictDup 0 3 8 11)
theorem t195226_ok : checkTreeNode 12 85 14 [1,5,13,11,4,3,0,12,9,8,2] [] [] t195226 = true := by
  decide +kernel
def t195225 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195225_ok : checkTreeNode 12 85 14 [1,5,0,11,4,3,0,12,9,8,2] [13] [] t195225 = true := by
  decide +kernel
def t195224 : CertTree := (.conflictDup 4 7 7 9)
theorem t195224_ok : checkTreeNode 12 85 14 [1,5,12,0,4,3,13,9,11,8,2] [] [] t195224 = true := by
  decide +kernel
def t195223 : CertTree := (.conflictDup 1 4 7 11)
theorem t195223_ok : checkTreeNode 12 85 14 [1,5,12,13,4,3,0,9,11,8,2] [] [] t195223 = true := by
  decide +kernel
def t195222 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195222_ok : checkTreeNode 12 85 14 [1,5,12,0,4,3,0,9,11,8,2] [13] [] t195222 = true := by
  decide +kernel
def t195221 : CertTree := (.conflictDup 5 8 8 11)
theorem t195221_ok : checkTreeNode 12 85 14 [1,5,0,12,4,3,11,9,13,8,2] [] [] t195221 = true := by
  decide +kernel
def t195220 : CertTree := (.conflictDup 1 3 4 7)
theorem t195220_ok : checkTreeNode 12 85 14 [1,5,13,12,4,3,11,9,0,8,2] [] [] t195220 = true := by
  decide +kernel
def t195219 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195219_ok : checkTreeNode 12 85 14 [1,5,0,12,4,3,11,9,0,8,2] [13] [] t195219 = true := by
  decide +kernel
def t195218 : CertTree := (.conflictDup 6 8 8 11)
theorem t195218_ok : checkTreeNode 12 85 14 [1,5,0,11,4,3,13,9,12,8,2] [] [] t195218 = true := by
  decide +kernel
def t195217 : CertTree := (.conflictDup 2 6 7 11)
theorem t195217_ok : checkTreeNode 12 85 14 [1,5,13,11,4,3,0,9,12,8,2] [] [] t195217 = true := by
  decide +kernel
def t195216 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195216_ok : checkTreeNode 12 85 14 [1,5,0,11,4,3,0,9,12,8,2] [13] [] t195216 = true := by
  decide +kernel
def t195215 : CertTree := (.conflictDup 6 8 8 11)
theorem t195215_ok : checkTreeNode 12 85 14 [1,5,11,0,4,3,13,9,12,8,2] [] [] t195215 = true := by
  decide +kernel
def t195214 : CertTree := (.conflictDup 3 6 8 10)
theorem t195214_ok : checkTreeNode 12 85 14 [1,5,11,13,4,3,0,9,12,8,2] [] [] t195214 = true := by
  decide +kernel
def t195213 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195213_ok : checkTreeNode 12 85 14 [1,5,11,0,4,3,0,9,12,8,2] [13] [] t195213 = true := by
  decide +kernel
def t195212 : CertTree := (.conflictDup 6 8 8 10)
theorem t195212_ok : checkTreeNode 12 85 14 [1,5,11,0,4,3,12,9,13,8,2] [] [] t195212 = true := by
  decide +kernel
def t195211 : CertTree := (.conflictDup 2 4 5 8)
theorem t195211_ok : checkTreeNode 12 85 14 [1,5,11,13,4,3,12,9,0,8,2] [] [] t195211 = true := by
  decide +kernel
def t195210 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t195210_ok : checkTreeNode 12 85 14 [1,5,11,0,4,3,12,9,0,8,2] [13] [] t195210 = true := by
  decide +kernel
def t195209 : CertTree := (.dual 10000 [(10000,p 0x2108)] [])
theorem t195209_ok : checkTreeNode 12 85 14 [1,5,9,0,4,3,13,12,11,8,2] [] [] t195209 = true := by
  decide +kernel
def t195208 : CertTree := (.conflictDup 1 5 7 10)
theorem t195208_ok : checkTreeNode 12 85 14 [1,5,9,13,4,3,0,12,11,8,2] [] [] t195208 = true := by
  decide +kernel
def t195207 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195207_ok : checkTreeNode 12 85 14 [1,5,9,0,4,3,0,12,11,8,2] [13] [] t195207 = true := by
  decide +kernel
def t195206 : CertTree := (.conflictDup 4 7 8 10)
theorem t195206_ok : checkTreeNode 12 85 14 [1,5,9,0,4,3,13,11,12,8,2] [] [] t195206 = true := by
  decide +kernel
def t195205 : CertTree := (.conflictDup 2 4 8 11)
theorem t195205_ok : checkTreeNode 12 85 14 [1,5,9,13,4,3,0,11,12,8,2] [] [] t195205 = true := by
  decide +kernel
def t195204 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195204_ok : checkTreeNode 12 85 14 [1,5,9,0,4,3,0,11,12,8,2] [13] [] t195204 = true := by
  decide +kernel
def t195203 : CertTree := (.conflictDup 4 7 7 9)
theorem t195203_ok : checkTreeNode 12 85 14 [1,5,10,0,4,3,13,12,8,9,2] [] [] t195203 = true := by
  decide +kernel
def t195202 : CertTree := (.conflictDup 3 5 8 10)
theorem t195202_ok : checkTreeNode 12 85 14 [1,5,10,13,4,3,0,12,8,9,2] [] [] t195202 = true := by
  decide +kernel
def t195201 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195201_ok : checkTreeNode 12 85 14 [1,5,10,0,4,3,0,12,8,9,2] [13] [] t195201 = true := by
  decide +kernel
def t195200 : CertTree := (.branch false t205515 [(2,t205516),(6,t205517)])
theorem t195200_ok : checkTreeNode 12 85 14 [1,5,0,9,4,3,0,11,8,10,2] [] [] t195200 = true := by
  dsimp only [t195200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205515_ok,t205516_ok,t205517_ok]
  decide +kernel
def t195199 : CertTree := (.conflictDup 4 7 8 11)
theorem t195199_ok : checkTreeNode 12 85 14 [1,5,9,0,4,3,13,11,8,10,2] [] [] t195199 = true := by
  decide +kernel
def t195198 : CertTree := (.conflictDup 3 6 8 11)
theorem t195198_ok : checkTreeNode 12 85 14 [1,5,9,13,4,3,0,11,8,10,2] [] [] t195198 = true := by
  decide +kernel
def t195197 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195197_ok : checkTreeNode 12 85 14 [1,5,9,0,4,3,0,11,8,10,2] [13] [] t195197 = true := by
  decide +kernel
def t195196 : CertTree := (.conflictDup 6 8 8 10)
theorem t195196_ok : checkTreeNode 12 85 14 [1,5,10,0,4,3,13,8,12,9,2] [] [] t195196 = true := by
  decide +kernel
def t195195 : CertTree := (.conflictDup 2 4 8 11)
theorem t195195_ok : checkTreeNode 12 85 14 [1,5,10,13,4,3,0,8,12,9,2] [] [] t195195 = true := by
  decide +kernel
def t195194 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195194_ok : checkTreeNode 12 85 14 [1,5,10,0,4,3,0,8,12,9,2] [13] [] t195194 = true := by
  decide +kernel
def t195193 : CertTree := (.conflictDup 6 8 8 11)
theorem t195193_ok : checkTreeNode 12 85 14 [1,5,0,11,4,3,13,8,9,10,2] [] [] t195193 = true := by
  decide +kernel
def t195192 : CertTree := (.conflictDup 0 3 8 10)
theorem t195192_ok : checkTreeNode 12 85 14 [1,5,13,11,4,3,0,8,9,10,2] [] [] t195192 = true := by
  decide +kernel
def t195191 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195191_ok : checkTreeNode 12 85 14 [1,5,0,11,4,3,0,8,9,10,2] [13] [] t195191 = true := by
  decide +kernel
def t195190 : CertTree := (.conflictDup 6 8 8 10)
theorem t195190_ok : checkTreeNode 12 85 14 [1,5,9,0,4,3,13,8,11,10,2] [] [] t195190 = true := by
  decide +kernel
def t195189 : CertTree := (.conflictDup 1 5 7 11)
theorem t195189_ok : checkTreeNode 12 85 14 [1,5,9,13,4,3,0,8,11,10,2] [] [] t195189 = true := by
  decide +kernel
def t195188 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195188_ok : checkTreeNode 12 85 14 [1,5,9,0,4,3,0,8,11,10,2] [13] [] t195188 = true := by
  decide +kernel
def t195187 : CertTree := (.advance 0 3 t205514)
theorem t195187_ok : checkTreeNode 12 85 14 [1,5,8,0,4,3,0,11,9,10,2] [] [] t195187 = true := by
  dsimp only [t195187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205514_ok]
  decide +kernel
def t195186 : CertTree := (.advance 0 3 t205513)
theorem t195186_ok : checkTreeNode 12 85 14 [1,5,8,0,4,3,0,9,11,10,2] [] [] t195186 = true := by
  dsimp only [t195186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205513_ok]
  decide +kernel
def t174197 : CertTree := (.conflictDup 4 7 8 11)
theorem t174197_ok : checkTreeNode 12 85 13 [1,5,0,0,4,3,12,11,9,8,2] [] [] t174197 = true := by
  decide +kernel
def t174196 : CertTree := (.conflictDup 3 6 8 11)
theorem t174196_ok : checkTreeNode 12 85 13 [1,5,0,12,4,3,0,11,9,8,2] [] [] t174196 = true := by
  decide +kernel
def t174195 : CertTree := (.conflictDup 1 3 8 10)
theorem t174195_ok : checkTreeNode 12 85 13 [1,5,12,0,4,3,0,11,9,8,2] [] [] t174195 = true := by
  decide +kernel
def t174194 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t174194_ok : checkTreeNode 12 85 13 [1,5,0,0,4,3,0,11,9,8,2] [12] [] t174194 = true := by
  decide +kernel
def t174193 : CertTree := (.branch false t195225 [(2,t195226),(6,t195227)])
theorem t174193_ok : checkTreeNode 12 85 13 [1,5,0,11,4,3,0,12,9,8,2] [] [] t174193 = true := by
  dsimp only [t174193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195225_ok,t195226_ok,t195227_ok]
  decide +kernel
def t174192 : CertTree := (.conflictDup 4 7 8 11)
theorem t174192_ok : checkTreeNode 12 85 13 [1,5,0,11,4,3,12,0,9,8,2] [] [] t174192 = true := by
  decide +kernel
def t174191 : CertTree := (.conflictDup 1 3 8 10)
theorem t174191_ok : checkTreeNode 12 85 13 [1,5,12,11,4,3,0,0,9,8,2] [] [] t174191 = true := by
  decide +kernel
def t174190 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t174190_ok : checkTreeNode 12 85 13 [1,5,0,11,4,3,0,0,9,8,2] [12] [] t174190 = true := by
  decide +kernel
def t174189 : CertTree := (.conflictDup 6 8 8 11)
theorem t174189_ok : checkTreeNode 12 85 13 [1,5,0,0,4,3,12,9,11,8,2] [] [] t174189 = true := by
  decide +kernel
def t174188 : CertTree := (.conflictDup 3 6 8 10)
theorem t174188_ok : checkTreeNode 12 85 13 [1,5,0,12,4,3,0,9,11,8,2] [] [] t174188 = true := by
  decide +kernel
def t174187 : CertTree := (.branch false t195222 [(3,t195223),(6,t195224)])
theorem t174187_ok : checkTreeNode 12 85 13 [1,5,12,0,4,3,0,9,11,8,2] [] [] t174187 = true := by
  dsimp only [t174187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195222_ok,t195223_ok,t195224_ok]
  decide +kernel
def t174186 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t174186_ok : checkTreeNode 12 85 13 [1,5,0,0,4,3,0,9,11,8,2] [12] [] t174186 = true := by
  decide +kernel
def t174185 : CertTree := (.conflictDup 6 8 8 10)
theorem t174185_ok : checkTreeNode 12 85 13 [1,5,0,0,4,3,11,9,12,8,2] [] [] t174185 = true := by
  decide +kernel
def t174184 : CertTree := (.branch false t195219 [(2,t195220),(8,t195221)])
theorem t174184_ok : checkTreeNode 12 85 13 [1,5,0,12,4,3,11,9,0,8,2] [] [] t174184 = true := by
  dsimp only [t174184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195219_ok,t195220_ok,t195221_ok]
  decide +kernel
def t174183 : CertTree := (.conflictDup 0 3 4 7)
theorem t174183_ok : checkTreeNode 12 85 13 [1,5,12,0,4,3,11,9,0,8,2] [] [] t174183 = true := by
  decide +kernel
def t174182 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t174182_ok : checkTreeNode 12 85 13 [1,5,0,0,4,3,11,9,0,8,2] [12] [] t174182 = true := by
  decide +kernel
def t174181 : CertTree := (.branch false t195216 [(2,t195217),(6,t195218)])
theorem t174181_ok : checkTreeNode 12 85 13 [1,5,0,11,4,3,0,9,12,8,2] [] [] t174181 = true := by
  dsimp only [t174181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195216_ok,t195217_ok,t195218_ok]
  decide +kernel
def t174180 : CertTree := (.conflictDup 3 5 5 7)
theorem t174180_ok : checkTreeNode 12 85 13 [1,5,0,11,4,3,12,9,0,8,2] [] [] t174180 = true := by
  decide +kernel
def t174179 : CertTree := (.conflictDup 0 3 3 6)
theorem t174179_ok : checkTreeNode 12 85 13 [1,5,12,11,4,3,0,9,0,8,2] [] [] t174179 = true := by
  decide +kernel
def t174178 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174178_ok : checkTreeNode 12 85 13 [1,5,0,11,4,3,0,9,0,8,2] [12] [] t174178 = true := by
  decide +kernel
def t174177 : CertTree := (.branch false t195213 [(3,t195214),(6,t195215)])
theorem t174177_ok : checkTreeNode 12 85 13 [1,5,11,0,4,3,0,9,12,8,2] [] [] t174177 = true := by
  dsimp only [t174177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195213_ok,t195214_ok,t195215_ok]
  decide +kernel
def t174176 : CertTree := (.branch false t195210 [(3,t195211),(8,t195212)])
theorem t174176_ok : checkTreeNode 12 85 13 [1,5,11,0,4,3,12,9,0,8,2] [] [] t174176 = true := by
  dsimp only [t174176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195210_ok,t195211_ok,t195212_ok]
  decide +kernel
def t174175 : CertTree := (.conflictDup 1 3 3 5)
theorem t174175_ok : checkTreeNode 12 85 13 [1,5,11,12,4,3,0,9,0,8,2] [] [] t174175 = true := by
  decide +kernel
def t174174 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174174_ok : checkTreeNode 12 85 13 [1,5,11,0,4,3,0,9,0,8,2] [12] [] t174174 = true := by
  decide +kernel
def t174173 : CertTree := (.branch false t195207 [(3,t195208),(6,t195209)])
theorem t174173_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,0,12,11,8,2] [] [] t174173 = true := by
  dsimp only [t174173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195207_ok,t195208_ok,t195209_ok]
  decide +kernel
def t174172 : CertTree := (.conflictDup 4 7 8 10)
theorem t174172_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,12,0,11,8,2] [] [] t174172 = true := by
  decide +kernel
def t174171 : CertTree := (.conflictDup 2 4 8 11)
theorem t174171_ok : checkTreeNode 12 85 13 [1,5,9,12,4,3,0,0,11,8,2] [] [] t174171 = true := by
  decide +kernel
def t174170 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t174170_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,0,0,11,8,2] [12] [] t174170 = true := by
  decide +kernel
def t174169 : CertTree := (.branch false t195204 [(3,t195205),(6,t195206)])
theorem t174169_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,0,11,12,8,2] [] [] t174169 = true := by
  dsimp only [t174169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195204_ok,t195205_ok,t195206_ok]
  decide +kernel
def t174168 : CertTree := (.conflictDup 0 3 5 7)
theorem t174168_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,12,11,0,8,2] [] [] t174168 = true := by
  decide +kernel
def t174167 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t174167_ok : checkTreeNode 12 85 13 [1,5,9,12,4,3,0,11,0,8,2] [] [] t174167 = true := by
  decide +kernel
def t174166 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174166_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,0,11,0,8,2] [12] [] t174166 = true := by
  decide +kernel
def t174165 : CertTree := (.conflictDup 4 7 8 11)
theorem t174165_ok : checkTreeNode 12 85 13 [1,5,0,0,4,3,12,10,8,9,2] [] [] t174165 = true := by
  decide +kernel
def t174164 : CertTree := (.conflictDup 3 6 8 11)
theorem t174164_ok : checkTreeNode 12 85 13 [1,5,0,12,4,3,0,10,8,9,2] [] [] t174164 = true := by
  decide +kernel
def t174163 : CertTree := (.conflictDup 1 3 8 10)
theorem t174163_ok : checkTreeNode 12 85 13 [1,5,12,0,4,3,0,10,8,9,2] [] [] t174163 = true := by
  decide +kernel
def t174162 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t174162_ok : checkTreeNode 12 85 13 [1,5,0,0,4,3,0,10,8,9,2] [12] [] t174162 = true := by
  decide +kernel
def t174161 : CertTree := (.branch false t195201 [(3,t195202),(6,t195203)])
theorem t174161_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,0,12,8,9,2] [] [] t174161 = true := by
  dsimp only [t174161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195201_ok,t195202_ok,t195203_ok]
  decide +kernel
def t174160 : CertTree := (.conflictDup 4 7 8 11)
theorem t174160_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,12,0,8,9,2] [] [] t174160 = true := by
  decide +kernel
def t174159 : CertTree := (.conflictDup 3 6 8 11)
theorem t174159_ok : checkTreeNode 12 85 13 [1,5,10,12,4,3,0,0,8,9,2] [] [] t174159 = true := by
  decide +kernel
def t174158 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t174158_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,0,0,8,9,2] [12] [] t174158 = true := by
  decide +kernel
def t174157 : CertTree := (.conflictDup 6 8 8 11)
theorem t174157_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,12,9,8,11,2] [] [] t174157 = true := by
  decide +kernel
def t174156 : CertTree := (.conflictDup 3 6 8 10)
theorem t174156_ok : checkTreeNode 12 85 13 [1,5,10,12,4,3,0,9,8,11,2] [] [] t174156 = true := by
  decide +kernel
def t174155 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t174155_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,0,9,8,11,2] [12] [] t174155 = true := by
  decide +kernel
def t174154 : CertTree := (.conflictDup 5 7 9 11)
theorem t174154_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,11,9,8,12,2] [] [] t174154 = true := by
  decide +kernel
def t174153 : CertTree := (.conflictDup 0 4 6 9)
theorem t174153_ok : checkTreeNode 12 85 13 [1,5,10,12,4,3,11,9,8,0,2] [] [] t174153 = true := by
  decide +kernel
def t174152 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t174152_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,11,9,8,0,2] [12] [] t174152 = true := by
  decide +kernel
def t174151 : CertTree := (.advance 3 5 t195200)
theorem t174151_ok : checkTreeNode 12 85 13 [1,5,0,9,4,3,0,11,8,10,2] [] [] t174151 = true := by
  dsimp only [t174151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195200_ok]
  decide +kernel
def t174150 : CertTree := (.branch false t195197 [(3,t195198),(6,t195199)])
theorem t174150_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,0,11,8,10,2] [] [] t174150 = true := by
  dsimp only [t174150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195197_ok,t195198_ok,t195199_ok]
  decide +kernel
def t174149 : CertTree := (.conflictDup 4 7 8 10)
theorem t174149_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,12,10,8,11,2] [] [] t174149 = true := by
  decide +kernel
def t174148 : CertTree := (.conflictDup 2 4 8 11)
theorem t174148_ok : checkTreeNode 12 85 13 [1,5,9,12,4,3,0,10,8,11,2] [] [] t174148 = true := by
  decide +kernel
def t174147 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t174147_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,0,10,8,11,2] [12] [] t174147 = true := by
  decide +kernel
def t174146 : CertTree := (.conflictDup 1 3 9 11)
theorem t174146_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,10,11,8,12,2] [] [] t174146 = true := by
  decide +kernel
def t174145 : CertTree := (.conflictDup 3 6 7 9)
theorem t174145_ok : checkTreeNode 12 85 13 [1,5,9,12,4,3,10,11,8,0,2] [] [] t174145 = true := by
  decide +kernel
def t174144 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t174144_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,10,11,8,0,2] [12] [] t174144 = true := by
  decide +kernel
def t174143 : CertTree := (.conflictDup 4 7 8 10)
theorem t174143_ok : checkTreeNode 12 85 13 [1,5,0,0,4,3,12,8,10,9,2] [] [] t174143 = true := by
  decide +kernel
def t174142 : CertTree := (.conflictDup 3 6 8 10)
theorem t174142_ok : checkTreeNode 12 85 13 [1,5,0,12,4,3,0,8,10,9,2] [] [] t174142 = true := by
  decide +kernel
def t174141 : CertTree := (.conflictDup 0 3 7 9)
theorem t174141_ok : checkTreeNode 12 85 13 [1,5,12,0,4,3,0,8,10,9,2] [] [] t174141 = true := by
  decide +kernel
def t174140 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t174140_ok : checkTreeNode 12 85 13 [1,5,0,0,4,3,0,8,10,9,2] [12] [] t174140 = true := by
  decide +kernel
def t174139 : CertTree := (.conflictDup 5 8 8 10)
theorem t174139_ok : checkTreeNode 12 85 13 [1,5,0,0,4,3,10,8,12,9,2] [] [] t174139 = true := by
  decide +kernel
def t174138 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t174138_ok : checkTreeNode 12 85 13 [1,5,0,12,4,3,10,8,0,9,2] [] [] t174138 = true := by
  decide +kernel
def t174137 : CertTree := (.conflictDup 0 3 6 8)
theorem t174137_ok : checkTreeNode 12 85 13 [1,5,12,0,4,3,10,8,0,9,2] [] [] t174137 = true := by
  decide +kernel
def t174136 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t174136_ok : checkTreeNode 12 85 13 [1,5,0,0,4,3,10,8,0,9,2] [12] [] t174136 = true := by
  decide +kernel
def t174135 : CertTree := (.branch false t195194 [(3,t195195),(6,t195196)])
theorem t174135_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,0,8,12,9,2] [] [] t174135 = true := by
  dsimp only [t174135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195194_ok,t195195_ok,t195196_ok]
  decide +kernel
def t174134 : CertTree := (.conflictDup 1 3 5 7)
theorem t174134_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,12,8,0,9,2] [] [] t174134 = true := by
  decide +kernel
def t174133 : CertTree := (.conflictDup 0 3 3 5)
theorem t174133_ok : checkTreeNode 12 85 13 [1,5,10,12,4,3,0,8,0,9,2] [] [] t174133 = true := by
  decide +kernel
def t174132 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174132_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,0,8,0,9,2] [12] [] t174132 = true := by
  decide +kernel
def t174131 : CertTree := (.branch false t195191 [(2,t195192),(6,t195193)])
theorem t174131_ok : checkTreeNode 12 85 13 [1,5,0,11,4,3,0,8,9,10,2] [] [] t174131 = true := by
  dsimp only [t174131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195191_ok,t195192_ok,t195193_ok]
  decide +kernel
def t174130 : CertTree := (.conflictDup 6 8 8 10)
theorem t174130_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,12,8,9,11,2] [] [] t174130 = true := by
  decide +kernel
def t174129 : CertTree := (.conflictDup 2 4 8 11)
theorem t174129_ok : checkTreeNode 12 85 13 [1,5,10,12,4,3,0,8,9,11,2] [] [] t174129 = true := by
  decide +kernel
def t174128 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t174128_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,0,8,9,11,2] [12] [] t174128 = true := by
  decide +kernel
def t174127 : CertTree := (.conflictDup 5 7 9 11)
theorem t174127_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,11,8,9,12,2] [] [] t174127 = true := by
  decide +kernel
def t174126 : CertTree := (.conflictDup 0 4 6 9)
theorem t174126_ok : checkTreeNode 12 85 13 [1,5,10,12,4,3,11,8,9,0,2] [] [] t174126 = true := by
  decide +kernel
def t174125 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t174125_ok : checkTreeNode 12 85 13 [1,5,10,0,4,3,11,8,9,0,2] [12] [] t174125 = true := by
  decide +kernel
def t174124 : CertTree := (.branch false t195188 [(3,t195189),(6,t195190)])
theorem t174124_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,0,8,11,10,2] [] [] t174124 = true := by
  dsimp only [t174124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195188_ok,t195189_ok,t195190_ok]
  decide +kernel
def t174123 : CertTree := (.conflictDup 5 8 8 11)
theorem t174123_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,12,8,10,11,2] [] [] t174123 = true := by
  decide +kernel
def t174122 : CertTree := (.conflictDup 2 4 8 10)
theorem t174122_ok : checkTreeNode 12 85 13 [1,5,9,12,4,3,0,8,10,11,2] [] [] t174122 = true := by
  decide +kernel
def t174121 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t174121_ok : checkTreeNode 12 85 13 [1,5,9,0,4,3,0,8,10,11,2] [12] [] t174121 = true := by
  decide +kernel
def t174120 : CertTree := (.advance 1 3 t195187)
theorem t174120_ok : checkTreeNode 12 85 13 [1,5,8,0,4,3,0,11,9,10,2] [] [] t174120 = true := by
  dsimp only [t174120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195187_ok]
  decide +kernel
def t174119 : CertTree := (.advance 1 3 t195186)
theorem t174119_ok : checkTreeNode 12 85 13 [1,5,8,0,4,3,0,9,11,10,2] [] [] t174119 = true := by
  dsimp only [t174119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195186_ok]
  decide +kernel
def t140233 : CertTree := (.branch false t174194 [(2,t174195),(3,t174196),(6,t174197)])
theorem t140233_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,0,11,9,8,2] [] [] t140233 = true := by
  dsimp only [t140233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174194_ok,t174195_ok,t174196_ok,t174197_ok]
  decide +kernel
def t140232 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t140232_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,11,0,9,8,2] [] [] t140232 = true := by
  decide +kernel
def t140231 : CertTree := (.branch false t174190 [(2,t174191),(6,t174192),(7,t174193)])
theorem t140231_ok : checkTreeNode 12 85 12 [1,5,0,11,4,3,0,0,9,8,2] [] [] t140231 = true := by
  dsimp only [t140231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174190_ok,t174191_ok,t174192_ok,t174193_ok]
  decide +kernel
def t140230 : CertTree := (.conflictDup 0 3 8 10)
theorem t140230_ok : checkTreeNode 12 85 12 [1,5,11,0,4,3,0,0,9,8,2] [] [] t140230 = true := by
  decide +kernel
def t140229 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t140229_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,0,0,9,8,2] [11] [] t140229 = true := by
  decide +kernel
def t140228 : CertTree := (.branch false t174186 [(2,t174187),(3,t174188),(6,t174189)])
theorem t140228_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,0,9,11,8,2] [] [] t140228 = true := by
  dsimp only [t140228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174186_ok,t174187_ok,t174188_ok,t174189_ok]
  decide +kernel
def t140227 : CertTree := (.branch false t174182 [(2,t174183),(3,t174184),(8,t174185)])
theorem t140227_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,11,9,0,8,2] [] [] t140227 = true := by
  dsimp only [t140227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174182_ok,t174183_ok,t174184_ok,t174185_ok]
  decide +kernel
def t140226 : CertTree := (.branch false t174178 [(2,t174179),(6,t174180),(8,t174181)])
theorem t140226_ok : checkTreeNode 12 85 12 [1,5,0,11,4,3,0,9,0,8,2] [] [] t140226 = true := by
  dsimp only [t140226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174178_ok,t174179_ok,t174180_ok,t174181_ok]
  decide +kernel
def t140225 : CertTree := (.branch false t174174 [(3,t174175),(6,t174176),(8,t174177)])
theorem t140225_ok : checkTreeNode 12 85 12 [1,5,11,0,4,3,0,9,0,8,2] [] [] t140225 = true := by
  dsimp only [t140225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174174_ok,t174175_ok,t174176_ok,t174177_ok]
  decide +kernel
def t140224 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t140224_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,0,9,0,8,2] [11] [] t140224 = true := by
  decide +kernel
def t140223 : CertTree := (.branch false t174170 [(3,t174171),(6,t174172),(7,t174173)])
theorem t140223_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,0,0,11,8,2] [] [] t140223 = true := by
  dsimp only [t140223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174170_ok,t174171_ok,t174172_ok,t174173_ok]
  decide +kernel
def t140222 : CertTree := (.branch false t174166 [(3,t174167),(6,t174168),(8,t174169)])
theorem t140222_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,0,11,0,8,2] [] [] t140222 = true := by
  dsimp only [t140222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174166_ok,t174167_ok,t174168_ok,t174169_ok]
  decide +kernel
def t140221 : CertTree := (.conflictDup 1 3 5 7)
theorem t140221_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,11,0,0,8,2] [] [] t140221 = true := by
  decide +kernel
def t140220 : CertTree := (.conflictDup 0 3 3 5)
theorem t140220_ok : checkTreeNode 12 85 12 [1,5,9,11,4,3,0,0,0,8,2] [] [] t140220 = true := by
  decide +kernel
def t140219 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t140219_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,0,0,0,8,2] [11] [] t140219 = true := by
  decide +kernel
def t140218 : CertTree := (.branch false t174162 [(2,t174163),(3,t174164),(6,t174165)])
theorem t140218_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,0,10,8,9,2] [] [] t140218 = true := by
  dsimp only [t140218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174162_ok,t174163_ok,t174164_ok,t174165_ok]
  decide +kernel
def t140217 : CertTree := (.branch false t174158 [(3,t174159),(6,t174160),(7,t174161)])
theorem t140217_ok : checkTreeNode 12 85 12 [1,5,10,0,4,3,0,0,8,9,2] [] [] t140217 = true := by
  dsimp only [t140217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174158_ok,t174159_ok,t174160_ok,t174161_ok]
  decide +kernel
def t140216 : CertTree := (.conflictDup 6 8 8 11)
theorem t140216_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,11,9,8,10,2] [] [] t140216 = true := by
  decide +kernel
def t140215 : CertTree := (.conflictDup 3 6 8 10)
theorem t140215_ok : checkTreeNode 12 85 12 [1,5,0,11,4,3,0,9,8,10,2] [] [] t140215 = true := by
  decide +kernel
def t140214 : CertTree := (.conflictDup 0 3 7 9)
theorem t140214_ok : checkTreeNode 12 85 12 [1,5,11,0,4,3,0,9,8,10,2] [] [] t140214 = true := by
  decide +kernel
def t140213 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t140213_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,0,9,8,10,2] [11] [] t140213 = true := by
  decide +kernel
def t140212 : CertTree := (.branch false t174155 [(3,t174156),(6,t174157)])
theorem t140212_ok : checkTreeNode 12 85 12 [1,5,10,0,4,3,0,9,8,11,2] [] [] t140212 = true := by
  dsimp only [t140212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174155_ok,t174156_ok,t174157_ok]
  decide +kernel
def t140211 : CertTree := (.branch false t174152 [(3,t174153),(9,t174154)])
theorem t140211_ok : checkTreeNode 12 85 12 [1,5,10,0,4,3,11,9,8,0,2] [] [] t140211 = true := by
  dsimp only [t140211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174152_ok,t174153_ok,t174154_ok]
  decide +kernel
def t140210 : CertTree := (.conflictDup 1 3 3 5)
theorem t140210_ok : checkTreeNode 12 85 12 [1,5,10,11,4,3,0,9,8,0,2] [] [] t140210 = true := by
  decide +kernel
def t140209 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140209_ok : checkTreeNode 12 85 12 [1,5,10,0,4,3,0,9,8,0,2] [11] [] t140209 = true := by
  decide +kernel
def t140208 : CertTree := (.advance 9 11 t174151)
theorem t140208_ok : checkTreeNode 12 85 12 [1,5,0,9,4,3,0,11,8,10,2] [] [] t140208 = true := by
  dsimp only [t140208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174151_ok]
  decide +kernel
def t140207 : CertTree := (.conflictDup 4 7 8 10)
theorem t140207_ok : checkTreeNode 12 85 12 [1,5,0,9,4,3,11,0,8,10,2] [] [] t140207 = true := by
  decide +kernel
def t140206 : CertTree := (.conflictDup 2 4 8 11)
theorem t140206_ok : checkTreeNode 12 85 12 [1,5,11,9,4,3,0,0,8,10,2] [] [] t140206 = true := by
  decide +kernel
def t140205 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t140205_ok : checkTreeNode 12 85 12 [1,5,0,9,4,3,0,0,8,10,2] [11] [] t140205 = true := by
  decide +kernel
def t140204 : CertTree := (.advance 9 11 t174150)
theorem t140204_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,0,11,8,10,2] [] [] t140204 = true := by
  dsimp only [t140204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174150_ok]
  decide +kernel
def t140203 : CertTree := (.conflictDup 4 7 8 10)
theorem t140203_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,11,0,8,10,2] [] [] t140203 = true := by
  decide +kernel
def t140202 : CertTree := (.conflictDup 2 4 8 11)
theorem t140202_ok : checkTreeNode 12 85 12 [1,5,9,11,4,3,0,0,8,10,2] [] [] t140202 = true := by
  decide +kernel
def t140201 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t140201_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,0,0,8,10,2] [11] [] t140201 = true := by
  decide +kernel
def t140200 : CertTree := (.branch false t174147 [(3,t174148),(6,t174149)])
theorem t140200_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,0,10,8,11,2] [] [] t140200 = true := by
  dsimp only [t140200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174147_ok,t174148_ok,t174149_ok]
  decide +kernel
def t140199 : CertTree := (.conflictDup 4 7 7 9)
theorem t140199_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,11,10,8,0,2] [] [] t140199 = true := by
  decide +kernel
def t140198 : CertTree := (.conflictDup 3 6 7 9)
theorem t140198_ok : checkTreeNode 12 85 12 [1,5,9,11,4,3,0,10,8,0,2] [] [] t140198 = true := by
  decide +kernel
def t140197 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140197_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,0,10,8,0,2] [11] [] t140197 = true := by
  decide +kernel
def t140196 : CertTree := (.conflictDup 5 7 9 11)
theorem t140196_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,10,0,8,11,2] [] [] t140196 = true := by
  decide +kernel
def t140195 : CertTree := (.branch false t174144 [(3,t174145),(9,t174146)])
theorem t140195_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,10,11,8,0,2] [] [] t140195 = true := by
  dsimp only [t140195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174144_ok,t174145_ok,t174146_ok]
  decide +kernel
def t140194 : CertTree := (.conflictDup 0 3 3 5)
theorem t140194_ok : checkTreeNode 12 85 12 [1,5,9,11,4,3,10,0,8,0,2] [] [] t140194 = true := by
  decide +kernel
def t140193 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t140193_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,10,0,8,0,2] [11] [] t140193 = true := by
  decide +kernel
def t140192 : CertTree := (.branch false t174140 [(2,t174141),(3,t174142),(6,t174143)])
theorem t140192_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,0,8,10,9,2] [] [] t140192 = true := by
  dsimp only [t140192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174140_ok,t174141_ok,t174142_ok,t174143_ok]
  decide +kernel
def t140191 : CertTree := (.branch false t174136 [(2,t174137),(3,t174138),(8,t174139)])
theorem t140191_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,10,8,0,9,2] [] [] t140191 = true := by
  dsimp only [t140191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174136_ok,t174137_ok,t174138_ok,t174139_ok]
  decide +kernel
def t140190 : CertTree := (.branch false t174132 [(3,t174133),(6,t174134),(8,t174135)])
theorem t140190_ok : checkTreeNode 12 85 12 [1,5,10,0,4,3,0,8,0,9,2] [] [] t140190 = true := by
  dsimp only [t140190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174132_ok,t174133_ok,t174134_ok,t174135_ok]
  decide +kernel
def t140189 : CertTree := (.conflictDup 6 8 8 10)
theorem t140189_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,11,8,9,10,2] [] [] t140189 = true := by
  decide +kernel
def t140188 : CertTree := (.advance 9 11 t174131)
theorem t140188_ok : checkTreeNode 12 85 12 [1,5,0,11,4,3,0,8,9,10,2] [] [] t140188 = true := by
  dsimp only [t140188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174131_ok]
  decide +kernel
def t140187 : CertTree := (.conflictDup 0 3 7 9)
theorem t140187_ok : checkTreeNode 12 85 12 [1,5,11,0,4,3,0,8,9,10,2] [] [] t140187 = true := by
  decide +kernel
def t140186 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t140186_ok : checkTreeNode 12 85 12 [1,5,0,0,4,3,0,8,9,10,2] [11] [] t140186 = true := by
  decide +kernel
def t140185 : CertTree := (.branch false t174128 [(3,t174129),(6,t174130)])
theorem t140185_ok : checkTreeNode 12 85 12 [1,5,10,0,4,3,0,8,9,11,2] [] [] t140185 = true := by
  dsimp only [t140185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174128_ok,t174129_ok,t174130_ok]
  decide +kernel
def t140184 : CertTree := (.branch false t174125 [(3,t174126),(9,t174127)])
theorem t140184_ok : checkTreeNode 12 85 12 [1,5,10,0,4,3,11,8,9,0,2] [] [] t140184 = true := by
  dsimp only [t140184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174125_ok,t174126_ok,t174127_ok]
  decide +kernel
def t140183 : CertTree := (.conflictDup 1 3 3 5)
theorem t140183_ok : checkTreeNode 12 85 12 [1,5,10,11,4,3,0,8,9,0,2] [] [] t140183 = true := by
  decide +kernel
def t140182 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140182_ok : checkTreeNode 12 85 12 [1,5,10,0,4,3,0,8,9,0,2] [11] [] t140182 = true := by
  decide +kernel
def t140181 : CertTree := (.advance 9 11 t174124)
theorem t140181_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,0,8,11,10,2] [] [] t140181 = true := by
  dsimp only [t140181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174124_ok]
  decide +kernel
def t140180 : CertTree := (.conflictDup 1 3 5 7)
theorem t140180_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,11,8,0,10,2] [] [] t140180 = true := by
  decide +kernel
def t140179 : CertTree := (.conflictDup 0 3 3 5)
theorem t140179_ok : checkTreeNode 12 85 12 [1,5,9,11,4,3,0,8,0,10,2] [] [] t140179 = true := by
  decide +kernel
def t140178 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t140178_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,0,8,0,10,2] [11] [] t140178 = true := by
  decide +kernel
def t140177 : CertTree := (.branch false t174121 [(3,t174122),(6,t174123)])
theorem t140177_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,0,8,10,11,2] [] [] t140177 = true := by
  dsimp only [t140177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174121_ok,t174122_ok,t174123_ok]
  decide +kernel
def t140176 : CertTree := (.conflictDup 4 7 7 9)
theorem t140176_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,11,8,10,0,2] [] [] t140176 = true := by
  decide +kernel
def t140175 : CertTree := (.conflictDup 3 6 7 9)
theorem t140175_ok : checkTreeNode 12 85 12 [1,5,9,11,4,3,0,8,10,0,2] [] [] t140175 = true := by
  decide +kernel
def t140174 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140174_ok : checkTreeNode 12 85 12 [1,5,9,0,4,3,0,8,10,0,2] [11] [] t140174 = true := by
  decide +kernel
def t140173 : CertTree := (.advance 9 11 t174120)
theorem t140173_ok : checkTreeNode 12 85 12 [1,5,8,0,4,3,0,11,9,10,2] [] [] t140173 = true := by
  dsimp only [t140173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174120_ok]
  decide +kernel
def t140172 : CertTree := (.conflictDup 0 3 5 7)
theorem t140172_ok : checkTreeNode 12 85 12 [1,5,8,0,4,3,11,0,9,10,2] [] [] t140172 = true := by
  decide +kernel
def t140171 : CertTree := (.conflictDup 2 4 8 10)
theorem t140171_ok : checkTreeNode 12 85 12 [1,5,8,11,4,3,0,0,9,10,2] [] [] t140171 = true := by
  decide +kernel
def t140170 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t140170_ok : checkTreeNode 12 85 12 [1,5,8,0,4,3,0,0,9,10,2] [11] [] t140170 = true := by
  decide +kernel
def t140169 : CertTree := (.conflictDup 1 3 9 11)
theorem t140169_ok : checkTreeNode 12 85 12 [1,5,8,0,4,3,0,10,9,11,2] [] [] t140169 = true := by
  decide +kernel
def t140168 : CertTree := (.conflictDup 0 3 5 7)
theorem t140168_ok : checkTreeNode 12 85 12 [1,5,8,0,4,3,11,10,9,0,2] [] [] t140168 = true := by
  decide +kernel
def t140167 : CertTree := (.conflictDup 2 4 7 9)
theorem t140167_ok : checkTreeNode 12 85 12 [1,5,8,11,4,3,0,10,9,0,2] [] [] t140167 = true := by
  decide +kernel
def t140166 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140166_ok : checkTreeNode 12 85 12 [1,5,8,0,4,3,0,10,9,0,2] [11] [] t140166 = true := by
  decide +kernel
def t140165 : CertTree := (.advance 9 11 t174119)
theorem t140165_ok : checkTreeNode 12 85 12 [1,5,8,0,4,3,0,9,11,10,2] [] [] t140165 = true := by
  dsimp only [t140165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174119_ok]
  decide +kernel
def t140164 : CertTree := (.conflictDup 0 3 5 7)
theorem t140164_ok : checkTreeNode 12 85 12 [1,5,8,0,4,3,11,9,0,10,2] [] [] t140164 = true := by
  decide +kernel
def t140163 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t140163_ok : checkTreeNode 12 85 12 [1,5,8,11,4,3,0,9,0,10,2] [] [] t140163 = true := by
  decide +kernel
def t140162 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t140162_ok : checkTreeNode 12 85 12 [1,5,8,0,4,3,0,9,0,10,2] [11] [] t140162 = true := by
  decide +kernel
def t140161 : CertTree := (.conflictDup 1 3 9 11)
theorem t140161_ok : checkTreeNode 12 85 12 [1,5,8,0,4,3,0,9,10,11,2] [] [] t140161 = true := by
  decide +kernel
def t140160 : CertTree := (.conflictDup 0 3 5 7)
theorem t140160_ok : checkTreeNode 12 85 12 [1,5,8,0,4,3,11,9,10,0,2] [] [] t140160 = true := by
  decide +kernel
def t140159 : CertTree := (.conflictDup 2 4 7 9)
theorem t140159_ok : checkTreeNode 12 85 12 [1,5,8,11,4,3,0,9,10,0,2] [] [] t140159 = true := by
  decide +kernel
def t140158 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140158_ok : checkTreeNode 12 85 12 [1,5,8,0,4,3,0,9,10,0,2] [11] [] t140158 = true := by
  decide +kernel
def t101357 : CertTree := (.branch false t140229 [(2,t140230),(3,t140231),(6,t140232),(7,t140233)])
theorem t101357_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,0,0,9,8,2] [] [] t101357 = true := by
  dsimp only [t101357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140229_ok,t140230_ok,t140231_ok,t140232_ok,t140233_ok]
  decide +kernel
def t101356 : CertTree := (.branch false t140224 [(2,t140225),(3,t140226),(6,t140227),(8,t140228)])
theorem t101356_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,0,9,0,8,2] [] [] t101356 = true := by
  dsimp only [t101356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140224_ok,t140225_ok,t140226_ok,t140227_ok,t140228_ok]
  decide +kernel
def t101355 : CertTree := (.branch false t140219 [(3,t140220),(6,t140221),(7,t140222),(8,t140223)])
theorem t101355_ok : checkTreeNode 12 85 11 [1,5,9,0,4,3,0,0,0,8,2] [] [] t101355 = true := by
  dsimp only [t101355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140219_ok,t140220_ok,t140221_ok,t140222_ok,t140223_ok]
  decide +kernel
def t101354 : CertTree := (.advance 9 11 t140218)
theorem t101354_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,0,10,8,9,2] [] [] t101354 = true := by
  dsimp only [t101354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140218_ok]
  decide +kernel
def t101353 : CertTree := (.conflictDup 4 7 8 10)
theorem t101353_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,10,0,8,9,2] [] [] t101353 = true := by
  decide +kernel
def t101352 : CertTree := (.conflictDup 3 6 8 10)
theorem t101352_ok : checkTreeNode 12 85 11 [1,5,0,10,4,3,0,0,8,9,2] [] [] t101352 = true := by
  decide +kernel
def t101351 : CertTree := (.advance 9 11 t140217)
theorem t101351_ok : checkTreeNode 12 85 11 [1,5,10,0,4,3,0,0,8,9,2] [] [] t101351 = true := by
  dsimp only [t101351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140217_ok]
  decide +kernel
def t101350 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t101350_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,0,0,8,9,2] [10] [] t101350 = true := by
  decide +kernel
def t101349 : CertTree := (.branch false t140213 [(2,t140214),(3,t140215),(6,t140216)])
theorem t101349_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,0,9,8,10,2] [] [] t101349 = true := by
  dsimp only [t101349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140213_ok,t140214_ok,t140215_ok,t140216_ok]
  decide +kernel
def t101348 : CertTree := (.conflictDup 4 7 7 9)
theorem t101348_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,10,9,8,0,2] [] [] t101348 = true := by
  decide +kernel
def t101347 : CertTree := (.conflictDup 3 6 7 9)
theorem t101347_ok : checkTreeNode 12 85 11 [1,5,0,10,4,3,0,9,8,0,2] [] [] t101347 = true := by
  decide +kernel
def t101346 : CertTree := (.branch false t140209 [(3,t140210),(6,t140211),(9,t140212)])
theorem t101346_ok : checkTreeNode 12 85 11 [1,5,10,0,4,3,0,9,8,0,2] [] [] t101346 = true := by
  dsimp only [t101346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140209_ok,t140210_ok,t140211_ok,t140212_ok]
  decide +kernel
def t101345 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t101345_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,0,9,8,0,2] [10] [] t101345 = true := by
  decide +kernel
def t101344 : CertTree := (.conflictDup 5 7 9 11)
theorem t101344_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,9,0,8,10,2] [] [] t101344 = true := by
  decide +kernel
def t101343 : CertTree := (.dual 20 [(1,p 0x2e5a922d4816a38f34518828c2),(3,p 0xb96a48d1c318818c2)] [])
theorem t101343_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,9,10,8,0,2] [] [] t101343 = true := by
  decide +kernel
def t101342 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t101342_ok : checkTreeNode 12 85 11 [1,5,0,10,4,3,9,0,8,0,2] [] [] t101342 = true := by
  decide +kernel
def t101341 : CertTree := (.conflictDup 0 3 4 7)
theorem t101341_ok : checkTreeNode 12 85 11 [1,5,10,0,4,3,9,0,8,0,2] [] [] t101341 = true := by
  decide +kernel
def t101340 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t101340_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,9,0,8,0,2] [10] [] t101340 = true := by
  decide +kernel
def t101339 : CertTree := (.branch false t140205 [(2,t140206),(6,t140207),(7,t140208)])
theorem t101339_ok : checkTreeNode 12 85 11 [1,5,0,9,4,3,0,0,8,10,2] [] [] t101339 = true := by
  dsimp only [t101339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140205_ok,t140206_ok,t140207_ok,t140208_ok]
  decide +kernel
def t101338 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t101338_ok : checkTreeNode 12 85 11 [1,5,0,9,4,3,0,10,8,0,2] [] [] t101338 = true := by
  decide +kernel
def t101337 : CertTree := (.conflictDup 3 5 5 7)
theorem t101337_ok : checkTreeNode 12 85 11 [1,5,0,9,4,3,10,0,8,0,2] [] [] t101337 = true := by
  decide +kernel
def t101336 : CertTree := (.conflictDup 0 3 3 6)
theorem t101336_ok : checkTreeNode 12 85 11 [1,5,10,9,4,3,0,0,8,0,2] [] [] t101336 = true := by
  decide +kernel
def t101335 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t101335_ok : checkTreeNode 12 85 11 [1,5,0,9,4,3,0,0,8,0,2] [10] [] t101335 = true := by
  decide +kernel
def t101334 : CertTree := (.branch false t140201 [(3,t140202),(6,t140203),(7,t140204)])
theorem t101334_ok : checkTreeNode 12 85 11 [1,5,9,0,4,3,0,0,8,10,2] [] [] t101334 = true := by
  dsimp only [t101334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140201_ok,t140202_ok,t140203_ok,t140204_ok]
  decide +kernel
def t101333 : CertTree := (.branch false t140197 [(3,t140198),(6,t140199),(9,t140200)])
theorem t101333_ok : checkTreeNode 12 85 11 [1,5,9,0,4,3,0,10,8,0,2] [] [] t101333 = true := by
  dsimp only [t101333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140197_ok,t140198_ok,t140199_ok,t140200_ok]
  decide +kernel
def t101332 : CertTree := (.branch false t140193 [(3,t140194),(7,t140195),(9,t140196)])
theorem t101332_ok : checkTreeNode 12 85 11 [1,5,9,0,4,3,10,0,8,0,2] [] [] t101332 = true := by
  dsimp only [t101332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140193_ok,t140194_ok,t140195_ok,t140196_ok]
  decide +kernel
def t101331 : CertTree := (.conflictDup 1 3 3 5)
theorem t101331_ok : checkTreeNode 12 85 11 [1,5,9,10,4,3,0,0,8,0,2] [] [] t101331 = true := by
  decide +kernel
def t101330 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t101330_ok : checkTreeNode 12 85 11 [1,5,9,0,4,3,0,0,8,0,2] [10] [] t101330 = true := by
  decide +kernel
def t101329 : CertTree := (.advance 9 11 t140192)
theorem t101329_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,0,8,10,9,2] [] [] t101329 = true := by
  dsimp only [t101329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140192_ok]
  decide +kernel
def t101328 : CertTree := (.advance 9 11 t140191)
theorem t101328_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,10,8,0,9,2] [] [] t101328 = true := by
  dsimp only [t101328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140191_ok]
  decide +kernel
def t101327 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a92730939441c834618830c2),(1667,p 0x4a52)] [])
theorem t101327_ok : checkTreeNode 12 85 11 [1,5,0,10,4,3,0,8,0,9,2] [] [] t101327 = true := by
  decide +kernel
def t101326 : CertTree := (.advance 9 11 t140190)
theorem t101326_ok : checkTreeNode 12 85 11 [1,5,10,0,4,3,0,8,0,9,2] [] [] t101326 = true := by
  dsimp only [t101326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140190_ok]
  decide +kernel
def t101325 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t101325_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,0,8,0,9,2] [10] [] t101325 = true := by
  decide +kernel
def t101324 : CertTree := (.branch false t140186 [(2,t140187),(3,t140188),(6,t140189)])
theorem t101324_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,0,8,9,10,2] [] [] t101324 = true := by
  dsimp only [t101324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140186_ok,t140187_ok,t140188_ok,t140189_ok]
  decide +kernel
def t101323 : CertTree := (.conflictDup 4 7 7 9)
theorem t101323_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,10,8,9,0,2] [] [] t101323 = true := by
  decide +kernel
def t101322 : CertTree := (.conflictDup 3 6 7 9)
theorem t101322_ok : checkTreeNode 12 85 11 [1,5,0,10,4,3,0,8,9,0,2] [] [] t101322 = true := by
  decide +kernel
def t101321 : CertTree := (.branch false t140182 [(3,t140183),(6,t140184),(9,t140185)])
theorem t101321_ok : checkTreeNode 12 85 11 [1,5,10,0,4,3,0,8,9,0,2] [] [] t101321 = true := by
  dsimp only [t101321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140182_ok,t140183_ok,t140184_ok,t140185_ok]
  decide +kernel
def t101320 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t101320_ok : checkTreeNode 12 85 11 [1,5,0,0,4,3,0,8,9,0,2] [10] [] t101320 = true := by
  decide +kernel
def t101319 : CertTree := (.branch false t140178 [(3,t140179),(6,t140180),(8,t140181)])
theorem t101319_ok : checkTreeNode 12 85 11 [1,5,9,0,4,3,0,8,0,10,2] [] [] t101319 = true := by
  dsimp only [t101319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140178_ok,t140179_ok,t140180_ok,t140181_ok]
  decide +kernel
def t101318 : CertTree := (.branch false t140174 [(3,t140175),(6,t140176),(9,t140177)])
theorem t101318_ok : checkTreeNode 12 85 11 [1,5,9,0,4,3,0,8,10,0,2] [] [] t101318 = true := by
  dsimp only [t101318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140174_ok,t140175_ok,t140176_ok,t140177_ok]
  decide +kernel
def t101317 : CertTree := (.dual 10002 [(345,p 0xbae5a50292712930949488e41862083102),(1034,p 0x174c94a02908),(1724,p 0x174c94a02108),(1035,p 0x5c94a42108)] [])
theorem t101317_ok : checkTreeNode 12 85 11 [1,5,9,0,4,3,10,8,0,0,2] [] [] t101317 = true := by
  decide +kernel
def t101316 : CertTree := (.conflictDup 1 3 3 5)
theorem t101316_ok : checkTreeNode 12 85 11 [1,5,9,10,4,3,0,8,0,0,2] [] [] t101316 = true := by
  decide +kernel
def t101315 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t101315_ok : checkTreeNode 12 85 11 [1,5,9,0,4,3,0,8,0,0,2] [10] [] t101315 = true := by
  decide +kernel
def t101314 : CertTree := (.branch false t140170 [(3,t140171),(6,t140172),(7,t140173)])
theorem t101314_ok : checkTreeNode 12 85 11 [1,5,8,0,4,3,0,0,9,10,2] [] [] t101314 = true := by
  dsimp only [t101314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140170_ok,t140171_ok,t140172_ok,t140173_ok]
  decide +kernel
def t101313 : CertTree := (.branch false t140166 [(3,t140167),(6,t140168),(9,t140169)])
theorem t101313_ok : checkTreeNode 12 85 11 [1,5,8,0,4,3,0,10,9,0,2] [] [] t101313 = true := by
  dsimp only [t101313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140166_ok,t140167_ok,t140168_ok,t140169_ok]
  decide +kernel
def t101312 : CertTree := (.conflictDup 1 3 5 7)
theorem t101312_ok : checkTreeNode 12 85 11 [1,5,8,0,4,3,10,0,9,0,2] [] [] t101312 = true := by
  decide +kernel
def t101311 : CertTree := (.conflictDup 0 3 3 5)
theorem t101311_ok : checkTreeNode 12 85 11 [1,5,8,10,4,3,0,0,9,0,2] [] [] t101311 = true := by
  decide +kernel
def t101310 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t101310_ok : checkTreeNode 12 85 11 [1,5,8,0,4,3,0,0,9,0,2] [10] [] t101310 = true := by
  decide +kernel
def t101309 : CertTree := (.branch false t140162 [(3,t140163),(6,t140164),(8,t140165)])
theorem t101309_ok : checkTreeNode 12 85 11 [1,5,8,0,4,3,0,9,0,10,2] [] [] t101309 = true := by
  dsimp only [t101309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140162_ok,t140163_ok,t140164_ok,t140165_ok]
  decide +kernel
def t101308 : CertTree := (.branch false t140158 [(3,t140159),(6,t140160),(9,t140161)])
theorem t101308_ok : checkTreeNode 12 85 11 [1,5,8,0,4,3,0,9,10,0,2] [] [] t101308 = true := by
  dsimp only [t101308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140158_ok,t140159_ok,t140160_ok,t140161_ok]
  decide +kernel
def t101307 : CertTree := (.conflictDup 1 3 5 7)
theorem t101307_ok : checkTreeNode 12 85 11 [1,5,8,0,4,3,10,9,0,0,2] [] [] t101307 = true := by
  decide +kernel
def t101306 : CertTree := (.conflictDup 0 3 3 5)
theorem t101306_ok : checkTreeNode 12 85 11 [1,5,8,10,4,3,0,9,0,0,2] [] [] t101306 = true := by
  decide +kernel
def t101305 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t101305_ok : checkTreeNode 12 85 11 [1,5,8,0,4,3,0,9,0,0,2] [10] [] t101305 = true := by
  decide +kernel
def t63378 : CertTree := (.advance 9 11 t101357)
theorem t63378_ok : checkTreeNode 12 85 10 [1,5,0,0,4,3,0,0,9,8,2] [] [] t63378 = true := by
  dsimp only [t63378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101357_ok]
  decide +kernel
def t63377 : CertTree := (.advance 9 11 t101356)
theorem t63377_ok : checkTreeNode 12 85 10 [1,5,0,0,4,3,0,9,0,8,2] [] [] t63377 = true := by
  dsimp only [t63377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101356_ok]
  decide +kernel
def t63376 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t63376_ok : checkTreeNode 12 85 10 [1,5,0,0,4,3,9,0,0,8,2] [] [] t63376 = true := by
  decide +kernel
def t63375 : CertTree := (.dual 9998 [(833,p 0xbae990730839439c834618830c2),(3334,p 0x9a239ce),(833,p 0x4a52)] [])
theorem t63375_ok : checkTreeNode 12 85 10 [1,5,0,9,4,3,0,0,0,8,2] [] [] t63375 = true := by
  decide +kernel
def t63374 : CertTree := (.advance 9 11 t101355)
theorem t63374_ok : checkTreeNode 12 85 10 [1,5,9,0,4,3,0,0,0,8,2] [] [] t63374 = true := by
  dsimp only [t63374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101355_ok]
  decide +kernel
def t63373 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t63373_ok : checkTreeNode 12 85 10 [1,5,0,0,4,3,0,0,0,8,2] [9] [] t63373 = true := by
  decide +kernel
def t63372 : CertTree := (.branch false t101350 [(2,t101351),(3,t101352),(6,t101353),(7,t101354)])
theorem t63372_ok : checkTreeNode 12 85 10 [1,5,0,0,4,3,0,0,8,9,2] [] [] t63372 = true := by
  dsimp only [t63372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101350_ok,t101351_ok,t101352_ok,t101353_ok,t101354_ok]
  decide +kernel
def t63371 : CertTree := (.branch false t101345 [(2,t101346),(3,t101347),(6,t101348),(9,t101349)])
theorem t63371_ok : checkTreeNode 12 85 10 [1,5,0,0,4,3,0,9,8,0,2] [] [] t63371 = true := by
  dsimp only [t63371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101345_ok,t101346_ok,t101347_ok,t101348_ok,t101349_ok]
  decide +kernel
def t63370 : CertTree := (.branch false t101340 [(2,t101341),(3,t101342),(7,t101343),(9,t101344)])
theorem t63370_ok : checkTreeNode 12 85 10 [1,5,0,0,4,3,9,0,8,0,2] [] [] t63370 = true := by
  dsimp only [t63370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101340_ok,t101341_ok,t101342_ok,t101343_ok,t101344_ok]
  decide +kernel
def t63369 : CertTree := (.branch false t101335 [(2,t101336),(6,t101337),(7,t101338),(9,t101339)])
theorem t63369_ok : checkTreeNode 12 85 10 [1,5,0,9,4,3,0,0,8,0,2] [] [] t63369 = true := by
  dsimp only [t63369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101335_ok,t101336_ok,t101337_ok,t101338_ok,t101339_ok]
  decide +kernel
def t63368 : CertTree := (.branch false t101330 [(3,t101331),(6,t101332),(7,t101333),(9,t101334)])
theorem t63368_ok : checkTreeNode 12 85 10 [1,5,9,0,4,3,0,0,8,0,2] [] [] t63368 = true := by
  dsimp only [t63368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101330_ok,t101331_ok,t101332_ok,t101333_ok,t101334_ok]
  decide +kernel
def t63367 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t63367_ok : checkTreeNode 12 85 10 [1,5,0,0,4,3,0,0,8,0,2] [9] [] t63367 = true := by
  decide +kernel
def t63366 : CertTree := (.branch false t101325 [(2,t101326),(3,t101327),(6,t101328),(8,t101329)])
theorem t63366_ok : checkTreeNode 12 85 10 [1,5,0,0,4,3,0,8,0,9,2] [] [] t63366 = true := by
  dsimp only [t63366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101325_ok,t101326_ok,t101327_ok,t101328_ok,t101329_ok]
  decide +kernel
def t63365 : CertTree := (.branch false t101320 [(2,t101321),(3,t101322),(6,t101323),(9,t101324)])
theorem t63365_ok : checkTreeNode 12 85 10 [1,5,0,0,4,3,0,8,9,0,2] [] [] t63365 = true := by
  dsimp only [t63365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101320_ok,t101321_ok,t101322_ok,t101323_ok,t101324_ok]
  decide +kernel
def t63364 : CertTree := (.dual 40 [(1,p 0x175cb4a0524e25261292913c618830c2),(7,p 0x2eb92940d1c318818c2),(2,p 0xb92948b1c318818c2)] [])
theorem t63364_ok : checkTreeNode 12 85 10 [1,5,0,0,4,3,9,8,0,0,2] [] [] t63364 = true := by
  decide +kernel
def t63363 : CertTree := (.dual 9999 [(667,p 0x175cb4a0b92730939441c834618830c2),(166,p 0x175cb4a0990730839439c834618830c2)] [])
theorem t63363_ok : checkTreeNode 12 85 10 [1,5,0,9,4,3,0,8,0,0,2] [] [] t63363 = true := by
  decide +kernel
def t63362 : CertTree := (.branch false t101315 [(3,t101316),(6,t101317),(8,t101318),(9,t101319)])
theorem t63362_ok : checkTreeNode 12 85 10 [1,5,9,0,4,3,0,8,0,0,2] [] [] t63362 = true := by
  dsimp only [t63362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101315_ok,t101316_ok,t101317_ok,t101318_ok,t101319_ok]
  decide +kernel
def t63361 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t63361_ok : checkTreeNode 12 85 10 [1,5,0,0,4,3,0,8,0,0,2] [9] [] t63361 = true := by
  decide +kernel
def t63360 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t63360_ok : checkTreeNode 12 85 10 [1,5,8,0,4,3,0,0,0,9,2] [] [] t63360 = true := by
  decide +kernel
def t63359 : CertTree := (.branch false t101310 [(3,t101311),(6,t101312),(7,t101313),(9,t101314)])
theorem t63359_ok : checkTreeNode 12 85 10 [1,5,8,0,4,3,0,0,9,0,2] [] [] t63359 = true := by
  dsimp only [t63359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101310_ok,t101311_ok,t101312_ok,t101313_ok,t101314_ok]
  decide +kernel
def t63358 : CertTree := (.branch false t101305 [(3,t101306),(6,t101307),(8,t101308),(9,t101309)])
theorem t63358_ok : checkTreeNode 12 85 10 [1,5,8,0,4,3,0,9,0,0,2] [] [] t63358 = true := by
  dsimp only [t63358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101305_ok,t101306_ok,t101307_ok,t101308_ok,t101309_ok]
  decide +kernel
def t63357 : CertTree := (.dual 10003 [(435,p 0x175d72d0716830a41488e41872083902),(2608,p 0x174c84202108)] [])
theorem t63357_ok : checkTreeNode 12 85 10 [1,5,8,0,4,3,9,0,0,0,2] [] [] t63357 = true := by
  decide +kernel
def t63356 : CertTree := (.conflictDup 1 3 3 5)
theorem t63356_ok : checkTreeNode 12 85 10 [1,5,8,9,4,3,0,0,0,0,2] [] [] t63356 = true := by
  decide +kernel
def t63355 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839478c41852082902),(1,p 0x2ebae990730739468a41842082102),(2,p 0x2ebae890730739468841842082102),(3,p 0x175d14473982908),(1,p 0x5a9444739c2108)] [])
theorem t63355_ok : checkTreeNode 12 85 10 [1,5,8,0,4,3,0,0,0,0,2] [9] [] t63355 = true := by
  decide +kernel
def t33817 : CertTree := (.branch false t63373 [(2,t63374),(3,t63375),(6,t63376),(7,t63377),(8,t63378)])
theorem t33817_ok : checkTreeNode 12 85 9 [1,5,0,0,4,3,0,0,0,8,2] [] [] t33817 = true := by
  dsimp only [t33817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63373_ok,t63374_ok,t63375_ok,t63376_ok,t63377_ok,t63378_ok]
  decide +kernel
def t33816 : CertTree := (.branch false t63367 [(2,t63368),(3,t63369),(6,t63370),(7,t63371),(9,t63372)])
theorem t33816_ok : checkTreeNode 12 85 9 [1,5,0,0,4,3,0,0,8,0,2] [] [] t33816 = true := by
  dsimp only [t33816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63367_ok,t63368_ok,t63369_ok,t63370_ok,t63371_ok,t63372_ok]
  decide +kernel
def t33815 : CertTree := (.branch false t63361 [(2,t63362),(3,t63363),(6,t63364),(8,t63365),(9,t63366)])
theorem t33815_ok : checkTreeNode 12 85 9 [1,5,0,0,4,3,0,8,0,0,2] [] [] t33815 = true := by
  dsimp only [t33815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63361_ok,t63362_ok,t63363_ok,t63364_ok,t63365_ok,t63366_ok]
  decide +kernel
def t33814 : CertTree := (.dual 10003 [(278,p 0x2ebae5a0e2d061682913c718838c2),(972,p 0x175d3210710830d1c318818c2),(417,p 0xbae890838d1c318818c2),(555,p 0x2e990840b1c318818c2)] [])
theorem t33814_ok : checkTreeNode 12 85 9 [1,5,0,0,4,3,8,0,0,0,2] [] [] t33814 = true := by
  decide +kernel
def t33813 : CertTree := (.dual 10003 [(270,p 0x2ebaea92730939441c834618830c2),(451,p 0x2ebae992730839439c834618830c2),(1351,p 0x174d13c739818c6),(1351,p 0xba64210)] [])
theorem t33813_ok : checkTreeNode 12 85 9 [1,5,0,8,4,3,0,0,0,0,2] [] [] t33813 = true := by
  decide +kernel
def t33812 : CertTree := (.branch false t63355 [(3,t63356),(6,t63357),(7,t63358),(8,t63359),(9,t63360)])
theorem t33812_ok : checkTreeNode 12 85 9 [1,5,8,0,4,3,0,0,0,0,2] [] [] t33812 = true := by
  dsimp only [t33812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63355_ok,t63356_ok,t63357_ok,t63358_ok,t63359_ok,t63360_ok]
  decide +kernel
def t33811 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t33811_ok : checkTreeNode 12 85 9 [1,5,0,0,4,3,0,0,0,0,2] [8] [] t33811 = true := by
  decide +kernel
def t17040 : CertTree := (.branch false t33811 [(2,t33812),(3,t33813),(6,t33814),(7,t33815),(8,t33816),(9,t33817)])
theorem t17040_ok : checkTreeNode 12 85 8 [1,5,0,0,4,3,0,0,0,0,2] [] [] t17040 = true := by
  dsimp only [t17040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33811_ok,t33812_ok,t33813_ok,t33814_ok,t33815_ok,t33816_ok,t33817_ok]
  decide +kernel
def t7906 : CertTree := (.advance 4 6 t17040)
theorem t7906_ok : checkTreeNode 12 85 7 [1,5,0,0,4,3,0,0,0,0,2] [] [] t7906 = true := by
  dsimp only [t7906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17040_ok]
  decide +kernel
def t3028 : CertTree := (.advance 0 2 t7906)
theorem t3028_ok : checkTreeNode 12 85 6 [1,5,0,0,4,3,0,0,0,0,2] [] [] t3028 = true := by
  dsimp only [t3028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7906_ok]
  decide +kernel
end Pure12L85
