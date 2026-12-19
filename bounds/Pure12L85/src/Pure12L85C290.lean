import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205080 : CertTree := (.conflictDup 4 6 7 9)
theorem t205080_ok : checkTreeNode 12 85 15 [1,8,0,3,14,5,10,12,7,4,2] [] [] t205080 = true := by
  decide +kernel
def t205079 : CertTree := (.conflictDup 1 4 7 11)
theorem t205079_ok : checkTreeNode 12 85 15 [1,8,14,3,0,5,10,12,7,4,2] [] [] t205079 = true := by
  decide +kernel
def t205078 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205078_ok : checkTreeNode 12 85 15 [1,8,0,3,0,5,10,12,7,4,2] [14] [] t205078 = true := by
  decide +kernel
def t205077 : CertTree := (.conflictDup 4 7 7 10)
theorem t205077_ok : checkTreeNode 12 85 15 [1,9,0,3,8,5,12,7,14,4,2] [] [] t205077 = true := by
  decide +kernel
def t205076 : CertTree := (.conflictDup 0 3 5 8)
theorem t205076_ok : checkTreeNode 12 85 15 [1,9,14,3,8,5,12,7,0,4,2] [] [] t205076 = true := by
  decide +kernel
def t205075 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205075_ok : checkTreeNode 12 85 15 [1,9,0,3,8,5,12,7,0,4,2] [14] [] t205075 = true := by
  decide +kernel
def t205074 : CertTree := (.conflictDup 1 4 6 8)
theorem t205074_ok : checkTreeNode 12 85 15 [1,8,10,3,0,5,7,14,11,4,2] [] [] t205074 = true := by
  decide +kernel
def t205073 : CertTree := (.conflictDup 3 5 8 11)
theorem t205073_ok : checkTreeNode 12 85 15 [1,8,10,3,14,5,7,0,11,4,2] [] [] t205073 = true := by
  decide +kernel
def t205072 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205072_ok : checkTreeNode 12 85 15 [1,8,10,3,0,5,7,0,11,4,2] [14] [] t205072 = true := by
  decide +kernel
def t205071 : CertTree := (.conflictDup 5 7 8 11)
theorem t205071_ok : checkTreeNode 12 85 15 [1,8,0,3,7,5,14,11,13,4,2] [] [] t205071 = true := by
  decide +kernel
def t205070 : CertTree := (.conflictDup 2 4 8 10)
theorem t205070_ok : checkTreeNode 12 85 15 [1,8,14,3,7,5,0,11,13,4,2] [] [] t205070 = true := by
  decide +kernel
def t205069 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205069_ok : checkTreeNode 12 85 15 [1,8,0,3,7,5,0,11,13,4,2] [14] [] t205069 = true := by
  decide +kernel
def t205068 : CertTree := (.conflictDup 5 7 8 10)
theorem t205068_ok : checkTreeNode 12 85 15 [1,8,0,3,7,5,13,11,14,4,2] [] [] t205068 = true := by
  decide +kernel
def t205067 : CertTree := (.conflictDup 2 5 6 8)
theorem t205067_ok : checkTreeNode 12 85 15 [1,8,14,3,7,5,13,11,0,4,2] [] [] t205067 = true := by
  decide +kernel
def t205066 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205066_ok : checkTreeNode 12 85 15 [1,8,0,3,7,5,13,11,0,4,2] [14] [] t205066 = true := by
  decide +kernel
def t194158 : CertTree := (.branch false t205078 [(2,t205079),(4,t205080)])
theorem t194158_ok : checkTreeNode 12 85 14 [1,8,0,3,0,5,10,12,7,4,2] [] [] t194158 = true := by
  dsimp only [t194158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205078_ok,t205079_ok,t205080_ok]
  decide +kernel
def t194157 : CertTree := (.branch false t205075 [(2,t205076),(8,t205077)])
theorem t194157_ok : checkTreeNode 12 85 14 [1,9,0,3,8,5,12,7,0,4,2] [] [] t194157 = true := by
  dsimp only [t194157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205075_ok,t205076_ok,t205077_ok]
  decide +kernel
def t194156 : CertTree := (.conflictDup 1 3 8 10)
theorem t194156_ok : checkTreeNode 12 85 14 [1,9,8,3,0,5,7,0,13,4,2] [] [] t194156 = true := by
  decide +kernel
def t194155 : CertTree := (.conflictDup 1 4 6 8)
theorem t194155_ok : checkTreeNode 12 85 14 [1,9,8,3,0,5,7,13,0,4,2] [] [] t194155 = true := by
  decide +kernel
def t194154 : CertTree := (.conflictDup 0 3 4 6)
theorem t194154_ok : checkTreeNode 12 85 14 [1,9,8,3,13,5,7,0,0,4,2] [] [] t194154 = true := by
  decide +kernel
def t194153 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t194153_ok : checkTreeNode 12 85 14 [1,9,8,3,0,5,7,0,0,4,2] [13] [] t194153 = true := by
  decide +kernel
def t194152 : CertTree := (.conflictDup 3 5 8 11)
theorem t194152_ok : checkTreeNode 12 85 14 [1,8,0,3,13,5,7,11,10,4,2] [] [] t194152 = true := by
  decide +kernel
def t194151 : CertTree := (.conflictDup 2 4 8 11)
theorem t194151_ok : checkTreeNode 12 85 14 [1,8,13,3,0,5,7,11,10,4,2] [] [] t194151 = true := by
  decide +kernel
def t194150 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194150_ok : checkTreeNode 12 85 14 [1,8,0,3,0,5,7,11,10,4,2] [13] [] t194150 = true := by
  decide +kernel
def t194149 : CertTree := (.conflictDup 3 6 8 11)
theorem t194149_ok : checkTreeNode 12 85 14 [1,8,0,3,11,5,7,10,13,4,2] [] [] t194149 = true := by
  decide +kernel
def t194148 : CertTree := (.conflictDup 0 3 5 8)
theorem t194148_ok : checkTreeNode 12 85 14 [1,8,13,3,11,5,7,10,0,4,2] [] [] t194148 = true := by
  decide +kernel
def t194147 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194147_ok : checkTreeNode 12 85 14 [1,8,0,3,11,5,7,10,0,4,2] [13] [] t194147 = true := by
  decide +kernel
def t194146 : CertTree := (.branch false t205072 [(4,t205073),(7,t205074)])
theorem t194146_ok : checkTreeNode 12 85 14 [1,8,10,3,0,5,7,0,11,4,2] [] [] t194146 = true := by
  dsimp only [t194146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205072_ok,t205073_ok,t205074_ok]
  decide +kernel
def t194145 : CertTree := (.branch false t205069 [(2,t205070),(6,t205071)])
theorem t194145_ok : checkTreeNode 12 85 14 [1,8,0,3,7,5,0,11,13,4,2] [] [] t194145 = true := by
  dsimp only [t194145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205069_ok,t205070_ok,t205071_ok]
  decide +kernel
def t194144 : CertTree := (.branch false t205066 [(2,t205067),(8,t205068)])
theorem t194144_ok : checkTreeNode 12 85 14 [1,8,0,3,7,5,13,11,0,4,2] [] [] t194144 = true := by
  dsimp only [t194144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205066_ok,t205067_ok,t205068_ok]
  decide +kernel
def t194143 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t194143_ok : checkTreeNode 12 85 14 [1,8,13,3,7,5,0,11,0,4,2] [] [] t194143 = true := by
  decide +kernel
def t194142 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194142_ok : checkTreeNode 12 85 14 [1,8,0,3,7,5,0,11,0,4,2] [13] [] t194142 = true := by
  decide +kernel
def t194141 : CertTree := (.conflictDup 3 6 8 10)
theorem t194141_ok : checkTreeNode 12 85 14 [1,7,0,3,9,5,11,10,13,4,2] [] [] t194141 = true := by
  decide +kernel
def t194140 : CertTree := (.conflictDup 0 3 6 8)
theorem t194140_ok : checkTreeNode 12 85 14 [1,7,13,3,9,5,11,10,0,4,2] [] [] t194140 = true := by
  decide +kernel
def t194139 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194139_ok : checkTreeNode 12 85 14 [1,7,0,3,9,5,11,10,0,4,2] [13] [] t194139 = true := by
  decide +kernel
def t194138 : CertTree := (.conflictDup 3 6 8 10)
theorem t194138_ok : checkTreeNode 12 85 14 [1,7,0,3,9,5,10,11,13,4,2] [] [] t194138 = true := by
  decide +kernel
def t194137 : CertTree := (.conflictDup 0 3 6 8)
theorem t194137_ok : checkTreeNode 12 85 14 [1,7,13,3,9,5,10,11,0,4,2] [] [] t194137 = true := by
  decide +kernel
def t194136 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194136_ok : checkTreeNode 12 85 14 [1,7,0,3,9,5,10,11,0,4,2] [13] [] t194136 = true := by
  decide +kernel
def t172497 : CertTree := (.conflictDup 5 7 7 9)
theorem t172497_ok : checkTreeNode 12 85 13 [1,8,0,3,0,5,12,10,7,4,2] [] [] t172497 = true := by
  decide +kernel
def t172496 : CertTree := (.conflictDup 4 6 7 9)
theorem t172496_ok : checkTreeNode 12 85 13 [1,8,0,3,12,5,0,10,7,4,2] [] [] t172496 = true := by
  decide +kernel
def t172495 : CertTree := (.conflictDup 1 4 7 11)
theorem t172495_ok : checkTreeNode 12 85 13 [1,8,12,3,0,5,0,10,7,4,2] [] [] t172495 = true := by
  decide +kernel
def t172494 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t172494_ok : checkTreeNode 12 85 13 [1,8,0,3,0,5,0,10,7,4,2] [12] [] t172494 = true := by
  decide +kernel
def t172493 : CertTree := (.advance 8 11 t194158)
theorem t172493_ok : checkTreeNode 12 85 13 [1,8,0,3,0,5,10,12,7,4,2] [] [] t172493 = true := by
  dsimp only [t172493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194158_ok]
  decide +kernel
def t172492 : CertTree := (.conflictDup 3 5 5 7)
theorem t172492_ok : checkTreeNode 12 85 13 [1,8,0,3,12,5,10,0,7,4,2] [] [] t172492 = true := by
  decide +kernel
def t172491 : CertTree := (.conflictDup 2 4 5 7)
theorem t172491_ok : checkTreeNode 12 85 13 [1,8,12,3,0,5,10,0,7,4,2] [] [] t172491 = true := by
  decide +kernel
def t172490 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172490_ok : checkTreeNode 12 85 13 [1,8,0,3,0,5,10,0,7,4,2] [12] [] t172490 = true := by
  decide +kernel
def t172489 : CertTree := (.conflictDup 4 6 8 10)
theorem t172489_ok : checkTreeNode 12 85 13 [1,9,0,3,11,5,8,7,12,4,2] [] [] t172489 = true := by
  decide +kernel
def t172488 : CertTree := (.conflictDup 2 4 6 8)
theorem t172488_ok : checkTreeNode 12 85 13 [1,9,12,3,11,5,8,7,0,4,2] [] [] t172488 = true := by
  decide +kernel
def t172487 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172487_ok : checkTreeNode 12 85 13 [1,9,0,3,11,5,8,7,0,4,2] [12] [] t172487 = true := by
  decide +kernel
def t172486 : CertTree := (.conflictDup 3 6 8 10)
theorem t172486_ok : checkTreeNode 12 85 13 [1,9,0,3,8,5,0,7,12,4,2] [] [] t172486 = true := by
  decide +kernel
def t172485 : CertTree := (.advance 4 6 t194157)
theorem t172485_ok : checkTreeNode 12 85 13 [1,9,0,3,8,5,12,7,0,4,2] [] [] t172485 = true := by
  dsimp only [t172485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194157_ok]
  decide +kernel
def t172484 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t172484_ok : checkTreeNode 12 85 13 [1,9,12,3,8,5,0,7,0,4,2] [] [] t172484 = true := by
  decide +kernel
def t172483 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172483_ok : checkTreeNode 12 85 13 [1,9,0,3,8,5,0,7,0,4,2] [12] [] t172483 = true := by
  decide +kernel
def t172482 : CertTree := (.conflictDup 4 6 8 10)
theorem t172482_ok : checkTreeNode 12 85 13 [1,8,0,3,11,5,10,7,12,4,2] [] [] t172482 = true := by
  decide +kernel
def t172481 : CertTree := (.conflictDup 2 4 5 7)
theorem t172481_ok : checkTreeNode 12 85 13 [1,8,12,3,11,5,10,7,0,4,2] [] [] t172481 = true := by
  decide +kernel
def t172480 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172480_ok : checkTreeNode 12 85 13 [1,8,0,3,11,5,10,7,0,4,2] [12] [] t172480 = true := by
  decide +kernel
def t172479 : CertTree := (.branch false t194153 [(4,t194154),(7,t194155),(8,t194156)])
theorem t172479_ok : checkTreeNode 12 85 13 [1,9,8,3,0,5,7,0,0,4,2] [] [] t172479 = true := by
  dsimp only [t172479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194153_ok,t194154_ok,t194155_ok,t194156_ok]
  decide +kernel
def t172478 : CertTree := (.branch false t194150 [(2,t194151),(4,t194152)])
theorem t172478_ok : checkTreeNode 12 85 13 [1,8,0,3,0,5,7,11,10,4,2] [] [] t172478 = true := by
  dsimp only [t172478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194150_ok,t194151_ok,t194152_ok]
  decide +kernel
def t172477 : CertTree := (.branch false t194147 [(2,t194148),(8,t194149)])
theorem t172477_ok : checkTreeNode 12 85 13 [1,8,0,3,11,5,7,10,0,4,2] [] [] t172477 = true := by
  dsimp only [t172477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194147_ok,t194148_ok,t194149_ok]
  decide +kernel
def t172476 : CertTree := (.advance 2 4 t194146)
theorem t172476_ok : checkTreeNode 12 85 13 [1,8,10,3,0,5,7,0,11,4,2] [] [] t172476 = true := by
  dsimp only [t172476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194146_ok]
  decide +kernel
def t172475 : CertTree := (.branch false t194142 [(2,t194143),(6,t194144),(8,t194145)])
theorem t172475_ok : checkTreeNode 12 85 13 [1,8,0,3,7,5,0,11,0,4,2] [] [] t172475 = true := by
  dsimp only [t172475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194142_ok,t194143_ok,t194144_ok,t194145_ok]
  decide +kernel
def t172474 : CertTree := (.conflictDup 3 5 8 11)
theorem t172474_ok : checkTreeNode 12 85 13 [1,7,0,3,12,5,11,10,9,4,2] [] [] t172474 = true := by
  decide +kernel
def t172473 : CertTree := (.conflictDup 2 4 8 11)
theorem t172473_ok : checkTreeNode 12 85 13 [1,7,12,3,0,5,11,10,9,4,2] [] [] t172473 = true := by
  decide +kernel
def t172472 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172472_ok : checkTreeNode 12 85 13 [1,7,0,3,0,5,11,10,9,4,2] [12] [] t172472 = true := by
  decide +kernel
def t172471 : CertTree := (.conflictDup 3 6 8 11)
theorem t172471_ok : checkTreeNode 12 85 13 [1,7,0,3,10,5,11,9,12,4,2] [] [] t172471 = true := by
  decide +kernel
def t172470 : CertTree := (.conflictDup 0 3 6 8)
theorem t172470_ok : checkTreeNode 12 85 13 [1,7,12,3,10,5,11,9,0,4,2] [] [] t172470 = true := by
  decide +kernel
def t172469 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172469_ok : checkTreeNode 12 85 13 [1,7,0,3,10,5,11,9,0,4,2] [12] [] t172469 = true := by
  decide +kernel
def t172468 : CertTree := (.conflictDup 4 6 8 11)
theorem t172468_ok : checkTreeNode 12 85 13 [1,7,0,3,12,5,9,10,11,4,2] [] [] t172468 = true := by
  decide +kernel
def t172467 : CertTree := (.conflictDup 2 4 8 10)
theorem t172467_ok : checkTreeNode 12 85 13 [1,7,12,3,0,5,9,10,11,4,2] [] [] t172467 = true := by
  decide +kernel
def t172466 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172466_ok : checkTreeNode 12 85 13 [1,7,0,3,0,5,9,10,11,4,2] [12] [] t172466 = true := by
  decide +kernel
def t172465 : CertTree := (.conflictDup 3 6 8 11)
theorem t172465_ok : checkTreeNode 12 85 13 [1,7,0,3,10,5,9,11,12,4,2] [] [] t172465 = true := by
  decide +kernel
def t172464 : CertTree := (.conflictDup 0 3 6 8)
theorem t172464_ok : checkTreeNode 12 85 13 [1,7,12,3,10,5,9,11,0,4,2] [] [] t172464 = true := by
  decide +kernel
def t172463 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172463_ok : checkTreeNode 12 85 13 [1,7,0,3,10,5,9,11,0,4,2] [12] [] t172463 = true := by
  decide +kernel
def t172462 : CertTree := (.branch false t194139 [(2,t194140),(8,t194141)])
theorem t172462_ok : checkTreeNode 12 85 13 [1,7,0,3,9,5,11,10,0,4,2] [] [] t172462 = true := by
  dsimp only [t172462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194139_ok,t194140_ok,t194141_ok]
  decide +kernel
def t172461 : CertTree := (.branch false t194136 [(2,t194137),(8,t194138)])
theorem t172461_ok : checkTreeNode 12 85 13 [1,7,0,3,9,5,10,11,0,4,2] [] [] t172461 = true := by
  dsimp only [t172461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194136_ok,t194137_ok,t194138_ok]
  decide +kernel
def t138075 : CertTree := (.branch false t172494 [(2,t172495),(4,t172496),(6,t172497)])
theorem t138075_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,0,10,7,4,2] [] [] t138075 = true := by
  dsimp only [t138075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172494_ok,t172495_ok,t172496_ok,t172497_ok]
  decide +kernel
def t138074 : CertTree := (.branch false t172490 [(2,t172491),(4,t172492),(7,t172493)])
theorem t138074_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,10,0,7,4,2] [] [] t138074 = true := by
  dsimp only [t138074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172490_ok,t172491_ok,t172492_ok,t172493_ok]
  decide +kernel
def t138073 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t138073_ok : checkTreeNode 12 85 12 [1,9,0,3,0,5,11,7,8,4,2] [] [] t138073 = true := by
  decide +kernel
def t138072 : CertTree := (.conflictDup 3 5 8 11)
theorem t138072_ok : checkTreeNode 12 85 12 [1,9,0,3,11,5,0,7,8,4,2] [] [] t138072 = true := by
  decide +kernel
def t138071 : CertTree := (.conflictDup 2 4 8 11)
theorem t138071_ok : checkTreeNode 12 85 12 [1,9,11,3,0,5,0,7,8,4,2] [] [] t138071 = true := by
  decide +kernel
def t138070 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138070_ok : checkTreeNode 12 85 12 [1,9,0,3,0,5,0,7,8,4,2] [11] [] t138070 = true := by
  decide +kernel
def t138069 : CertTree := (.conflictDup 6 8 8 10)
theorem t138069_ok : checkTreeNode 12 85 12 [1,9,0,3,0,5,8,7,11,4,2] [] [] t138069 = true := by
  decide +kernel
def t138068 : CertTree := (.branch false t172487 [(2,t172488),(8,t172489)])
theorem t138068_ok : checkTreeNode 12 85 12 [1,9,0,3,11,5,8,7,0,4,2] [] [] t138068 = true := by
  dsimp only [t138068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172487_ok,t172488_ok,t172489_ok]
  decide +kernel
def t138067 : CertTree := (.conflictDup 1 3 5 8)
theorem t138067_ok : checkTreeNode 12 85 12 [1,9,11,3,0,5,8,7,0,4,2] [] [] t138067 = true := by
  decide +kernel
def t138066 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138066_ok : checkTreeNode 12 85 12 [1,9,0,3,0,5,8,7,0,4,2] [11] [] t138066 = true := by
  decide +kernel
def t138065 : CertTree := (.branch false t172483 [(2,t172484),(6,t172485),(8,t172486)])
theorem t138065_ok : checkTreeNode 12 85 12 [1,9,0,3,8,5,0,7,0,4,2] [] [] t138065 = true := by
  dsimp only [t138065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172483_ok,t172484_ok,t172485_ok,t172486_ok]
  decide +kernel
def t138064 : CertTree := (.conflictDup 5 7 8 11)
theorem t138064_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,11,7,10,4,2] [] [] t138064 = true := by
  decide +kernel
def t138063 : CertTree := (.conflictDup 4 6 8 11)
theorem t138063_ok : checkTreeNode 12 85 12 [1,8,0,3,11,5,0,7,10,4,2] [] [] t138063 = true := by
  decide +kernel
def t138062 : CertTree := (.conflictDup 2 4 8 10)
theorem t138062_ok : checkTreeNode 12 85 12 [1,8,11,3,0,5,0,7,10,4,2] [] [] t138062 = true := by
  decide +kernel
def t138061 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138061_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,0,7,10,4,2] [11] [] t138061 = true := by
  decide +kernel
def t138060 : CertTree := (.conflictDup 6 8 8 11)
theorem t138060_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,10,7,11,4,2] [] [] t138060 = true := by
  decide +kernel
def t138059 : CertTree := (.branch false t172480 [(2,t172481),(8,t172482)])
theorem t138059_ok : checkTreeNode 12 85 12 [1,8,0,3,11,5,10,7,0,4,2] [] [] t138059 = true := by
  dsimp only [t138059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172480_ok,t172481_ok,t172482_ok]
  decide +kernel
def t138058 : CertTree := (.conflictDup 1 4 5 8)
theorem t138058_ok : checkTreeNode 12 85 12 [1,8,11,3,0,5,10,7,0,4,2] [] [] t138058 = true := by
  decide +kernel
def t138057 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138057_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,10,7,0,4,2] [11] [] t138057 = true := by
  decide +kernel
def t138056 : CertTree := (.conflictDup 4 6 8 10)
theorem t138056_ok : checkTreeNode 12 85 12 [1,8,0,3,10,5,0,7,11,4,2] [] [] t138056 = true := by
  decide +kernel
def t138055 : CertTree := (.conflictDup 3 6 6 8)
theorem t138055_ok : checkTreeNode 12 85 12 [1,8,0,3,10,5,11,7,0,4,2] [] [] t138055 = true := by
  decide +kernel
def t138054 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t138054_ok : checkTreeNode 12 85 12 [1,8,11,3,10,5,0,7,0,4,2] [] [] t138054 = true := by
  decide +kernel
def t138053 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t138053_ok : checkTreeNode 12 85 12 [1,8,0,3,10,5,0,7,0,4,2] [11] [] t138053 = true := by
  decide +kernel
def t138052 : CertTree := (.conflictDup 0 4 7 10)
theorem t138052_ok : checkTreeNode 12 85 12 [1,8,10,3,0,5,0,7,11,4,2] [] [] t138052 = true := by
  decide +kernel
def t138051 : CertTree := (.conflictDup 1 3 6 8)
theorem t138051_ok : checkTreeNode 12 85 12 [1,8,10,3,0,5,11,7,0,4,2] [] [] t138051 = true := by
  decide +kernel
def t138050 : CertTree := (.conflictDup 0 3 3 6)
theorem t138050_ok : checkTreeNode 12 85 12 [1,8,10,3,11,5,0,7,0,4,2] [] [] t138050 = true := by
  decide +kernel
def t138049 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t138049_ok : checkTreeNode 12 85 12 [1,8,10,3,0,5,0,7,0,4,2] [11] [] t138049 = true := by
  decide +kernel
def t138048 : CertTree := (.conflictDup 6 8 8 10)
theorem t138048_ok : checkTreeNode 12 85 12 [1,9,0,3,0,5,7,8,11,4,2] [] [] t138048 = true := by
  decide +kernel
def t138047 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t138047_ok : checkTreeNode 12 85 12 [1,9,0,3,11,5,7,8,0,4,2] [] [] t138047 = true := by
  decide +kernel
def t138046 : CertTree := (.conflictDup 1 3 5 8)
theorem t138046_ok : checkTreeNode 12 85 12 [1,9,11,3,0,5,7,8,0,4,2] [] [] t138046 = true := by
  decide +kernel
def t138045 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138045_ok : checkTreeNode 12 85 12 [1,9,0,3,0,5,7,8,0,4,2] [11] [] t138045 = true := by
  decide +kernel
def t138044 : CertTree := (.advance 5 7 t172479)
theorem t138044_ok : checkTreeNode 12 85 12 [1,9,8,3,0,5,7,0,0,4,2] [] [] t138044 = true := by
  dsimp only [t138044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172479_ok]
  decide +kernel
def t138043 : CertTree := (.advance 5 7 t172478)
theorem t138043_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,7,11,10,4,2] [] [] t138043 = true := by
  dsimp only [t138043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172478_ok]
  decide +kernel
def t138042 : CertTree := (.conflictDup 4 6 8 11)
theorem t138042_ok : checkTreeNode 12 85 12 [1,8,0,3,11,5,7,0,10,4,2] [] [] t138042 = true := by
  decide +kernel
def t138041 : CertTree := (.conflictDup 2 4 8 10)
theorem t138041_ok : checkTreeNode 12 85 12 [1,8,11,3,0,5,7,0,10,4,2] [] [] t138041 = true := by
  decide +kernel
def t138040 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t138040_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,7,0,10,4,2] [11] [] t138040 = true := by
  decide +kernel
def t138039 : CertTree := (.conflictDup 6 8 8 11)
theorem t138039_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,7,10,11,4,2] [] [] t138039 = true := by
  decide +kernel
def t138038 : CertTree := (.advance 5 7 t172477)
theorem t138038_ok : checkTreeNode 12 85 12 [1,8,0,3,11,5,7,10,0,4,2] [] [] t138038 = true := by
  dsimp only [t138038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172477_ok]
  decide +kernel
def t138037 : CertTree := (.conflictDup 1 4 5 8)
theorem t138037_ok : checkTreeNode 12 85 12 [1,8,11,3,0,5,7,10,0,4,2] [] [] t138037 = true := by
  decide +kernel
def t138036 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138036_ok : checkTreeNode 12 85 12 [1,8,0,3,0,5,7,10,0,4,2] [11] [] t138036 = true := by
  decide +kernel
def t138035 : CertTree := (.conflictDup 4 6 8 10)
theorem t138035_ok : checkTreeNode 12 85 12 [1,8,0,3,10,5,7,0,11,4,2] [] [] t138035 = true := by
  decide +kernel
def t138034 : CertTree := (.conflictDup 3 6 6 8)
theorem t138034_ok : checkTreeNode 12 85 12 [1,8,0,3,10,5,7,11,0,4,2] [] [] t138034 = true := by
  decide +kernel
def t138033 : CertTree := (.conflictDup 1 4 4 7)
theorem t138033_ok : checkTreeNode 12 85 12 [1,8,11,3,10,5,7,0,0,4,2] [] [] t138033 = true := by
  decide +kernel
def t138032 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t138032_ok : checkTreeNode 12 85 12 [1,8,0,3,10,5,7,0,0,4,2] [11] [] t138032 = true := by
  decide +kernel
def t138031 : CertTree := (.advance 5 7 t172476)
theorem t138031_ok : checkTreeNode 12 85 12 [1,8,10,3,0,5,7,0,11,4,2] [] [] t138031 = true := by
  dsimp only [t138031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172476_ok]
  decide +kernel
def t138030 : CertTree := (.conflictDup 1 3 6 8)
theorem t138030_ok : checkTreeNode 12 85 12 [1,8,10,3,0,5,7,11,0,4,2] [] [] t138030 = true := by
  decide +kernel
def t138029 : CertTree := (.conflictDup 0 3 3 6)
theorem t138029_ok : checkTreeNode 12 85 12 [1,8,10,3,11,5,7,0,0,4,2] [] [] t138029 = true := by
  decide +kernel
def t138028 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t138028_ok : checkTreeNode 12 85 12 [1,8,10,3,0,5,7,0,0,4,2] [11] [] t138028 = true := by
  decide +kernel
def t138027 : CertTree := (.conflictDup 3 6 8 10)
theorem t138027_ok : checkTreeNode 12 85 12 [1,8,0,3,7,5,0,0,11,4,2] [] [] t138027 = true := by
  decide +kernel
def t138026 : CertTree := (.advance 4 6 t172475)
theorem t138026_ok : checkTreeNode 12 85 12 [1,8,0,3,7,5,0,11,0,4,2] [] [] t138026 = true := by
  dsimp only [t138026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172475_ok]
  decide +kernel
def t138025 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t138025_ok : checkTreeNode 12 85 12 [1,8,0,3,7,5,11,0,0,4,2] [] [] t138025 = true := by
  decide +kernel
def t138024 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t138024_ok : checkTreeNode 12 85 12 [1,8,11,3,7,5,0,0,0,4,2] [] [] t138024 = true := by
  decide +kernel
def t138023 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t138023_ok : checkTreeNode 12 85 12 [1,8,0,3,7,5,0,0,0,4,2] [11] [] t138023 = true := by
  decide +kernel
def t138022 : CertTree := (.conflictDup 6 8 8 11)
theorem t138022_ok : checkTreeNode 12 85 12 [1,0,7,3,0,5,9,8,11,4,2] [] [] t138022 = true := by
  decide +kernel
def t138021 : CertTree := (.conflictDup 3 5 5 7)
theorem t138021_ok : checkTreeNode 12 85 12 [1,0,7,3,11,5,9,8,0,4,2] [] [] t138021 = true := by
  decide +kernel
def t138020 : CertTree := (.conflictDup 0 4 5 8)
theorem t138020_ok : checkTreeNode 12 85 12 [1,11,7,3,0,5,9,8,0,4,2] [] [] t138020 = true := by
  decide +kernel
def t138019 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t138019_ok : checkTreeNode 12 85 12 [1,0,7,3,0,5,9,8,0,4,2] [11] [] t138019 = true := by
  decide +kernel
def t138018 : CertTree := (.conflictDup 6 8 8 11)
theorem t138018_ok : checkTreeNode 12 85 12 [1,0,7,3,0,5,8,9,11,4,2] [] [] t138018 = true := by
  decide +kernel
def t138017 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t138017_ok : checkTreeNode 12 85 12 [1,0,7,3,11,5,8,9,0,4,2] [] [] t138017 = true := by
  decide +kernel
def t138016 : CertTree := (.conflictDup 0 4 5 8)
theorem t138016_ok : checkTreeNode 12 85 12 [1,11,7,3,0,5,8,9,0,4,2] [] [] t138016 = true := by
  decide +kernel
def t138015 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t138015_ok : checkTreeNode 12 85 12 [1,0,7,3,0,5,8,9,0,4,2] [11] [] t138015 = true := by
  decide +kernel
def t138014 : CertTree := (.branch false t172472 [(2,t172473),(4,t172474)])
theorem t138014_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,11,10,9,4,2] [] [] t138014 = true := by
  dsimp only [t138014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172472_ok,t172473_ok,t172474_ok]
  decide +kernel
def t138013 : CertTree := (.conflictDup 3 6 7 9)
theorem t138013_ok : checkTreeNode 12 85 12 [1,7,0,3,11,5,0,10,9,4,2] [] [] t138013 = true := by
  decide +kernel
def t138012 : CertTree := (.conflictDup 0 3 7 9)
theorem t138012_ok : checkTreeNode 12 85 12 [1,7,11,3,0,5,0,10,9,4,2] [] [] t138012 = true := by
  decide +kernel
def t138011 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138011_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,0,10,9,4,2] [11] [] t138011 = true := by
  decide +kernel
def t138010 : CertTree := (.conflictDup 5 7 8 11)
theorem t138010_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,11,9,10,4,2] [] [] t138010 = true := by
  decide +kernel
def t138009 : CertTree := (.conflictDup 4 6 8 11)
theorem t138009_ok : checkTreeNode 12 85 12 [1,7,0,3,11,5,0,9,10,4,2] [] [] t138009 = true := by
  decide +kernel
def t138008 : CertTree := (.conflictDup 2 4 8 10)
theorem t138008_ok : checkTreeNode 12 85 12 [1,7,11,3,0,5,0,9,10,4,2] [] [] t138008 = true := by
  decide +kernel
def t138007 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138007_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,0,9,10,4,2] [11] [] t138007 = true := by
  decide +kernel
def t138006 : CertTree := (.conflictDup 5 7 8 10)
theorem t138006_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,10,9,11,4,2] [] [] t138006 = true := by
  decide +kernel
def t138005 : CertTree := (.conflictDup 3 6 6 8)
theorem t138005_ok : checkTreeNode 12 85 12 [1,7,0,3,11,5,10,9,0,4,2] [] [] t138005 = true := by
  decide +kernel
def t138004 : CertTree := (.conflictDup 0 3 6 8)
theorem t138004_ok : checkTreeNode 12 85 12 [1,7,11,3,0,5,10,9,0,4,2] [] [] t138004 = true := by
  decide +kernel
def t138003 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138003_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,10,9,0,4,2] [11] [] t138003 = true := by
  decide +kernel
def t138002 : CertTree := (.conflictDup 4 6 8 10)
theorem t138002_ok : checkTreeNode 12 85 12 [1,7,0,3,10,5,0,9,11,4,2] [] [] t138002 = true := by
  decide +kernel
def t138001 : CertTree := (.branch false t172469 [(2,t172470),(8,t172471)])
theorem t138001_ok : checkTreeNode 12 85 12 [1,7,0,3,10,5,11,9,0,4,2] [] [] t138001 = true := by
  dsimp only [t138001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172469_ok,t172470_ok,t172471_ok]
  decide +kernel
def t138000 : CertTree := (.conflictDup 1 3 3 6)
theorem t138000_ok : checkTreeNode 12 85 12 [1,7,11,3,10,5,0,9,0,4,2] [] [] t138000 = true := by
  decide +kernel
def t137999 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137999_ok : checkTreeNode 12 85 12 [1,7,0,3,10,5,0,9,0,4,2] [11] [] t137999 = true := by
  decide +kernel
def t137998 : CertTree := (.conflictDup 1 3 8 11)
theorem t137998_ok : checkTreeNode 12 85 12 [1,7,10,3,0,5,0,9,11,4,2] [] [] t137998 = true := by
  decide +kernel
def t137997 : CertTree := (.conflictDup 1 4 6 8)
theorem t137997_ok : checkTreeNode 12 85 12 [1,7,10,3,0,5,11,9,0,4,2] [] [] t137997 = true := by
  decide +kernel
def t137996 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t137996_ok : checkTreeNode 12 85 12 [1,7,10,3,11,5,0,9,0,4,2] [] [] t137996 = true := by
  decide +kernel
def t137995 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t137995_ok : checkTreeNode 12 85 12 [1,7,10,3,0,5,0,9,0,4,2] [11] [] t137995 = true := by
  decide +kernel
def t137994 : CertTree := (.branch false t172466 [(2,t172467),(4,t172468)])
theorem t137994_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,9,10,11,4,2] [] [] t137994 = true := by
  dsimp only [t137994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172466_ok,t172467_ok,t172468_ok]
  decide +kernel
def t137993 : CertTree := (.conflictDup 3 6 6 8)
theorem t137993_ok : checkTreeNode 12 85 12 [1,7,0,3,11,5,9,10,0,4,2] [] [] t137993 = true := by
  decide +kernel
def t137992 : CertTree := (.conflictDup 0 3 6 8)
theorem t137992_ok : checkTreeNode 12 85 12 [1,7,11,3,0,5,9,10,0,4,2] [] [] t137992 = true := by
  decide +kernel
def t137991 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137991_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,9,10,0,4,2] [11] [] t137991 = true := by
  decide +kernel
def t137990 : CertTree := (.conflictDup 4 6 8 10)
theorem t137990_ok : checkTreeNode 12 85 12 [1,7,0,3,10,5,9,0,11,4,2] [] [] t137990 = true := by
  decide +kernel
def t137989 : CertTree := (.branch false t172463 [(2,t172464),(8,t172465)])
theorem t137989_ok : checkTreeNode 12 85 12 [1,7,0,3,10,5,9,11,0,4,2] [] [] t137989 = true := by
  dsimp only [t137989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172463_ok,t172464_ok,t172465_ok]
  decide +kernel
def t137988 : CertTree := (.conflictDup 2 4 5 7)
theorem t137988_ok : checkTreeNode 12 85 12 [1,7,11,3,10,5,9,0,0,4,2] [] [] t137988 = true := by
  decide +kernel
def t137987 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t137987_ok : checkTreeNode 12 85 12 [1,7,0,3,10,5,9,0,0,4,2] [11] [] t137987 = true := by
  decide +kernel
def t137986 : CertTree := (.conflictDup 1 3 8 11)
theorem t137986_ok : checkTreeNode 12 85 12 [1,7,10,3,0,5,9,0,11,4,2] [] [] t137986 = true := by
  decide +kernel
def t137985 : CertTree := (.conflictDup 1 4 6 8)
theorem t137985_ok : checkTreeNode 12 85 12 [1,7,10,3,0,5,9,11,0,4,2] [] [] t137985 = true := by
  decide +kernel
def t137984 : CertTree := (.conflictDup 3 5 5 7)
theorem t137984_ok : checkTreeNode 12 85 12 [1,7,10,3,11,5,9,0,0,4,2] [] [] t137984 = true := by
  decide +kernel
def t137983 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t137983_ok : checkTreeNode 12 85 12 [1,7,10,3,0,5,9,0,0,4,2] [11] [] t137983 = true := by
  decide +kernel
def t137982 : CertTree := (.conflictDup 3 6 8 11)
theorem t137982_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,0,10,11,4,2] [] [] t137982 = true := by
  decide +kernel
def t137981 : CertTree := (.advance 3 5 t172462)
theorem t137981_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,11,10,0,4,2] [] [] t137981 = true := by
  dsimp only [t137981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172462_ok]
  decide +kernel
def t137980 : CertTree := (.conflictDup 2 4 4 6)
theorem t137980_ok : checkTreeNode 12 85 12 [1,7,11,3,9,5,0,10,0,4,2] [] [] t137980 = true := by
  decide +kernel
def t137979 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137979_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,0,10,0,4,2] [11] [] t137979 = true := by
  decide +kernel
def t137978 : CertTree := (.conflictDup 3 6 8 11)
theorem t137978_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,10,0,11,4,2] [] [] t137978 = true := by
  decide +kernel
def t137977 : CertTree := (.advance 3 5 t172461)
theorem t137977_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,10,11,0,4,2] [] [] t137977 = true := by
  dsimp only [t137977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172461_ok]
  decide +kernel
def t137976 : CertTree := (.conflictDup 2 4 4 6)
theorem t137976_ok : checkTreeNode 12 85 12 [1,7,11,3,9,5,10,0,0,4,2] [] [] t137976 = true := by
  decide +kernel
def t137975 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t137975_ok : checkTreeNode 12 85 12 [1,7,0,3,9,5,10,0,0,4,2] [11] [] t137975 = true := by
  decide +kernel
def t99518 : CertTree := (.advance 8 10 t138075)
theorem t99518_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,0,10,7,4,2] [] [] t99518 = true := by
  dsimp only [t99518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138075_ok]
  decide +kernel
def t99517 : CertTree := (.advance 8 10 t138074)
theorem t99517_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,10,0,7,4,2] [] [] t99517 = true := by
  dsimp only [t99517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138074_ok]
  decide +kernel
def t99516 : CertTree := (.conflictDup 3 5 8 11)
theorem t99516_ok : checkTreeNode 12 85 11 [1,8,0,3,10,5,0,0,7,4,2] [] [] t99516 = true := by
  decide +kernel
def t99515 : CertTree := (.conflictDup 2 4 8 11)
theorem t99515_ok : checkTreeNode 12 85 11 [1,8,10,3,0,5,0,0,7,4,2] [] [] t99515 = true := by
  decide +kernel
def t99514 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t99514_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,0,0,7,4,2] [10] [] t99514 = true := by
  decide +kernel
def t99513 : CertTree := (.branch false t138070 [(2,t138071),(4,t138072),(6,t138073)])
theorem t99513_ok : checkTreeNode 12 85 11 [1,9,0,3,0,5,0,7,8,4,2] [] [] t99513 = true := by
  dsimp only [t99513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138070_ok,t138071_ok,t138072_ok,t138073_ok]
  decide +kernel
def t99512 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t99512_ok : checkTreeNode 12 85 11 [1,0,9,3,0,5,8,7,10,4,2] [] [] t99512 = true := by
  decide +kernel
def t99511 : CertTree := (.conflictDup 4 6 6 8)
theorem t99511_ok : checkTreeNode 12 85 11 [1,0,9,3,10,5,8,7,0,4,2] [] [] t99511 = true := by
  decide +kernel
def t99510 : CertTree := (.conflictDup 0 3 5 8)
theorem t99510_ok : checkTreeNode 12 85 11 [1,10,9,3,0,5,8,7,0,4,2] [] [] t99510 = true := by
  decide +kernel
def t99509 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t99509_ok : checkTreeNode 12 85 11 [1,0,9,3,0,5,8,7,0,4,2] [10] [] t99509 = true := by
  decide +kernel
def t99508 : CertTree := (.branch false t138066 [(2,t138067),(4,t138068),(8,t138069)])
theorem t99508_ok : checkTreeNode 12 85 11 [1,9,0,3,0,5,8,7,0,4,2] [] [] t99508 = true := by
  dsimp only [t99508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138066_ok,t138067_ok,t138068_ok,t138069_ok]
  decide +kernel
def t99507 : CertTree := (.advance 3 5 t138065)
theorem t99507_ok : checkTreeNode 12 85 11 [1,9,0,3,8,5,0,7,0,4,2] [] [] t99507 = true := by
  dsimp only [t99507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138065_ok]
  decide +kernel
def t99506 : CertTree := (.conflictDup 6 8 8 11)
theorem t99506_ok : checkTreeNode 12 85 11 [1,0,8,3,0,5,9,7,10,4,2] [] [] t99506 = true := by
  decide +kernel
def t99505 : CertTree := (.conflictDup 2 5 5 8)
theorem t99505_ok : checkTreeNode 12 85 11 [1,0,8,3,10,5,9,7,0,4,2] [] [] t99505 = true := by
  decide +kernel
def t99504 : CertTree := (.conflictDup 1 4 5 8)
theorem t99504_ok : checkTreeNode 12 85 11 [1,10,8,3,0,5,9,7,0,4,2] [] [] t99504 = true := by
  decide +kernel
def t99503 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t99503_ok : checkTreeNode 12 85 11 [1,0,8,3,0,5,9,7,0,4,2] [10] [] t99503 = true := by
  decide +kernel
def t99502 : CertTree := (.branch false t138061 [(2,t138062),(4,t138063),(6,t138064)])
theorem t99502_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,0,7,10,4,2] [] [] t99502 = true := by
  dsimp only [t99502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138061_ok,t138062_ok,t138063_ok,t138064_ok]
  decide +kernel
def t99501 : CertTree := (.branch false t138057 [(2,t138058),(4,t138059),(8,t138060)])
theorem t99501_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,10,7,0,4,2] [] [] t99501 = true := by
  dsimp only [t99501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138057_ok,t138058_ok,t138059_ok,t138060_ok]
  decide +kernel
def t99500 : CertTree := (.branch false t138053 [(2,t138054),(6,t138055),(8,t138056)])
theorem t99500_ok : checkTreeNode 12 85 11 [1,8,0,3,10,5,0,7,0,4,2] [] [] t99500 = true := by
  dsimp only [t99500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138053_ok,t138054_ok,t138055_ok,t138056_ok]
  decide +kernel
def t99499 : CertTree := (.branch false t138049 [(4,t138050),(6,t138051),(8,t138052)])
theorem t99499_ok : checkTreeNode 12 85 11 [1,8,10,3,0,5,0,7,0,4,2] [] [] t99499 = true := by
  dsimp only [t99499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138049_ok,t138050_ok,t138051_ok,t138052_ok]
  decide +kernel
def t99498 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99498_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,0,7,0,4,2] [10] [] t99498 = true := by
  decide +kernel
def t99497 : CertTree := (.branch false t138045 [(2,t138046),(4,t138047),(8,t138048)])
theorem t99497_ok : checkTreeNode 12 85 11 [1,9,0,3,0,5,7,8,0,4,2] [] [] t99497 = true := by
  dsimp only [t99497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138045_ok,t138046_ok,t138047_ok,t138048_ok]
  decide +kernel
def t99496 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t99496_ok : checkTreeNode 12 85 11 [1,0,8,3,0,5,7,10,9,4,2] [] [] t99496 = true := by
  decide +kernel
def t99495 : CertTree := (.conflictDup 4 6 8 11)
theorem t99495_ok : checkTreeNode 12 85 11 [1,0,8,3,10,5,7,0,9,4,2] [] [] t99495 = true := by
  decide +kernel
def t99494 : CertTree := (.conflictDup 0 2 2 4)
theorem t99494_ok : checkTreeNode 12 85 11 [1,10,8,3,0,5,7,0,9,4,2] [] [] t99494 = true := by
  decide +kernel
def t99493 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t99493_ok : checkTreeNode 12 85 11 [1,0,8,3,0,5,7,0,9,4,2] [10] [] t99493 = true := by
  decide +kernel
def t99492 : CertTree := (.conflictDup 6 8 8 11)
theorem t99492_ok : checkTreeNode 12 85 11 [1,0,8,3,0,5,7,9,10,4,2] [] [] t99492 = true := by
  decide +kernel
def t99491 : CertTree := (.conflictDup 2 5 5 8)
theorem t99491_ok : checkTreeNode 12 85 11 [1,0,8,3,10,5,7,9,0,4,2] [] [] t99491 = true := by
  decide +kernel
def t99490 : CertTree := (.conflictDup 1 4 5 8)
theorem t99490_ok : checkTreeNode 12 85 11 [1,10,8,3,0,5,7,9,0,4,2] [] [] t99490 = true := by
  decide +kernel
def t99489 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t99489_ok : checkTreeNode 12 85 11 [1,0,8,3,0,5,7,9,0,4,2] [10] [] t99489 = true := by
  decide +kernel
def t99488 : CertTree := (.advance 2 4 t138044)
theorem t99488_ok : checkTreeNode 12 85 11 [1,9,8,3,0,5,7,0,0,4,2] [] [] t99488 = true := by
  dsimp only [t99488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138044_ok]
  decide +kernel
def t99487 : CertTree := (.branch false t138040 [(2,t138041),(4,t138042),(7,t138043)])
theorem t99487_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,7,0,10,4,2] [] [] t99487 = true := by
  dsimp only [t99487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138040_ok,t138041_ok,t138042_ok,t138043_ok]
  decide +kernel
def t99486 : CertTree := (.branch false t138036 [(2,t138037),(4,t138038),(8,t138039)])
theorem t99486_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,7,10,0,4,2] [] [] t99486 = true := by
  dsimp only [t99486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138036_ok,t138037_ok,t138038_ok,t138039_ok]
  decide +kernel
def t99485 : CertTree := (.branch false t138032 [(2,t138033),(7,t138034),(8,t138035)])
theorem t99485_ok : checkTreeNode 12 85 11 [1,8,0,3,10,5,7,0,0,4,2] [] [] t99485 = true := by
  dsimp only [t99485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138032_ok,t138033_ok,t138034_ok,t138035_ok]
  decide +kernel
def t99484 : CertTree := (.branch false t138028 [(4,t138029),(7,t138030),(8,t138031)])
theorem t99484_ok : checkTreeNode 12 85 11 [1,8,10,3,0,5,7,0,0,4,2] [] [] t99484 = true := by
  dsimp only [t99484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138028_ok,t138029_ok,t138030_ok,t138031_ok]
  decide +kernel
def t99483 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t99483_ok : checkTreeNode 12 85 11 [1,8,0,3,0,5,7,0,0,4,2] [10] [] t99483 = true := by
  decide +kernel
def t99482 : CertTree := (.branch false t138023 [(2,t138024),(6,t138025),(7,t138026),(8,t138027)])
theorem t99482_ok : checkTreeNode 12 85 11 [1,8,0,3,7,5,0,0,0,4,2] [] [] t99482 = true := by
  dsimp only [t99482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138023_ok,t138024_ok,t138025_ok,t138026_ok,t138027_ok]
  decide +kernel
def t99481 : CertTree := (.branch false t138019 [(1,t138020),(4,t138021),(8,t138022)])
theorem t99481_ok : checkTreeNode 12 85 11 [1,0,7,3,0,5,9,8,0,4,2] [] [] t99481 = true := by
  dsimp only [t99481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138019_ok,t138020_ok,t138021_ok,t138022_ok]
  decide +kernel
def t99480 : CertTree := (.branch false t138015 [(1,t138016),(4,t138017),(8,t138018)])
theorem t99480_ok : checkTreeNode 12 85 11 [1,0,7,3,0,5,8,9,0,4,2] [] [] t99480 = true := by
  dsimp only [t99480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138015_ok,t138016_ok,t138017_ok,t138018_ok]
  decide +kernel
def t99479 : CertTree := (.branch false t138011 [(2,t138012),(4,t138013),(6,t138014)])
theorem t99479_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,0,10,9,4,2] [] [] t99479 = true := by
  dsimp only [t99479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138011_ok,t138012_ok,t138013_ok,t138014_ok]
  decide +kernel
def t99478 : CertTree := (.conflictDup 5 7 8 11)
theorem t99478_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,10,0,9,4,2] [] [] t99478 = true := by
  decide +kernel
def t99477 : CertTree := (.conflictDup 4 6 8 11)
theorem t99477_ok : checkTreeNode 12 85 11 [1,7,0,3,10,5,0,0,9,4,2] [] [] t99477 = true := by
  decide +kernel
def t99476 : CertTree := (.conflictDup 2 4 8 10)
theorem t99476_ok : checkTreeNode 12 85 11 [1,7,10,3,0,5,0,0,9,4,2] [] [] t99476 = true := by
  decide +kernel
def t99475 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t99475_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,0,0,9,4,2] [10] [] t99475 = true := by
  decide +kernel
def t99474 : CertTree := (.branch false t138007 [(2,t138008),(4,t138009),(6,t138010)])
theorem t99474_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,0,9,10,4,2] [] [] t99474 = true := by
  dsimp only [t99474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138007_ok,t138008_ok,t138009_ok,t138010_ok]
  decide +kernel
def t99473 : CertTree := (.branch false t138003 [(2,t138004),(4,t138005),(8,t138006)])
theorem t99473_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,10,9,0,4,2] [] [] t99473 = true := by
  dsimp only [t99473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138003_ok,t138004_ok,t138005_ok,t138006_ok]
  decide +kernel
def t99472 : CertTree := (.branch false t137999 [(2,t138000),(6,t138001),(8,t138002)])
theorem t99472_ok : checkTreeNode 12 85 11 [1,7,0,3,10,5,0,9,0,4,2] [] [] t99472 = true := by
  dsimp only [t99472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137999_ok,t138000_ok,t138001_ok,t138002_ok]
  decide +kernel
def t99471 : CertTree := (.branch false t137995 [(4,t137996),(6,t137997),(8,t137998)])
theorem t99471_ok : checkTreeNode 12 85 11 [1,7,10,3,0,5,0,9,0,4,2] [] [] t99471 = true := by
  dsimp only [t99471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137995_ok,t137996_ok,t137997_ok,t137998_ok]
  decide +kernel
def t99470 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99470_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,0,9,0,4,2] [10] [] t99470 = true := by
  decide +kernel
def t99469 : CertTree := (.conflictDup 5 7 8 10)
theorem t99469_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,9,0,10,4,2] [] [] t99469 = true := by
  decide +kernel
def t99468 : CertTree := (.branch false t137991 [(2,t137992),(4,t137993),(8,t137994)])
theorem t99468_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,9,10,0,4,2] [] [] t99468 = true := by
  dsimp only [t99468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137991_ok,t137992_ok,t137993_ok,t137994_ok]
  decide +kernel
def t99467 : CertTree := (.branch false t137987 [(2,t137988),(7,t137989),(8,t137990)])
theorem t99467_ok : checkTreeNode 12 85 11 [1,7,0,3,10,5,9,0,0,4,2] [] [] t99467 = true := by
  dsimp only [t99467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137987_ok,t137988_ok,t137989_ok,t137990_ok]
  decide +kernel
def t99466 : CertTree := (.branch false t137983 [(4,t137984),(7,t137985),(8,t137986)])
theorem t99466_ok : checkTreeNode 12 85 11 [1,7,10,3,0,5,9,0,0,4,2] [] [] t99466 = true := by
  dsimp only [t99466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137983_ok,t137984_ok,t137985_ok,t137986_ok]
  decide +kernel
def t99465 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t99465_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,9,0,0,4,2] [10] [] t99465 = true := by
  decide +kernel
def t99464 : CertTree := (.conflictDup 4 6 8 10)
theorem t99464_ok : checkTreeNode 12 85 11 [1,7,0,3,9,5,0,0,10,4,2] [] [] t99464 = true := by
  decide +kernel
def t99463 : CertTree := (.branch false t137979 [(2,t137980),(6,t137981),(8,t137982)])
theorem t99463_ok : checkTreeNode 12 85 11 [1,7,0,3,9,5,0,10,0,4,2] [] [] t99463 = true := by
  dsimp only [t99463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137979_ok,t137980_ok,t137981_ok,t137982_ok]
  decide +kernel
def t99462 : CertTree := (.branch false t137975 [(2,t137976),(7,t137977),(8,t137978)])
theorem t99462_ok : checkTreeNode 12 85 11 [1,7,0,3,9,5,10,0,0,4,2] [] [] t99462 = true := by
  dsimp only [t99462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137975_ok,t137976_ok,t137977_ok,t137978_ok]
  decide +kernel
def t99461 : CertTree := (.conflictDup 1 3 3 6)
theorem t99461_ok : checkTreeNode 12 85 11 [1,7,10,3,9,5,0,0,0,4,2] [] [] t99461 = true := by
  decide +kernel
def t99460 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t99460_ok : checkTreeNode 12 85 11 [1,7,0,3,9,5,0,0,0,4,2] [10] [] t99460 = true := by
  decide +kernel
def t61602 : CertTree := (.branch false t99514 [(2,t99515),(4,t99516),(6,t99517),(7,t99518)])
theorem t61602_ok : checkTreeNode 12 85 10 [1,8,0,3,0,5,0,0,7,4,2] [] [] t61602 = true := by
  dsimp only [t61602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99514_ok,t99515_ok,t99516_ok,t99517_ok,t99518_ok]
  decide +kernel
def t61601 : CertTree := (.conflictDup 5 7 8 11)
theorem t61601_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,9,7,8,4,2] [] [] t61601 = true := by
  decide +kernel
def t61600 : CertTree := (.conflictDup 4 6 8 11)
theorem t61600_ok : checkTreeNode 12 85 10 [1,0,0,3,9,5,0,7,8,4,2] [] [] t61600 = true := by
  decide +kernel
def t61599 : CertTree := (.conflictDup 2 4 8 10)
theorem t61599_ok : checkTreeNode 12 85 10 [1,0,9,3,0,5,0,7,8,4,2] [] [] t61599 = true := by
  decide +kernel
def t61598 : CertTree := (.advance 0 2 t99513)
theorem t61598_ok : checkTreeNode 12 85 10 [1,9,0,3,0,5,0,7,8,4,2] [] [] t61598 = true := by
  dsimp only [t61598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99513_ok]
  decide +kernel
def t61597 : CertTree := (.dual 48 [(2,p 0x2e49cc4472906962882),(1,p 0x2641cc3c62905922082),(2,p 0x2241cc3c62904922082),(3,p 0x2239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t61597_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,0,7,8,4,2] [9] [] t61597 = true := by
  decide +kernel
def t61596 : CertTree := (.conflictDup 6 8 8 11)
theorem t61596_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,8,7,9,4,2] [] [] t61596 = true := by
  decide +kernel
def t61595 : CertTree := (.dual 10003 [(526,p 0x172d281693894986962882),(527,p 0xb96940b49c5962882)] [])
theorem t61595_ok : checkTreeNode 12 85 10 [1,0,0,3,9,5,8,7,0,4,2] [] [] t61595 = true := by
  decide +kernel
def t61594 : CertTree := (.branch false t99509 [(1,t99510),(4,t99511),(8,t99512)])
theorem t61594_ok : checkTreeNode 12 85 10 [1,0,9,3,0,5,8,7,0,4,2] [] [] t61594 = true := by
  dsimp only [t61594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99509_ok,t99510_ok,t99511_ok,t99512_ok]
  decide +kernel
def t61593 : CertTree := (.advance 0 2 t99508)
theorem t61593_ok : checkTreeNode 12 85 10 [1,9,0,3,0,5,8,7,0,4,2] [] [] t61593 = true := by
  dsimp only [t61593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99508_ok]
  decide +kernel
def t61592 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t61592_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,8,7,0,4,2] [9] [] t61592 = true := by
  decide +kernel
def t61591 : CertTree := (.conflictDup 4 6 8 10)
theorem t61591_ok : checkTreeNode 12 85 10 [1,0,0,3,8,5,0,7,9,4,2] [] [] t61591 = true := by
  decide +kernel
def t61590 : CertTree := (.conflictDup 3 6 6 8)
theorem t61590_ok : checkTreeNode 12 85 10 [1,0,0,3,8,5,9,7,0,4,2] [] [] t61590 = true := by
  decide +kernel
def t61589 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t61589_ok : checkTreeNode 12 85 10 [1,0,9,3,8,5,0,7,0,4,2] [] [] t61589 = true := by
  decide +kernel
def t61588 : CertTree := (.advance 0 2 t99507)
theorem t61588_ok : checkTreeNode 12 85 10 [1,9,0,3,8,5,0,7,0,4,2] [] [] t61588 = true := by
  dsimp only [t61588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99507_ok]
  decide +kernel
def t61587 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t61587_ok : checkTreeNode 12 85 10 [1,0,0,3,8,5,0,7,0,4,2] [9] [] t61587 = true := by
  decide +kernel
def t61586 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t61586_ok : checkTreeNode 12 85 10 [1,0,8,3,0,5,0,7,9,4,2] [] [] t61586 = true := by
  decide +kernel
def t61585 : CertTree := (.branch false t99503 [(1,t99504),(4,t99505),(8,t99506)])
theorem t61585_ok : checkTreeNode 12 85 10 [1,0,8,3,0,5,9,7,0,4,2] [] [] t61585 = true := by
  dsimp only [t61585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99503_ok,t99504_ok,t99505_ok,t99506_ok]
  decide +kernel
def t61584 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t61584_ok : checkTreeNode 12 85 10 [1,0,8,3,9,5,0,7,0,4,2] [] [] t61584 = true := by
  decide +kernel
def t61583 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] [])
theorem t61583_ok : checkTreeNode 12 85 10 [1,9,8,3,0,5,0,7,0,4,2] [] [] t61583 = true := by
  decide +kernel
def t61582 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t61582_ok : checkTreeNode 12 85 10 [1,0,8,3,0,5,0,7,0,4,2] [9] [] t61582 = true := by
  decide +kernel
def t61581 : CertTree := (.branch false t99498 [(2,t99499),(4,t99500),(6,t99501),(8,t99502)])
theorem t61581_ok : checkTreeNode 12 85 10 [1,8,0,3,0,5,0,7,0,4,2] [] [] t61581 = true := by
  dsimp only [t61581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99498_ok,t99499_ok,t99500_ok,t99501_ok,t99502_ok]
  decide +kernel
def t61580 : CertTree := (.conflictDup 6 8 8 11)
theorem t61580_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,7,8,9,4,2] [] [] t61580 = true := by
  decide +kernel
def t61579 : CertTree := (.conflictDup 3 5 5 7)
theorem t61579_ok : checkTreeNode 12 85 10 [1,0,0,3,9,5,7,8,0,4,2] [] [] t61579 = true := by
  decide +kernel
def t61578 : CertTree := (.conflictDup 2 4 5 7)
theorem t61578_ok : checkTreeNode 12 85 10 [1,0,9,3,0,5,7,8,0,4,2] [] [] t61578 = true := by
  decide +kernel
def t61577 : CertTree := (.advance 0 2 t99497)
theorem t61577_ok : checkTreeNode 12 85 10 [1,9,0,3,0,5,7,8,0,4,2] [] [] t61577 = true := by
  dsimp only [t61577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99497_ok]
  decide +kernel
def t61576 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t61576_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,7,8,0,4,2] [9] [] t61576 = true := by
  decide +kernel
def t61575 : CertTree := (.branch false t99493 [(1,t99494),(4,t99495),(7,t99496)])
theorem t61575_ok : checkTreeNode 12 85 10 [1,0,8,3,0,5,7,0,9,4,2] [] [] t61575 = true := by
  dsimp only [t61575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99493_ok,t99494_ok,t99495_ok,t99496_ok]
  decide +kernel
def t61574 : CertTree := (.branch false t99489 [(1,t99490),(4,t99491),(8,t99492)])
theorem t61574_ok : checkTreeNode 12 85 10 [1,0,8,3,0,5,7,9,0,4,2] [] [] t61574 = true := by
  dsimp only [t61574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99489_ok,t99490_ok,t99491_ok,t99492_ok]
  decide +kernel
def t61573 : CertTree := (.conflictDup 3 5 5 7)
theorem t61573_ok : checkTreeNode 12 85 10 [1,0,8,3,9,5,7,0,0,4,2] [] [] t61573 = true := by
  decide +kernel
def t61572 : CertTree := (.advance 0 2 t99488)
theorem t61572_ok : checkTreeNode 12 85 10 [1,9,8,3,0,5,7,0,0,4,2] [] [] t61572 = true := by
  dsimp only [t61572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99488_ok]
  decide +kernel
def t61571 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t61571_ok : checkTreeNode 12 85 10 [1,0,8,3,0,5,7,0,0,4,2] [9] [] t61571 = true := by
  decide +kernel
def t61570 : CertTree := (.branch false t99483 [(2,t99484),(4,t99485),(7,t99486),(8,t99487)])
theorem t61570_ok : checkTreeNode 12 85 10 [1,8,0,3,0,5,7,0,0,4,2] [] [] t61570 = true := by
  dsimp only [t61570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99483_ok,t99484_ok,t99485_ok,t99486_ok,t99487_ok]
  decide +kernel
def t61569 : CertTree := (.conflictDup 3 6 8 11)
theorem t61569_ok : checkTreeNode 12 85 10 [1,0,0,3,7,5,0,8,9,4,2] [] [] t61569 = true := by
  decide +kernel
def t61568 : CertTree := (.dual 10003 [(526,p 0x172d281693894986962882),(527,p 0xb96940b49c5962882)] [])
theorem t61568_ok : checkTreeNode 12 85 10 [1,0,0,3,7,5,9,8,0,4,2] [] [] t61568 = true := by
  decide +kernel
def t61567 : CertTree := (.conflictDup 2 4 4 6)
theorem t61567_ok : checkTreeNode 12 85 10 [1,0,9,3,7,5,0,8,0,4,2] [] [] t61567 = true := by
  decide +kernel
def t61566 : CertTree := (.conflictDup 0 2 3 5)
theorem t61566_ok : checkTreeNode 12 85 10 [1,9,0,3,7,5,0,8,0,4,2] [] [] t61566 = true := by
  decide +kernel
def t61565 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t61565_ok : checkTreeNode 12 85 10 [1,0,0,3,7,5,0,8,0,4,2] [9] [] t61565 = true := by
  decide +kernel
def t61564 : CertTree := (.advance 3 5 t99482)
theorem t61564_ok : checkTreeNode 12 85 10 [1,8,0,3,7,5,0,0,0,4,2] [] [] t61564 = true := by
  dsimp only [t61564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99482_ok]
  decide +kernel
def t61563 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t61563_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,0,9,8,4,2] [] [] t61563 = true := by
  decide +kernel
def t61562 : CertTree := (.conflictDup 5 7 8 11)
theorem t61562_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,9,0,8,4,2] [] [] t61562 = true := by
  decide +kernel
def t61561 : CertTree := (.conflictDup 4 6 8 11)
theorem t61561_ok : checkTreeNode 12 85 10 [1,0,7,3,9,5,0,0,8,4,2] [] [] t61561 = true := by
  decide +kernel
def t61560 : CertTree := (.conflictDup 0 2 2 4)
theorem t61560_ok : checkTreeNode 12 85 10 [1,9,7,3,0,5,0,0,8,4,2] [] [] t61560 = true := by
  decide +kernel
def t61559 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t61559_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,0,0,8,4,2] [9] [] t61559 = true := by
  decide +kernel
def t61558 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t61558_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,0,8,9,4,2] [] [] t61558 = true := by
  decide +kernel
def t61557 : CertTree := (.advance 2 4 t99481)
theorem t61557_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,9,8,0,4,2] [] [] t61557 = true := by
  dsimp only [t61557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99481_ok]
  decide +kernel
def t61556 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t61556_ok : checkTreeNode 12 85 10 [1,0,7,3,9,5,0,8,0,4,2] [] [] t61556 = true := by
  decide +kernel
def t61555 : CertTree := (.conflictDup 0 2 2 4)
theorem t61555_ok : checkTreeNode 12 85 10 [1,9,7,3,0,5,0,8,0,4,2] [] [] t61555 = true := by
  decide +kernel
def t61554 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t61554_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,0,8,0,4,2] [9] [] t61554 = true := by
  decide +kernel
def t61553 : CertTree := (.conflictDup 5 7 8 10)
theorem t61553_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,8,0,9,4,2] [] [] t61553 = true := by
  decide +kernel
def t61552 : CertTree := (.advance 2 4 t99480)
theorem t61552_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,8,9,0,4,2] [] [] t61552 = true := by
  dsimp only [t61552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99480_ok]
  decide +kernel
def t61551 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t61551_ok : checkTreeNode 12 85 10 [1,0,7,3,9,5,8,0,0,4,2] [] [] t61551 = true := by
  decide +kernel
def t61550 : CertTree := (.conflictDup 0 2 2 4)
theorem t61550_ok : checkTreeNode 12 85 10 [1,9,7,3,0,5,8,0,0,4,2] [] [] t61550 = true := by
  decide +kernel
def t61549 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t61549_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,8,0,0,4,2] [9] [] t61549 = true := by
  decide +kernel
def t61548 : CertTree := (.branch false t99475 [(2,t99476),(4,t99477),(6,t99478),(7,t99479)])
theorem t61548_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,0,0,9,4,2] [] [] t61548 = true := by
  dsimp only [t61548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99475_ok,t99476_ok,t99477_ok,t99478_ok,t99479_ok]
  decide +kernel
def t61547 : CertTree := (.branch false t99470 [(2,t99471),(4,t99472),(6,t99473),(8,t99474)])
theorem t61547_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,0,9,0,4,2] [] [] t61547 = true := by
  dsimp only [t61547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99470_ok,t99471_ok,t99472_ok,t99473_ok,t99474_ok]
  decide +kernel
def t61546 : CertTree := (.branch false t99465 [(2,t99466),(4,t99467),(7,t99468),(8,t99469)])
theorem t61546_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,9,0,0,4,2] [] [] t61546 = true := by
  dsimp only [t61546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99465_ok,t99466_ok,t99467_ok,t99468_ok,t99469_ok]
  decide +kernel
def t61545 : CertTree := (.branch false t99460 [(2,t99461),(6,t99462),(7,t99463),(8,t99464)])
theorem t61545_ok : checkTreeNode 12 85 10 [1,7,0,3,9,5,0,0,0,4,2] [] [] t61545 = true := by
  dsimp only [t61545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99460_ok,t99461_ok,t99462_ok,t99463_ok,t99464_ok]
  decide +kernel
def t61544 : CertTree := (.dual 4 [(1,p 0x174d120e61a3148)] [])
theorem t61544_ok : checkTreeNode 12 85 10 [1,7,9,3,0,5,0,0,0,4,2] [] [] t61544 = true := by
  decide +kernel
def t61543 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t61543_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,0,0,0,4,2] [9] [] t61543 = true := by
  decide +kernel
def t32709 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t32709_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,0,8,7,4,2] [] [] t32709 = true := by
  decide +kernel
def t32708 : CertTree := (.conflictDup 5 7 8 11)
theorem t32708_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,8,0,7,4,2] [] [] t32708 = true := by
  decide +kernel
def t32707 : CertTree := (.conflictDup 4 6 8 11)
theorem t32707_ok : checkTreeNode 12 85 9 [1,0,0,3,8,5,0,0,7,4,2] [] [] t32707 = true := by
  decide +kernel
def t32706 : CertTree := (.conflictDup 2 4 8 10)
theorem t32706_ok : checkTreeNode 12 85 9 [1,0,8,3,0,5,0,0,7,4,2] [] [] t32706 = true := by
  decide +kernel
def t32705 : CertTree := (.advance 0 2 t61602)
theorem t32705_ok : checkTreeNode 12 85 9 [1,8,0,3,0,5,0,0,7,4,2] [] [] t32705 = true := by
  dsimp only [t32705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61602_ok]
  decide +kernel
def t32704 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t32704_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,0,0,7,4,2] [8] [] t32704 = true := by
  decide +kernel
def t32703 : CertTree := (.branch false t61597 [(1,t61598),(2,t61599),(4,t61600),(6,t61601)])
theorem t32703_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,0,7,8,4,2] [] [] t32703 = true := by
  dsimp only [t32703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61597_ok,t61598_ok,t61599_ok,t61600_ok,t61601_ok]
  decide +kernel
def t32702 : CertTree := (.branch false t61592 [(1,t61593),(2,t61594),(4,t61595),(8,t61596)])
theorem t32702_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,8,7,0,4,2] [] [] t32702 = true := by
  dsimp only [t32702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61592_ok,t61593_ok,t61594_ok,t61595_ok,t61596_ok]
  decide +kernel
def t32701 : CertTree := (.branch false t61587 [(1,t61588),(2,t61589),(6,t61590),(8,t61591)])
theorem t32701_ok : checkTreeNode 12 85 9 [1,0,0,3,8,5,0,7,0,4,2] [] [] t32701 = true := by
  dsimp only [t32701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61587_ok,t61588_ok,t61589_ok,t61590_ok,t61591_ok]
  decide +kernel
def t32700 : CertTree := (.branch false t61582 [(1,t61583),(4,t61584),(6,t61585),(8,t61586)])
theorem t32700_ok : checkTreeNode 12 85 9 [1,0,8,3,0,5,0,7,0,4,2] [] [] t32700 = true := by
  dsimp only [t32700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61582_ok,t61583_ok,t61584_ok,t61585_ok,t61586_ok]
  decide +kernel
def t32699 : CertTree := (.advance 0 2 t61581)
theorem t32699_ok : checkTreeNode 12 85 9 [1,8,0,3,0,5,0,7,0,4,2] [] [] t32699 = true := by
  dsimp only [t32699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61581_ok]
  decide +kernel
def t32698 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t32698_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,0,7,0,4,2] [8] [] t32698 = true := by
  decide +kernel
def t32697 : CertTree := (.conflictDup 5 7 8 10)
theorem t32697_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,7,0,8,4,2] [] [] t32697 = true := by
  decide +kernel
def t32696 : CertTree := (.branch false t61576 [(1,t61577),(2,t61578),(4,t61579),(8,t61580)])
theorem t32696_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,7,8,0,4,2] [] [] t32696 = true := by
  dsimp only [t32696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61576_ok,t61577_ok,t61578_ok,t61579_ok,t61580_ok]
  decide +kernel
def t32695 : CertTree := (.dual 9998 [(403,p 0xbae5a0e290610828841079a3082),(242,p 0x2e99083884185922082),(1532,p 0x1744841c48a1082),(726,p 0x21080a1082)] [])
theorem t32695_ok : checkTreeNode 12 85 9 [1,0,0,3,8,5,7,0,0,4,2] [] [] t32695 = true := by
  decide +kernel
def t32694 : CertTree := (.branch false t61571 [(1,t61572),(4,t61573),(7,t61574),(8,t61575)])
theorem t32694_ok : checkTreeNode 12 85 9 [1,0,8,3,0,5,7,0,0,4,2] [] [] t32694 = true := by
  dsimp only [t32694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61571_ok,t61572_ok,t61573_ok,t61574_ok,t61575_ok]
  decide +kernel
def t32693 : CertTree := (.advance 0 2 t61570)
theorem t32693_ok : checkTreeNode 12 85 9 [1,8,0,3,0,5,7,0,0,4,2] [] [] t32693 = true := by
  dsimp only [t32693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61570_ok]
  decide +kernel
def t32692 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t32692_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,7,0,0,4,2] [8] [] t32692 = true := by
  decide +kernel
def t32691 : CertTree := (.conflictDup 4 6 8 10)
theorem t32691_ok : checkTreeNode 12 85 9 [1,0,0,3,7,5,0,0,8,4,2] [] [] t32691 = true := by
  decide +kernel
def t32690 : CertTree := (.branch false t61565 [(1,t61566),(2,t61567),(6,t61568),(8,t61569)])
theorem t32690_ok : checkTreeNode 12 85 9 [1,0,0,3,7,5,0,8,0,4,2] [] [] t32690 = true := by
  dsimp only [t32690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61565_ok,t61566_ok,t61567_ok,t61568_ok,t61569_ok]
  decide +kernel
def t32689 : CertTree := (.dual 10001 [(625,p 0xbae5a0e290610828841079a3082),(1042,p 0x5c842038a1082),(833,p 0x842038a1082)] [])
theorem t32689_ok : checkTreeNode 12 85 9 [1,0,0,3,7,5,8,0,0,4,2] [] [] t32689 = true := by
  decide +kernel
def t32688 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t32688_ok : checkTreeNode 12 85 9 [1,0,8,3,7,5,0,0,0,4,2] [] [] t32688 = true := by
  decide +kernel
def t32687 : CertTree := (.advance 0 2 t61564)
theorem t32687_ok : checkTreeNode 12 85 9 [1,8,0,3,7,5,0,0,0,4,2] [] [] t32687 = true := by
  dsimp only [t32687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61564_ok]
  decide +kernel
def t32686 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t32686_ok : checkTreeNode 12 85 9 [1,0,0,3,7,5,0,0,0,4,2] [8] [] t32686 = true := by
  decide +kernel
def t32685 : CertTree := (.branch false t61559 [(1,t61560),(4,t61561),(6,t61562),(7,t61563)])
theorem t32685_ok : checkTreeNode 12 85 9 [1,0,7,3,0,5,0,0,8,4,2] [] [] t32685 = true := by
  dsimp only [t32685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61559_ok,t61560_ok,t61561_ok,t61562_ok,t61563_ok]
  decide +kernel
def t32684 : CertTree := (.branch false t61554 [(1,t61555),(4,t61556),(6,t61557),(8,t61558)])
theorem t32684_ok : checkTreeNode 12 85 9 [1,0,7,3,0,5,0,8,0,4,2] [] [] t32684 = true := by
  dsimp only [t32684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61554_ok,t61555_ok,t61556_ok,t61557_ok,t61558_ok]
  decide +kernel
def t32683 : CertTree := (.branch false t61549 [(1,t61550),(4,t61551),(7,t61552),(8,t61553)])
theorem t32683_ok : checkTreeNode 12 85 9 [1,0,7,3,0,5,8,0,0,4,2] [] [] t32683 = true := by
  dsimp only [t32683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61549_ok,t61550_ok,t61551_ok,t61552_ok,t61553_ok]
  decide +kernel
def t32682 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t32682_ok : checkTreeNode 12 85 9 [1,0,7,3,8,5,0,0,0,4,2] [] [] t32682 = true := by
  decide +kernel
def t32681 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t32681_ok : checkTreeNode 12 85 9 [1,8,7,3,0,5,0,0,0,4,2] [] [] t32681 = true := by
  decide +kernel
def t32680 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t32680_ok : checkTreeNode 12 85 9 [1,0,7,3,0,5,0,0,0,4,2] [8] [] t32680 = true := by
  decide +kernel
def t32679 : CertTree := (.branch false t61543 [(2,t61544),(4,t61545),(6,t61546),(7,t61547),(8,t61548)])
theorem t32679_ok : checkTreeNode 12 85 9 [1,7,0,3,0,5,0,0,0,4,2] [] [] t32679 = true := by
  dsimp only [t32679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61543_ok,t61544_ok,t61545_ok,t61546_ok,t61547_ok,t61548_ok]
  decide +kernel
def t16416 : CertTree := (.branch false t32704 [(1,t32705),(2,t32706),(4,t32707),(6,t32708),(7,t32709)])
theorem t16416_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,0,7,4,2] [] [] t16416 = true := by
  dsimp only [t16416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32704_ok,t32705_ok,t32706_ok,t32707_ok,t32708_ok,t32709_ok]
  decide +kernel
def t16415 : CertTree := (.branch false t32698 [(1,t32699),(2,t32700),(4,t32701),(6,t32702),(8,t32703)])
theorem t16415_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,7,0,4,2] [] [] t16415 = true := by
  dsimp only [t16415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32698_ok,t32699_ok,t32700_ok,t32701_ok,t32702_ok,t32703_ok]
  decide +kernel
def t16414 : CertTree := (.branch false t32692 [(1,t32693),(2,t32694),(4,t32695),(7,t32696),(8,t32697)])
theorem t16414_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,7,0,0,4,2] [] [] t16414 = true := by
  dsimp only [t16414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32692_ok,t32693_ok,t32694_ok,t32695_ok,t32696_ok,t32697_ok]
  decide +kernel
def t16413 : CertTree := (.branch false t32686 [(1,t32687),(2,t32688),(6,t32689),(7,t32690),(8,t32691)])
theorem t16413_ok : checkTreeNode 12 85 8 [1,0,0,3,7,5,0,0,0,4,2] [] [] t16413 = true := by
  dsimp only [t16413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32686_ok,t32687_ok,t32688_ok,t32689_ok,t32690_ok,t32691_ok]
  decide +kernel
def t16412 : CertTree := (.branch false t32680 [(1,t32681),(4,t32682),(6,t32683),(7,t32684),(8,t32685)])
theorem t16412_ok : checkTreeNode 12 85 8 [1,0,7,3,0,5,0,0,0,4,2] [] [] t16412 = true := by
  dsimp only [t16412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32680_ok,t32681_ok,t32682_ok,t32683_ok,t32684_ok,t32685_ok]
  decide +kernel
def t16411 : CertTree := (.advance 0 2 t32679)
theorem t16411_ok : checkTreeNode 12 85 8 [1,7,0,3,0,5,0,0,0,4,2] [] [] t16411 = true := by
  dsimp only [t16411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32679_ok]
  decide +kernel
def t16410 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t16410_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,0,0,4,2] [7] [] t16410 = true := by
  decide +kernel
def t7614 : CertTree := (.branch false t16410 [(1,t16411),(2,t16412),(4,t16413),(6,t16414),(7,t16415),(8,t16416)])
theorem t7614_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,0,0,0,4,2] [] [] t7614 = true := by
  dsimp only [t7614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16410_ok,t16411_ok,t16412_ok,t16413_ok,t16414_ok,t16415_ok,t16416_ok]
  decide +kernel
def t2949 : CertTree := (.advance 9 11 t7614)
theorem t2949_ok : checkTreeNode 12 85 6 [1,0,0,3,0,5,0,0,0,4,2] [] [] t2949 = true := by
  dsimp only [t2949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7614_ok]
  decide +kernel
end Pure12L85
