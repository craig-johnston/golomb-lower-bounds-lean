import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201033 : CertTree := (.conflictDup 3 6 8 10)
theorem t201033_ok : checkTreeNode 12 85 14 [2,6,0,1,11,5,10,9,13,4,3] [] [] t201033 = true := by
  decide +kernel
def t201032 : CertTree := (.conflictDup 1 3 6 8)
theorem t201032_ok : checkTreeNode 12 85 14 [2,6,13,1,11,5,10,9,0,4,3] [] [] t201032 = true := by
  decide +kernel
def t201031 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201031_ok : checkTreeNode 12 85 14 [2,6,0,1,11,5,10,9,0,4,3] [13] [] t201031 = true := by
  decide +kernel
def t201030 : CertTree := (.conflictDup 5 7 8 10)
theorem t201030_ok : checkTreeNode 12 85 14 [2,6,0,1,10,5,12,9,13,4,3] [] [] t201030 = true := by
  decide +kernel
def t201029 : CertTree := (.conflictDup 0 3 6 8)
theorem t201029_ok : checkTreeNode 12 85 14 [2,6,13,1,10,5,12,9,0,4,3] [] [] t201029 = true := by
  decide +kernel
def t201028 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201028_ok : checkTreeNode 12 85 14 [2,6,0,1,10,5,12,9,0,4,3] [13] [] t201028 = true := by
  decide +kernel
def t201027 : CertTree := (.conflictDup 3 6 8 10)
theorem t201027_ok : checkTreeNode 12 85 14 [2,6,0,1,11,5,9,10,13,4,3] [] [] t201027 = true := by
  decide +kernel
def t201026 : CertTree := (.conflictDup 1 3 6 8)
theorem t201026_ok : checkTreeNode 12 85 14 [2,6,13,1,11,5,9,10,0,4,3] [] [] t201026 = true := by
  decide +kernel
def t201025 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201025_ok : checkTreeNode 12 85 14 [2,6,0,1,11,5,9,10,0,4,3] [13] [] t201025 = true := by
  decide +kernel
def t201024 : CertTree := (.conflictDup 3 7 7 9)
theorem t201024_ok : checkTreeNode 12 85 14 [2,6,0,1,10,5,9,12,13,4,3] [] [] t201024 = true := by
  decide +kernel
def t201023 : CertTree := (.conflictDup 0 3 6 8)
theorem t201023_ok : checkTreeNode 12 85 14 [2,6,13,1,10,5,9,12,0,4,3] [] [] t201023 = true := by
  decide +kernel
def t201022 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201022_ok : checkTreeNode 12 85 14 [2,6,0,1,10,5,9,12,0,4,3] [13] [] t201022 = true := by
  decide +kernel
def t201021 : CertTree := (.conflictDup 4 7 7 10)
theorem t201021_ok : checkTreeNode 12 85 14 [2,6,0,1,9,5,13,11,12,4,3] [] [] t201021 = true := by
  decide +kernel
def t201020 : CertTree := (.conflictDup 1 3 8 11)
theorem t201020_ok : checkTreeNode 12 85 14 [2,6,13,1,9,5,0,11,12,4,3] [] [] t201020 = true := by
  decide +kernel
def t201019 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201019_ok : checkTreeNode 12 85 14 [2,6,0,1,9,5,0,11,12,4,3] [13] [] t201019 = true := by
  decide +kernel
def t201018 : CertTree := (.conflictDup 5 7 8 10)
theorem t201018_ok : checkTreeNode 12 85 14 [2,6,0,1,9,5,12,11,13,4,3] [] [] t201018 = true := by
  decide +kernel
def t201017 : CertTree := (.conflictDup 2 5 6 8)
theorem t201017_ok : checkTreeNode 12 85 14 [2,6,13,1,9,5,12,11,0,4,3] [] [] t201017 = true := by
  decide +kernel
def t201016 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201016_ok : checkTreeNode 12 85 14 [2,6,0,1,9,5,12,11,0,4,3] [13] [] t201016 = true := by
  decide +kernel
def t201015 : CertTree := (.conflictDup 4 7 7 9)
theorem t201015_ok : checkTreeNode 12 85 14 [2,6,0,1,9,5,11,12,13,4,3] [] [] t201015 = true := by
  decide +kernel
def t201014 : CertTree := (.conflictDup 2 5 6 8)
theorem t201014_ok : checkTreeNode 12 85 14 [2,6,13,1,9,5,11,12,0,4,3] [] [] t201014 = true := by
  decide +kernel
def t201013 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201013_ok : checkTreeNode 12 85 14 [2,6,0,1,9,5,11,12,0,4,3] [13] [] t201013 = true := by
  decide +kernel
def t185167 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t185167_ok : checkTreeNode 12 85 13 [2,8,0,1,0,5,6,12,9,4,3] [] [] t185167 = true := by
  decide +kernel
def t185166 : CertTree := (.conflictDup 3 5 8 10)
theorem t185166_ok : checkTreeNode 12 85 13 [2,8,0,1,12,5,6,0,9,4,3] [] [] t185166 = true := by
  decide +kernel
def t185165 : CertTree := (.conflictDup 2 4 8 10)
theorem t185165_ok : checkTreeNode 12 85 13 [2,8,12,1,0,5,6,0,9,4,3] [] [] t185165 = true := by
  decide +kernel
def t185164 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185164_ok : checkTreeNode 12 85 13 [2,8,0,1,0,5,6,0,9,4,3] [12] [] t185164 = true := by
  decide +kernel
def t185163 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t185163_ok : checkTreeNode 12 85 13 [2,8,0,1,0,5,6,9,12,4,3] [] [] t185163 = true := by
  decide +kernel
def t185162 : CertTree := (.dual 10003 [(566,p 0x172d2816938b4985a4a3c718830c2),(189,p 0x5cb4a0524e34618828c2)] [])
theorem t185162_ok : checkTreeNode 12 85 13 [2,8,0,1,12,5,6,9,0,4,3] [] [] t185162 = true := by
  decide +kernel
def t185161 : CertTree := (.conflictDup 1 3 5 8)
theorem t185161_ok : checkTreeNode 12 85 13 [2,8,12,1,0,5,6,9,0,4,3] [] [] t185161 = true := by
  decide +kernel
def t185160 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t185160_ok : checkTreeNode 12 85 13 [2,8,0,1,0,5,6,9,0,4,3] [12] [] t185160 = true := by
  decide +kernel
def t185159 : CertTree := (.conflictDup 3 5 8 10)
theorem t185159_ok : checkTreeNode 12 85 13 [2,6,0,1,12,5,10,11,9,4,3] [] [] t185159 = true := by
  decide +kernel
def t185158 : CertTree := (.conflictDup 2 4 8 10)
theorem t185158_ok : checkTreeNode 12 85 13 [2,6,12,1,0,5,10,11,9,4,3] [] [] t185158 = true := by
  decide +kernel
def t185157 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185157_ok : checkTreeNode 12 85 13 [2,6,0,1,0,5,10,11,9,4,3] [12] [] t185157 = true := by
  decide +kernel
def t185156 : CertTree := (.conflictDup 4 6 8 11)
theorem t185156_ok : checkTreeNode 12 85 13 [2,6,0,1,12,5,11,9,10,4,3] [] [] t185156 = true := by
  decide +kernel
def t185155 : CertTree := (.conflictDup 1 4 7 9)
theorem t185155_ok : checkTreeNode 12 85 13 [2,6,12,1,0,5,11,9,10,4,3] [] [] t185155 = true := by
  decide +kernel
def t185154 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185154_ok : checkTreeNode 12 85 13 [2,6,0,1,0,5,11,9,10,4,3] [12] [] t185154 = true := by
  decide +kernel
def t185153 : CertTree := (.branch false t201031 [(2,t201032),(8,t201033)])
theorem t185153_ok : checkTreeNode 12 85 13 [2,6,0,1,11,5,10,9,0,4,3] [] [] t185153 = true := by
  dsimp only [t185153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201031_ok,t201032_ok,t201033_ok]
  decide +kernel
def t185152 : CertTree := (.conflictDup 3 6 8 10)
theorem t185152_ok : checkTreeNode 12 85 13 [2,6,0,1,10,5,0,9,12,4,3] [] [] t185152 = true := by
  decide +kernel
def t185151 : CertTree := (.branch false t201028 [(2,t201029),(8,t201030)])
theorem t185151_ok : checkTreeNode 12 85 13 [2,6,0,1,10,5,12,9,0,4,3] [] [] t185151 = true := by
  dsimp only [t185151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201028_ok,t201029_ok,t201030_ok]
  decide +kernel
def t185150 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t185150_ok : checkTreeNode 12 85 13 [2,6,12,1,10,5,0,9,0,4,3] [] [] t185150 = true := by
  decide +kernel
def t185149 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185149_ok : checkTreeNode 12 85 13 [2,6,0,1,10,5,0,9,0,4,3] [12] [] t185149 = true := by
  decide +kernel
def t185148 : CertTree := (.conflictDup 3 6 8 11)
theorem t185148_ok : checkTreeNode 12 85 13 [2,6,0,1,12,5,9,10,11,4,3] [] [] t185148 = true := by
  decide +kernel
def t185147 : CertTree := (.conflictDup 1 3 8 11)
theorem t185147_ok : checkTreeNode 12 85 13 [2,6,12,1,0,5,9,10,11,4,3] [] [] t185147 = true := by
  decide +kernel
def t185146 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185146_ok : checkTreeNode 12 85 13 [2,6,0,1,0,5,9,10,11,4,3] [12] [] t185146 = true := by
  decide +kernel
def t185145 : CertTree := (.branch false t201025 [(2,t201026),(8,t201027)])
theorem t185145_ok : checkTreeNode 12 85 13 [2,6,0,1,11,5,9,10,0,4,3] [] [] t185145 = true := by
  dsimp only [t185145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201025_ok,t201026_ok,t201027_ok]
  decide +kernel
def t185144 : CertTree := (.conflictDup 3 6 8 10)
theorem t185144_ok : checkTreeNode 12 85 13 [2,6,0,1,10,5,9,0,12,4,3] [] [] t185144 = true := by
  decide +kernel
def t185143 : CertTree := (.branch false t201022 [(2,t201023),(8,t201024)])
theorem t185143_ok : checkTreeNode 12 85 13 [2,6,0,1,10,5,9,12,0,4,3] [] [] t185143 = true := by
  dsimp only [t185143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201022_ok,t201023_ok,t201024_ok]
  decide +kernel
def t185142 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t185142_ok : checkTreeNode 12 85 13 [2,6,12,1,10,5,9,0,0,4,3] [] [] t185142 = true := by
  decide +kernel
def t185141 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185141_ok : checkTreeNode 12 85 13 [2,6,0,1,10,5,9,0,0,4,3] [12] [] t185141 = true := by
  decide +kernel
def t185140 : CertTree := (.branch false t201019 [(2,t201020),(6,t201021)])
theorem t185140_ok : checkTreeNode 12 85 13 [2,6,0,1,9,5,0,11,12,4,3] [] [] t185140 = true := by
  dsimp only [t185140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201019_ok,t201020_ok,t201021_ok]
  decide +kernel
def t185139 : CertTree := (.branch false t201016 [(2,t201017),(8,t201018)])
theorem t185139_ok : checkTreeNode 12 85 13 [2,6,0,1,9,5,12,11,0,4,3] [] [] t185139 = true := by
  dsimp only [t185139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201016_ok,t201017_ok,t201018_ok]
  decide +kernel
def t185138 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t185138_ok : checkTreeNode 12 85 13 [2,6,12,1,9,5,0,11,0,4,3] [] [] t185138 = true := by
  decide +kernel
def t185137 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185137_ok : checkTreeNode 12 85 13 [2,6,0,1,9,5,0,11,0,4,3] [12] [] t185137 = true := by
  decide +kernel
def t185136 : CertTree := (.conflictDup 5 7 8 10)
theorem t185136_ok : checkTreeNode 12 85 13 [2,6,0,1,9,5,11,0,12,4,3] [] [] t185136 = true := by
  decide +kernel
def t185135 : CertTree := (.branch false t201013 [(2,t201014),(8,t201015)])
theorem t185135_ok : checkTreeNode 12 85 13 [2,6,0,1,9,5,11,12,0,4,3] [] [] t185135 = true := by
  dsimp only [t185135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201013_ok,t201014_ok,t201015_ok]
  decide +kernel
def t185134 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t185134_ok : checkTreeNode 12 85 13 [2,6,12,1,9,5,11,0,0,4,3] [] [] t185134 = true := by
  decide +kernel
def t185133 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185133_ok : checkTreeNode 12 85 13 [2,6,0,1,9,5,11,0,0,4,3] [12] [] t185133 = true := by
  decide +kernel
def t156245 : CertTree := (.conflictDup 6 8 8 10)
theorem t156245_ok : checkTreeNode 12 85 12 [2,8,0,1,0,5,9,6,11,4,3] [] [] t156245 = true := by
  decide +kernel
def t156244 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t156244_ok : checkTreeNode 12 85 12 [2,8,0,1,11,5,9,6,0,4,3] [] [] t156244 = true := by
  decide +kernel
def t156243 : CertTree := (.conflictDup 1 4 5 8)
theorem t156243_ok : checkTreeNode 12 85 12 [2,8,11,1,0,5,9,6,0,4,3] [] [] t156243 = true := by
  decide +kernel
def t156242 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156242_ok : checkTreeNode 12 85 12 [2,8,0,1,0,5,9,6,0,4,3] [11] [] t156242 = true := by
  decide +kernel
def t156241 : CertTree := (.branch false t185164 [(2,t185165),(4,t185166),(7,t185167)])
theorem t156241_ok : checkTreeNode 12 85 12 [2,8,0,1,0,5,6,0,9,4,3] [] [] t156241 = true := by
  dsimp only [t156241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185164_ok,t185165_ok,t185166_ok,t185167_ok]
  decide +kernel
def t156240 : CertTree := (.branch false t185160 [(2,t185161),(4,t185162),(8,t185163)])
theorem t156240_ok : checkTreeNode 12 85 12 [2,8,0,1,0,5,6,9,0,4,3] [] [] t156240 = true := by
  dsimp only [t156240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185160_ok,t185161_ok,t185162_ok,t185163_ok]
  decide +kernel
def t156239 : CertTree := (.conflictDup 5 7 8 11)
theorem t156239_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,11,10,9,4,3] [] [] t156239 = true := by
  decide +kernel
def t156238 : CertTree := (.conflictDup 4 6 8 11)
theorem t156238_ok : checkTreeNode 12 85 12 [2,6,0,1,11,5,0,10,9,4,3] [] [] t156238 = true := by
  decide +kernel
def t156237 : CertTree := (.conflictDup 0 3 7 9)
theorem t156237_ok : checkTreeNode 12 85 12 [2,6,11,1,0,5,0,10,9,4,3] [] [] t156237 = true := by
  decide +kernel
def t156236 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156236_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,0,10,9,4,3] [11] [] t156236 = true := by
  decide +kernel
def t156235 : CertTree := (.branch false t185157 [(2,t185158),(4,t185159)])
theorem t156235_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,10,11,9,4,3] [] [] t156235 = true := by
  dsimp only [t156235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185157_ok,t185158_ok,t185159_ok]
  decide +kernel
def t156234 : CertTree := (.conflictDup 4 6 8 11)
theorem t156234_ok : checkTreeNode 12 85 12 [2,6,0,1,11,5,10,0,9,4,3] [] [] t156234 = true := by
  decide +kernel
def t156233 : CertTree := (.dual 10000 [(1667,p 0x22420e21061a2948),(1666,p 0x44841c314a),(1667,p 0x8420294a)] [])
theorem t156233_ok : checkTreeNode 12 85 12 [2,6,11,1,0,5,10,0,9,4,3] [] [] t156233 = true := by
  decide +kernel
def t156232 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156232_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,10,0,9,4,3] [11] [] t156232 = true := by
  decide +kernel
def t156231 : CertTree := (.branch false t185154 [(2,t185155),(4,t185156)])
theorem t156231_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,11,9,10,4,3] [] [] t156231 = true := by
  dsimp only [t156231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185154_ok,t185155_ok,t185156_ok]
  decide +kernel
def t156230 : CertTree := (.conflictDup 3 6 8 11)
theorem t156230_ok : checkTreeNode 12 85 12 [2,6,0,1,11,5,0,9,10,4,3] [] [] t156230 = true := by
  decide +kernel
def t156229 : CertTree := (.conflictDup 1 3 8 11)
theorem t156229_ok : checkTreeNode 12 85 12 [2,6,11,1,0,5,0,9,10,4,3] [] [] t156229 = true := by
  decide +kernel
def t156228 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156228_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,0,9,10,4,3] [11] [] t156228 = true := by
  decide +kernel
def t156227 : CertTree := (.conflictDup 5 7 8 10)
theorem t156227_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,10,9,11,4,3] [] [] t156227 = true := by
  decide +kernel
def t156226 : CertTree := (.advance 3 5 t185153)
theorem t156226_ok : checkTreeNode 12 85 12 [2,6,0,1,11,5,10,9,0,4,3] [] [] t156226 = true := by
  dsimp only [t156226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185153_ok]
  decide +kernel
def t156225 : CertTree := (.conflictDup 0 3 6 8)
theorem t156225_ok : checkTreeNode 12 85 12 [2,6,11,1,0,5,10,9,0,4,3] [] [] t156225 = true := by
  decide +kernel
def t156224 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156224_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,10,9,0,4,3] [11] [] t156224 = true := by
  decide +kernel
def t156223 : CertTree := (.branch false t185149 [(2,t185150),(6,t185151),(8,t185152)])
theorem t156223_ok : checkTreeNode 12 85 12 [2,6,0,1,10,5,0,9,0,4,3] [] [] t156223 = true := by
  dsimp only [t156223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185149_ok,t185150_ok,t185151_ok,t185152_ok]
  decide +kernel
def t156222 : CertTree := (.branch false t185146 [(2,t185147),(4,t185148)])
theorem t156222_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,9,10,11,4,3] [] [] t156222 = true := by
  dsimp only [t156222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185146_ok,t185147_ok,t185148_ok]
  decide +kernel
def t156221 : CertTree := (.advance 3 5 t185145)
theorem t156221_ok : checkTreeNode 12 85 12 [2,6,0,1,11,5,9,10,0,4,3] [] [] t156221 = true := by
  dsimp only [t156221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185145_ok]
  decide +kernel
def t156220 : CertTree := (.conflictDup 0 3 6 8)
theorem t156220_ok : checkTreeNode 12 85 12 [2,6,11,1,0,5,9,10,0,4,3] [] [] t156220 = true := by
  decide +kernel
def t156219 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156219_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,9,10,0,4,3] [11] [] t156219 = true := by
  decide +kernel
def t156218 : CertTree := (.branch false t185141 [(2,t185142),(7,t185143),(8,t185144)])
theorem t156218_ok : checkTreeNode 12 85 12 [2,6,0,1,10,5,9,0,0,4,3] [] [] t156218 = true := by
  dsimp only [t156218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185141_ok,t185142_ok,t185143_ok,t185144_ok]
  decide +kernel
def t156217 : CertTree := (.conflictDup 3 6 8 10)
theorem t156217_ok : checkTreeNode 12 85 12 [2,6,0,1,9,5,0,0,11,4,3] [] [] t156217 = true := by
  decide +kernel
def t156216 : CertTree := (.branch false t185137 [(2,t185138),(6,t185139),(8,t185140)])
theorem t156216_ok : checkTreeNode 12 85 12 [2,6,0,1,9,5,0,11,0,4,3] [] [] t156216 = true := by
  dsimp only [t156216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185137_ok,t185138_ok,t185139_ok,t185140_ok]
  decide +kernel
def t156215 : CertTree := (.branch false t185133 [(2,t185134),(7,t185135),(8,t185136)])
theorem t156215_ok : checkTreeNode 12 85 12 [2,6,0,1,9,5,11,0,0,4,3] [] [] t156215 = true := by
  dsimp only [t156215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185133_ok,t185134_ok,t185135_ok,t185136_ok]
  decide +kernel
def t156214 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t156214_ok : checkTreeNode 12 85 12 [2,6,11,1,9,5,0,0,0,4,3] [] [] t156214 = true := by
  decide +kernel
def t156213 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t156213_ok : checkTreeNode 12 85 12 [2,6,0,1,9,5,0,0,0,4,3] [11] [] t156213 = true := by
  decide +kernel
def t116317 : CertTree := (.branch false t156242 [(2,t156243),(4,t156244),(8,t156245)])
theorem t116317_ok : checkTreeNode 12 85 11 [2,8,0,1,0,5,9,6,0,4,3] [] [] t116317 = true := by
  dsimp only [t116317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156242_ok,t156243_ok,t156244_ok,t156245_ok]
  decide +kernel
def t116316 : CertTree := (.advance 5 7 t156241)
theorem t116316_ok : checkTreeNode 12 85 11 [2,8,0,1,0,5,6,0,9,4,3] [] [] t116316 = true := by
  dsimp only [t116316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156241_ok]
  decide +kernel
def t116315 : CertTree := (.advance 5 7 t156240)
theorem t116315_ok : checkTreeNode 12 85 11 [2,8,0,1,0,5,6,9,0,4,3] [] [] t116315 = true := by
  dsimp only [t116315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156240_ok]
  decide +kernel
def t116314 : CertTree := (.branch false t156236 [(2,t156237),(4,t156238),(6,t156239)])
theorem t116314_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,0,10,9,4,3] [] [] t116314 = true := by
  dsimp only [t116314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156236_ok,t156237_ok,t156238_ok,t156239_ok]
  decide +kernel
def t116313 : CertTree := (.branch false t156232 [(2,t156233),(4,t156234),(7,t156235)])
theorem t116313_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,10,0,9,4,3] [] [] t116313 = true := by
  dsimp only [t116313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156232_ok,t156233_ok,t156234_ok,t156235_ok]
  decide +kernel
def t116312 : CertTree := (.conflictDup 3 6 8 11)
theorem t116312_ok : checkTreeNode 12 85 11 [2,6,0,1,10,5,0,0,9,4,3] [] [] t116312 = true := by
  decide +kernel
def t116311 : CertTree := (.conflictDup 1 3 8 11)
theorem t116311_ok : checkTreeNode 12 85 11 [2,6,10,1,0,5,0,0,9,4,3] [] [] t116311 = true := by
  decide +kernel
def t116310 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116310_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,0,0,9,4,3] [10] [] t116310 = true := by
  decide +kernel
def t116309 : CertTree := (.branch false t156228 [(2,t156229),(4,t156230),(6,t156231)])
theorem t116309_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,0,9,10,4,3] [] [] t116309 = true := by
  dsimp only [t116309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156228_ok,t156229_ok,t156230_ok,t156231_ok]
  decide +kernel
def t116308 : CertTree := (.branch false t156224 [(2,t156225),(4,t156226),(8,t156227)])
theorem t116308_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,10,9,0,4,3] [] [] t116308 = true := by
  dsimp only [t116308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156224_ok,t156225_ok,t156226_ok,t156227_ok]
  decide +kernel
def t116307 : CertTree := (.advance 3 5 t156223)
theorem t116307_ok : checkTreeNode 12 85 11 [2,6,0,1,10,5,0,9,0,4,3] [] [] t116307 = true := by
  dsimp only [t116307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156223_ok]
  decide +kernel
def t116306 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116306_ok : checkTreeNode 12 85 11 [2,6,10,1,0,5,0,9,0,4,3] [] [] t116306 = true := by
  decide +kernel
def t116305 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116305_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,0,9,0,4,3] [10] [] t116305 = true := by
  decide +kernel
def t116304 : CertTree := (.conflictDup 5 7 8 10)
theorem t116304_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,9,0,10,4,3] [] [] t116304 = true := by
  decide +kernel
def t116303 : CertTree := (.branch false t156219 [(2,t156220),(4,t156221),(8,t156222)])
theorem t116303_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,9,10,0,4,3] [] [] t116303 = true := by
  dsimp only [t116303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156219_ok,t156220_ok,t156221_ok,t156222_ok]
  decide +kernel
def t116302 : CertTree := (.advance 3 5 t156218)
theorem t116302_ok : checkTreeNode 12 85 11 [2,6,0,1,10,5,9,0,0,4,3] [] [] t116302 = true := by
  dsimp only [t116302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156218_ok]
  decide +kernel
def t116301 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t116301_ok : checkTreeNode 12 85 11 [2,6,10,1,0,5,9,0,0,4,3] [] [] t116301 = true := by
  decide +kernel
def t116300 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116300_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,9,0,0,4,3] [10] [] t116300 = true := by
  decide +kernel
def t116299 : CertTree := (.branch false t156213 [(2,t156214),(6,t156215),(7,t156216),(8,t156217)])
theorem t116299_ok : checkTreeNode 12 85 11 [2,6,0,1,9,5,0,0,0,4,3] [] [] t116299 = true := by
  dsimp only [t116299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156213_ok,t156214_ok,t156215_ok,t156216_ok,t156217_ok]
  decide +kernel
def t77199 : CertTree := (.dual 10003 [(179,p 0x172ce622414834518828c2),(1071,p 0x1320e61e31482c418820c2),(357,p 0x2239cc34629020c6)] [])
theorem t77199_ok : checkTreeNode 12 85 10 [2,8,0,1,0,5,0,6,9,4,3] [] [] t77199 = true := by
  decide +kernel
def t77198 : CertTree := (.advance 0 2 t116317)
theorem t77198_ok : checkTreeNode 12 85 10 [2,8,0,1,0,5,9,6,0,4,3] [] [] t77198 = true := by
  dsimp only [t77198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116317_ok]
  decide +kernel
def t77197 : CertTree := (.conflictDup 0 2 3 5)
theorem t77197_ok : checkTreeNode 12 85 10 [2,8,0,1,9,5,0,6,0,4,3] [] [] t77197 = true := by
  decide +kernel
def t77196 : CertTree := (.conflictDup 0 2 2 4)
theorem t77196_ok : checkTreeNode 12 85 10 [2,8,9,1,0,5,0,6,0,4,3] [] [] t77196 = true := by
  decide +kernel
def t77195 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77195_ok : checkTreeNode 12 85 10 [2,8,0,1,0,5,0,6,0,4,3] [9] [] t77195 = true := by
  decide +kernel
def t77194 : CertTree := (.conflictDup 6 8 8 11)
theorem t77194_ok : checkTreeNode 12 85 10 [2,0,0,1,0,5,6,9,8,4,3] [] [] t77194 = true := by
  decide +kernel
def t77193 : CertTree := (.conflictDup 3 6 8 11)
theorem t77193_ok : checkTreeNode 12 85 10 [2,0,0,1,9,5,6,0,8,4,3] [] [] t77193 = true := by
  decide +kernel
def t77192 : CertTree := (.dual 10003 [(714,p 0x2e4a0e21061e394818a3122082),(715,p 0x2e4a0e21061e314814a3122082),(1428,p 0x1084)] [])
theorem t77192_ok : checkTreeNode 12 85 10 [2,0,9,1,0,5,6,0,8,4,3] [] [] t77192 = true := by
  decide +kernel
def t77191 : CertTree := (.conflictDup 0 2 5 7)
theorem t77191_ok : checkTreeNode 12 85 10 [2,9,0,1,0,5,6,0,8,4,3] [] [] t77191 = true := by
  decide +kernel
def t77190 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t77190_ok : checkTreeNode 12 85 10 [2,0,0,1,0,5,6,0,8,4,3] [9] [] t77190 = true := by
  decide +kernel
def t77189 : CertTree := (.advance 0 2 t116316)
theorem t77189_ok : checkTreeNode 12 85 10 [2,8,0,1,0,5,6,0,9,4,3] [] [] t77189 = true := by
  dsimp only [t77189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116316_ok]
  decide +kernel
def t77188 : CertTree := (.advance 0 2 t116315)
theorem t77188_ok : checkTreeNode 12 85 10 [2,8,0,1,0,5,6,9,0,4,3] [] [] t77188 = true := by
  dsimp only [t77188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116315_ok]
  decide +kernel
def t77187 : CertTree := (.conflictDup 0 2 3 5)
theorem t77187_ok : checkTreeNode 12 85 10 [2,8,0,1,9,5,6,0,0,4,3] [] [] t77187 = true := by
  decide +kernel
def t77186 : CertTree := (.conflictDup 0 2 2 4)
theorem t77186_ok : checkTreeNode 12 85 10 [2,8,9,1,0,5,6,0,0,4,3] [] [] t77186 = true := by
  decide +kernel
def t77185 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77185_ok : checkTreeNode 12 85 10 [2,8,0,1,0,5,6,0,0,4,3] [9] [] t77185 = true := by
  decide +kernel
def t77184 : CertTree := (.branch false t116310 [(2,t116311),(4,t116312),(6,t116313),(7,t116314)])
theorem t77184_ok : checkTreeNode 12 85 10 [2,6,0,1,0,5,0,0,9,4,3] [] [] t77184 = true := by
  dsimp only [t77184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116310_ok,t116311_ok,t116312_ok,t116313_ok,t116314_ok]
  decide +kernel
def t77183 : CertTree := (.branch false t116305 [(2,t116306),(4,t116307),(6,t116308),(8,t116309)])
theorem t77183_ok : checkTreeNode 12 85 10 [2,6,0,1,0,5,0,9,0,4,3] [] [] t77183 = true := by
  dsimp only [t77183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116305_ok,t116306_ok,t116307_ok,t116308_ok,t116309_ok]
  decide +kernel
def t77182 : CertTree := (.branch false t116300 [(2,t116301),(4,t116302),(7,t116303),(8,t116304)])
theorem t77182_ok : checkTreeNode 12 85 10 [2,6,0,1,0,5,9,0,0,4,3] [] [] t77182 = true := by
  dsimp only [t77182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116300_ok,t116301_ok,t116302_ok,t116303_ok,t116304_ok]
  decide +kernel
def t77181 : CertTree := (.advance 3 5 t116299)
theorem t77181_ok : checkTreeNode 12 85 10 [2,6,0,1,9,5,0,0,0,4,3] [] [] t77181 = true := by
  dsimp only [t77181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116299_ok]
  decide +kernel
def t77180 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t77180_ok : checkTreeNode 12 85 10 [2,6,9,1,0,5,0,0,0,4,3] [] [] t77180 = true := by
  decide +kernel
def t77179 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77179_ok : checkTreeNode 12 85 10 [2,6,0,1,0,5,0,0,0,4,3] [9] [] t77179 = true := by
  decide +kernel
def t41776 : CertTree := (.dual 10003 [(179,p 0x2e59cc4482906962882),(1071,p 0x2641cc3c62905922082),(357,p 0x2239cc34629048a1082)] [])
theorem t41776_ok : checkTreeNode 12 85 9 [2,0,0,1,0,5,0,8,6,4,3] [] [] t41776 = true := by
  decide +kernel
def t41775 : CertTree := (.conflictDup 5 7 8 11)
theorem t41775_ok : checkTreeNode 12 85 9 [2,0,0,1,0,5,8,0,6,4,3] [] [] t41775 = true := by
  decide +kernel
def t41774 : CertTree := (.conflictDup 4 6 8 11)
theorem t41774_ok : checkTreeNode 12 85 9 [2,0,0,1,8,5,0,0,6,4,3] [] [] t41774 = true := by
  decide +kernel
def t41773 : CertTree := (.dual 10001 [(60,p 0x5d320e61e39481ca3162882),(181,p 0x5d320e61e39481ca3122082),(964,p 0x5d320e61e314814a3122082),(60,p 0x55320e61e314814a3122082),(181,p 0x4d120e61e314814a3122082),(120,p 0x2288e730d14a4122082),(121,p 0x8a239cc14a50e1882)] [])
theorem t41773_ok : checkTreeNode 12 85 9 [2,0,8,1,0,5,0,0,6,4,3] [] [] t41773 = true := by
  decide +kernel
def t41772 : CertTree := (.conflictDup 0 2 8 10)
theorem t41772_ok : checkTreeNode 12 85 9 [2,8,0,1,0,5,0,0,6,4,3] [] [] t41772 = true := by
  decide +kernel
def t41771 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t41771_ok : checkTreeNode 12 85 9 [2,0,0,1,0,5,0,0,6,4,3] [8] [] t41771 = true := by
  decide +kernel
def t41770 : CertTree := (.dual 10003 [(179,p 0x2e59cc4482906962882),(1071,p 0x2641cc3c62905922082),(357,p 0x2239cc34629048a1082)] [])
theorem t41770_ok : checkTreeNode 12 85 9 [2,0,0,1,0,5,0,6,8,4,3] [] [] t41770 = true := by
  decide +kernel
def t41769 : CertTree := (.dual 33 [(2,p 0xb96940b49c5a4c4482907962882),(1,p 0xb96940a49c4a4c3c72905922082),(2,p 0x48a1082)] [])
theorem t41769_ok : checkTreeNode 12 85 9 [2,0,0,1,0,5,8,6,0,4,3] [] [] t41769 = true := by
  decide +kernel
def t41768 : CertTree := (.dual 10004 [(417,p 0xb96941728e610728839069a2882),(625,p 0xb96941320e60e72873906922082),(208,p 0xb94940739c48a1082)] [])
theorem t41768_ok : checkTreeNode 12 85 9 [2,0,0,1,8,5,0,6,0,4,3] [] [] t41768 = true := by
  decide +kernel
def t41767 : CertTree := (.dual 10003 [(70,p 0xb9694172ce622414820a31e3082),(210,p 0xb96941320e61e314818a3122082),(979,p 0xb96941320e61e314814a3122082),(210,p 0xb92941120e61e314814a3122082),(209,p 0x2239cc14a50e1882)] [])
theorem t41767_ok : checkTreeNode 12 85 9 [2,0,8,1,0,5,0,6,0,4,3] [] [] t41767 = true := by
  decide +kernel
def t41766 : CertTree := (.branch false t77195 [(2,t77196),(4,t77197),(6,t77198),(8,t77199)])
theorem t41766_ok : checkTreeNode 12 85 9 [2,8,0,1,0,5,0,6,0,4,3] [] [] t41766 = true := by
  dsimp only [t41766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77195_ok,t77196_ok,t77197_ok,t77198_ok,t77199_ok]
  decide +kernel
def t41765 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t41765_ok : checkTreeNode 12 85 9 [2,0,0,1,0,5,0,6,0,4,3] [8] [] t41765 = true := by
  decide +kernel
def t41764 : CertTree := (.branch false t77190 [(1,t77191),(2,t77192),(4,t77193),(7,t77194)])
theorem t41764_ok : checkTreeNode 12 85 9 [2,0,0,1,0,5,6,0,8,4,3] [] [] t41764 = true := by
  dsimp only [t41764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77190_ok,t77191_ok,t77192_ok,t77193_ok,t77194_ok]
  decide +kernel
def t41763 : CertTree := (.dual 33 [(2,p 0xb96940b49c5a4c4482907962882),(1,p 0xb96940a49c4a4c3c72905922082),(2,p 0x48a1082)] [])
theorem t41763_ok : checkTreeNode 12 85 9 [2,0,0,1,0,5,6,8,0,4,3] [] [] t41763 = true := by
  decide +kernel
def t41762 : CertTree := (.dual 9998 [(294,p 0xbae5a0e290614828841079a3082),(294,p 0x5d7290712830941469a3082),(294,p 0x174c841c38e1882),(294,p 0x5c942038e1882),(883,p 0x4c842038a1082)] [])
theorem t41762_ok : checkTreeNode 12 85 9 [2,0,0,1,8,5,6,0,0,4,3] [] [] t41762 = true := by
  decide +kernel
def t41761 : CertTree := (.dual 10002 [(556,p 0xbae4a0e21061e394818a3122082),(555,p 0xbae4a0e21061e314814a3122082),(556,p 0x5d3210710830d18a4122082)] [])
theorem t41761_ok : checkTreeNode 12 85 9 [2,0,8,1,0,5,6,0,0,4,3] [] [] t41761 = true := by
  decide +kernel
def t41760 : CertTree := (.branch false t77185 [(2,t77186),(4,t77187),(7,t77188),(8,t77189)])
theorem t41760_ok : checkTreeNode 12 85 9 [2,8,0,1,0,5,6,0,0,4,3] [] [] t41760 = true := by
  dsimp only [t41760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77185_ok,t77186_ok,t77187_ok,t77188_ok,t77189_ok]
  decide +kernel
def t41759 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t41759_ok : checkTreeNode 12 85 9 [2,0,0,1,0,5,6,0,0,4,3] [8] [] t41759 = true := by
  decide +kernel
def t41758 : CertTree := (.branch false t77179 [(2,t77180),(4,t77181),(6,t77182),(7,t77183),(8,t77184)])
theorem t41758_ok : checkTreeNode 12 85 9 [2,6,0,1,0,5,0,0,0,4,3] [] [] t41758 = true := by
  dsimp only [t41758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77179_ok,t77180_ok,t77181_ok,t77182_ok,t77183_ok,t77184_ok]
  decide +kernel
def t20690 : CertTree := (.branch false t41771 [(1,t41772),(2,t41773),(4,t41774),(6,t41775),(7,t41776)])
theorem t20690_ok : checkTreeNode 12 85 8 [2,0,0,1,0,5,0,0,6,4,3] [] [] t20690 = true := by
  dsimp only [t20690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41771_ok,t41772_ok,t41773_ok,t41774_ok,t41775_ok,t41776_ok]
  decide +kernel
def t20689 : CertTree := (.branch false t41765 [(1,t41766),(2,t41767),(4,t41768),(6,t41769),(8,t41770)])
theorem t20689_ok : checkTreeNode 12 85 8 [2,0,0,1,0,5,0,6,0,4,3] [] [] t20689 = true := by
  dsimp only [t20689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41765_ok,t41766_ok,t41767_ok,t41768_ok,t41769_ok,t41770_ok]
  decide +kernel
def t20688 : CertTree := (.branch false t41759 [(1,t41760),(2,t41761),(4,t41762),(7,t41763),(8,t41764)])
theorem t20688_ok : checkTreeNode 12 85 8 [2,0,0,1,0,5,6,0,0,4,3] [] [] t20688 = true := by
  dsimp only [t20688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41759_ok,t41760_ok,t41761_ok,t41762_ok,t41763_ok,t41764_ok]
  decide +kernel
def t20687 : CertTree := (.advance 0 2 t41758)
theorem t20687_ok : checkTreeNode 12 85 8 [2,6,0,1,0,5,0,0,0,4,3] [] [] t20687 = true := by
  dsimp only [t20687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41758_ok]
  decide +kernel
def t9645 : CertTree := (.advance 9 11 t20690)
theorem t9645_ok : checkTreeNode 12 85 7 [2,0,0,1,0,5,0,0,6,4,3] [] [] t9645 = true := by
  dsimp only [t9645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20690_ok]
  decide +kernel
def t9644 : CertTree := (.advance 9 11 t20689)
theorem t9644_ok : checkTreeNode 12 85 7 [2,0,0,1,0,5,0,6,0,4,3] [] [] t9644 = true := by
  dsimp only [t9644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20689_ok]
  decide +kernel
def t9643 : CertTree := (.advance 9 11 t20688)
theorem t9643_ok : checkTreeNode 12 85 7 [2,0,0,1,0,5,6,0,0,4,3] [] [] t9643 = true := by
  dsimp only [t9643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20688_ok]
  decide +kernel
def t9642 : CertTree := (.conflictDup 3 5 9 11)
theorem t9642_ok : checkTreeNode 12 85 7 [2,0,0,1,6,5,0,0,0,4,3] [] [] t9642 = true := by
  decide +kernel
def t9641 : CertTree := (.conflictDup 2 4 9 11)
theorem t9641_ok : checkTreeNode 12 85 7 [2,0,6,1,0,5,0,0,0,4,3] [] [] t9641 = true := by
  decide +kernel
def t9640 : CertTree := (.advance 9 11 t20687)
theorem t9640_ok : checkTreeNode 12 85 7 [2,6,0,1,0,5,0,0,0,4,3] [] [] t9640 = true := by
  dsimp only [t9640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20687_ok]
  decide +kernel
def t9639 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t9639_ok : checkTreeNode 12 85 7 [2,0,0,1,0,5,0,0,0,4,3] [6] [] t9639 = true := by
  decide +kernel
def t3845 : CertTree := (.branch false t9639 [(1,t9640),(2,t9641),(4,t9642),(6,t9643),(7,t9644),(8,t9645)])
theorem t3845_ok : checkTreeNode 12 85 6 [2,0,0,1,0,5,0,0,0,4,3] [] [] t3845 = true := by
  dsimp only [t3845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9639_ok,t9640_ok,t9641_ok,t9642_ok,t9643_ok,t9644_ok,t9645_ok]
  decide +kernel
end Pure12L85
