import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208052 : CertTree := (.conflictDup 4 7 7 11)
theorem t208052_ok : checkTreeNode 12 85 15 [2,3,0,8,11,1,14,9,7,6,4] [] [] t208052 = true := by
  decide +kernel
def t208051 : CertTree := (.conflictDup 1 3 8 11)
theorem t208051_ok : checkTreeNode 12 85 15 [2,3,14,8,11,1,0,9,7,6,4] [] [] t208051 = true := by
  decide +kernel
def t208050 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t208050_ok : checkTreeNode 12 85 15 [2,3,0,8,11,1,0,9,7,6,4] [14] [] t208050 = true := by
  decide +kernel
def t208049 : CertTree := (.conflictDup 3 5 7 9)
theorem t208049_ok : checkTreeNode 12 85 15 [2,3,13,9,14,1,7,12,11,6,4] [] [] t208049 = true := by
  decide +kernel
def t208048 : CertTree := (.dual 48 [(2,p 0x111ca40c51852882942),(1,p 0x3c62902946),(2,p 0x1e3148),(3,p 0x1a2948),(1,p 0x294a)] [])
theorem t208048_ok : checkTreeNode 12 85 15 [2,3,13,9,0,1,7,12,11,6,4] [14] [] t208048 = true := by
  decide +kernel
def t201711 : CertTree := (.conflictDup 3 6 6 8)
theorem t201711_ok : checkTreeNode 12 85 15 [1,2,0,6,7,11,10,14,8,4,5] [] [] t201711 = true := by
  decide +kernel
def t201710 : CertTree := (.conflictDup 0 3 8 11)
theorem t201710_ok : checkTreeNode 12 85 15 [1,2,14,6,7,11,10,0,8,4,5] [] [] t201710 = true := by
  decide +kernel
def t201709 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201709_ok : checkTreeNode 12 85 15 [1,2,0,6,7,11,10,0,8,4,5] [14] [] t201709 = true := by
  decide +kernel
def t201439 : CertTree := (.branch false t208050 [(2,t208051),(6,t208052)])
theorem t201439_ok : checkTreeNode 12 85 14 [2,3,0,8,11,1,0,9,7,6,4] [] [] t201439 = true := by
  dsimp only [t201439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208050_ok,t208051_ok,t208052_ok]
  decide +kernel
def t201438 : CertTree := (.conflictDup 4 7 8 11)
theorem t201438_ok : checkTreeNode 12 85 14 [2,3,11,0,8,1,13,7,12,6,4] [] [] t201438 = true := by
  decide +kernel
def t201437 : CertTree := (.conflictDup 3 6 8 11)
theorem t201437_ok : checkTreeNode 12 85 14 [2,3,11,13,8,1,0,7,12,6,4] [] [] t201437 = true := by
  decide +kernel
def t201436 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t201436_ok : checkTreeNode 12 85 14 [2,3,11,0,8,1,0,7,12,6,4] [13] [] t201436 = true := by
  decide +kernel
def t201435 : CertTree := (.conflictDup 4 7 8 11)
theorem t201435_ok : checkTreeNode 12 85 14 [2,3,0,9,13,1,7,12,11,6,4] [] [] t201435 = true := by
  decide +kernel
def t201434 : CertTree := (.branch false t208048 [(4,t208049)])
theorem t201434_ok : checkTreeNode 12 85 14 [2,3,13,9,0,1,7,12,11,6,4] [] [] t201434 = true := by
  dsimp only [t201434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208048_ok,t208049_ok]
  decide +kernel
def t201433 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201433_ok : checkTreeNode 12 85 14 [2,3,0,9,0,1,7,12,11,6,4] [13] [] t201433 = true := by
  decide +kernel
def t201432 : CertTree := (.conflictDup 6 8 8 11)
theorem t201432_ok : checkTreeNode 12 85 14 [2,3,11,0,7,1,13,9,12,6,4] [] [] t201432 = true := by
  decide +kernel
def t201431 : CertTree := (.conflictDup 2 5 7 11)
theorem t201431_ok : checkTreeNode 12 85 14 [2,3,11,13,7,1,0,9,12,6,4] [] [] t201431 = true := by
  decide +kernel
def t201430 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t201430_ok : checkTreeNode 12 85 14 [2,3,11,0,7,1,0,9,12,6,4] [13] [] t201430 = true := by
  decide +kernel
def t201429 : CertTree := (.conflictDup 4 7 8 11)
theorem t201429_ok : checkTreeNode 12 85 14 [2,3,0,7,13,1,8,11,12,6,4] [] [] t201429 = true := by
  decide +kernel
def t201428 : CertTree := (.conflictDup 0 3 8 10)
theorem t201428_ok : checkTreeNode 12 85 14 [2,3,13,7,0,1,8,11,12,6,4] [] [] t201428 = true := by
  decide +kernel
def t201427 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201427_ok : checkTreeNode 12 85 14 [2,3,0,7,0,1,8,11,12,6,4] [13] [] t201427 = true := by
  decide +kernel
def t186832 : CertTree := (.branch false t201709 [(2,t201710),(7,t201711)])
theorem t186832_ok : checkTreeNode 12 85 14 [1,2,0,6,7,11,10,0,8,4,5] [] [] t186832 = true := by
  dsimp only [t186832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201709_ok,t201710_ok,t201711_ok]
  decide +kernel
def t186195 : CertTree := (.advance 8 10 t201439)
theorem t186195_ok : checkTreeNode 12 85 13 [2,3,0,8,11,1,0,9,7,6,4] [] [] t186195 = true := by
  dsimp only [t186195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201439_ok]
  decide +kernel
def t186194 : CertTree := (.conflictDup 4 7 8 11)
theorem t186194_ok : checkTreeNode 12 85 13 [2,3,0,0,8,1,12,7,11,6,4] [] [] t186194 = true := by
  decide +kernel
def t186193 : CertTree := (.conflictDup 3 6 8 11)
theorem t186193_ok : checkTreeNode 12 85 13 [2,3,0,12,8,1,0,7,11,6,4] [] [] t186193 = true := by
  decide +kernel
def t186192 : CertTree := (.conflictDup 0 3 8 10)
theorem t186192_ok : checkTreeNode 12 85 13 [2,3,12,0,8,1,0,7,11,6,4] [] [] t186192 = true := by
  decide +kernel
def t186191 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t186191_ok : checkTreeNode 12 85 13 [2,3,0,0,8,1,0,7,11,6,4] [12] [] t186191 = true := by
  decide +kernel
def t186190 : CertTree := (.conflictDup 3 5 7 9)
theorem t186190_ok : checkTreeNode 12 85 13 [2,3,0,11,8,1,0,7,12,6,4] [] [] t186190 = true := by
  decide +kernel
def t186189 : CertTree := (.conflictDup 3 5 6 8)
theorem t186189_ok : checkTreeNode 12 85 13 [2,3,0,11,8,1,12,7,0,6,4] [] [] t186189 = true := by
  decide +kernel
def t186188 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t186188_ok : checkTreeNode 12 85 13 [2,3,12,11,8,1,0,7,0,6,4] [] [] t186188 = true := by
  decide +kernel
def t186187 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186187_ok : checkTreeNode 12 85 13 [2,3,0,11,8,1,0,7,0,6,4] [12] [] t186187 = true := by
  decide +kernel
def t186186 : CertTree := (.branch false t201436 [(3,t201437),(6,t201438)])
theorem t186186_ok : checkTreeNode 12 85 13 [2,3,11,0,8,1,0,7,12,6,4] [] [] t186186 = true := by
  dsimp only [t186186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201436_ok,t201437_ok,t201438_ok]
  decide +kernel
def t186185 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t186185_ok : checkTreeNode 12 85 13 [2,3,11,0,8,1,12,7,0,6,4] [] [] t186185 = true := by
  decide +kernel
def t186184 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t186184_ok : checkTreeNode 12 85 13 [2,3,11,12,8,1,0,7,0,6,4] [] [] t186184 = true := by
  decide +kernel
def t186183 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186183_ok : checkTreeNode 12 85 13 [2,3,11,0,8,1,0,7,0,6,4] [12] [] t186183 = true := by
  decide +kernel
def t186182 : CertTree := (.conflictDup 6 8 8 11)
theorem t186182_ok : checkTreeNode 12 85 13 [2,3,0,11,0,1,7,12,9,6,4] [] [] t186182 = true := by
  decide +kernel
def t186181 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t186181_ok : checkTreeNode 12 85 13 [2,3,0,11,12,1,7,0,9,6,4] [] [] t186181 = true := by
  decide +kernel
def t186180 : CertTree := (.conflictDup 1 3 8 10)
theorem t186180_ok : checkTreeNode 12 85 13 [2,3,12,11,0,1,7,0,9,6,4] [] [] t186180 = true := by
  decide +kernel
def t186179 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186179_ok : checkTreeNode 12 85 13 [2,3,0,11,0,1,7,0,9,6,4] [12] [] t186179 = true := by
  decide +kernel
def t186178 : CertTree := (.branch false t201433 [(2,t201434),(4,t201435)])
theorem t186178_ok : checkTreeNode 12 85 13 [2,3,0,9,0,1,7,12,11,6,4] [] [] t186178 = true := by
  dsimp only [t186178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201433_ok,t201434_ok,t201435_ok]
  decide +kernel
def t186177 : CertTree := (.conflictDup 3 5 8 11)
theorem t186177_ok : checkTreeNode 12 85 13 [2,3,0,9,12,1,7,0,11,6,4] [] [] t186177 = true := by
  decide +kernel
def t186176 : CertTree := (.conflictDup 2 4 8 11)
theorem t186176_ok : checkTreeNode 12 85 13 [2,3,12,9,0,1,7,0,11,6,4] [] [] t186176 = true := by
  decide +kernel
def t186175 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186175_ok : checkTreeNode 12 85 13 [2,3,0,9,0,1,7,0,11,6,4] [12] [] t186175 = true := by
  decide +kernel
def t186174 : CertTree := (.conflictDup 6 8 8 10)
theorem t186174_ok : checkTreeNode 12 85 13 [2,3,0,9,0,1,7,11,12,6,4] [] [] t186174 = true := by
  decide +kernel
def t186173 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t186173_ok : checkTreeNode 12 85 13 [2,3,0,9,12,1,7,11,0,6,4] [] [] t186173 = true := by
  decide +kernel
def t186172 : CertTree := (.dual 5 [(1,p 0x1725281e3148)] [])
theorem t186172_ok : checkTreeNode 12 85 13 [2,3,12,9,0,1,7,11,0,6,4] [] [] t186172 = true := by
  decide +kernel
def t186171 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186171_ok : checkTreeNode 12 85 13 [2,3,0,9,0,1,7,11,0,6,4] [12] [] t186171 = true := by
  decide +kernel
def t186170 : CertTree := (.conflictDup 6 8 8 11)
theorem t186170_ok : checkTreeNode 12 85 13 [2,3,0,0,7,1,12,9,11,6,4] [] [] t186170 = true := by
  decide +kernel
def t186169 : CertTree := (.conflictDup 3 6 7 9)
theorem t186169_ok : checkTreeNode 12 85 13 [2,3,0,12,7,1,0,9,11,6,4] [] [] t186169 = true := by
  decide +kernel
def t186168 : CertTree := (.conflictDup 0 3 8 10)
theorem t186168_ok : checkTreeNode 12 85 13 [2,3,12,0,7,1,0,9,11,6,4] [] [] t186168 = true := by
  decide +kernel
def t186167 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t186167_ok : checkTreeNode 12 85 13 [2,3,0,0,7,1,0,9,11,6,4] [12] [] t186167 = true := by
  decide +kernel
def t186166 : CertTree := (.conflictDup 3 5 8 10)
theorem t186166_ok : checkTreeNode 12 85 13 [2,3,0,11,7,1,0,9,12,6,4] [] [] t186166 = true := by
  decide +kernel
def t186165 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t186165_ok : checkTreeNode 12 85 13 [2,3,0,11,7,1,12,9,0,6,4] [] [] t186165 = true := by
  decide +kernel
def t186164 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t186164_ok : checkTreeNode 12 85 13 [2,3,12,11,7,1,0,9,0,6,4] [] [] t186164 = true := by
  decide +kernel
def t186163 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186163_ok : checkTreeNode 12 85 13 [2,3,0,11,7,1,0,9,0,6,4] [12] [] t186163 = true := by
  decide +kernel
def t186162 : CertTree := (.branch false t201430 [(3,t201431),(6,t201432)])
theorem t186162_ok : checkTreeNode 12 85 13 [2,3,11,0,7,1,0,9,12,6,4] [] [] t186162 = true := by
  dsimp only [t186162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201430_ok,t201431_ok,t201432_ok]
  decide +kernel
def t186161 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t186161_ok : checkTreeNode 12 85 13 [2,3,11,0,7,1,12,9,0,6,4] [] [] t186161 = true := by
  decide +kernel
def t186160 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t186160_ok : checkTreeNode 12 85 13 [2,3,11,12,7,1,0,9,0,6,4] [] [] t186160 = true := by
  decide +kernel
def t186159 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186159_ok : checkTreeNode 12 85 13 [2,3,11,0,7,1,0,9,0,6,4] [12] [] t186159 = true := by
  decide +kernel
def t186158 : CertTree := (.conflictDup 5 8 8 11)
theorem t186158_ok : checkTreeNode 12 85 13 [2,3,0,7,0,1,8,12,11,6,4] [] [] t186158 = true := by
  decide +kernel
def t186157 : CertTree := (.conflictDup 4 7 8 11)
theorem t186157_ok : checkTreeNode 12 85 13 [2,3,0,7,12,1,8,0,11,6,4] [] [] t186157 = true := by
  decide +kernel
def t186156 : CertTree := (.conflictDup 0 3 8 10)
theorem t186156_ok : checkTreeNode 12 85 13 [2,3,12,7,0,1,8,0,11,6,4] [] [] t186156 = true := by
  decide +kernel
def t186155 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186155_ok : checkTreeNode 12 85 13 [2,3,0,7,0,1,8,0,11,6,4] [12] [] t186155 = true := by
  decide +kernel
def t186154 : CertTree := (.branch false t201427 [(2,t201428),(4,t201429)])
theorem t186154_ok : checkTreeNode 12 85 13 [2,3,0,7,0,1,8,11,12,6,4] [] [] t186154 = true := by
  dsimp only [t186154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201427_ok,t201428_ok,t201429_ok]
  decide +kernel
def t186153 : CertTree := (.conflictDup 3 5 6 8)
theorem t186153_ok : checkTreeNode 12 85 13 [2,3,0,7,12,1,8,11,0,6,4] [] [] t186153 = true := by
  decide +kernel
def t186152 : CertTree := (.conflictDup 2 4 6 8)
theorem t186152_ok : checkTreeNode 12 85 13 [2,3,12,7,0,1,8,11,0,6,4] [] [] t186152 = true := by
  decide +kernel
def t186151 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186151_ok : checkTreeNode 12 85 13 [2,3,0,7,0,1,8,11,0,6,4] [12] [] t186151 = true := by
  decide +kernel
def t158168 : CertTree := (.advance 3 5 t186832)
theorem t158168_ok : checkTreeNode 12 85 13 [1,2,0,6,7,11,10,0,8,4,5] [] [] t158168 = true := by
  dsimp only [t158168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186832_ok]
  decide +kernel
def t158167 : CertTree := (.conflictDup 4 6 7 9)
theorem t158167_ok : checkTreeNode 12 85 13 [1,2,0,6,7,12,10,8,11,4,5] [] [] t158167 = true := by
  decide +kernel
def t158166 : CertTree := (.conflictDup 1 4 8 11)
theorem t158166_ok : checkTreeNode 12 85 13 [1,2,12,6,7,0,10,8,11,4,5] [] [] t158166 = true := by
  decide +kernel
def t158165 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158165_ok : checkTreeNode 12 85 13 [1,2,0,6,7,0,10,8,11,4,5] [12] [] t158165 = true := by
  decide +kernel
def t158164 : CertTree := (.conflictDup 5 7 8 11)
theorem t158164_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,11,8,12,4,5] [] [] t158164 = true := by
  decide +kernel
def t158163 : CertTree := (.conflictDup 0 4 5 7)
theorem t158163_ok : checkTreeNode 12 85 13 [1,2,12,6,7,10,11,8,0,4,5] [] [] t158163 = true := by
  decide +kernel
def t158162 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158162_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,11,8,0,4,5] [12] [] t158162 = true := by
  decide +kernel
def t158161 : CertTree := (.conflictDup 5 7 8 11)
theorem t158161_ok : checkTreeNode 12 85 13 [1,2,0,6,7,12,8,10,11,4,5] [] [] t158161 = true := by
  decide +kernel
def t158160 : CertTree := (.conflictDup 1 4 8 11)
theorem t158160_ok : checkTreeNode 12 85 13 [1,2,12,6,7,0,8,10,11,4,5] [] [] t158160 = true := by
  decide +kernel
def t158159 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158159_ok : checkTreeNode 12 85 13 [1,2,0,6,7,0,8,10,11,4,5] [12] [] t158159 = true := by
  decide +kernel
def t158158 : CertTree := (.conflictDup 6 8 8 11)
theorem t158158_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,8,12,11,4,5] [] [] t158158 = true := by
  decide +kernel
def t158157 : CertTree := (.conflictDup 1 4 8 11)
theorem t158157_ok : checkTreeNode 12 85 13 [1,2,12,6,7,10,8,0,11,4,5] [] [] t158157 = true := by
  decide +kernel
def t158156 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158156_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,8,0,11,4,5] [12] [] t158156 = true := by
  decide +kernel
def t158155 : CertTree := (.conflictDup 3 6 7 9)
theorem t158155_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,8,11,12,4,5] [] [] t158155 = true := by
  decide +kernel
def t158154 : CertTree := (.conflictDup 2 4 5 7)
theorem t158154_ok : checkTreeNode 12 85 13 [1,2,12,6,7,10,8,11,0,4,5] [] [] t158154 = true := by
  decide +kernel
def t158153 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158153_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,8,11,0,4,5] [12] [] t158153 = true := by
  decide +kernel
def t157352 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t157352_ok : checkTreeNode 12 85 12 [2,3,0,8,0,1,11,9,7,6,4] [] [] t157352 = true := by
  decide +kernel
def t157351 : CertTree := (.advance 4 6 t186195)
theorem t157351_ok : checkTreeNode 12 85 12 [2,3,0,8,11,1,0,9,7,6,4] [] [] t157351 = true := by
  dsimp only [t157351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186195_ok]
  decide +kernel
def t157350 : CertTree := (.conflictDup 1 4 7 10)
theorem t157350_ok : checkTreeNode 12 85 12 [2,3,11,8,0,1,0,9,7,6,4] [] [] t157350 = true := by
  decide +kernel
def t157349 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157349_ok : checkTreeNode 12 85 12 [2,3,0,8,0,1,0,9,7,6,4] [11] [] t157349 = true := by
  decide +kernel
def t157348 : CertTree := (.branch false t186191 [(2,t186192),(3,t186193),(6,t186194)])
theorem t157348_ok : checkTreeNode 12 85 12 [2,3,0,0,8,1,0,7,11,6,4] [] [] t157348 = true := by
  dsimp only [t157348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186191_ok,t186192_ok,t186193_ok,t186194_ok]
  decide +kernel
def t157347 : CertTree := (.dual 33 [(2,p 0x5cb4a05a4e2d2612929134618830c2),(1,p 0xb92940b1c318818c2),(3,p 0x94a448e18c4)] [])
theorem t157347_ok : checkTreeNode 12 85 12 [2,3,0,0,8,1,11,7,0,6,4] [] [] t157347 = true := by
  decide +kernel
def t157346 : CertTree := (.branch false t186187 [(2,t186188),(6,t186189),(8,t186190)])
theorem t157346_ok : checkTreeNode 12 85 12 [2,3,0,11,8,1,0,7,0,6,4] [] [] t157346 = true := by
  dsimp only [t157346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186187_ok,t186188_ok,t186189_ok,t186190_ok]
  decide +kernel
def t157345 : CertTree := (.branch false t186183 [(3,t186184),(6,t186185),(8,t186186)])
theorem t157345_ok : checkTreeNode 12 85 12 [2,3,11,0,8,1,0,7,0,6,4] [] [] t157345 = true := by
  dsimp only [t157345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186183_ok,t186184_ok,t186185_ok,t186186_ok]
  decide +kernel
def t157344 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157344_ok : checkTreeNode 12 85 12 [2,3,0,0,8,1,0,7,0,6,4] [11] [] t157344 = true := by
  decide +kernel
def t157343 : CertTree := (.conflictDup 5 8 8 11)
theorem t157343_ok : checkTreeNode 12 85 12 [2,3,0,8,0,1,11,7,9,6,4] [] [] t157343 = true := by
  decide +kernel
def t157342 : CertTree := (.conflictDup 3 5 8 11)
theorem t157342_ok : checkTreeNode 12 85 12 [2,3,0,8,11,1,0,7,9,6,4] [] [] t157342 = true := by
  decide +kernel
def t157341 : CertTree := (.conflictDup 2 4 8 11)
theorem t157341_ok : checkTreeNode 12 85 12 [2,3,11,8,0,1,0,7,9,6,4] [] [] t157341 = true := by
  decide +kernel
def t157340 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157340_ok : checkTreeNode 12 85 12 [2,3,0,8,0,1,0,7,9,6,4] [11] [] t157340 = true := by
  decide +kernel
def t157339 : CertTree := (.conflictDup 5 8 8 11)
theorem t157339_ok : checkTreeNode 12 85 12 [2,3,0,0,0,1,7,11,9,6,4] [] [] t157339 = true := by
  decide +kernel
def t157338 : CertTree := (.conflictDup 4 7 8 11)
theorem t157338_ok : checkTreeNode 12 85 12 [2,3,0,0,11,1,7,0,9,6,4] [] [] t157338 = true := by
  decide +kernel
def t157337 : CertTree := (.branch false t186179 [(2,t186180),(4,t186181),(7,t186182)])
theorem t157337_ok : checkTreeNode 12 85 12 [2,3,0,11,0,1,7,0,9,6,4] [] [] t157337 = true := by
  dsimp only [t157337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186179_ok,t186180_ok,t186181_ok,t186182_ok]
  decide +kernel
def t157336 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t157336_ok : checkTreeNode 12 85 12 [2,3,11,0,0,1,7,0,9,6,4] [] [] t157336 = true := by
  decide +kernel
def t157335 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t157335_ok : checkTreeNode 12 85 12 [2,3,0,0,0,1,7,0,9,6,4] [11] [] t157335 = true := by
  decide +kernel
def t157334 : CertTree := (.branch false t186175 [(2,t186176),(4,t186177),(7,t186178)])
theorem t157334_ok : checkTreeNode 12 85 12 [2,3,0,9,0,1,7,0,11,6,4] [] [] t157334 = true := by
  dsimp only [t157334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186175_ok,t186176_ok,t186177_ok,t186178_ok]
  decide +kernel
def t157333 : CertTree := (.branch false t186171 [(2,t186172),(4,t186173),(8,t186174)])
theorem t157333_ok : checkTreeNode 12 85 12 [2,3,0,9,0,1,7,11,0,6,4] [] [] t157333 = true := by
  dsimp only [t157333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186171_ok,t186172_ok,t186173_ok,t186174_ok]
  decide +kernel
def t157332 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t157332_ok : checkTreeNode 12 85 12 [2,3,0,9,11,1,7,0,0,6,4] [] [] t157332 = true := by
  decide +kernel
def t157331 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t157331_ok : checkTreeNode 12 85 12 [2,3,11,9,0,1,7,0,0,6,4] [] [] t157331 = true := by
  decide +kernel
def t157330 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157330_ok : checkTreeNode 12 85 12 [2,3,0,9,0,1,7,0,0,6,4] [11] [] t157330 = true := by
  decide +kernel
def t157329 : CertTree := (.branch false t186167 [(2,t186168),(3,t186169),(6,t186170)])
theorem t157329_ok : checkTreeNode 12 85 12 [2,3,0,0,7,1,0,9,11,6,4] [] [] t157329 = true := by
  dsimp only [t157329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186167_ok,t186168_ok,t186169_ok,t186170_ok]
  decide +kernel
def t157328 : CertTree := (.dual 5 [(1,p 0xb92940d1c318818c2),(1,p 0x94a448e18c4)] [])
theorem t157328_ok : checkTreeNode 12 85 12 [2,3,0,0,7,1,11,9,0,6,4] [] [] t157328 = true := by
  decide +kernel
def t157327 : CertTree := (.branch false t186163 [(2,t186164),(6,t186165),(8,t186166)])
theorem t157327_ok : checkTreeNode 12 85 12 [2,3,0,11,7,1,0,9,0,6,4] [] [] t157327 = true := by
  dsimp only [t157327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186163_ok,t186164_ok,t186165_ok,t186166_ok]
  decide +kernel
def t157326 : CertTree := (.branch false t186159 [(3,t186160),(6,t186161),(8,t186162)])
theorem t157326_ok : checkTreeNode 12 85 12 [2,3,11,0,7,1,0,9,0,6,4] [] [] t157326 = true := by
  dsimp only [t157326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186159_ok,t186160_ok,t186161_ok,t186162_ok]
  decide +kernel
def t157325 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157325_ok : checkTreeNode 12 85 12 [2,3,0,0,7,1,0,9,0,6,4] [11] [] t157325 = true := by
  decide +kernel
def t157324 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t157324_ok : checkTreeNode 12 85 12 [2,3,0,7,0,1,11,9,8,6,4] [] [] t157324 = true := by
  decide +kernel
def t157323 : CertTree := (.conflictDup 3 5 8 11)
theorem t157323_ok : checkTreeNode 12 85 12 [2,3,0,7,11,1,0,9,8,6,4] [] [] t157323 = true := by
  decide +kernel
def t157322 : CertTree := (.conflictDup 2 4 8 11)
theorem t157322_ok : checkTreeNode 12 85 12 [2,3,11,7,0,1,0,9,8,6,4] [] [] t157322 = true := by
  decide +kernel
def t157321 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157321_ok : checkTreeNode 12 85 12 [2,3,0,7,0,1,0,9,8,6,4] [11] [] t157321 = true := by
  decide +kernel
def t157320 : CertTree := (.conflictDup 6 8 8 11)
theorem t157320_ok : checkTreeNode 12 85 12 [2,3,0,7,0,1,11,8,9,6,4] [] [] t157320 = true := by
  decide +kernel
def t157319 : CertTree := (.conflictDup 3 6 8 11)
theorem t157319_ok : checkTreeNode 12 85 12 [2,3,0,7,11,1,0,8,9,6,4] [] [] t157319 = true := by
  decide +kernel
def t157318 : CertTree := (.conflictDup 0 4 7 10)
theorem t157318_ok : checkTreeNode 12 85 12 [2,3,11,7,0,1,0,8,9,6,4] [] [] t157318 = true := by
  decide +kernel
def t157317 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157317_ok : checkTreeNode 12 85 12 [2,3,0,7,0,1,0,8,9,6,4] [11] [] t157317 = true := by
  decide +kernel
def t157316 : CertTree := (.branch false t186155 [(2,t186156),(4,t186157),(7,t186158)])
theorem t157316_ok : checkTreeNode 12 85 12 [2,3,0,7,0,1,8,0,11,6,4] [] [] t157316 = true := by
  dsimp only [t157316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186155_ok,t186156_ok,t186157_ok,t186158_ok]
  decide +kernel
def t157315 : CertTree := (.branch false t186151 [(2,t186152),(4,t186153),(8,t186154)])
theorem t157315_ok : checkTreeNode 12 85 12 [2,3,0,7,0,1,8,11,0,6,4] [] [] t157315 = true := by
  dsimp only [t157315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186151_ok,t186152_ok,t186153_ok,t186154_ok]
  decide +kernel
def t157314 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c24418820c2),(3333,p 0x264210)] [])
theorem t157314_ok : checkTreeNode 12 85 12 [2,3,0,7,11,1,8,0,0,6,4] [] [] t157314 = true := by
  decide +kernel
def t157313 : CertTree := (.dual 5 [(1,p 0xba2420e21061e3148),(2,p 0x264210)] [])
theorem t157313_ok : checkTreeNode 12 85 12 [2,3,11,7,0,1,8,0,0,6,4] [] [] t157313 = true := by
  decide +kernel
def t157312 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157312_ok : checkTreeNode 12 85 12 [2,3,0,7,0,1,8,0,0,6,4] [11] [] t157312 = true := by
  decide +kernel
def t118634 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2),(3,p 0x318c)] [])
theorem t118634_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,10,11,8,4,5] [] [] t118634 = true := by
  decide +kernel
def t118633 : CertTree := (.advance 8 10 t158168)
theorem t118633_ok : checkTreeNode 12 85 12 [1,2,0,6,7,11,10,0,8,4,5] [] [] t118633 = true := by
  dsimp only [t118633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158168_ok]
  decide +kernel
def t118632 : CertTree := (.conflictDup 2 4 8 11)
theorem t118632_ok : checkTreeNode 12 85 12 [1,2,11,6,7,0,10,0,8,4,5] [] [] t118632 = true := by
  decide +kernel
def t118631 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118631_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,10,0,8,4,5] [11] [] t118631 = true := by
  decide +kernel
def t118630 : CertTree := (.conflictDup 6 8 8 11)
theorem t118630_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,11,8,10,4,5] [] [] t118630 = true := by
  decide +kernel
def t118629 : CertTree := (.conflictDup 4 6 7 9)
theorem t118629_ok : checkTreeNode 12 85 12 [1,2,0,6,7,11,0,8,10,4,5] [] [] t118629 = true := by
  decide +kernel
def t118628 : CertTree := (.conflictDup 1 4 8 11)
theorem t118628_ok : checkTreeNode 12 85 12 [1,2,11,6,7,0,0,8,10,4,5] [] [] t118628 = true := by
  decide +kernel
def t118627 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t118627_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,0,8,10,4,5] [11] [] t118627 = true := by
  decide +kernel
def t118626 : CertTree := (.branch false t158165 [(2,t158166),(5,t158167)])
theorem t118626_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,10,8,11,4,5] [] [] t118626 = true := by
  dsimp only [t118626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158165_ok,t158166_ok,t158167_ok]
  decide +kernel
def t118625 : CertTree := (.conflictDup 4 6 6 8)
theorem t118625_ok : checkTreeNode 12 85 12 [1,2,0,6,7,11,10,8,0,4,5] [] [] t118625 = true := by
  decide +kernel
def t118624 : CertTree := (.conflictDup 1 3 3 5)
theorem t118624_ok : checkTreeNode 12 85 12 [1,2,11,6,7,0,10,8,0,4,5] [] [] t118624 = true := by
  decide +kernel
def t118623 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t118623_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,10,8,0,4,5] [11] [] t118623 = true := by
  decide +kernel
def t118622 : CertTree := (.conflictDup 3 6 7 10)
theorem t118622_ok : checkTreeNode 12 85 12 [1,2,0,6,7,10,0,8,11,4,5] [] [] t118622 = true := by
  decide +kernel
def t118621 : CertTree := (.branch false t158162 [(2,t158163),(8,t158164)])
theorem t118621_ok : checkTreeNode 12 85 12 [1,2,0,6,7,10,11,8,0,4,5] [] [] t118621 = true := by
  dsimp only [t118621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158162_ok,t158163_ok,t158164_ok]
  decide +kernel
def t118620 : CertTree := (.conflictDup 2 4 4 6)
theorem t118620_ok : checkTreeNode 12 85 12 [1,2,11,6,7,10,0,8,0,4,5] [] [] t118620 = true := by
  decide +kernel
def t118619 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118619_ok : checkTreeNode 12 85 12 [1,2,0,6,7,10,0,8,0,4,5] [11] [] t118619 = true := by
  decide +kernel
def t118618 : CertTree := (.conflictDup 6 8 8 11)
theorem t118618_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,8,11,10,4,5] [] [] t118618 = true := by
  decide +kernel
def t118617 : CertTree := (.conflictDup 5 7 8 11)
theorem t118617_ok : checkTreeNode 12 85 12 [1,2,0,6,7,11,8,0,10,4,5] [] [] t118617 = true := by
  decide +kernel
def t118616 : CertTree := (.conflictDup 1 4 8 11)
theorem t118616_ok : checkTreeNode 12 85 12 [1,2,11,6,7,0,8,0,10,4,5] [] [] t118616 = true := by
  decide +kernel
def t118615 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118615_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,8,0,10,4,5] [11] [] t118615 = true := by
  decide +kernel
def t118614 : CertTree := (.branch false t158159 [(2,t158160),(5,t158161)])
theorem t118614_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,8,10,11,4,5] [] [] t118614 = true := by
  dsimp only [t118614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158159_ok,t158160_ok,t158161_ok]
  decide +kernel
def t118613 : CertTree := (.conflictDup 4 6 6 8)
theorem t118613_ok : checkTreeNode 12 85 12 [1,2,0,6,7,11,8,10,0,4,5] [] [] t118613 = true := by
  decide +kernel
def t118612 : CertTree := (.conflictDup 1 3 3 5)
theorem t118612_ok : checkTreeNode 12 85 12 [1,2,11,6,7,0,8,10,0,4,5] [] [] t118612 = true := by
  decide +kernel
def t118611 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t118611_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,8,10,0,4,5] [11] [] t118611 = true := by
  decide +kernel
def t118610 : CertTree := (.branch false t158156 [(2,t158157),(7,t158158)])
theorem t118610_ok : checkTreeNode 12 85 12 [1,2,0,6,7,10,8,0,11,4,5] [] [] t118610 = true := by
  dsimp only [t118610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158156_ok,t158157_ok,t158158_ok]
  decide +kernel
def t118609 : CertTree := (.branch false t158153 [(2,t158154),(8,t158155)])
theorem t118609_ok : checkTreeNode 12 85 12 [1,2,0,6,7,10,8,11,0,4,5] [] [] t118609 = true := by
  dsimp only [t118609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158153_ok,t158154_ok,t158155_ok]
  decide +kernel
def t118608 : CertTree := (.conflictDup 2 4 4 6)
theorem t118608_ok : checkTreeNode 12 85 12 [1,2,11,6,7,10,8,0,0,4,5] [] [] t118608 = true := by
  decide +kernel
def t118607 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118607_ok : checkTreeNode 12 85 12 [1,2,0,6,7,10,8,0,0,4,5] [11] [] t118607 = true := by
  decide +kernel
def t118606 : CertTree := (.conflictDup 3 6 7 9)
theorem t118606_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,0,11,10,4,5] [] [] t118606 = true := by
  decide +kernel
def t118605 : CertTree := (.conflictDup 5 7 8 11)
theorem t118605_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,11,0,10,4,5] [] [] t118605 = true := by
  decide +kernel
def t118604 : CertTree := (.conflictDup 1 4 8 11)
theorem t118604_ok : checkTreeNode 12 85 12 [1,2,11,6,7,8,0,0,10,4,5] [] [] t118604 = true := by
  decide +kernel
def t118603 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t118603_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,0,0,10,4,5] [11] [] t118603 = true := by
  decide +kernel
def t118602 : CertTree := (.conflictDup 4 6 8 10)
theorem t118602_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,0,10,11,4,5] [] [] t118602 = true := by
  decide +kernel
def t118601 : CertTree := (.conflictDup 3 6 6 8)
theorem t118601_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,11,10,0,4,5] [] [] t118601 = true := by
  decide +kernel
def t118600 : CertTree := (.conflictDup 1 3 3 5)
theorem t118600_ok : checkTreeNode 12 85 12 [1,2,11,6,7,8,0,10,0,4,5] [] [] t118600 = true := by
  decide +kernel
def t118599 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118599_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,0,10,0,4,5] [11] [] t118599 = true := by
  decide +kernel
def t118598 : CertTree := (.conflictDup 4 6 8 10)
theorem t118598_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,10,0,11,4,5] [] [] t118598 = true := by
  decide +kernel
def t118597 : CertTree := (.conflictDup 3 6 6 8)
theorem t118597_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,10,11,0,4,5] [] [] t118597 = true := by
  decide +kernel
def t118596 : CertTree := (.conflictDup 1 3 3 5)
theorem t118596_ok : checkTreeNode 12 85 12 [1,2,11,6,7,8,10,0,0,4,5] [] [] t118596 = true := by
  decide +kernel
def t118595 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118595_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,10,0,0,4,5] [11] [] t118595 = true := by
  decide +kernel
def t117424 : CertTree := (.branch false t157349 [(2,t157350),(4,t157351),(6,t157352)])
theorem t117424_ok : checkTreeNode 12 85 11 [2,3,0,8,0,1,0,9,7,6,4] [] [] t117424 = true := by
  dsimp only [t117424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157349_ok,t157350_ok,t157351_ok,t157352_ok]
  decide +kernel
def t117423 : CertTree := (.branch false t157344 [(2,t157345),(3,t157346),(6,t157347),(8,t157348)])
theorem t117423_ok : checkTreeNode 12 85 11 [2,3,0,0,8,1,0,7,0,6,4] [] [] t117423 = true := by
  dsimp only [t117423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157344_ok,t157345_ok,t157346_ok,t157347_ok,t157348_ok]
  decide +kernel
def t117422 : CertTree := (.branch false t157340 [(2,t157341),(4,t157342),(6,t157343)])
theorem t117422_ok : checkTreeNode 12 85 11 [2,3,0,8,0,1,0,7,9,6,4] [] [] t117422 = true := by
  dsimp only [t117422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157340_ok,t157341_ok,t157342_ok,t157343_ok]
  decide +kernel
def t117421 : CertTree := (.branch false t157335 [(2,t157336),(3,t157337),(4,t157338),(7,t157339)])
theorem t117421_ok : checkTreeNode 12 85 11 [2,3,0,0,0,1,7,0,9,6,4] [] [] t117421 = true := by
  dsimp only [t117421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157335_ok,t157336_ok,t157337_ok,t157338_ok,t157339_ok]
  decide +kernel
def t117420 : CertTree := (.branch false t157330 [(2,t157331),(4,t157332),(7,t157333),(8,t157334)])
theorem t117420_ok : checkTreeNode 12 85 11 [2,3,0,9,0,1,7,0,0,6,4] [] [] t117420 = true := by
  dsimp only [t117420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157330_ok,t157331_ok,t157332_ok,t157333_ok,t157334_ok]
  decide +kernel
def t117419 : CertTree := (.branch false t157325 [(2,t157326),(3,t157327),(6,t157328),(8,t157329)])
theorem t117419_ok : checkTreeNode 12 85 11 [2,3,0,0,7,1,0,9,0,6,4] [] [] t117419 = true := by
  dsimp only [t117419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157325_ok,t157326_ok,t157327_ok,t157328_ok,t157329_ok]
  decide +kernel
def t117418 : CertTree := (.branch false t157321 [(2,t157322),(4,t157323),(6,t157324)])
theorem t117418_ok : checkTreeNode 12 85 11 [2,3,0,7,0,1,0,9,8,6,4] [] [] t117418 = true := by
  dsimp only [t117418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157321_ok,t157322_ok,t157323_ok,t157324_ok]
  decide +kernel
def t117417 : CertTree := (.branch false t157317 [(2,t157318),(4,t157319),(6,t157320)])
theorem t117417_ok : checkTreeNode 12 85 11 [2,3,0,7,0,1,0,8,9,6,4] [] [] t117417 = true := by
  dsimp only [t117417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157317_ok,t157318_ok,t157319_ok,t157320_ok]
  decide +kernel
def t117416 : CertTree := (.branch false t157312 [(2,t157313),(4,t157314),(7,t157315),(8,t157316)])
theorem t117416_ok : checkTreeNode 12 85 11 [2,3,0,7,0,1,8,0,0,6,4] [] [] t117416 = true := by
  dsimp only [t117416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157312_ok,t157313_ok,t157314_ok,t157315_ok,t157316_ok]
  decide +kernel
def t80892 : CertTree := (.dual 10000 [(1111,p 0x133c731431882c518828c2),(4445,p 0x1e318c)] [])
theorem t80892_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,0,10,8,4,5] [] [] t80892 = true := by
  decide +kernel
def t80891 : CertTree := (.branch false t118631 [(2,t118632),(5,t118633),(7,t118634)])
theorem t80891_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,10,0,8,4,5] [] [] t80891 = true := by
  dsimp only [t80891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118631_ok,t118632_ok,t118633_ok,t118634_ok]
  decide +kernel
def t80890 : CertTree := (.conflictDup 4 6 8 11)
theorem t80890_ok : checkTreeNode 12 85 11 [1,2,0,6,7,10,0,0,8,4,5] [] [] t80890 = true := by
  decide +kernel
def t80889 : CertTree := (.conflictDup 1 3 8 10)
theorem t80889_ok : checkTreeNode 12 85 11 [1,2,10,6,7,0,0,0,8,4,5] [] [] t80889 = true := by
  decide +kernel
def t80888 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t80888_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,0,0,8,4,5] [10] [] t80888 = true := by
  decide +kernel
def t80887 : CertTree := (.branch false t118627 [(2,t118628),(5,t118629),(6,t118630)])
theorem t80887_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,0,8,10,4,5] [] [] t80887 = true := by
  dsimp only [t80887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118627_ok,t118628_ok,t118629_ok,t118630_ok]
  decide +kernel
def t80886 : CertTree := (.branch false t118623 [(2,t118624),(5,t118625),(8,t118626)])
theorem t80886_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,10,8,0,4,5] [] [] t80886 = true := by
  dsimp only [t80886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118623_ok,t118624_ok,t118625_ok,t118626_ok]
  decide +kernel
def t80885 : CertTree := (.branch false t118619 [(2,t118620),(6,t118621),(8,t118622)])
theorem t80885_ok : checkTreeNode 12 85 11 [1,2,0,6,7,10,0,8,0,4,5] [] [] t80885 = true := by
  dsimp only [t80885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118619_ok,t118620_ok,t118621_ok,t118622_ok]
  decide +kernel
def t80884 : CertTree := (.conflictDup 0 3 3 5)
theorem t80884_ok : checkTreeNode 12 85 11 [1,2,10,6,7,0,0,8,0,4,5] [] [] t80884 = true := by
  decide +kernel
def t80883 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t80883_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,0,8,0,4,5] [10] [] t80883 = true := by
  decide +kernel
def t80882 : CertTree := (.branch false t118615 [(2,t118616),(5,t118617),(7,t118618)])
theorem t80882_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,8,0,10,4,5] [] [] t80882 = true := by
  dsimp only [t80882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118615_ok,t118616_ok,t118617_ok,t118618_ok]
  decide +kernel
def t80881 : CertTree := (.branch false t118611 [(2,t118612),(5,t118613),(8,t118614)])
theorem t80881_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,8,10,0,4,5] [] [] t80881 = true := by
  dsimp only [t80881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118611_ok,t118612_ok,t118613_ok,t118614_ok]
  decide +kernel
def t80880 : CertTree := (.branch false t118607 [(2,t118608),(7,t118609),(8,t118610)])
theorem t80880_ok : checkTreeNode 12 85 11 [1,2,0,6,7,10,8,0,0,4,5] [] [] t80880 = true := by
  dsimp only [t80880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118607_ok,t118608_ok,t118609_ok,t118610_ok]
  decide +kernel
def t80879 : CertTree := (.conflictDup 0 3 3 5)
theorem t80879_ok : checkTreeNode 12 85 11 [1,2,10,6,7,0,8,0,0,4,5] [] [] t80879 = true := by
  decide +kernel
def t80878 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80878_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,8,0,0,4,5] [10] [] t80878 = true := by
  decide +kernel
def t80877 : CertTree := (.branch false t118603 [(2,t118604),(6,t118605),(7,t118606)])
theorem t80877_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,0,0,10,4,5] [] [] t80877 = true := by
  dsimp only [t80877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118603_ok,t118604_ok,t118605_ok,t118606_ok]
  decide +kernel
def t80876 : CertTree := (.branch false t118599 [(2,t118600),(6,t118601),(8,t118602)])
theorem t80876_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,0,10,0,4,5] [] [] t80876 = true := by
  dsimp only [t80876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118599_ok,t118600_ok,t118601_ok,t118602_ok]
  decide +kernel
def t80875 : CertTree := (.branch false t118595 [(2,t118596),(7,t118597),(8,t118598)])
theorem t80875_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,10,0,0,4,5] [] [] t80875 = true := by
  dsimp only [t80875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118595_ok,t118596_ok,t118597_ok,t118598_ok]
  decide +kernel
def t80874 : CertTree := (.conflictDup 0 3 3 5)
theorem t80874_ok : checkTreeNode 12 85 11 [1,2,10,6,7,8,0,0,0,4,5] [] [] t80874 = true := by
  decide +kernel
def t80873 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80873_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,0,0,0,4,5] [10] [] t80873 = true := by
  decide +kernel
def t78546 : CertTree := (.advance 9 11 t117424)
theorem t78546_ok : checkTreeNode 12 85 10 [2,3,0,8,0,1,0,9,7,6,4] [] [] t78546 = true := by
  dsimp only [t78546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117424_ok]
  decide +kernel
def t78545 : CertTree := (.conflictDup 5 7 9 11)
theorem t78545_ok : checkTreeNode 12 85 10 [2,3,0,8,0,1,9,0,7,6,4] [] [] t78545 = true := by
  decide +kernel
def t78544 : CertTree := (.conflictDup 4 6 9 11)
theorem t78544_ok : checkTreeNode 12 85 10 [2,3,0,8,9,1,0,0,7,6,4] [] [] t78544 = true := by
  decide +kernel
def t78543 : CertTree := (.conflictDup 2 4 8 11)
theorem t78543_ok : checkTreeNode 12 85 10 [2,3,9,8,0,1,0,0,7,6,4] [] [] t78543 = true := by
  decide +kernel
def t78542 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78542_ok : checkTreeNode 12 85 10 [2,3,0,8,0,1,0,0,7,6,4] [9] [] t78542 = true := by
  decide +kernel
def t78541 : CertTree := (.advance 9 11 t117423)
theorem t78541_ok : checkTreeNode 12 85 10 [2,3,0,0,8,1,0,7,0,6,4] [] [] t78541 = true := by
  dsimp only [t78541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117423_ok]
  decide +kernel
def t78540 : CertTree := (.advance 9 11 t117422)
theorem t78540_ok : checkTreeNode 12 85 10 [2,3,0,8,0,1,0,7,9,6,4] [] [] t78540 = true := by
  dsimp only [t78540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117422_ok]
  decide +kernel
def t78539 : CertTree := (.conflictDup 5 7 9 11)
theorem t78539_ok : checkTreeNode 12 85 10 [2,3,0,8,0,1,9,7,0,6,4] [] [] t78539 = true := by
  decide +kernel
def t78538 : CertTree := (.conflictDup 4 6 9 11)
theorem t78538_ok : checkTreeNode 12 85 10 [2,3,0,8,9,1,0,7,0,6,4] [] [] t78538 = true := by
  decide +kernel
def t78537 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t78537_ok : checkTreeNode 12 85 10 [2,3,9,8,0,1,0,7,0,6,4] [] [] t78537 = true := by
  decide +kernel
def t78536 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78536_ok : checkTreeNode 12 85 10 [2,3,0,8,0,1,0,7,0,6,4] [9] [] t78536 = true := by
  decide +kernel
def t78535 : CertTree := (.advance 9 11 t117421)
theorem t78535_ok : checkTreeNode 12 85 10 [2,3,0,0,0,1,7,0,9,6,4] [] [] t78535 = true := by
  dsimp only [t78535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117421_ok]
  decide +kernel
def t78534 : CertTree := (.dual 9999 [(204,p 0xb96940b49c5a4c4d13c618830c2),(612,p 0xb96940949c4a4c44f24418820c2),(1225,p 0x52523491c318818c2),(1428,p 0x2108)] [])
theorem t78534_ok : checkTreeNode 12 85 10 [2,3,0,0,0,1,7,9,0,6,4] [] [] t78534 = true := by
  decide +kernel
def t78533 : CertTree := (.conflictDup 4 6 9 11)
theorem t78533_ok : checkTreeNode 12 85 10 [2,3,0,0,9,1,7,0,0,6,4] [] [] t78533 = true := by
  decide +kernel
def t78532 : CertTree := (.advance 9 11 t117420)
theorem t78532_ok : checkTreeNode 12 85 10 [2,3,0,9,0,1,7,0,0,6,4] [] [] t78532 = true := by
  dsimp only [t78532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117420_ok]
  decide +kernel
def t78531 : CertTree := (.dual 10000 [(3333,p 0x1521081a2108),(3334,p 0x132108162108),(3333,p 0x84202108)] [])
theorem t78531_ok : checkTreeNode 12 85 10 [2,3,9,0,0,1,7,0,0,6,4] [] [] t78531 = true := by
  decide +kernel
def t78530 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t78530_ok : checkTreeNode 12 85 10 [2,3,0,0,0,1,7,0,0,6,4] [9] [] t78530 = true := by
  decide +kernel
def t78529 : CertTree := (.dual 10000 [(3333,p 0x4cf1ce60e728d1c318818c2),(3334,p 0x4210)] [])
theorem t78529_ok : checkTreeNode 12 85 10 [2,3,0,0,7,1,0,0,9,6,4] [] [] t78529 = true := by
  decide +kernel
def t78528 : CertTree := (.advance 9 11 t117419)
theorem t78528_ok : checkTreeNode 12 85 10 [2,3,0,0,7,1,0,9,0,6,4] [] [] t78528 = true := by
  dsimp only [t78528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117419_ok]
  decide +kernel
def t78527 : CertTree := (.conflictDup 5 7 9 11)
theorem t78527_ok : checkTreeNode 12 85 10 [2,3,0,0,7,1,9,0,0,6,4] [] [] t78527 = true := by
  decide +kernel
def t78526 : CertTree := (.dual 9998 [(833,p 0xbae992730839439c834618830c2),(1250,p 0x2689e39cc),(1250,p 0x264210),(834,p 0x4a52)] [])
theorem t78526_ok : checkTreeNode 12 85 10 [2,3,0,9,7,1,0,0,0,6,4] [] [] t78526 = true := by
  decide +kernel
def t78525 : CertTree := (.dual 9998 [(588,p 0xbae992730839478c41862083102),(2353,p 0x5513c73982108)] [])
theorem t78525_ok : checkTreeNode 12 85 10 [2,3,9,0,7,1,0,0,0,6,4] [] [] t78525 = true := by
  decide +kernel
def t78524 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t78524_ok : checkTreeNode 12 85 10 [2,3,0,0,7,1,0,0,0,6,4] [9] [] t78524 = true := by
  decide +kernel
def t78523 : CertTree := (.advance 9 11 t117418)
theorem t78523_ok : checkTreeNode 12 85 10 [2,3,0,7,0,1,0,9,8,6,4] [] [] t78523 = true := by
  dsimp only [t78523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117418_ok]
  decide +kernel
def t78522 : CertTree := (.conflictDup 5 7 9 11)
theorem t78522_ok : checkTreeNode 12 85 10 [2,3,0,7,0,1,9,0,8,6,4] [] [] t78522 = true := by
  decide +kernel
def t78521 : CertTree := (.conflictDup 4 6 9 11)
theorem t78521_ok : checkTreeNode 12 85 10 [2,3,0,7,9,1,0,0,8,6,4] [] [] t78521 = true := by
  decide +kernel
def t78520 : CertTree := (.conflictDup 0 3 8 10)
theorem t78520_ok : checkTreeNode 12 85 10 [2,3,9,7,0,1,0,0,8,6,4] [] [] t78520 = true := by
  decide +kernel
def t78519 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78519_ok : checkTreeNode 12 85 10 [2,3,0,7,0,1,0,0,8,6,4] [9] [] t78519 = true := by
  decide +kernel
def t78518 : CertTree := (.advance 9 11 t117417)
theorem t78518_ok : checkTreeNode 12 85 10 [2,3,0,7,0,1,0,8,9,6,4] [] [] t78518 = true := by
  dsimp only [t78518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117417_ok]
  decide +kernel
def t78517 : CertTree := (.conflictDup 5 7 9 11)
theorem t78517_ok : checkTreeNode 12 85 10 [2,3,0,7,0,1,9,8,0,6,4] [] [] t78517 = true := by
  decide +kernel
def t78516 : CertTree := (.conflictDup 4 6 9 11)
theorem t78516_ok : checkTreeNode 12 85 10 [2,3,0,7,9,1,0,8,0,6,4] [] [] t78516 = true := by
  decide +kernel
def t78515 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t78515_ok : checkTreeNode 12 85 10 [2,3,9,7,0,1,0,8,0,6,4] [] [] t78515 = true := by
  decide +kernel
def t78514 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78514_ok : checkTreeNode 12 85 10 [2,3,0,7,0,1,0,8,0,6,4] [9] [] t78514 = true := by
  decide +kernel
def t78513 : CertTree := (.advance 9 11 t117416)
theorem t78513_ok : checkTreeNode 12 85 10 [2,3,0,7,0,1,8,0,0,6,4] [] [] t78513 = true := by
  dsimp only [t78513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117416_ok]
  decide +kernel
def t45374 : CertTree := (.branch false t80888 [(2,t80889),(5,t80890),(6,t80891),(7,t80892)])
theorem t45374_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,0,0,8,4,5] [] [] t45374 = true := by
  dsimp only [t45374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80888_ok,t80889_ok,t80890_ok,t80891_ok,t80892_ok]
  decide +kernel
def t45373 : CertTree := (.branch false t80883 [(2,t80884),(5,t80885),(6,t80886),(8,t80887)])
theorem t45373_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,0,8,0,4,5] [] [] t45373 = true := by
  dsimp only [t45373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80883_ok,t80884_ok,t80885_ok,t80886_ok,t80887_ok]
  decide +kernel
def t45372 : CertTree := (.branch false t80878 [(2,t80879),(5,t80880),(7,t80881),(8,t80882)])
theorem t45372_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,8,0,0,4,5] [] [] t45372 = true := by
  dsimp only [t45372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80878_ok,t80879_ok,t80880_ok,t80881_ok,t80882_ok]
  decide +kernel
def t45371 : CertTree := (.branch false t80873 [(2,t80874),(6,t80875),(7,t80876),(8,t80877)])
theorem t45371_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,0,0,0,4,5] [] [] t45371 = true := by
  dsimp only [t45371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80873_ok,t80874_ok,t80875_ok,t80876_ok,t80877_ok]
  decide +kernel
def t42724 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42724_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,0,8,7,6,4] [] [] t42724 = true := by
  decide +kernel
def t42723 : CertTree := (.dual 10000 [(909,p 0x5c941c4a0c3cd24418820c2),(1818,p 0x21081a48e18c4),(909,p 0x842069218c6),(1819,p 0x2108)] [])
theorem t42723_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,8,0,7,6,4] [] [] t42723 = true := by
  decide +kernel
def t42722 : CertTree := (.dual 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] [])
theorem t42722_ok : checkTreeNode 12 85 9 [2,3,0,0,8,1,0,0,7,6,4] [] [] t42722 = true := by
  decide +kernel
def t42721 : CertTree := (.branch false t78542 [(2,t78543),(4,t78544),(6,t78545),(7,t78546)])
theorem t42721_ok : checkTreeNode 12 85 9 [2,3,0,8,0,1,0,0,7,6,4] [] [] t42721 = true := by
  dsimp only [t42721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78542_ok,t78543_ok,t78544_ok,t78545_ok,t78546_ok]
  decide +kernel
def t42720 : CertTree := (.conflictDup 0 3 8 10)
theorem t42720_ok : checkTreeNode 12 85 9 [2,3,8,0,0,1,0,0,7,6,4] [] [] t42720 = true := by
  decide +kernel
def t42719 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t42719_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,0,0,7,6,4] [8] [] t42719 = true := by
  decide +kernel
def t42718 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42718_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,0,7,8,6,4] [] [] t42718 = true := by
  decide +kernel
def t42717 : CertTree := (.dual 9 [(1,p 0xb96940949c4a4c44f24418820c2),(1,p 0x4a523491c318818c2),(1,p 0x2108)] [])
theorem t42717_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,8,7,0,6,4] [] [] t42717 = true := by
  decide +kernel
def t42716 : CertTree := (.advance 4 6 t78541)
theorem t42716_ok : checkTreeNode 12 85 9 [2,3,0,0,8,1,0,7,0,6,4] [] [] t42716 = true := by
  dsimp only [t42716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78541_ok]
  decide +kernel
def t42715 : CertTree := (.branch false t78536 [(2,t78537),(4,t78538),(6,t78539),(8,t78540)])
theorem t42715_ok : checkTreeNode 12 85 9 [2,3,0,8,0,1,0,7,0,6,4] [] [] t42715 = true := by
  dsimp only [t42715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78536_ok,t78537_ok,t78538_ok,t78539_ok,t78540_ok]
  decide +kernel
def t42714 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e68841842082102),(1428,p 0x12948f1ce61a2108)] [])
theorem t42714_ok : checkTreeNode 12 85 9 [2,3,8,0,0,1,0,7,0,6,4] [] [] t42714 = true := by
  decide +kernel
def t42713 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t42713_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,0,7,0,6,4] [8] [] t42713 = true := by
  decide +kernel
def t42712 : CertTree := (.branch false t78530 [(2,t78531),(3,t78532),(4,t78533),(7,t78534),(8,t78535)])
theorem t42712_ok : checkTreeNode 12 85 9 [2,3,0,0,0,1,7,0,0,6,4] [] [] t42712 = true := by
  dsimp only [t42712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78530_ok,t78531_ok,t78532_ok,t78533_ok,t78534_ok,t78535_ok]
  decide +kernel
def t42711 : CertTree := (.branch false t78524 [(2,t78525),(3,t78526),(6,t78527),(7,t78528),(8,t78529)])
theorem t42711_ok : checkTreeNode 12 85 9 [2,3,0,0,7,1,0,0,0,6,4] [] [] t42711 = true := by
  dsimp only [t42711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78524_ok,t78525_ok,t78526_ok,t78527_ok,t78528_ok,t78529_ok]
  decide +kernel
def t42710 : CertTree := (.branch false t78519 [(2,t78520),(4,t78521),(6,t78522),(7,t78523)])
theorem t42710_ok : checkTreeNode 12 85 9 [2,3,0,7,0,1,0,0,8,6,4] [] [] t42710 = true := by
  dsimp only [t42710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78519_ok,t78520_ok,t78521_ok,t78522_ok,t78523_ok]
  decide +kernel
def t42709 : CertTree := (.branch false t78514 [(2,t78515),(4,t78516),(6,t78517),(8,t78518)])
theorem t42709_ok : checkTreeNode 12 85 9 [2,3,0,7,0,1,0,8,0,6,4] [] [] t42709 = true := by
  dsimp only [t42709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78514_ok,t78515_ok,t78516_ok,t78517_ok,t78518_ok]
  decide +kernel
def t42708 : CertTree := (.advance 5 7 t78513)
theorem t42708_ok : checkTreeNode 12 85 9 [2,3,0,7,0,1,8,0,0,6,4] [] [] t42708 = true := by
  dsimp only [t42708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78513_ok]
  decide +kernel
def t42707 : CertTree := (.dual 9998 [(833,p 0xbae992730839439c834618830c2),(1250,p 0x2689e39cc),(1250,p 0x264210),(834,p 0x4a52)] [])
theorem t42707_ok : checkTreeNode 12 85 9 [2,3,0,7,8,1,0,0,0,6,4] [] [] t42707 = true := by
  decide +kernel
def t42706 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t42706_ok : checkTreeNode 12 85 9 [2,3,8,7,0,1,0,0,0,6,4] [] [] t42706 = true := by
  decide +kernel
def t42705 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t42705_ok : checkTreeNode 12 85 9 [2,3,0,7,0,1,0,0,0,6,4] [8] [] t42705 = true := by
  decide +kernel
def t23006 : CertTree := (.advance 9 11 t45374)
theorem t23006_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,0,8,4,5] [] [] t23006 = true := by
  dsimp only [t23006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45374_ok]
  decide +kernel
def t23005 : CertTree := (.advance 9 11 t45373)
theorem t23005_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,8,0,4,5] [] [] t23005 = true := by
  dsimp only [t23005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45373_ok]
  decide +kernel
def t23004 : CertTree := (.advance 9 11 t45372)
theorem t23004_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,8,0,0,4,5] [] [] t23004 = true := by
  dsimp only [t23004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45372_ok]
  decide +kernel
def t23003 : CertTree := (.advance 9 11 t45371)
theorem t23003_ok : checkTreeNode 12 85 9 [1,2,0,6,7,8,0,0,0,4,5] [] [] t23003 = true := by
  dsimp only [t23003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45371_ok]
  decide +kernel
def t23002 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t23002_ok : checkTreeNode 12 85 9 [1,2,8,6,7,0,0,0,0,4,5] [] [] t23002 = true := by
  decide +kernel
def t23001 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t23001_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,0,0,4,5] [8] [] t23001 = true := by
  decide +kernel
def t21404 : CertTree := (.branch false t42719 [(2,t42720),(3,t42721),(4,t42722),(6,t42723),(7,t42724)])
theorem t21404_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,0,0,7,6,4] [] [] t21404 = true := by
  dsimp only [t21404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42719_ok,t42720_ok,t42721_ok,t42722_ok,t42723_ok,t42724_ok]
  decide +kernel
def t21403 : CertTree := (.branch false t42713 [(2,t42714),(3,t42715),(4,t42716),(6,t42717),(8,t42718)])
theorem t21403_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,0,7,0,6,4] [] [] t21403 = true := by
  dsimp only [t21403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42713_ok,t42714_ok,t42715_ok,t42716_ok,t42717_ok,t42718_ok]
  decide +kernel
def t21402 : CertTree := (.advance 5 7 t42712)
theorem t21402_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,7,0,0,6,4] [] [] t21402 = true := by
  dsimp only [t21402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42712_ok]
  decide +kernel
def t21401 : CertTree := (.advance 4 6 t42711)
theorem t21401_ok : checkTreeNode 12 85 8 [2,3,0,0,7,1,0,0,0,6,4] [] [] t21401 = true := by
  dsimp only [t21401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42711_ok]
  decide +kernel
def t21400 : CertTree := (.branch false t42705 [(2,t42706),(4,t42707),(6,t42708),(7,t42709),(8,t42710)])
theorem t21400_ok : checkTreeNode 12 85 8 [2,3,0,7,0,1,0,0,0,6,4] [] [] t21400 = true := by
  dsimp only [t21400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42705_ok,t42706_ok,t42707_ok,t42708_ok,t42709_ok,t42710_ok]
  decide +kernel
def t21399 : CertTree := (.conflictDup 1 3 9 11)
theorem t21399_ok : checkTreeNode 12 85 8 [2,3,7,0,0,1,0,0,0,6,4] [] [] t21399 = true := by
  decide +kernel
def t21398 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t21398_ok : checkTreeNode 12 85 8 [2,3,0,0,0,1,0,0,0,6,4] [7] [] t21398 = true := by
  decide +kernel
def t11171 : CertTree := (.branch false t23001 [(2,t23002),(5,t23003),(6,t23004),(7,t23005),(8,t23006)])
theorem t11171_ok : checkTreeNode 12 85 8 [1,2,0,6,7,0,0,0,0,4,5] [] [] t11171 = true := by
  dsimp only [t11171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23001_ok,t23002_ok,t23003_ok,t23004_ok,t23005_ok,t23006_ok]
  decide +kernel
def t11170 : CertTree := (.conflictDup 1 3 9 11)
theorem t11170_ok : checkTreeNode 12 85 8 [1,2,7,6,0,0,0,0,0,4,5] [] [] t11170 = true := by
  decide +kernel
def t11169 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t11169_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,0,0,4,5] [7] [] t11169 = true := by
  decide +kernel
def t10244 : CertTree := (.branch false t21398 [(2,t21399),(3,t21400),(4,t21401),(6,t21402),(7,t21403),(8,t21404)])
theorem t10244_ok : checkTreeNode 12 85 7 [2,3,0,0,0,1,0,0,0,6,4] [] [] t10244 = true := by
  dsimp only [t10244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21398_ok,t21399_ok,t21400_ok,t21401_ok,t21402_ok,t21403_ok,t21404_ok]
  decide +kernel
end Pure12L85
