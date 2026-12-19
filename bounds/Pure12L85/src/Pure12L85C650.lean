import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198799 : CertTree := (.conflictDup 5 7 8 10)
theorem t198799_ok : checkTreeNode 12 85 14 [2,1,0,9,6,5,13,7,10,8,4] [] [] t198799 = true := by
  decide +kernel
def t198798 : CertTree := (.conflictDup 2 4 8 11)
theorem t198798_ok : checkTreeNode 12 85 14 [2,1,13,9,6,5,0,7,10,8,4] [] [] t198798 = true := by
  decide +kernel
def t198797 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t198797_ok : checkTreeNode 12 85 14 [2,1,0,9,6,5,0,7,10,8,4] [13] [] t198797 = true := by
  decide +kernel
def t180370 : CertTree := (.conflictDup 3 5 6 8)
theorem t180370_ok : checkTreeNode 12 85 13 [2,1,0,8,10,5,6,12,7,9,4] [] [] t180370 = true := by
  decide +kernel
def t180369 : CertTree := (.conflictDup 1 3 9 11)
theorem t180369_ok : checkTreeNode 12 85 13 [2,1,12,8,10,5,6,0,7,9,4] [] [] t180369 = true := by
  decide +kernel
def t180368 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180368_ok : checkTreeNode 12 85 13 [2,1,0,8,10,5,6,0,7,9,4] [12] [] t180368 = true := by
  decide +kernel
def t180367 : CertTree := (.conflictDup 5 7 7 9)
theorem t180367_ok : checkTreeNode 12 85 13 [2,1,0,8,6,5,12,10,7,9,4] [] [] t180367 = true := by
  decide +kernel
def t180366 : CertTree := (.conflictDup 1 3 9 11)
theorem t180366_ok : checkTreeNode 12 85 13 [2,1,12,8,6,5,0,10,7,9,4] [] [] t180366 = true := by
  decide +kernel
def t180365 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180365_ok : checkTreeNode 12 85 13 [2,1,0,8,6,5,0,10,7,9,4] [12] [] t180365 = true := by
  decide +kernel
def t180364 : CertTree := (.conflictDup 3 6 7 9)
theorem t180364_ok : checkTreeNode 12 85 13 [2,1,0,8,6,5,10,12,7,9,4] [] [] t180364 = true := by
  decide +kernel
def t180363 : CertTree := (.conflictDup 1 3 9 11)
theorem t180363_ok : checkTreeNode 12 85 13 [2,1,12,8,6,5,10,0,7,9,4] [] [] t180363 = true := by
  decide +kernel
def t180362 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180362_ok : checkTreeNode 12 85 13 [2,1,0,8,6,5,10,0,7,9,4] [12] [] t180362 = true := by
  decide +kernel
def t180361 : CertTree := (.branch false t198797 [(2,t198798),(6,t198799)])
theorem t180361_ok : checkTreeNode 12 85 13 [2,1,0,9,6,5,0,7,10,8,4] [] [] t180361 = true := by
  dsimp only [t180361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198797_ok,t198798_ok,t198799_ok]
  decide +kernel
def t148728 : CertTree := (.branch false t180368 [(2,t180369),(7,t180370)])
theorem t148728_ok : checkTreeNode 12 85 12 [2,1,0,8,10,5,6,0,7,9,4] [] [] t148728 = true := by
  dsimp only [t148728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180368_ok,t180369_ok,t180370_ok]
  decide +kernel
def t148727 : CertTree := (.branch false t180365 [(2,t180366),(6,t180367)])
theorem t148727_ok : checkTreeNode 12 85 12 [2,1,0,8,6,5,0,10,7,9,4] [] [] t148727 = true := by
  dsimp only [t148727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180365_ok,t180366_ok,t180367_ok]
  decide +kernel
def t148726 : CertTree := (.branch false t180362 [(2,t180363),(7,t180364)])
theorem t148726_ok : checkTreeNode 12 85 12 [2,1,0,8,6,5,10,0,7,9,4] [] [] t148726 = true := by
  dsimp only [t148726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180362_ok,t180363_ok,t180364_ok]
  decide +kernel
def t148725 : CertTree := (.advance 9 11 t180361)
theorem t148725_ok : checkTreeNode 12 85 12 [2,1,0,9,6,5,0,7,10,8,4] [] [] t148725 = true := by
  dsimp only [t148725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180361_ok]
  decide +kernel
def t109236 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t109236_ok : checkTreeNode 12 85 11 [2,1,0,0,9,5,6,10,7,8,4] [] [] t109236 = true := by
  decide +kernel
def t109235 : CertTree := (.conflictDup 3 5 8 11)
theorem t109235_ok : checkTreeNode 12 85 11 [2,1,0,10,9,5,6,0,7,8,4] [] [] t109235 = true := by
  decide +kernel
def t109234 : CertTree := (.conflictDup 1 3 5 7)
theorem t109234_ok : checkTreeNode 12 85 11 [2,1,10,0,9,5,6,0,7,8,4] [] [] t109234 = true := by
  decide +kernel
def t109233 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t109233_ok : checkTreeNode 12 85 11 [2,1,0,0,9,5,6,0,7,8,4] [10] [] t109233 = true := by
  decide +kernel
def t109232 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t109232_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,6,10,7,8,4] [] [] t109232 = true := by
  decide +kernel
def t109231 : CertTree := (.conflictDup 3 5 8 11)
theorem t109231_ok : checkTreeNode 12 85 11 [2,1,0,9,10,5,6,0,7,8,4] [] [] t109231 = true := by
  decide +kernel
def t109230 : CertTree := (.conflictDup 2 4 8 11)
theorem t109230_ok : checkTreeNode 12 85 11 [2,1,10,9,0,5,6,0,7,8,4] [] [] t109230 = true := by
  decide +kernel
def t109229 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109229_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,6,0,7,8,4] [10] [] t109229 = true := by
  decide +kernel
def t109228 : CertTree := (.conflictDup 6 8 8 10)
theorem t109228_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,6,10,7,9,4] [] [] t109228 = true := by
  decide +kernel
def t109227 : CertTree := (.advance 5 7 t148728)
theorem t109227_ok : checkTreeNode 12 85 11 [2,1,0,8,10,5,6,0,7,9,4] [] [] t109227 = true := by
  dsimp only [t109227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148728_ok]
  decide +kernel
def t109226 : CertTree := (.conflictDup 0 3 9 11)
theorem t109226_ok : checkTreeNode 12 85 11 [2,1,10,8,0,5,6,0,7,9,4] [] [] t109226 = true := by
  decide +kernel
def t109225 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109225_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,6,0,7,9,4] [10] [] t109225 = true := by
  decide +kernel
def t109224 : CertTree := (.conflictDup 5 8 8 10)
theorem t109224_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,6,7,10,8,4] [] [] t109224 = true := by
  decide +kernel
def t109223 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t109223_ok : checkTreeNode 12 85 11 [2,1,0,9,10,5,6,7,0,8,4] [] [] t109223 = true := by
  decide +kernel
def t109222 : CertTree := (.conflictDup 0 3 6 8)
theorem t109222_ok : checkTreeNode 12 85 11 [2,1,10,9,0,5,6,7,0,8,4] [] [] t109222 = true := by
  decide +kernel
def t109221 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109221_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,6,7,0,8,4] [10] [] t109221 = true := by
  decide +kernel
def t109220 : CertTree := (.conflictDup 5 8 8 11)
theorem t109220_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,6,10,8,9,4] [] [] t109220 = true := by
  decide +kernel
def t109219 : CertTree := (.conflictDup 3 5 8 10)
theorem t109219_ok : checkTreeNode 12 85 11 [2,1,0,10,7,5,6,0,8,9,4] [] [] t109219 = true := by
  decide +kernel
def t109218 : CertTree := (.conflictDup 0 3 9 11)
theorem t109218_ok : checkTreeNode 12 85 11 [2,1,10,0,7,5,6,0,8,9,4] [] [] t109218 = true := by
  decide +kernel
def t109217 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t109217_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,6,0,8,9,4] [10] [] t109217 = true := by
  decide +kernel
def t109216 : CertTree := (.conflictDup 5 8 8 11)
theorem t109216_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,6,10,9,8,4] [] [] t109216 = true := by
  decide +kernel
def t109215 : CertTree := (.conflictDup 4 7 8 11)
theorem t109215_ok : checkTreeNode 12 85 11 [2,1,0,7,10,5,6,0,9,8,4] [] [] t109215 = true := by
  decide +kernel
def t109214 : CertTree := (.conflictDup 2 4 8 10)
theorem t109214_ok : checkTreeNode 12 85 11 [2,1,10,7,0,5,6,0,9,8,4] [] [] t109214 = true := by
  decide +kernel
def t109213 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109213_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,6,0,9,8,4] [10] [] t109213 = true := by
  decide +kernel
def t109212 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t109212_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,6,9,10,8,4] [] [] t109212 = true := by
  decide +kernel
def t109211 : CertTree := (.conflictDup 4 6 6 8)
theorem t109211_ok : checkTreeNode 12 85 11 [2,1,0,7,10,5,6,9,0,8,4] [] [] t109211 = true := by
  decide +kernel
def t109210 : CertTree := (.conflictDup 0 4 5 8)
theorem t109210_ok : checkTreeNode 12 85 11 [2,1,10,7,0,5,6,9,0,8,4] [] [] t109210 = true := by
  decide +kernel
def t109209 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109209_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,6,9,0,8,4] [10] [] t109209 = true := by
  decide +kernel
def t109208 : CertTree := (.conflictDup 5 8 8 11)
theorem t109208_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,6,10,8,9,4] [] [] t109208 = true := by
  decide +kernel
def t109207 : CertTree := (.conflictDup 4 7 8 11)
theorem t109207_ok : checkTreeNode 12 85 11 [2,1,0,7,10,5,6,0,8,9,4] [] [] t109207 = true := by
  decide +kernel
def t109206 : CertTree := (.conflictDup 0 3 9 11)
theorem t109206_ok : checkTreeNode 12 85 11 [2,1,10,7,0,5,6,0,8,9,4] [] [] t109206 = true := by
  decide +kernel
def t109205 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109205_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,6,0,8,9,4] [10] [] t109205 = true := by
  decide +kernel
def t109204 : CertTree := (.conflictDup 5 8 8 10)
theorem t109204_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,6,8,10,9,4] [] [] t109204 = true := by
  decide +kernel
def t109203 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t109203_ok : checkTreeNode 12 85 11 [2,1,0,7,10,5,6,8,0,9,4] [] [] t109203 = true := by
  decide +kernel
def t109202 : CertTree := (.conflictDup 0 3 9 11)
theorem t109202_ok : checkTreeNode 12 85 11 [2,1,10,7,0,5,6,8,0,9,4] [] [] t109202 = true := by
  decide +kernel
def t109201 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109201_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,6,8,0,9,4] [10] [] t109201 = true := by
  decide +kernel
def t109200 : CertTree := (.conflictDup 6 8 8 11)
theorem t109200_ok : checkTreeNode 12 85 11 [2,1,0,0,6,5,10,9,7,8,4] [] [] t109200 = true := by
  decide +kernel
def t109199 : CertTree := (.conflictDup 3 5 7 9)
theorem t109199_ok : checkTreeNode 12 85 11 [2,1,0,10,6,5,0,9,7,8,4] [] [] t109199 = true := by
  decide +kernel
def t109198 : CertTree := (.conflictDup 1 3 4 6)
theorem t109198_ok : checkTreeNode 12 85 11 [2,1,10,0,6,5,0,9,7,8,4] [] [] t109198 = true := by
  decide +kernel
def t109197 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109197_ok : checkTreeNode 12 85 11 [2,1,0,0,6,5,0,9,7,8,4] [10] [] t109197 = true := by
  decide +kernel
def t109196 : CertTree := (.conflictDup 5 7 7 9)
theorem t109196_ok : checkTreeNode 12 85 11 [2,1,0,0,6,5,10,8,7,9,4] [] [] t109196 = true := by
  decide +kernel
def t109195 : CertTree := (.conflictDup 3 5 8 10)
theorem t109195_ok : checkTreeNode 12 85 11 [2,1,0,10,6,5,0,8,7,9,4] [] [] t109195 = true := by
  decide +kernel
def t109194 : CertTree := (.conflictDup 0 3 9 11)
theorem t109194_ok : checkTreeNode 12 85 11 [2,1,10,0,6,5,0,8,7,9,4] [] [] t109194 = true := by
  decide +kernel
def t109193 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109193_ok : checkTreeNode 12 85 11 [2,1,0,0,6,5,0,8,7,9,4] [10] [] t109193 = true := by
  decide +kernel
def t109192 : CertTree := (.advance 4 6 t148727)
theorem t109192_ok : checkTreeNode 12 85 11 [2,1,0,8,6,5,0,10,7,9,4] [] [] t109192 = true := by
  dsimp only [t109192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148727_ok]
  decide +kernel
def t109191 : CertTree := (.advance 4 6 t148726)
theorem t109191_ok : checkTreeNode 12 85 11 [2,1,0,8,6,5,10,0,7,9,4] [] [] t109191 = true := by
  dsimp only [t109191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148726_ok]
  decide +kernel
def t109190 : CertTree := (.conflictDup 0 3 9 11)
theorem t109190_ok : checkTreeNode 12 85 11 [2,1,10,8,6,5,0,0,7,9,4] [] [] t109190 = true := by
  decide +kernel
def t109189 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t109189_ok : checkTreeNode 12 85 11 [2,1,0,8,6,5,0,0,7,9,4] [10] [] t109189 = true := by
  decide +kernel
def t109188 : CertTree := (.conflictDup 4 7 8 11)
theorem t109188_ok : checkTreeNode 12 85 11 [2,1,0,0,6,5,10,7,9,8,4] [] [] t109188 = true := by
  decide +kernel
def t109187 : CertTree := (.conflictDup 3 6 8 11)
theorem t109187_ok : checkTreeNode 12 85 11 [2,1,0,10,6,5,0,7,9,8,4] [] [] t109187 = true := by
  decide +kernel
def t109186 : CertTree := (.conflictDup 1 3 4 6)
theorem t109186_ok : checkTreeNode 12 85 11 [2,1,10,0,6,5,0,7,9,8,4] [] [] t109186 = true := by
  decide +kernel
def t109185 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109185_ok : checkTreeNode 12 85 11 [2,1,0,0,6,5,0,7,9,8,4] [10] [] t109185 = true := by
  decide +kernel
def t109184 : CertTree := (.dual 9999 [(667,p 0xf24418820c2),(666,p 0xd24418820c2),(667,p 0xb1c318818c2)] [])
theorem t109184_ok : checkTreeNode 12 85 11 [2,1,0,0,6,5,9,7,10,8,4] [] [] t109184 = true := by
  decide +kernel
def t109183 : CertTree := (.conflictDup 3 5 6 8)
theorem t109183_ok : checkTreeNode 12 85 11 [2,1,0,10,6,5,9,7,0,8,4] [] [] t109183 = true := by
  decide +kernel
def t109182 : CertTree := (.conflictDup 1 3 4 6)
theorem t109182_ok : checkTreeNode 12 85 11 [2,1,10,0,6,5,9,7,0,8,4] [] [] t109182 = true := by
  decide +kernel
def t109181 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t109181_ok : checkTreeNode 12 85 11 [2,1,0,0,6,5,9,7,0,8,4] [10] [] t109181 = true := by
  decide +kernel
def t109180 : CertTree := (.advance 4 6 t148725)
theorem t109180_ok : checkTreeNode 12 85 11 [2,1,0,9,6,5,0,7,10,8,4] [] [] t109180 = true := by
  dsimp only [t109180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148725_ok]
  decide +kernel
def t109179 : CertTree := (.conflictDup 3 5 5 7)
theorem t109179_ok : checkTreeNode 12 85 11 [2,1,0,9,6,5,10,7,0,8,4] [] [] t109179 = true := by
  decide +kernel
def t109178 : CertTree := (.conflictDup 1 3 4 6)
theorem t109178_ok : checkTreeNode 12 85 11 [2,1,10,9,6,5,0,7,0,8,4] [] [] t109178 = true := by
  decide +kernel
def t109177 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109177_ok : checkTreeNode 12 85 11 [2,1,0,9,6,5,0,7,0,8,4] [10] [] t109177 = true := by
  decide +kernel
def t109176 : CertTree := (.conflictDup 4 7 8 11)
theorem t109176_ok : checkTreeNode 12 85 11 [2,1,0,0,6,5,10,7,8,9,4] [] [] t109176 = true := by
  decide +kernel
def t109175 : CertTree := (.conflictDup 3 6 8 11)
theorem t109175_ok : checkTreeNode 12 85 11 [2,1,0,10,6,5,0,7,8,9,4] [] [] t109175 = true := by
  decide +kernel
def t109174 : CertTree := (.conflictDup 0 3 9 11)
theorem t109174_ok : checkTreeNode 12 85 11 [2,1,10,0,6,5,0,7,8,9,4] [] [] t109174 = true := by
  decide +kernel
def t109173 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109173_ok : checkTreeNode 12 85 11 [2,1,0,0,6,5,0,7,8,9,4] [10] [] t109173 = true := by
  decide +kernel
def t71338 : CertTree := (.conflictDup 6 8 8 10)
theorem t71338_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,6,9,7,8,4] [] [] t71338 = true := by
  decide +kernel
def t71337 : CertTree := (.branch false t109233 [(2,t109234),(3,t109235),(7,t109236)])
theorem t71337_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,6,0,7,8,4] [] [] t71337 = true := by
  dsimp only [t71337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109233_ok,t109234_ok,t109235_ok,t109236_ok]
  decide +kernel
def t71336 : CertTree := (.branch false t109229 [(2,t109230),(4,t109231),(7,t109232)])
theorem t71336_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,6,0,7,8,4] [] [] t71336 = true := by
  dsimp only [t71336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109229_ok,t109230_ok,t109231_ok,t109232_ok]
  decide +kernel
def t71335 : CertTree := (.conflictDup 0 3 9 11)
theorem t71335_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,6,0,7,8,4] [] [] t71335 = true := by
  decide +kernel
def t71334 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t71334_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,6,0,7,8,4] [9] [] t71334 = true := by
  decide +kernel
def t71333 : CertTree := (.conflictDup 4 6 9 11)
theorem t71333_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,6,0,7,9,4] [] [] t71333 = true := by
  decide +kernel
def t71332 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t71332_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,6,9,7,0,4] [] [] t71332 = true := by
  decide +kernel
def t71331 : CertTree := (.dual 14 [(1,p 0xb96a4972d0714830941442083c718830c2)] [])
theorem t71331_ok : checkTreeNode 12 85 10 [2,1,0,9,8,5,6,0,7,0,4] [] [] t71331 = true := by
  decide +kernel
def t71330 : CertTree := (.dual 10000 [(526,p 0xb96a497290712830941478c41862083102),(1053,p 0x2e5a924c841c2908),(1053,p 0x16a5084202108)] [])
theorem t71330_ok : checkTreeNode 12 85 10 [2,1,9,0,8,5,6,0,7,0,4] [] [] t71330 = true := by
  decide +kernel
def t71329 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71329_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,6,0,7,0,4] [9] [] t71329 = true := by
  decide +kernel
def t71328 : CertTree := (.branch false t109225 [(2,t109226),(4,t109227),(7,t109228)])
theorem t71328_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,6,0,7,9,4] [] [] t71328 = true := by
  dsimp only [t71328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109225_ok,t109226_ok,t109227_ok,t109228_ok]
  decide +kernel
def t71327 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71327_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,6,9,7,0,4] [] [] t71327 = true := by
  decide +kernel
def t71326 : CertTree := (.dual 14 [(1,p 0xb96a4972d0714830941442083c718830c2)] [])
theorem t71326_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,6,0,7,0,4] [] [] t71326 = true := by
  decide +kernel
def t71325 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t71325_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,6,0,7,0,4] [] [] t71325 = true := by
  decide +kernel
def t71324 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t71324_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,6,0,7,0,4] [9] [] t71324 = true := by
  decide +kernel
def t71323 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t71323_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,6,7,9,8,4] [] [] t71323 = true := by
  decide +kernel
def t71322 : CertTree := (.dual 33 [(2,p 0x5cb4a05a4e2d2612929134618830c2),(2,p 0xa92940b1c318818c2),(1,p 0x1294891c318818c2)] [])
theorem t71322_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,6,7,0,8,4] [] [] t71322 = true := by
  decide +kernel
def t71321 : CertTree := (.branch false t109221 [(2,t109222),(4,t109223),(8,t109224)])
theorem t71321_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,6,7,0,8,4] [] [] t71321 = true := by
  dsimp only [t71321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109221_ok,t109222_ok,t109223_ok,t109224_ok]
  decide +kernel
def t71320 : CertTree := (.conflictDup 0 3 9 11)
theorem t71320_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,6,7,0,8,4] [] [] t71320 = true := by
  decide +kernel
def t71319 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t71319_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,6,7,0,8,4] [9] [] t71319 = true := by
  decide +kernel
def t71318 : CertTree := (.conflictDup 6 8 9 11)
theorem t71318_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,6,7,0,9,4] [] [] t71318 = true := by
  decide +kernel
def t71317 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71317_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,6,7,9,0,4] [] [] t71317 = true := by
  decide +kernel
def t71316 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t71316_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,6,7,0,0,4] [] [] t71316 = true := by
  decide +kernel
def t71315 : CertTree := (.conflictDup 1 4 5 8)
theorem t71315_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,6,7,0,0,4] [] [] t71315 = true := by
  decide +kernel
def t71314 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71314_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,6,7,0,0,4] [9] [] t71314 = true := by
  decide +kernel
def t71313 : CertTree := (.branch false t109217 [(2,t109218),(3,t109219),(7,t109220)])
theorem t71313_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,6,0,8,9,4] [] [] t71313 = true := by
  dsimp only [t71313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109217_ok,t109218_ok,t109219_ok,t109220_ok]
  decide +kernel
def t71312 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t71312_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,6,9,8,0,4] [] [] t71312 = true := by
  decide +kernel
def t71311 : CertTree := (.dual 9998 [(556,p 0xb96a4972d07128309414420834618830c2),(277,p 0x5cb524b948389418420a34618830c2)] [])
theorem t71311_ok : checkTreeNode 12 85 10 [2,1,0,9,7,5,6,0,8,0,4] [] [] t71311 = true := by
  decide +kernel
def t71310 : CertTree := (.conflictDup 0 3 4 6)
theorem t71310_ok : checkTreeNode 12 85 10 [2,1,9,0,7,5,6,0,8,0,4] [] [] t71310 = true := by
  decide +kernel
def t71309 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71309_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,6,0,8,0,4] [9] [] t71309 = true := by
  decide +kernel
def t71308 : CertTree := (.branch false t109213 [(2,t109214),(4,t109215),(7,t109216)])
theorem t71308_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,6,0,9,8,4] [] [] t71308 = true := by
  dsimp only [t71308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109213_ok,t109214_ok,t109215_ok,t109216_ok]
  decide +kernel
def t71307 : CertTree := (.branch false t109209 [(2,t109210),(4,t109211),(8,t109212)])
theorem t71307_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,6,9,0,8,4] [] [] t71307 = true := by
  dsimp only [t71307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109209_ok,t109210_ok,t109211_ok,t109212_ok]
  decide +kernel
def t71306 : CertTree := (.dual 15 [(1,p 0x5d72d0716830941442083c718838c2)] [])
theorem t71306_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,6,0,0,8,4] [] [] t71306 = true := by
  decide +kernel
def t71305 : CertTree := (.conflictDup 0 3 9 11)
theorem t71305_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,6,0,0,8,4] [] [] t71305 = true := by
  decide +kernel
def t71304 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t71304_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,6,0,0,8,4] [9] [] t71304 = true := by
  decide +kernel
def t71303 : CertTree := (.branch false t109205 [(2,t109206),(4,t109207),(7,t109208)])
theorem t71303_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,6,0,8,9,4] [] [] t71303 = true := by
  dsimp only [t71303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109205_ok,t109206_ok,t109207_ok,t109208_ok]
  decide +kernel
def t71302 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71302_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,6,9,8,0,4] [] [] t71302 = true := by
  decide +kernel
def t71301 : CertTree := (.dual 14 [(1,p 0xb96a4972d0714830941442083c718830c2)] [])
theorem t71301_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,6,0,8,0,4] [] [] t71301 = true := by
  decide +kernel
def t71300 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t71300_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,6,0,8,0,4] [] [] t71300 = true := by
  decide +kernel
def t71299 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t71299_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,6,0,8,0,4] [9] [] t71299 = true := by
  decide +kernel
def t71298 : CertTree := (.branch false t109201 [(2,t109202),(4,t109203),(8,t109204)])
theorem t71298_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,6,8,0,9,4] [] [] t71298 = true := by
  dsimp only [t71298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109201_ok,t109202_ok,t109203_ok,t109204_ok]
  decide +kernel
def t71297 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71297_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,6,8,9,0,4] [] [] t71297 = true := by
  decide +kernel
def t71296 : CertTree := (.conflictDup 4 6 6 8)
theorem t71296_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,6,8,0,0,4] [] [] t71296 = true := by
  decide +kernel
def t71295 : CertTree := (.conflictDup 0 4 5 8)
theorem t71295_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,6,8,0,0,4] [] [] t71295 = true := by
  decide +kernel
def t71294 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71294_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,6,8,0,0,4] [9] [] t71294 = true := by
  decide +kernel
def t71293 : CertTree := (.branch false t109197 [(2,t109198),(3,t109199),(6,t109200)])
theorem t71293_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,0,9,7,8,4] [] [] t71293 = true := by
  dsimp only [t71293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109197_ok,t109198_ok,t109199_ok,t109200_ok]
  decide +kernel
def t71292 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t71292_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,9,0,7,8,4] [] [] t71292 = true := by
  decide +kernel
def t71291 : CertTree := (.conflictDup 3 5 8 10)
theorem t71291_ok : checkTreeNode 12 85 10 [2,1,0,9,6,5,0,0,7,8,4] [] [] t71291 = true := by
  decide +kernel
def t71290 : CertTree := (.conflictDup 0 3 9 11)
theorem t71290_ok : checkTreeNode 12 85 10 [2,1,9,0,6,5,0,0,7,8,4] [] [] t71290 = true := by
  decide +kernel
def t71289 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t71289_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,0,0,7,8,4] [9] [] t71289 = true := by
  decide +kernel
def t71288 : CertTree := (.branch false t109193 [(2,t109194),(3,t109195),(6,t109196)])
theorem t71288_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,0,8,7,9,4] [] [] t71288 = true := by
  dsimp only [t71288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109193_ok,t109194_ok,t109195_ok,t109196_ok]
  decide +kernel
def t71287 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t71287_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,9,8,7,0,4] [] [] t71287 = true := by
  decide +kernel
def t71286 : CertTree := (.conflictDup 3 5 7 9)
theorem t71286_ok : checkTreeNode 12 85 10 [2,1,0,9,6,5,0,8,7,0,4] [] [] t71286 = true := by
  decide +kernel
def t71285 : CertTree := (.dual 11 [(1,p 0xb96a48b520992730839468c41852082902),(1,p 0xb94a48739c2108),(2,p 0xa52839ce)] [])
theorem t71285_ok : checkTreeNode 12 85 10 [2,1,9,0,6,5,0,8,7,0,4] [] [] t71285 = true := by
  decide +kernel
def t71284 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t71284_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,0,8,7,0,4] [9] [] t71284 = true := by
  decide +kernel
def t71283 : CertTree := (.conflictDup 5 7 9 11)
theorem t71283_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,8,0,7,9,4] [] [] t71283 = true := by
  decide +kernel
def t71282 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t71282_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,8,9,7,0,4] [] [] t71282 = true := by
  decide +kernel
def t71281 : CertTree := (.dual 9998 [(556,p 0xb96a4972d07128309414420834618830c2),(277,p 0x5cb524b948389418420a34618830c2)] [])
theorem t71281_ok : checkTreeNode 12 85 10 [2,1,0,9,6,5,8,0,7,0,4] [] [] t71281 = true := by
  decide +kernel
def t71280 : CertTree := (.dual 10000 [(526,p 0xb96a497290712830941478c41862083102),(1053,p 0x2e5a924c841c2908),(1053,p 0x16a5084202108)] [])
theorem t71280_ok : checkTreeNode 12 85 10 [2,1,9,0,6,5,8,0,7,0,4] [] [] t71280 = true := by
  decide +kernel
def t71279 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71279_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,8,0,7,0,4] [9] [] t71279 = true := by
  decide +kernel
def t71278 : CertTree := (.branch false t109189 [(2,t109190),(6,t109191),(7,t109192)])
theorem t71278_ok : checkTreeNode 12 85 10 [2,1,0,8,6,5,0,0,7,9,4] [] [] t71278 = true := by
  dsimp only [t71278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109189_ok,t109190_ok,t109191_ok,t109192_ok]
  decide +kernel
def t71277 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t71277_ok : checkTreeNode 12 85 10 [2,1,0,8,6,5,0,9,7,0,4] [] [] t71277 = true := by
  decide +kernel
def t71276 : CertTree := (.conflictDup 3 5 5 7)
theorem t71276_ok : checkTreeNode 12 85 10 [2,1,0,8,6,5,9,0,7,0,4] [] [] t71276 = true := by
  decide +kernel
def t71275 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t71275_ok : checkTreeNode 12 85 10 [2,1,9,8,6,5,0,0,7,0,4] [] [] t71275 = true := by
  decide +kernel
def t71274 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t71274_ok : checkTreeNode 12 85 10 [2,1,0,8,6,5,0,0,7,0,4] [9] [] t71274 = true := by
  decide +kernel
def t71273 : CertTree := (.branch false t109185 [(2,t109186),(3,t109187),(6,t109188)])
theorem t71273_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,0,7,9,8,4] [] [] t71273 = true := by
  dsimp only [t71273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109185_ok,t109186_ok,t109187_ok,t109188_ok]
  decide +kernel
def t71272 : CertTree := (.branch false t109181 [(2,t109182),(3,t109183),(8,t109184)])
theorem t71272_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,9,7,0,8,4] [] [] t71272 = true := by
  dsimp only [t71272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109181_ok,t109182_ok,t109183_ok,t109184_ok]
  decide +kernel
def t71271 : CertTree := (.branch false t109177 [(2,t109178),(6,t109179),(8,t109180)])
theorem t71271_ok : checkTreeNode 12 85 10 [2,1,0,9,6,5,0,7,0,8,4] [] [] t71271 = true := by
  dsimp only [t71271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109177_ok,t109178_ok,t109179_ok,t109180_ok]
  decide +kernel
def t71270 : CertTree := (.conflictDup 0 3 9 11)
theorem t71270_ok : checkTreeNode 12 85 10 [2,1,9,0,6,5,0,7,0,8,4] [] [] t71270 = true := by
  decide +kernel
def t71269 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71269_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,0,7,0,8,4] [9] [] t71269 = true := by
  decide +kernel
def t71268 : CertTree := (.branch false t109173 [(2,t109174),(3,t109175),(6,t109176)])
theorem t71268_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,0,7,8,9,4] [] [] t71268 = true := by
  dsimp only [t71268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109173_ok,t109174_ok,t109175_ok,t109176_ok]
  decide +kernel
def t71267 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t71267_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,9,7,8,0,4] [] [] t71267 = true := by
  decide +kernel
def t71266 : CertTree := (.conflictDup 3 5 7 9)
theorem t71266_ok : checkTreeNode 12 85 10 [2,1,0,9,6,5,0,7,8,0,4] [] [] t71266 = true := by
  decide +kernel
def t71265 : CertTree := (.dual 11 [(1,p 0xb96a48b520992730839468c41852082902),(1,p 0xb94a48739c2108),(2,p 0xa52839ce)] [])
theorem t71265_ok : checkTreeNode 12 85 10 [2,1,9,0,6,5,0,7,8,0,4] [] [] t71265 = true := by
  decide +kernel
def t71264 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t71264_ok : checkTreeNode 12 85 10 [2,1,0,0,6,5,0,7,8,0,4] [9] [] t71264 = true := by
  decide +kernel
def t38313 : CertTree := (.branch false t71334 [(2,t71335),(3,t71336),(4,t71337),(7,t71338)])
theorem t38313_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,6,0,7,8,4] [] [] t38313 = true := by
  dsimp only [t38313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71334_ok,t71335_ok,t71336_ok,t71337_ok,t71338_ok]
  decide +kernel
def t38312 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38312_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,6,8,7,0,4] [] [] t38312 = true := by
  decide +kernel
def t38311 : CertTree := (.branch false t71329 [(2,t71330),(3,t71331),(7,t71332),(9,t71333)])
theorem t38311_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,6,0,7,0,4] [] [] t38311 = true := by
  dsimp only [t38311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71329_ok,t71330_ok,t71331_ok,t71332_ok,t71333_ok]
  decide +kernel
def t38310 : CertTree := (.branch false t71324 [(2,t71325),(4,t71326),(7,t71327),(9,t71328)])
theorem t38310_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,6,0,7,0,4] [] [] t38310 = true := by
  dsimp only [t38310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71324_ok,t71325_ok,t71326_ok,t71327_ok,t71328_ok]
  decide +kernel
def t38309 : CertTree := (.conflictDup 0 3 5 7)
theorem t38309_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,6,0,7,0,4] [] [] t38309 = true := by
  decide +kernel
def t38308 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t38308_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,6,0,7,0,4] [8] [] t38308 = true := by
  decide +kernel
def t38307 : CertTree := (.branch false t71319 [(2,t71320),(3,t71321),(4,t71322),(8,t71323)])
theorem t38307_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,6,7,0,8,4] [] [] t38307 = true := by
  dsimp only [t38307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71319_ok,t71320_ok,t71321_ok,t71322_ok,t71323_ok]
  decide +kernel
def t38306 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38306_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,6,7,8,0,4] [] [] t38306 = true := by
  decide +kernel
def t38305 : CertTree := (.conflictDup 4 6 6 8)
theorem t38305_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,6,7,0,0,4] [] [] t38305 = true := by
  decide +kernel
def t38304 : CertTree := (.branch false t71314 [(2,t71315),(4,t71316),(8,t71317),(9,t71318)])
theorem t38304_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,6,7,0,0,4] [] [] t38304 = true := by
  dsimp only [t38304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71314_ok,t71315_ok,t71316_ok,t71317_ok,t71318_ok]
  decide +kernel
def t38303 : CertTree := (.conflictDup 0 3 5 7)
theorem t38303_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,6,7,0,0,4] [] [] t38303 = true := by
  decide +kernel
def t38302 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38302_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,6,7,0,0,4] [8] [] t38302 = true := by
  decide +kernel
def t38301 : CertTree := (.conflictDup 4 6 9 11)
theorem t38301_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,6,0,0,8,4] [] [] t38301 = true := by
  decide +kernel
def t38300 : CertTree := (.branch false t71309 [(2,t71310),(3,t71311),(7,t71312),(9,t71313)])
theorem t38300_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,6,0,8,0,4] [] [] t38300 = true := by
  dsimp only [t38300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71309_ok,t71310_ok,t71311_ok,t71312_ok,t71313_ok]
  decide +kernel
def t38299 : CertTree := (.dual 10006 [(185,p 0x175cb4a05a4e2d2614929134618830c2),(371,p 0x175cb4a05a4e252612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t38299_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,6,8,0,0,4] [] [] t38299 = true := by
  decide +kernel
def t38298 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t38298_ok : checkTreeNode 12 85 9 [2,1,0,8,7,5,6,0,0,0,4] [] [] t38298 = true := by
  decide +kernel
def t38297 : CertTree := (.conflictDup 0 3 5 7)
theorem t38297_ok : checkTreeNode 12 85 9 [2,1,8,0,7,5,6,0,0,0,4] [] [] t38297 = true := by
  decide +kernel
def t38296 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t38296_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,6,0,0,0,4] [8] [] t38296 = true := by
  decide +kernel
def t38295 : CertTree := (.branch false t71304 [(2,t71305),(4,t71306),(7,t71307),(8,t71308)])
theorem t38295_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,6,0,0,8,4] [] [] t38295 = true := by
  dsimp only [t38295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71304_ok,t71305_ok,t71306_ok,t71307_ok,t71308_ok]
  decide +kernel
def t38294 : CertTree := (.branch false t71299 [(2,t71300),(4,t71301),(7,t71302),(9,t71303)])
theorem t38294_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,6,0,8,0,4] [] [] t38294 = true := by
  dsimp only [t38294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71299_ok,t71300_ok,t71301_ok,t71302_ok,t71303_ok]
  decide +kernel
def t38293 : CertTree := (.branch false t71294 [(2,t71295),(4,t71296),(8,t71297),(9,t71298)])
theorem t38293_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,6,8,0,0,4] [] [] t38293 = true := by
  dsimp only [t38293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71294_ok,t71295_ok,t71296_ok,t71297_ok,t71298_ok]
  decide +kernel
def t38292 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t38292_ok : checkTreeNode 12 85 9 [2,1,0,7,8,5,6,0,0,0,4] [] [] t38292 = true := by
  decide +kernel
def t38291 : CertTree := (.conflictDup 0 3 5 7)
theorem t38291_ok : checkTreeNode 12 85 9 [2,1,8,7,0,5,6,0,0,0,4] [] [] t38291 = true := by
  decide +kernel
def t38290 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t38290_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,6,0,0,0,4] [8] [] t38290 = true := by
  decide +kernel
def t38289 : CertTree := (.branch false t71289 [(2,t71290),(3,t71291),(6,t71292),(7,t71293)])
theorem t38289_ok : checkTreeNode 12 85 9 [2,1,0,0,6,5,0,0,7,8,4] [] [] t38289 = true := by
  dsimp only [t38289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71289_ok,t71290_ok,t71291_ok,t71292_ok,t71293_ok]
  decide +kernel
def t38288 : CertTree := (.branch false t71284 [(2,t71285),(3,t71286),(6,t71287),(9,t71288)])
theorem t38288_ok : checkTreeNode 12 85 9 [2,1,0,0,6,5,0,8,7,0,4] [] [] t38288 = true := by
  dsimp only [t38288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71284_ok,t71285_ok,t71286_ok,t71287_ok,t71288_ok]
  decide +kernel
def t38287 : CertTree := (.branch false t71279 [(2,t71280),(3,t71281),(7,t71282),(9,t71283)])
theorem t38287_ok : checkTreeNode 12 85 9 [2,1,0,0,6,5,8,0,7,0,4] [] [] t38287 = true := by
  dsimp only [t38287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71279_ok,t71280_ok,t71281_ok,t71282_ok,t71283_ok]
  decide +kernel
def t38286 : CertTree := (.branch false t71274 [(2,t71275),(6,t71276),(7,t71277),(9,t71278)])
theorem t38286_ok : checkTreeNode 12 85 9 [2,1,0,8,6,5,0,0,7,0,4] [] [] t38286 = true := by
  dsimp only [t38286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71274_ok,t71275_ok,t71276_ok,t71277_ok,t71278_ok]
  decide +kernel
def t38285 : CertTree := (.conflictDup 0 3 4 6)
theorem t38285_ok : checkTreeNode 12 85 9 [2,1,8,0,6,5,0,0,7,0,4] [] [] t38285 = true := by
  decide +kernel
def t38284 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t38284_ok : checkTreeNode 12 85 9 [2,1,0,0,6,5,0,0,7,0,4] [8] [] t38284 = true := by
  decide +kernel
def t38283 : CertTree := (.branch false t71269 [(2,t71270),(3,t71271),(6,t71272),(8,t71273)])
theorem t38283_ok : checkTreeNode 12 85 9 [2,1,0,0,6,5,0,7,0,8,4] [] [] t38283 = true := by
  dsimp only [t38283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71269_ok,t71270_ok,t71271_ok,t71272_ok,t71273_ok]
  decide +kernel
def t38282 : CertTree := (.branch false t71264 [(2,t71265),(3,t71266),(6,t71267),(9,t71268)])
theorem t38282_ok : checkTreeNode 12 85 9 [2,1,0,0,6,5,0,7,8,0,4] [] [] t38282 = true := by
  dsimp only [t38282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71264_ok,t71265_ok,t71266_ok,t71267_ok,t71268_ok]
  decide +kernel
def t38281 : CertTree := (.dual 10006 [(185,p 0x175cb4a05a4e2d2614929134618830c2),(371,p 0x175cb4a05a4e252612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t38281_ok : checkTreeNode 12 85 9 [2,1,0,0,6,5,8,7,0,0,4] [] [] t38281 = true := by
  decide +kernel
def t38280 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t38280_ok : checkTreeNode 12 85 9 [2,1,0,8,6,5,0,7,0,0,4] [] [] t38280 = true := by
  decide +kernel
def t38279 : CertTree := (.conflictDup 0 3 4 6)
theorem t38279_ok : checkTreeNode 12 85 9 [2,1,8,0,6,5,0,7,0,0,4] [] [] t38279 = true := by
  decide +kernel
def t38278 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t38278_ok : checkTreeNode 12 85 9 [2,1,0,0,6,5,0,7,0,0,4] [8] [] t38278 = true := by
  decide +kernel
def t38277 : CertTree := (.conflictDup 5 7 9 11)
theorem t38277_ok : checkTreeNode 12 85 9 [2,1,0,0,6,5,7,0,0,8,4] [] [] t38277 = true := by
  decide +kernel
def t38276 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t38276_ok : checkTreeNode 12 85 9 [2,1,0,0,6,5,7,0,8,0,4] [] [] t38276 = true := by
  decide +kernel
def t38275 : CertTree := (.dual 10006 [(185,p 0x175cb4a05a4e2d2614929134618830c2),(371,p 0x175cb4a05a4e252612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t38275_ok : checkTreeNode 12 85 9 [2,1,0,0,6,5,7,8,0,0,4] [] [] t38275 = true := by
  decide +kernel
def t38274 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t38274_ok : checkTreeNode 12 85 9 [2,1,0,8,6,5,7,0,0,0,4] [] [] t38274 = true := by
  decide +kernel
def t38273 : CertTree := (.conflictDup 0 3 4 6)
theorem t38273_ok : checkTreeNode 12 85 9 [2,1,8,0,6,5,7,0,0,0,4] [] [] t38273 = true := by
  decide +kernel
def t38272 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t38272_ok : checkTreeNode 12 85 9 [2,1,0,0,6,5,7,0,0,0,4] [8] [] t38272 = true := by
  decide +kernel
def t19147 : CertTree := (.conflictDup 5 7 9 11)
theorem t19147_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,6,0,0,7,4] [] [] t19147 = true := by
  decide +kernel
def t19146 : CertTree := (.branch false t38308 [(2,t38309),(3,t38310),(4,t38311),(7,t38312),(9,t38313)])
theorem t19146_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,6,0,7,0,4] [] [] t19146 = true := by
  dsimp only [t19146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38308_ok,t38309_ok,t38310_ok,t38311_ok,t38312_ok,t38313_ok]
  decide +kernel
def t19145 : CertTree := (.branch false t38302 [(2,t38303),(3,t38304),(4,t38305),(8,t38306),(9,t38307)])
theorem t19145_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,6,7,0,0,4] [] [] t19145 = true := by
  dsimp only [t19145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38302_ok,t38303_ok,t38304_ok,t38305_ok,t38306_ok,t38307_ok]
  decide +kernel
def t19144 : CertTree := (.branch false t38296 [(2,t38297),(3,t38298),(7,t38299),(8,t38300),(9,t38301)])
theorem t19144_ok : checkTreeNode 12 85 8 [2,1,0,0,7,5,6,0,0,0,4] [] [] t19144 = true := by
  dsimp only [t19144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38296_ok,t38297_ok,t38298_ok,t38299_ok,t38300_ok,t38301_ok]
  decide +kernel
def t19143 : CertTree := (.branch false t38290 [(2,t38291),(4,t38292),(7,t38293),(8,t38294),(9,t38295)])
theorem t19143_ok : checkTreeNode 12 85 8 [2,1,0,7,0,5,6,0,0,0,4] [] [] t19143 = true := by
  dsimp only [t19143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38290_ok,t38291_ok,t38292_ok,t38293_ok,t38294_ok,t38295_ok]
  decide +kernel
def t19142 : CertTree := (.dual 10001 [(1667,p 0x2eba6420e21061e58841842082102),(1666,p 0x5d321081a2108)] [])
theorem t19142_ok : checkTreeNode 12 85 8 [2,1,7,0,0,5,6,0,0,0,4] [] [] t19142 = true := by
  decide +kernel
def t19141 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t19141_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,6,0,0,0,4] [7] [] t19141 = true := by
  decide +kernel
def t19140 : CertTree := (.conflictDup 4 6 9 11)
theorem t19140_ok : checkTreeNode 12 85 8 [2,1,0,0,6,5,0,0,0,7,4] [] [] t19140 = true := by
  decide +kernel
def t19139 : CertTree := (.branch false t38284 [(2,t38285),(3,t38286),(6,t38287),(7,t38288),(9,t38289)])
theorem t19139_ok : checkTreeNode 12 85 8 [2,1,0,0,6,5,0,0,7,0,4] [] [] t19139 = true := by
  dsimp only [t19139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38284_ok,t38285_ok,t38286_ok,t38287_ok,t38288_ok,t38289_ok]
  decide +kernel
def t19138 : CertTree := (.branch false t38278 [(2,t38279),(3,t38280),(6,t38281),(8,t38282),(9,t38283)])
theorem t19138_ok : checkTreeNode 12 85 8 [2,1,0,0,6,5,0,7,0,0,4] [] [] t19138 = true := by
  dsimp only [t19138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38278_ok,t38279_ok,t38280_ok,t38281_ok,t38282_ok,t38283_ok]
  decide +kernel
def t19137 : CertTree := (.branch false t38272 [(2,t38273),(3,t38274),(7,t38275),(8,t38276),(9,t38277)])
theorem t19137_ok : checkTreeNode 12 85 8 [2,1,0,0,6,5,7,0,0,0,4] [] [] t19137 = true := by
  dsimp only [t19137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38272_ok,t38273_ok,t38274_ok,t38275_ok,t38276_ok,t38277_ok]
  decide +kernel
def t19136 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0x2e9a239ce),(1666,p 0x2a4a52)] [])
theorem t19136_ok : checkTreeNode 12 85 8 [2,1,0,7,6,5,0,0,0,0,4] [] [] t19136 = true := by
  decide +kernel
def t19135 : CertTree := (.dual 10004 [(690,p 0x2ebae992730839478c41862083102),(1034,p 0x174d13c73982108),(1035,p 0x2e9a239ce),(689,p 0x2a9a239ce),(1035,p 0xaa64210)] [])
theorem t19135_ok : checkTreeNode 12 85 8 [2,1,7,0,6,5,0,0,0,0,4] [] [] t19135 = true := by
  decide +kernel
def t19134 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t19134_ok : checkTreeNode 12 85 8 [2,1,0,0,6,5,0,0,0,0,4] [7] [] t19134 = true := by
  decide +kernel
def t8864 : CertTree := (.branch false t19141 [(2,t19142),(3,t19143),(4,t19144),(7,t19145),(8,t19146),(9,t19147)])
theorem t8864_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,6,0,0,0,4] [] [] t8864 = true := by
  dsimp only [t8864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19141_ok,t19142_ok,t19143_ok,t19144_ok,t19145_ok,t19146_ok,t19147_ok]
  decide +kernel
def t8863 : CertTree := (.branch false t19134 [(2,t19135),(3,t19136),(6,t19137),(7,t19138),(8,t19139),(9,t19140)])
theorem t8863_ok : checkTreeNode 12 85 7 [2,1,0,0,6,5,0,0,0,0,4] [] [] t8863 = true := by
  dsimp only [t8863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19134_ok,t19135_ok,t19136_ok,t19137_ok,t19138_ok,t19139_ok,t19140_ok]
  decide +kernel
end Pure12L85
