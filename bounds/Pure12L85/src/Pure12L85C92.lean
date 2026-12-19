import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207128 : CertTree := (.conflictDup 4 7 8 11)
theorem t207128_ok : checkTreeNode 12 85 15 [5,1,12,0,2,8,11,9,14,4,3] [] [] t207128 = true := by
  decide +kernel
def t207127 : CertTree := (.conflictDup 2 5 5 8)
theorem t207127_ok : checkTreeNode 12 85 15 [5,1,12,14,2,8,11,9,0,4,3] [] [] t207127 = true := by
  decide +kernel
def t207126 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207126_ok : checkTreeNode 12 85 15 [5,1,12,0,2,8,11,9,0,4,3] [14] [] t207126 = true := by
  decide +kernel
def t199102 : CertTree := (.conflictDup 6 8 8 10)
theorem t199102_ok : checkTreeNode 12 85 14 [5,1,10,0,2,12,9,8,13,4,3] [] [] t199102 = true := by
  decide +kernel
def t199101 : CertTree := (.conflictDup 0 4 5 8)
theorem t199101_ok : checkTreeNode 12 85 14 [5,1,10,13,2,12,9,8,0,4,3] [] [] t199101 = true := by
  decide +kernel
def t199100 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199100_ok : checkTreeNode 12 85 14 [5,1,10,0,2,12,9,8,0,4,3] [13] [] t199100 = true := by
  decide +kernel
def t199099 : CertTree := (.conflictDup 4 7 7 9)
theorem t199099_ok : checkTreeNode 12 85 14 [5,1,0,12,2,9,10,8,13,4,3] [] [] t199099 = true := by
  decide +kernel
def t199098 : CertTree := (.conflictDup 2 5 5 8)
theorem t199098_ok : checkTreeNode 12 85 14 [5,1,13,12,2,9,10,8,0,4,3] [] [] t199098 = true := by
  decide +kernel
def t199097 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199097_ok : checkTreeNode 12 85 14 [5,1,0,12,2,9,10,8,0,4,3] [13] [] t199097 = true := by
  decide +kernel
def t199096 : CertTree := (.conflictDup 5 7 8 11)
theorem t199096_ok : checkTreeNode 12 85 14 [5,1,10,0,2,12,8,9,13,4,3] [] [] t199096 = true := by
  decide +kernel
def t199095 : CertTree := (.conflictDup 0 4 5 8)
theorem t199095_ok : checkTreeNode 12 85 14 [5,1,10,13,2,12,8,9,0,4,3] [] [] t199095 = true := by
  decide +kernel
def t199094 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199094_ok : checkTreeNode 12 85 14 [5,1,10,0,2,12,8,9,0,4,3] [13] [] t199094 = true := by
  decide +kernel
def t199093 : CertTree := (.conflictDup 5 7 8 10)
theorem t199093_ok : checkTreeNode 12 85 14 [5,1,0,12,2,9,8,10,13,4,3] [] [] t199093 = true := by
  decide +kernel
def t199092 : CertTree := (.conflictDup 2 5 5 8)
theorem t199092_ok : checkTreeNode 12 85 14 [5,1,13,12,2,9,8,10,0,4,3] [] [] t199092 = true := by
  decide +kernel
def t199091 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199091_ok : checkTreeNode 12 85 14 [5,1,0,12,2,9,8,10,0,4,3] [13] [] t199091 = true := by
  decide +kernel
def t199090 : CertTree := (.conflictDup 3 6 6 8)
theorem t199090_ok : checkTreeNode 12 85 14 [5,1,0,12,2,8,13,9,11,4,3] [] [] t199090 = true := by
  decide +kernel
def t199089 : CertTree := (.conflictDup 2 5 7 11)
theorem t199089_ok : checkTreeNode 12 85 14 [5,1,13,12,2,8,0,9,11,4,3] [] [] t199089 = true := by
  decide +kernel
def t199088 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199088_ok : checkTreeNode 12 85 14 [5,1,0,12,2,8,0,9,11,4,3] [13] [] t199088 = true := by
  decide +kernel
def t199087 : CertTree := (.conflictDup 6 8 8 11)
theorem t199087_ok : checkTreeNode 12 85 14 [5,1,0,12,2,8,11,9,13,4,3] [] [] t199087 = true := by
  decide +kernel
def t199086 : CertTree := (.conflictDup 1 5 5 8)
theorem t199086_ok : checkTreeNode 12 85 14 [5,1,13,12,2,8,11,9,0,4,3] [] [] t199086 = true := by
  decide +kernel
def t199085 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199085_ok : checkTreeNode 12 85 14 [5,1,0,12,2,8,11,9,0,4,3] [13] [] t199085 = true := by
  decide +kernel
def t199084 : CertTree := (.branch false t207126 [(3,t207127),(8,t207128)])
theorem t199084_ok : checkTreeNode 12 85 14 [5,1,12,0,2,8,11,9,0,4,3] [] [] t199084 = true := by
  dsimp only [t199084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207126_ok,t207127_ok,t207128_ok]
  decide +kernel
def t181071 : CertTree := (.conflictDup 0 3 8 10)
theorem t181071_ok : checkTreeNode 12 85 13 [5,1,10,0,2,0,9,8,12,4,3] [] [] t181071 = true := by
  decide +kernel
def t181070 : CertTree := (.branch false t199100 [(3,t199101),(8,t199102)])
theorem t181070_ok : checkTreeNode 12 85 13 [5,1,10,0,2,12,9,8,0,4,3] [] [] t181070 = true := by
  dsimp only [t181070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199100_ok,t199101_ok,t199102_ok]
  decide +kernel
def t181069 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t181069_ok : checkTreeNode 12 85 13 [5,1,10,12,2,0,9,8,0,4,3] [] [] t181069 = true := by
  decide +kernel
def t181068 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t181068_ok : checkTreeNode 12 85 13 [5,1,10,0,2,0,9,8,0,4,3] [12] [] t181068 = true := by
  decide +kernel
def t181067 : CertTree := (.conflictDup 5 7 8 11)
theorem t181067_ok : checkTreeNode 12 85 13 [5,1,0,0,2,9,10,8,12,4,3] [] [] t181067 = true := by
  decide +kernel
def t181066 : CertTree := (.branch false t199097 [(2,t199098),(8,t199099)])
theorem t181066_ok : checkTreeNode 12 85 13 [5,1,0,12,2,9,10,8,0,4,3] [] [] t181066 = true := by
  dsimp only [t181066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199097_ok,t199098_ok,t199099_ok]
  decide +kernel
def t181065 : CertTree := (.conflictDup 0 3 6 8)
theorem t181065_ok : checkTreeNode 12 85 13 [5,1,12,0,2,9,10,8,0,4,3] [] [] t181065 = true := by
  decide +kernel
def t181064 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t181064_ok : checkTreeNode 12 85 13 [5,1,0,0,2,9,10,8,0,4,3] [12] [] t181064 = true := by
  decide +kernel
def t181063 : CertTree := (.conflictDup 0 3 8 10)
theorem t181063_ok : checkTreeNode 12 85 13 [5,1,10,0,2,0,8,9,12,4,3] [] [] t181063 = true := by
  decide +kernel
def t181062 : CertTree := (.branch false t199094 [(3,t199095),(8,t199096)])
theorem t181062_ok : checkTreeNode 12 85 13 [5,1,10,0,2,12,8,9,0,4,3] [] [] t181062 = true := by
  dsimp only [t181062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199094_ok,t199095_ok,t199096_ok]
  decide +kernel
def t181061 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t181061_ok : checkTreeNode 12 85 13 [5,1,10,12,2,0,8,9,0,4,3] [] [] t181061 = true := by
  decide +kernel
def t181060 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t181060_ok : checkTreeNode 12 85 13 [5,1,10,0,2,0,8,9,0,4,3] [12] [] t181060 = true := by
  decide +kernel
def t181059 : CertTree := (.conflictDup 4 7 8 11)
theorem t181059_ok : checkTreeNode 12 85 13 [5,1,0,0,2,9,8,10,12,4,3] [] [] t181059 = true := by
  decide +kernel
def t181058 : CertTree := (.branch false t199091 [(2,t199092),(8,t199093)])
theorem t181058_ok : checkTreeNode 12 85 13 [5,1,0,12,2,9,8,10,0,4,3] [] [] t181058 = true := by
  dsimp only [t181058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199091_ok,t199092_ok,t199093_ok]
  decide +kernel
def t181057 : CertTree := (.conflictDup 0 3 6 8)
theorem t181057_ok : checkTreeNode 12 85 13 [5,1,12,0,2,9,8,10,0,4,3] [] [] t181057 = true := by
  decide +kernel
def t181056 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t181056_ok : checkTreeNode 12 85 13 [5,1,0,0,2,9,8,10,0,4,3] [12] [] t181056 = true := by
  decide +kernel
def t181055 : CertTree := (.conflictDup 5 7 7 9)
theorem t181055_ok : checkTreeNode 12 85 13 [5,1,0,0,2,8,12,9,11,4,3] [] [] t181055 = true := by
  decide +kernel
def t181054 : CertTree := (.branch false t199088 [(2,t199089),(6,t199090)])
theorem t181054_ok : checkTreeNode 12 85 13 [5,1,0,12,2,8,0,9,11,4,3] [] [] t181054 = true := by
  dsimp only [t181054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199088_ok,t199089_ok,t199090_ok]
  decide +kernel
def t181053 : CertTree := (.conflictDup 0 3 8 11)
theorem t181053_ok : checkTreeNode 12 85 13 [5,1,12,0,2,8,0,9,11,4,3] [] [] t181053 = true := by
  decide +kernel
def t181052 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181052_ok : checkTreeNode 12 85 13 [5,1,0,0,2,8,0,9,11,4,3] [12] [] t181052 = true := by
  decide +kernel
def t181051 : CertTree := (.conflictDup 5 7 8 11)
theorem t181051_ok : checkTreeNode 12 85 13 [5,1,0,0,2,8,11,9,12,4,3] [] [] t181051 = true := by
  decide +kernel
def t181050 : CertTree := (.branch false t199085 [(2,t199086),(8,t199087)])
theorem t181050_ok : checkTreeNode 12 85 13 [5,1,0,12,2,8,11,9,0,4,3] [] [] t181050 = true := by
  dsimp only [t181050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199085_ok,t199086_ok,t199087_ok]
  decide +kernel
def t181049 : CertTree := (.advance 1 3 t199084)
theorem t181049_ok : checkTreeNode 12 85 13 [5,1,12,0,2,8,11,9,0,4,3] [] [] t181049 = true := by
  dsimp only [t181049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199084_ok]
  decide +kernel
def t181048 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t181048_ok : checkTreeNode 12 85 13 [5,1,0,0,2,8,11,9,0,4,3] [12] [] t181048 = true := by
  decide +kernel
def t150062 : CertTree := (.conflictDup 5 7 7 9)
theorem t150062_ok : checkTreeNode 12 85 12 [5,1,0,0,2,10,9,8,11,4,3] [] [] t150062 = true := by
  decide +kernel
def t150061 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t150061_ok : checkTreeNode 12 85 12 [5,1,0,11,2,10,9,8,0,4,3] [] [] t150061 = true := by
  decide +kernel
def t150060 : CertTree := (.conflictDup 0 3 6 8)
theorem t150060_ok : checkTreeNode 12 85 12 [5,1,11,0,2,10,9,8,0,4,3] [] [] t150060 = true := by
  decide +kernel
def t150059 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150059_ok : checkTreeNode 12 85 12 [5,1,0,0,2,10,9,8,0,4,3] [11] [] t150059 = true := by
  decide +kernel
def t150058 : CertTree := (.branch false t181068 [(3,t181069),(5,t181070),(8,t181071)])
theorem t150058_ok : checkTreeNode 12 85 12 [5,1,10,0,2,0,9,8,0,4,3] [] [] t150058 = true := by
  dsimp only [t150058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181068_ok,t181069_ok,t181070_ok,t181071_ok]
  decide +kernel
def t150057 : CertTree := (.branch false t181064 [(2,t181065),(3,t181066),(8,t181067)])
theorem t150057_ok : checkTreeNode 12 85 12 [5,1,0,0,2,9,10,8,0,4,3] [] [] t150057 = true := by
  dsimp only [t150057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181064_ok,t181065_ok,t181066_ok,t181067_ok]
  decide +kernel
def t150056 : CertTree := (.conflictDup 5 7 8 11)
theorem t150056_ok : checkTreeNode 12 85 12 [5,1,0,0,2,10,8,9,11,4,3] [] [] t150056 = true := by
  decide +kernel
def t150055 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t150055_ok : checkTreeNode 12 85 12 [5,1,0,11,2,10,8,9,0,4,3] [] [] t150055 = true := by
  decide +kernel
def t150054 : CertTree := (.conflictDup 0 3 6 8)
theorem t150054_ok : checkTreeNode 12 85 12 [5,1,11,0,2,10,8,9,0,4,3] [] [] t150054 = true := by
  decide +kernel
def t150053 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150053_ok : checkTreeNode 12 85 12 [5,1,0,0,2,10,8,9,0,4,3] [11] [] t150053 = true := by
  decide +kernel
def t150052 : CertTree := (.branch false t181060 [(3,t181061),(5,t181062),(8,t181063)])
theorem t150052_ok : checkTreeNode 12 85 12 [5,1,10,0,2,0,8,9,0,4,3] [] [] t150052 = true := by
  dsimp only [t150052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181060_ok,t181061_ok,t181062_ok,t181063_ok]
  decide +kernel
def t150051 : CertTree := (.branch false t181056 [(2,t181057),(3,t181058),(8,t181059)])
theorem t150051_ok : checkTreeNode 12 85 12 [5,1,0,0,2,9,8,10,0,4,3] [] [] t150051 = true := by
  dsimp only [t150051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181056_ok,t181057_ok,t181058_ok,t181059_ok]
  decide +kernel
def t150050 : CertTree := (.branch false t181052 [(2,t181053),(3,t181054),(6,t181055)])
theorem t150050_ok : checkTreeNode 12 85 12 [5,1,0,0,2,8,0,9,11,4,3] [] [] t150050 = true := by
  dsimp only [t150050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181052_ok,t181053_ok,t181054_ok,t181055_ok]
  decide +kernel
def t150049 : CertTree := (.branch false t181048 [(2,t181049),(3,t181050),(8,t181051)])
theorem t150049_ok : checkTreeNode 12 85 12 [5,1,0,0,2,8,11,9,0,4,3] [] [] t150049 = true := by
  dsimp only [t150049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181048_ok,t181049_ok,t181050_ok,t181051_ok]
  decide +kernel
def t150048 : CertTree := (.dual 9998 [(769,p 0x5cb4a0a90730839439c834618828c2),(769,p 0x52521ce70e18c4),(2308,p 0x94a439ce)] [])
theorem t150048_ok : checkTreeNode 12 85 12 [5,1,0,11,2,8,0,9,0,4,3] [] [] t150048 = true := by
  decide +kernel
def t150047 : CertTree := (.dual 2 [(1,p 0x12948739c2908),(1,p 0x94a439ce)] [])
theorem t150047_ok : checkTreeNode 12 85 12 [5,1,11,0,2,8,0,9,0,4,3] [] [] t150047 = true := by
  decide +kernel
def t150046 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t150046_ok : checkTreeNode 12 85 12 [5,1,0,0,2,8,0,9,0,4,3] [11] [] t150046 = true := by
  decide +kernel
def t110652 : CertTree := (.conflictDup 6 8 8 11)
theorem t110652_ok : checkTreeNode 12 85 11 [5,1,0,0,2,0,9,8,10,4,3] [] [] t110652 = true := by
  decide +kernel
def t110651 : CertTree := (.branch false t150059 [(2,t150060),(3,t150061),(8,t150062)])
theorem t110651_ok : checkTreeNode 12 85 11 [5,1,0,0,2,10,9,8,0,4,3] [] [] t110651 = true := by
  dsimp only [t110651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150059_ok,t150060_ok,t150061_ok,t150062_ok]
  decide +kernel
def t110650 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t110650_ok : checkTreeNode 12 85 11 [5,1,0,10,2,0,9,8,0,4,3] [] [] t110650 = true := by
  decide +kernel
def t110649 : CertTree := (.advance 1 3 t150058)
theorem t110649_ok : checkTreeNode 12 85 11 [5,1,10,0,2,0,9,8,0,4,3] [] [] t110649 = true := by
  dsimp only [t110649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150058_ok]
  decide +kernel
def t110648 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110648_ok : checkTreeNode 12 85 11 [5,1,0,0,2,0,9,8,0,4,3] [10] [] t110648 = true := by
  decide +kernel
def t110647 : CertTree := (.dual 5 [(1,p 0x111ce60e728d1c318818c2),(1,p 0x739c58e18c4)] [])
theorem t110647_ok : checkTreeNode 12 85 11 [5,1,0,0,2,9,0,8,10,4,3] [] [] t110647 = true := by
  decide +kernel
def t110646 : CertTree := (.advance 4 6 t150057)
theorem t110646_ok : checkTreeNode 12 85 11 [5,1,0,0,2,9,10,8,0,4,3] [] [] t110646 = true := by
  dsimp only [t110646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150057_ok]
  decide +kernel
def t110645 : CertTree := (.dual 11 [(1,p 0x5cb4a0a90730839439c834618828c2),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t110645_ok : checkTreeNode 12 85 11 [5,1,0,10,2,9,0,8,0,4,3] [] [] t110645 = true := by
  decide +kernel
def t110644 : CertTree := (.conflictDup 1 3 4 6)
theorem t110644_ok : checkTreeNode 12 85 11 [5,1,10,0,2,9,0,8,0,4,3] [] [] t110644 = true := by
  decide +kernel
def t110643 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110643_ok : checkTreeNode 12 85 11 [5,1,0,0,2,9,0,8,0,4,3] [10] [] t110643 = true := by
  decide +kernel
def t110642 : CertTree := (.dual 10000 [(417,p 0x992628f2c518828c2),(416,p 0x890628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t110642_ok : checkTreeNode 12 85 11 [5,1,0,0,2,0,8,10,9,4,3] [] [] t110642 = true := by
  decide +kernel
def t110641 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t110641_ok : checkTreeNode 12 85 11 [5,1,0,0,2,10,8,0,9,4,3] [] [] t110641 = true := by
  decide +kernel
def t110640 : CertTree := (.dual 11 [(1,p 0x2e520e44831439882c518828c2),(1,p 0x10840d18c50e18c4),(1,p 0x8420318c)] [])
theorem t110640_ok : checkTreeNode 12 85 11 [5,1,0,10,2,0,8,0,9,4,3] [] [] t110640 = true := by
  decide +kernel
def t110639 : CertTree := (.conflictDup 0 3 8 11)
theorem t110639_ok : checkTreeNode 12 85 11 [5,1,10,0,2,0,8,0,9,4,3] [] [] t110639 = true := by
  decide +kernel
def t110638 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110638_ok : checkTreeNode 12 85 11 [5,1,0,0,2,0,8,0,9,4,3] [10] [] t110638 = true := by
  decide +kernel
def t110637 : CertTree := (.conflictDup 6 8 8 11)
theorem t110637_ok : checkTreeNode 12 85 11 [5,1,0,0,2,0,8,9,10,4,3] [] [] t110637 = true := by
  decide +kernel
def t110636 : CertTree := (.branch false t150053 [(2,t150054),(3,t150055),(8,t150056)])
theorem t110636_ok : checkTreeNode 12 85 11 [5,1,0,0,2,10,8,9,0,4,3] [] [] t110636 = true := by
  dsimp only [t110636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150053_ok,t150054_ok,t150055_ok,t150056_ok]
  decide +kernel
def t110635 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t110635_ok : checkTreeNode 12 85 11 [5,1,0,10,2,0,8,9,0,4,3] [] [] t110635 = true := by
  decide +kernel
def t110634 : CertTree := (.advance 1 3 t150052)
theorem t110634_ok : checkTreeNode 12 85 11 [5,1,10,0,2,0,8,9,0,4,3] [] [] t110634 = true := by
  dsimp only [t110634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150052_ok]
  decide +kernel
def t110633 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110633_ok : checkTreeNode 12 85 11 [5,1,0,0,2,0,8,9,0,4,3] [10] [] t110633 = true := by
  decide +kernel
def t110632 : CertTree := (.conflictDup 5 7 8 11)
theorem t110632_ok : checkTreeNode 12 85 11 [5,1,0,0,2,9,8,0,10,4,3] [] [] t110632 = true := by
  decide +kernel
def t110631 : CertTree := (.advance 4 6 t150051)
theorem t110631_ok : checkTreeNode 12 85 11 [5,1,0,0,2,9,8,10,0,4,3] [] [] t110631 = true := by
  dsimp only [t110631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150051_ok]
  decide +kernel
def t110630 : CertTree := (.dual 10000 [(3333,p 0xba2420e1c318818c2),(3334,p 0x4210)] [])
theorem t110630_ok : checkTreeNode 12 85 11 [5,1,0,10,2,9,8,0,0,4,3] [] [] t110630 = true := by
  decide +kernel
def t110629 : CertTree := (.conflictDup 1 3 4 6)
theorem t110629_ok : checkTreeNode 12 85 11 [5,1,10,0,2,9,8,0,0,4,3] [] [] t110629 = true := by
  decide +kernel
def t110628 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110628_ok : checkTreeNode 12 85 11 [5,1,0,0,2,9,8,0,0,4,3] [10] [] t110628 = true := by
  decide +kernel
def t110627 : CertTree := (.branch false t150046 [(2,t150047),(3,t150048),(6,t150049),(8,t150050)])
theorem t110627_ok : checkTreeNode 12 85 11 [5,1,0,0,2,8,0,9,0,4,3] [] [] t110627 = true := by
  dsimp only [t110627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150046_ok,t150047_ok,t150048_ok,t150049_ok,t150050_ok]
  decide +kernel
def t72584 : CertTree := (.dual 33 [(2,p 0x2e890628f2c518828c2),(1,p 0x2278e628d1c318818c2),(2,p 0x2278c628b1c318818c2),(3,p 0xf34631458e18c4)] [])
theorem t72584_ok : checkTreeNode 12 85 10 [5,1,0,0,2,0,0,8,9,4,3] [] [] t72584 = true := by
  decide +kernel
def t72583 : CertTree := (.branch false t110648 [(2,t110649),(3,t110650),(5,t110651),(8,t110652)])
theorem t72583_ok : checkTreeNode 12 85 10 [5,1,0,0,2,0,9,8,0,4,3] [] [] t72583 = true := by
  dsimp only [t72583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110648_ok,t110649_ok,t110650_ok,t110651_ok,t110652_ok]
  decide +kernel
def t72582 : CertTree := (.branch false t110643 [(2,t110644),(3,t110645),(6,t110646),(8,t110647)])
theorem t72582_ok : checkTreeNode 12 85 10 [5,1,0,0,2,9,0,8,0,4,3] [] [] t72582 = true := by
  dsimp only [t72582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110643_ok,t110644_ok,t110645_ok,t110646_ok,t110647_ok]
  decide +kernel
def t72581 : CertTree := (.dual 10002 [(986,p 0xb96941544831439882c518828c2),(141,p 0xb9694113c731431882c518820c2),(563,p 0xa4a479a318a),(141,p 0x25291a318a)] [])
theorem t72581_ok : checkTreeNode 12 85 10 [5,1,0,9,2,0,0,8,0,4,3] [] [] t72581 = true := by
  decide +kernel
def t72580 : CertTree := (.dual 9 [(1,p 0xb96941544831468a41852082902),(1,p 0x94a479a318a)] [])
theorem t72580_ok : checkTreeNode 12 85 10 [5,1,9,0,2,0,0,8,0,4,3] [] [] t72580 = true := by
  decide +kernel
def t72579 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t72579_ok : checkTreeNode 12 85 10 [5,1,0,0,2,0,0,8,0,4,3] [9] [] t72579 = true := by
  decide +kernel
def t72578 : CertTree := (.branch false t110638 [(2,t110639),(3,t110640),(5,t110641),(7,t110642)])
theorem t72578_ok : checkTreeNode 12 85 10 [5,1,0,0,2,0,8,0,9,4,3] [] [] t72578 = true := by
  dsimp only [t72578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110638_ok,t110639_ok,t110640_ok,t110641_ok,t110642_ok]
  decide +kernel
def t72577 : CertTree := (.branch false t110633 [(2,t110634),(3,t110635),(5,t110636),(8,t110637)])
theorem t72577_ok : checkTreeNode 12 85 10 [5,1,0,0,2,0,8,9,0,4,3] [] [] t72577 = true := by
  dsimp only [t72577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110633_ok,t110634_ok,t110635_ok,t110636_ok,t110637_ok]
  decide +kernel
def t72576 : CertTree := (.branch false t110628 [(2,t110629),(3,t110630),(7,t110631),(8,t110632)])
theorem t72576_ok : checkTreeNode 12 85 10 [5,1,0,0,2,9,8,0,0,4,3] [] [] t72576 = true := by
  dsimp only [t72576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110628_ok,t110629_ok,t110630_ok,t110631_ok,t110632_ok]
  decide +kernel
def t72575 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t72575_ok : checkTreeNode 12 85 10 [5,1,0,9,2,0,8,0,0,4,3] [] [] t72575 = true := by
  decide +kernel
def t72574 : CertTree := (.dual 10000 [(769,p 0xbae4a0e44831468a41852082902),(1539,p 0xba2420e3c63142908),(769,p 0x4210)] [])
theorem t72574_ok : checkTreeNode 12 85 10 [5,1,9,0,2,0,8,0,0,4,3] [] [] t72574 = true := by
  decide +kernel
def t72573 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72573_ok : checkTreeNode 12 85 10 [5,1,0,0,2,0,8,0,0,4,3] [9] [] t72573 = true := by
  decide +kernel
def t72572 : CertTree := (.dual 5 [(1,p 0x2288e730b1c318818c2),(1,p 0x44739c58e18c4),(1,p 0x44739c2108)] [])
theorem t72572_ok : checkTreeNode 12 85 10 [5,1,0,0,2,8,0,0,9,4,3] [] [] t72572 = true := by
  decide +kernel
def t72571 : CertTree := (.advance 4 6 t110627)
theorem t72571_ok : checkTreeNode 12 85 10 [5,1,0,0,2,8,0,9,0,4,3] [] [] t72571 = true := by
  dsimp only [t72571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110627_ok]
  decide +kernel
def t72570 : CertTree := (.dual 10000 [(3333,p 0x2e890838d1c318818c2),(3334,p 0x4210)] [])
theorem t72570_ok : checkTreeNode 12 85 10 [5,1,0,0,2,8,9,0,0,4,3] [] [] t72570 = true := by
  decide +kernel
def t72569 : CertTree := (.dual 5000 [(263,p 0xbae990730839439c834618828c2),(1053,p 0x5d11ce70e18c4),(1842,p 0x2239ce)] [])
theorem t72569_ok : checkTreeNode 12 85 10 [5,1,0,9,2,8,0,0,0,4,3] [] [] t72569 = true := by
  decide +kernel
def t72568 : CertTree := (.conflictDup 1 3 4 6)
theorem t72568_ok : checkTreeNode 12 85 10 [5,1,9,0,2,8,0,0,0,4,3] [] [] t72568 = true := by
  decide +kernel
def t72567 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t72567_ok : checkTreeNode 12 85 10 [5,1,0,0,2,8,0,0,0,4,3] [9] [] t72567 = true := by
  decide +kernel
def t39126 : CertTree := (.dual 4 [(1,p 0x4d134631458e18c4),(1,p 0x44f34631458e18c4)] [])
theorem t39126_ok : checkTreeNode 12 85 9 [5,1,0,0,2,0,0,0,8,4,3] [] [] t39126 = true := by
  decide +kernel
def t39125 : CertTree := (.branch false t72579 [(2,t72580),(3,t72581),(5,t72582),(6,t72583),(8,t72584)])
theorem t39125_ok : checkTreeNode 12 85 9 [5,1,0,0,2,0,0,8,0,4,3] [] [] t39125 = true := by
  dsimp only [t39125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72579_ok,t72580_ok,t72581_ok,t72582_ok,t72583_ok,t72584_ok]
  decide +kernel
def t39124 : CertTree := (.branch false t72573 [(2,t72574),(3,t72575),(5,t72576),(7,t72577),(8,t72578)])
theorem t39124_ok : checkTreeNode 12 85 9 [5,1,0,0,2,0,8,0,0,4,3] [] [] t39124 = true := by
  dsimp only [t39124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72573_ok,t72574_ok,t72575_ok,t72576_ok,t72577_ok,t72578_ok]
  decide +kernel
def t39123 : CertTree := (.branch false t72567 [(2,t72568),(3,t72569),(6,t72570),(7,t72571),(8,t72572)])
theorem t39123_ok : checkTreeNode 12 85 9 [5,1,0,0,2,8,0,0,0,4,3] [] [] t39123 = true := by
  dsimp only [t39123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72567_ok,t72568_ok,t72569_ok,t72570_ok,t72571_ok,t72572_ok]
  decide +kernel
def t39122 : CertTree := (.dual 20 [(2,p 0x175d544831439882c518828c2),(1,p 0x5d13cd18c50e18c4),(1,p 0x9a279a318a)] [])
theorem t39122_ok : checkTreeNode 12 85 9 [5,1,0,8,2,0,0,0,0,4,3] [] [] t39122 = true := by
  decide +kernel
def t39121 : CertTree := (.dual 2 [(1,p 0x1544f3463142908),(1,p 0x4210)] [])
theorem t39121_ok : checkTreeNode 12 85 9 [5,1,8,0,2,0,0,0,0,4,3] [] [] t39121 = true := by
  decide +kernel
def t39120 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t39120_ok : checkTreeNode 12 85 9 [5,1,0,0,2,0,0,0,0,4,3] [8] [] t39120 = true := by
  decide +kernel
def t19408 : CertTree := (.branch false t39120 [(2,t39121),(3,t39122),(5,t39123),(6,t39124),(7,t39125),(8,t39126)])
theorem t19408_ok : checkTreeNode 12 85 8 [5,1,0,0,2,0,0,0,0,4,3] [] [] t19408 = true := by
  dsimp only [t19408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39120_ok,t39121_ok,t39122_ok,t39123_ok,t39124_ok,t39125_ok,t39126_ok]
  decide +kernel
def t8925 : CertTree := (.advance 9 11 t19408)
theorem t8925_ok : checkTreeNode 12 85 7 [5,1,0,0,2,0,0,0,0,4,3] [] [] t8925 = true := by
  dsimp only [t8925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19408_ok]
  decide +kernel
def t3343 : CertTree := (.dual 10003 [(93,p 0x175d324c51e68a310b),(561,p 0x175d320c51e68a310b),(94,p 0x175d320c51e58a310b),(327,p 0x133cf1cc5163863107),(514,p 0x133cd18c5163863107),(93,p 0xf3463145863185),(94,p 0xe7385),(3271,p 0x3)] [])
theorem t3343_ok : checkTreeNode 12 85 6 [0,1,0,0,2,0,0,0,5,4,3] [] [] t3343 = true := by
  decide +kernel
def t3342 : CertTree := (.dual 10003 [(455,p 0x2e5a5055120c51a58a3109),(454,p 0x2e5a504d120c51a58a3109),(455,p 0x2e5a504d120c51a4883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t3342_ok : checkTreeNode 12 85 6 [0,1,0,0,2,0,0,5,0,4,3] [] [] t3342 = true := by
  decide +kernel
def t3341 : CertTree := (.dual 10000 [(106,p 0x2eb9683972cc52288e310f),(639,p 0x2eb96839120c51e58a310b),(851,p 0x2e890838f18c5163863107),(106,p 0x129485),(3298,p 0x3)] [])
theorem t3341_ok : checkTreeNode 12 85 6 [0,1,0,0,2,0,5,0,0,4,3] [] [] t3341 = true := by
  decide +kernel
def t3340 : CertTree := (.conflictDup 4 6 9 11)
theorem t3340_ok : checkTreeNode 12 85 6 [0,1,0,0,2,5,0,0,0,4,3] [] [] t3340 = true := by
  decide +kernel
def t3339 : CertTree := (.conflictDup 3 5 9 11)
theorem t3339_ok : checkTreeNode 12 85 6 [0,1,0,5,2,0,0,0,0,4,3] [] [] t3339 = true := by
  decide +kernel
def t3338 : CertTree := (.dual 48 [(2,p 0x2ebae990628f18830a410b),(1,p 0x2eba688e628d1483084109),(2,p 0x2eba288e628d1083084109),(3,p 0x5d144f18c50a4207),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t3338_ok : checkTreeNode 12 85 6 [0,1,5,0,2,0,0,0,0,4,3] [] [] t3338 = true := by
  decide +kernel
def t3337 : CertTree := (.advance 0 2 t8925)
theorem t3337_ok : checkTreeNode 12 85 6 [5,1,0,0,2,0,0,0,0,4,3] [] [] t3337 = true := by
  dsimp only [t3337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8925_ok]
  decide +kernel
def t3336 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e68a310b),(1,p 0x5d74d11cc51a5883109),(2,p 0x5d74511cc51a4883109),(3,p 0x5d144f18c5163863107),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t3336_ok : checkTreeNode 12 85 6 [0,1,0,0,2,0,0,0,0,4,3] [5] [] t3336 = true := by
  decide +kernel
def t975 : CertTree := (.dual 10000 [(156,p 0xb96a4975cb39899e68c310d),(469,p 0xb96a4974c939879e4883109),(156,p 0xb96a4974c939879a4883109),(157,p 0xb96a49744839879a4883109),(312,p 0xb96a4933c739879a4883107),(625,p 0xb96a4933c73986963863107)] [])
theorem t975_ok : checkTreeNode 12 85 5 [0,1,0,0,0,2,0,0,4,0,3] [] [] t975 = true := by
  decide +kernel
def t974 : CertTree := (.dual 10004 [(233,p 0xbae5a505cb3989a268c310d),(116,p 0xbae5a504c939889a68c3109),(232,p 0xbae5a5044839889a4883109),(466,p 0xbae5a5044839879a4883109),(232,p 0xbae5a5044839879a4883107),(233,p 0xba64a504473986923863107),(930,p 0x14a505)] [])
theorem t974_ok : checkTreeNode 12 85 5 [0,1,0,0,0,2,0,4,0,0,3] [] [] t974 = true := by
  decide +kernel
def t973 : CertTree := (.dual 10000 [(444,p 0xbaeb94838941879e4883109),(1334,p 0xbae990838841879a4883107),(222,p 0xbae89083884187923863107),(333,p 0x16a505)] [])
theorem t973_ok : checkTreeNode 12 85 5 [0,1,0,0,0,2,4,0,0,0,3] [] [] t973 = true := by
  decide +kernel
def t972 : CertTree := (.dual 10002 [(367,p 0xbaebae59cc2ce52278c310d),(232,p 0xbaeba641cc20e51e68c310d),(61,p 0xbae9a239cc1ce51a3863107),(391,p 0xbae99e39cc1ce51a3863107),(61,p 0x5d744f1ce6163863107),(881,p 0x5d32108063185),(195,p 0x16a503),(2910,p 0x3)] [])
theorem t972_ok : checkTreeNode 12 85 5 [0,1,0,0,4,2,0,0,0,0,3] [] [] t972 = true := by
  decide +kernel
def t971 : CertTree := (.dual 10002 [(278,p 0xbaebae59cc44829068c310d),(555,p 0xbaeba241cc3c72904883109),(556,p 0xbaeaa241cc3c62904883109),(1111,p 0x14a505)] [])
theorem t971_ok : checkTreeNode 12 85 5 [0,1,0,4,0,2,0,0,0,0,3] [] [] t971 = true := by
  decide +kernel
def t970 : CertTree := (.dual 10002 [(357,p 0xbaeba641cc3cd14830a4109),(357,p 0xbaeba641cc3cd1483084109),(357,p 0xbae9a641cc3cb1483084109),(358,p 0xbae9a641cc3c91083084109),(1071,p 0x5d344739c6884207),(357,p 0x174d11ce70a5287)] [])
theorem t970_ok : checkTreeNode 12 85 5 [0,1,4,0,0,2,0,0,0,0,3] [] [] t970 = true := by
  decide +kernel
def t968 : CertTree := (.dual 48 [(2,p 0x175d75c939889e68a310b),(1,p 0x175d74c839879a5883109),(2,p 0x175d744839879a4883109),(3,p 0x175d14473986963863107),(1,p 0x5a9444739c5884205),(15,p 0x3)] [])
theorem t968_ok : checkTreeNode 12 85 5 [0,1,0,0,0,2,0,0,0,0,3] [4] [] t968 = true := by
  decide +kernel
def t966 : CertTree := (.branch false t3336 [(0,t3337),(2,t3338),(3,t3339),(5,t3340),(6,t3341),(7,t3342),(8,t3343)])
theorem t966_ok : checkTreeNode 12 85 5 [0,1,0,0,2,0,0,0,0,4,3] [] [] t966 = true := by
  dsimp only [t966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3336_ok,t3337_ok,t3338_ok,t3339_ok,t3340_ok,t3341_ok,t3342_ok,t3343_ok]
  decide +kernel
def t965 : CertTree := (.dual 10003 [(93,p 0xb96a4975d324c51e68a310b),(561,p 0xb96a4975d320c51e68a310b),(94,p 0xb96a4975d320c51e58a310b),(327,p 0xb96a4933cf1cc5163863107),(514,p 0xb96a4933cd18c5163863107),(93,p 0xb96a48f3463145863185),(94,p 0x1729490e7385),(3271,p 0x3)] [])
theorem t965_ok : checkTreeNode 12 85 5 [0,1,0,0,2,0,0,0,4,0,3] [] [] t965 = true := by
  decide +kernel
def t964 : CertTree := (.dual 10003 [(1429,p 0xbae5a504d120c51a58a3107),(1428,p 0x14a503)] [])
theorem t964_ok : checkTreeNode 12 85 5 [0,1,0,0,2,0,0,4,0,0,3] [] [] t964 = true := by
  decide +kernel
def t963 : CertTree := (.dual 10000 [(833,p 0xbaeb96839120c51e58a310b),(834,p 0xbae890838f1cc5163863107)] [])
theorem t963_ok : checkTreeNode 12 85 5 [0,1,0,0,2,0,4,0,0,0,3] [] [] t963 = true := by
  decide +kernel
def t962 : CertTree := (.dual 10002 [(367,p 0xbaebae59cc2ce52278c310d),(232,p 0xbaeba641cc20e51e68c310d),(61,p 0xbae9a239cc1ce51a3863107),(391,p 0xbae99e39cc1ce51a3863107),(61,p 0x5d744f1ce6163863107),(881,p 0x5d32108063185),(195,p 0x16a503),(2910,p 0x3)] [])
theorem t962_ok : checkTreeNode 12 85 5 [0,1,0,0,2,4,0,0,0,0,3] [] [] t962 = true := by
  decide +kernel
def t961 : CertTree := (.dual 10003 [(81,p 0xbaebae990628731068c310d),(651,p 0xbaebae990628731068a310b),(81,p 0xbaeba688e628731068a310b),(163,p 0xbaeba688e62863105883109),(81,p 0xbaea9e78e62863105883109),(163,p 0x2e5a523cd18c50c6205),(4552,p 0x3)] [])
theorem t961_ok : checkTreeNode 12 85 5 [0,1,0,4,2,0,0,0,0,0,3] [] [] t961 = true := by
  decide +kernel
def t960 : CertTree := (.dual 10002 [(357,p 0xbaeba688e628d14830a4109),(357,p 0xbaeba688e628d1483084109),(357,p 0xbae9a688e628b1483084109),(358,p 0xbae9a688e62891083084109),(1071,p 0x174d13cd18c5084207),(357,p 0xba688e7387)] [])
theorem t960_ok : checkTreeNode 12 85 5 [0,1,4,0,2,0,0,0,0,0,3] [] [] t960 = true := by
  decide +kernel
def t958 : CertTree := (.dual 48 [(2,p 0x175d75d320c51e68a310b),(1,p 0x175d74d11cc51a5883109),(2,p 0x175d74511cc51a4883109),(3,p 0x175d144f18c5163863107),(1,p 0x5a9444f18c6084205),(15,p 0x3)] [])
theorem t958_ok : checkTreeNode 12 85 5 [0,1,0,0,2,0,0,0,0,0,3] [4] [] t958 = true := by
  decide +kernel
def t947 : CertTree := (.dual 8 [(1,p 0x5d75513c729058a3109),(1,p 0xc6305),(2,p 0x3)] [])
theorem t947_ok : checkTreeNode 12 85 5 [0,1,0,2,0,0,0,0,0,4,3] [] [] t947 = true := by
  decide +kernel
def t946 : CertTree := (.dual 10003 [(714,p 0xb96a4974d13c72905883109),(715,p 0xb96a4974d13c62905883109),(357,p 0x5cb52479e58a5205),(714,p 0x3)] [])
theorem t946_ok : checkTreeNode 12 85 5 [0,1,0,2,0,0,0,0,4,0,3] [] [] t946 = true := by
  decide +kernel
end Pure12L85
