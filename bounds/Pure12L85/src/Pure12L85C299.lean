import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210589 : CertTree := (.conflictDup 2 5 7 9)
theorem t210589_ok : checkTreeNode 12 85 17 [1,6,5,16,3,14,4,9,15,8,2] [] [] t210589 = true := by
  decide +kernel
def t210588 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210588_ok : checkTreeNode 12 85 17 [1,6,5,0,3,14,4,9,15,8,2] [16] [] t210588 = true := by
  decide +kernel
def t209325 : CertTree := (.conflictDup 5 8 8 11)
theorem t209325_ok : checkTreeNode 12 85 16 [1,7,5,0,3,15,4,6,14,9,2] [] [] t209325 = true := by
  decide +kernel
def t209324 : CertTree := (.conflictDup 2 5 8 10)
theorem t209324_ok : checkTreeNode 12 85 16 [1,7,5,15,3,0,4,6,14,9,2] [] [] t209324 = true := by
  decide +kernel
def t209323 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209323_ok : checkTreeNode 12 85 16 [1,7,5,0,3,0,4,6,14,9,2] [15] [] t209323 = true := by
  decide +kernel
def t209322 : CertTree := (.conflictDup 5 8 8 10)
theorem t209322_ok : checkTreeNode 12 85 16 [1,7,5,0,3,14,4,6,15,9,2] [] [] t209322 = true := by
  decide +kernel
def t209321 : CertTree := (.conflictDup 3 5 5 7)
theorem t209321_ok : checkTreeNode 12 85 16 [1,7,5,15,3,14,4,6,0,9,2] [] [] t209321 = true := by
  decide +kernel
def t209320 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209320_ok : checkTreeNode 12 85 16 [1,7,5,0,3,14,4,6,0,9,2] [15] [] t209320 = true := by
  decide +kernel
def t209319 : CertTree := (.conflictDup 4 7 8 10)
theorem t209319_ok : checkTreeNode 12 85 16 [1,6,5,0,3,15,4,9,14,8,2] [] [] t209319 = true := by
  decide +kernel
def t209318 : CertTree := (.conflictDup 2 5 7 9)
theorem t209318_ok : checkTreeNode 12 85 16 [1,6,5,15,3,0,4,9,14,8,2] [] [] t209318 = true := by
  decide +kernel
def t209317 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209317_ok : checkTreeNode 12 85 16 [1,6,5,0,3,0,4,9,14,8,2] [15] [] t209317 = true := by
  decide +kernel
def t209316 : CertTree := (.branch false t210588 [(3,t210589)])
theorem t209316_ok : checkTreeNode 12 85 16 [1,6,5,0,3,14,4,9,15,8,2] [] [] t209316 = true := by
  dsimp only [t209316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210588_ok,t210589_ok]
  decide +kernel
def t209315 : CertTree := (.conflictDup 0 4 5 8)
theorem t209315_ok : checkTreeNode 12 85 16 [1,6,5,15,3,14,4,9,0,8,2] [] [] t209315 = true := by
  decide +kernel
def t209314 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209314_ok : checkTreeNode 12 85 16 [1,6,5,0,3,14,4,9,0,8,2] [15] [] t209314 = true := by
  decide +kernel
def t209313 : CertTree := (.conflictDup 1 4 8 11)
theorem t209313_ok : checkTreeNode 12 85 16 [1,6,5,14,3,0,4,9,15,8,2] [] [] t209313 = true := by
  decide +kernel
def t209312 : CertTree := (.conflictDup 1 5 5 8)
theorem t209312_ok : checkTreeNode 12 85 16 [1,6,5,14,3,15,4,9,0,8,2] [] [] t209312 = true := by
  decide +kernel
def t209311 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t209311_ok : checkTreeNode 12 85 16 [1,6,5,14,3,0,4,9,0,8,2] [15] [] t209311 = true := by
  decide +kernel
def t205278 : CertTree := (.branch false t209323 [(3,t209324),(5,t209325)])
theorem t205278_ok : checkTreeNode 12 85 15 [1,7,5,0,3,0,4,6,14,9,2] [] [] t205278 = true := by
  dsimp only [t205278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209323_ok,t209324_ok,t209325_ok]
  decide +kernel
def t205277 : CertTree := (.branch false t209320 [(3,t209321),(8,t209322)])
theorem t205277_ok : checkTreeNode 12 85 15 [1,7,5,0,3,14,4,6,0,9,2] [] [] t205277 = true := by
  dsimp only [t205277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209320_ok,t209321_ok,t209322_ok]
  decide +kernel
def t205276 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t205276_ok : checkTreeNode 12 85 15 [1,7,5,14,3,0,4,6,0,9,2] [] [] t205276 = true := by
  decide +kernel
def t205275 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t205275_ok : checkTreeNode 12 85 15 [1,7,5,0,3,0,4,6,0,9,2] [14] [] t205275 = true := by
  decide +kernel
def t205274 : CertTree := (.branch false t209317 [(3,t209318),(5,t209319)])
theorem t205274_ok : checkTreeNode 12 85 15 [1,6,5,0,3,0,4,9,14,8,2] [] [] t205274 = true := by
  dsimp only [t205274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209317_ok,t209318_ok,t209319_ok]
  decide +kernel
def t205273 : CertTree := (.branch false t209314 [(3,t209315),(8,t209316)])
theorem t205273_ok : checkTreeNode 12 85 15 [1,6,5,0,3,14,4,9,0,8,2] [] [] t205273 = true := by
  dsimp only [t205273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209314_ok,t209315_ok,t209316_ok]
  decide +kernel
def t205272 : CertTree := (.branch false t209311 [(5,t209312),(8,t209313)])
theorem t205272_ok : checkTreeNode 12 85 15 [1,6,5,14,3,0,4,9,0,8,2] [] [] t205272 = true := by
  dsimp only [t205272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209311_ok,t209312_ok,t209313_ok]
  decide +kernel
def t205271 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t205271_ok : checkTreeNode 12 85 15 [1,6,5,0,3,0,4,9,0,8,2] [14] [] t205271 = true := by
  decide +kernel
def t194683 : CertTree := (.conflictDup 5 8 8 11)
theorem t194683_ok : checkTreeNode 12 85 14 [1,10,7,0,3,12,4,5,13,6,2] [] [] t194683 = true := by
  decide +kernel
def t194682 : CertTree := (.conflictDup 3 5 5 7)
theorem t194682_ok : checkTreeNode 12 85 14 [1,10,7,13,3,12,4,5,0,6,2] [] [] t194682 = true := by
  decide +kernel
def t194681 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194681_ok : checkTreeNode 12 85 14 [1,10,7,0,3,12,4,5,0,6,2] [13] [] t194681 = true := by
  decide +kernel
def t194680 : CertTree := (.conflictDup 5 8 8 10)
theorem t194680_ok : checkTreeNode 12 85 14 [1,6,11,0,3,12,4,5,13,8,2] [] [] t194680 = true := by
  decide +kernel
def t194679 : CertTree := (.conflictDup 3 5 5 7)
theorem t194679_ok : checkTreeNode 12 85 14 [1,6,11,13,3,12,4,5,0,8,2] [] [] t194679 = true := by
  decide +kernel
def t194678 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194678_ok : checkTreeNode 12 85 14 [1,6,11,0,3,12,4,5,0,8,2] [13] [] t194678 = true := by
  decide +kernel
def t194677 : CertTree := (.branch false t205275 [(3,t205276),(5,t205277),(8,t205278)])
theorem t194677_ok : checkTreeNode 12 85 14 [1,7,5,0,3,0,4,6,0,9,2] [] [] t194677 = true := by
  dsimp only [t194677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205275_ok,t205276_ok,t205277_ok,t205278_ok]
  decide +kernel
def t194676 : CertTree := (.conflictDup 6 8 8 10)
theorem t194676_ok : checkTreeNode 12 85 14 [1,6,5,0,3,0,4,13,9,8,2] [] [] t194676 = true := by
  decide +kernel
def t194675 : CertTree := (.conflictDup 5 7 8 10)
theorem t194675_ok : checkTreeNode 12 85 14 [1,6,5,0,3,13,4,0,9,8,2] [] [] t194675 = true := by
  decide +kernel
def t194674 : CertTree := (.dual 4 [(1,p 0x1321071e398a)] [])
theorem t194674_ok : checkTreeNode 12 85 14 [1,6,5,13,3,0,4,0,9,8,2] [] [] t194674 = true := by
  decide +kernel
def t194673 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t194673_ok : checkTreeNode 12 85 14 [1,6,5,0,3,0,4,0,9,8,2] [13] [] t194673 = true := by
  decide +kernel
def t194672 : CertTree := (.branch false t205271 [(3,t205272),(5,t205273),(8,t205274)])
theorem t194672_ok : checkTreeNode 12 85 14 [1,6,5,0,3,0,4,9,0,8,2] [] [] t194672 = true := by
  dsimp only [t194672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205271_ok,t205272_ok,t205273_ok,t205274_ok]
  decide +kernel
def t173219 : CertTree := (.conflictDup 0 3 8 10)
theorem t173219_ok : checkTreeNode 12 85 13 [1,10,7,0,3,0,4,5,12,6,2] [] [] t173219 = true := by
  decide +kernel
def t173218 : CertTree := (.branch false t194681 [(3,t194682),(8,t194683)])
theorem t173218_ok : checkTreeNode 12 85 13 [1,10,7,0,3,12,4,5,0,6,2] [] [] t173218 = true := by
  dsimp only [t173218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194681_ok,t194682_ok,t194683_ok]
  decide +kernel
def t173217 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t173217_ok : checkTreeNode 12 85 13 [1,10,7,12,3,0,4,5,0,6,2] [] [] t173217 = true := by
  decide +kernel
def t173216 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t173216_ok : checkTreeNode 12 85 13 [1,10,7,0,3,0,4,5,0,6,2] [12] [] t173216 = true := by
  decide +kernel
def t173215 : CertTree := (.conflictDup 5 8 8 10)
theorem t173215_ok : checkTreeNode 12 85 13 [1,6,0,0,3,11,4,5,12,8,2] [] [] t173215 = true := by
  decide +kernel
def t173214 : CertTree := (.conflictDup 3 5 5 7)
theorem t173214_ok : checkTreeNode 12 85 13 [1,6,0,12,3,11,4,5,0,8,2] [] [] t173214 = true := by
  decide +kernel
def t173213 : CertTree := (.conflictDup 1 3 4 7)
theorem t173213_ok : checkTreeNode 12 85 13 [1,6,12,0,3,11,4,5,0,8,2] [] [] t173213 = true := by
  decide +kernel
def t173212 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173212_ok : checkTreeNode 12 85 13 [1,6,0,0,3,11,4,5,0,8,2] [12] [] t173212 = true := by
  decide +kernel
def t173211 : CertTree := (.conflictDup 1 3 7 9)
theorem t173211_ok : checkTreeNode 12 85 13 [1,6,11,0,3,0,4,5,12,8,2] [] [] t173211 = true := by
  decide +kernel
def t173210 : CertTree := (.branch false t194678 [(3,t194679),(8,t194680)])
theorem t173210_ok : checkTreeNode 12 85 13 [1,6,11,0,3,12,4,5,0,8,2] [] [] t173210 = true := by
  dsimp only [t173210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194678_ok,t194679_ok,t194680_ok]
  decide +kernel
def t173209 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883103186),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t173209_ok : checkTreeNode 12 85 13 [1,6,11,12,3,0,4,5,0,8,2] [] [] t173209 = true := by
  decide +kernel
def t173208 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t173208_ok : checkTreeNode 12 85 13 [1,6,11,0,3,0,4,5,0,8,2] [12] [] t173208 = true := by
  decide +kernel
def t173207 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t173207_ok : checkTreeNode 12 85 13 [1,10,0,5,3,0,4,12,6,7,2] [] [] t173207 = true := by
  decide +kernel
def t173206 : CertTree := (.conflictDup 4 6 8 11)
theorem t173206_ok : checkTreeNode 12 85 13 [1,10,0,5,3,12,4,0,6,7,2] [] [] t173206 = true := by
  decide +kernel
def t173205 : CertTree := (.dual 8 [(1,p 0x5ca41c88e62873103186)] [])
theorem t173205_ok : checkTreeNode 12 85 13 [1,10,12,5,3,0,4,0,6,7,2] [] [] t173205 = true := by
  decide +kernel
def t173204 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t173204_ok : checkTreeNode 12 85 13 [1,10,0,5,3,0,4,0,6,7,2] [12] [] t173204 = true := by
  decide +kernel
def t173203 : CertTree := (.dual 13 [(1,p 0x44831468a41852082902),(1,p 0x1120c5162906)] [])
theorem t173203_ok : checkTreeNode 12 85 13 [1,9,5,0,3,0,4,7,12,6,2] [] [] t173203 = true := by
  decide +kernel
def t173202 : CertTree := (.conflictDup 0 3 4 6)
theorem t173202_ok : checkTreeNode 12 85 13 [1,9,5,0,3,12,4,7,0,6,2] [] [] t173202 = true := by
  decide +kernel
def t173201 : CertTree := (.conflictDup 0 3 3 5)
theorem t173201_ok : checkTreeNode 12 85 13 [1,9,5,12,3,0,4,7,0,6,2] [] [] t173201 = true := by
  decide +kernel
def t173200 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t173200_ok : checkTreeNode 12 85 13 [1,9,5,0,3,0,4,7,0,6,2] [12] [] t173200 = true := by
  decide +kernel
def t173199 : CertTree := (.advance 0 3 t194677)
theorem t173199_ok : checkTreeNode 12 85 13 [1,7,5,0,3,0,4,6,0,9,2] [] [] t173199 = true := by
  dsimp only [t173199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194677_ok]
  decide +kernel
def t173198 : CertTree := (.branch false t194673 [(3,t194674),(5,t194675),(7,t194676)])
theorem t173198_ok : checkTreeNode 12 85 13 [1,6,5,0,3,0,4,0,9,8,2] [] [] t173198 = true := by
  dsimp only [t173198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194673_ok,t194674_ok,t194675_ok,t194676_ok]
  decide +kernel
def t173197 : CertTree := (.advance 6 8 t194672)
theorem t173197_ok : checkTreeNode 12 85 13 [1,6,5,0,3,0,4,9,0,8,2] [] [] t173197 = true := by
  dsimp only [t173197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194672_ok]
  decide +kernel
def t139025 : CertTree := (.branch false t173216 [(3,t173217),(5,t173218),(8,t173219)])
theorem t139025_ok : checkTreeNode 12 85 12 [1,10,7,0,3,0,4,5,0,6,2] [] [] t139025 = true := by
  dsimp only [t139025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173216_ok,t173217_ok,t173218_ok,t173219_ok]
  decide +kernel
def t139024 : CertTree := (.dual 6 [(1,p 0x44831458a41842082102)] [])
theorem t139024_ok : checkTreeNode 12 85 12 [1,7,6,0,3,0,4,5,11,10,2] [] [] t139024 = true := by
  decide +kernel
def t139023 : CertTree := (.conflictDup 0 3 4 6)
theorem t139023_ok : checkTreeNode 12 85 12 [1,7,6,0,3,11,4,5,0,10,2] [] [] t139023 = true := by
  decide +kernel
def t139022 : CertTree := (.conflictDup 0 3 3 5)
theorem t139022_ok : checkTreeNode 12 85 12 [1,7,6,11,3,0,4,5,0,10,2] [] [] t139022 = true := by
  decide +kernel
def t139021 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139021_ok : checkTreeNode 12 85 12 [1,7,6,0,3,0,4,5,0,10,2] [11] [] t139021 = true := by
  decide +kernel
def t139020 : CertTree := (.dual 10 [(1,p 0x992628f2c518828c2)] [])
theorem t139020_ok : checkTreeNode 12 85 12 [1,6,0,0,3,0,4,5,11,8,2] [] [] t139020 = true := by
  decide +kernel
def t139019 : CertTree := (.branch false t173212 [(2,t173213),(3,t173214),(8,t173215)])
theorem t139019_ok : checkTreeNode 12 85 12 [1,6,0,0,3,11,4,5,0,8,2] [] [] t139019 = true := by
  dsimp only [t139019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173212_ok,t173213_ok,t173214_ok,t173215_ok]
  decide +kernel
def t139018 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c9314418834518828c2),(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t139018_ok : checkTreeNode 12 85 12 [1,6,0,11,3,0,4,5,0,8,2] [] [] t139018 = true := by
  decide +kernel
def t139017 : CertTree := (.branch false t173208 [(3,t173209),(5,t173210),(8,t173211)])
theorem t139017_ok : checkTreeNode 12 85 12 [1,6,11,0,3,0,4,5,0,8,2] [] [] t139017 = true := by
  dsimp only [t139017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173208_ok,t173209_ok,t173210_ok,t173211_ok]
  decide +kernel
def t139016 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t139016_ok : checkTreeNode 12 85 12 [1,6,0,0,3,0,4,5,0,8,2] [11] [] t139016 = true := by
  decide +kernel
def t139015 : CertTree := (.dual 6 [(1,p 0x44831458a41842082102)] [])
theorem t139015_ok : checkTreeNode 12 85 12 [1,6,8,0,3,0,4,5,11,10,2] [] [] t139015 = true := by
  decide +kernel
def t139014 : CertTree := (.conflictDup 0 3 5 7)
theorem t139014_ok : checkTreeNode 12 85 12 [1,6,8,0,3,11,4,5,0,10,2] [] [] t139014 = true := by
  decide +kernel
def t139013 : CertTree := (.conflictDup 1 3 3 5)
theorem t139013_ok : checkTreeNode 12 85 12 [1,6,8,11,3,0,4,5,0,10,2] [] [] t139013 = true := by
  decide +kernel
def t139012 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139012_ok : checkTreeNode 12 85 12 [1,6,8,0,3,0,4,5,0,10,2] [11] [] t139012 = true := by
  decide +kernel
def t139011 : CertTree := (.branch false t173204 [(2,t173205),(5,t173206),(7,t173207)])
theorem t139011_ok : checkTreeNode 12 85 12 [1,10,0,5,3,0,4,0,6,7,2] [] [] t139011 = true := by
  dsimp only [t139011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173204_ok,t173205_ok,t173206_ok,t173207_ok]
  decide +kernel
def t139010 : CertTree := (.branch false t173200 [(3,t173201),(5,t173202),(8,t173203)])
theorem t139010_ok : checkTreeNode 12 85 12 [1,9,5,0,3,0,4,7,0,6,2] [] [] t139010 = true := by
  dsimp only [t139010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173200_ok,t173201_ok,t173202_ok,t173203_ok]
  decide +kernel
def t139009 : CertTree := (.advance 1 3 t173199)
theorem t139009_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,4,6,0,9,2] [] [] t139009 = true := by
  dsimp only [t139009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173199_ok]
  decide +kernel
def t139008 : CertTree := (.advance 0 3 t173198)
theorem t139008_ok : checkTreeNode 12 85 12 [1,6,5,0,3,0,4,0,9,8,2] [] [] t139008 = true := by
  dsimp only [t139008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173198_ok]
  decide +kernel
def t139007 : CertTree := (.advance 0 3 t173197)
theorem t139007_ok : checkTreeNode 12 85 12 [1,6,5,0,3,0,4,9,0,8,2] [] [] t139007 = true := by
  dsimp only [t139007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173197_ok]
  decide +kernel
def t100262 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t100262_ok : checkTreeNode 12 85 11 [1,0,7,0,3,0,4,5,10,6,2] [] [] t100262 = true := by
  decide +kernel
def t100261 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t100261_ok : checkTreeNode 12 85 11 [1,0,7,0,3,10,4,5,0,6,2] [] [] t100261 = true := by
  decide +kernel
def t100260 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t100260_ok : checkTreeNode 12 85 11 [1,0,7,10,3,0,4,5,0,6,2] [] [] t100260 = true := by
  decide +kernel
def t100259 : CertTree := (.advance 0 2 t139025)
theorem t100259_ok : checkTreeNode 12 85 11 [1,10,7,0,3,0,4,5,0,6,2] [] [] t100259 = true := by
  dsimp only [t100259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139025_ok]
  decide +kernel
def t100258 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t100258_ok : checkTreeNode 12 85 11 [1,0,7,0,3,0,4,5,0,6,2] [10] [] t100258 = true := by
  decide +kernel
def t100257 : CertTree := (.branch false t139021 [(3,t139022),(5,t139023),(8,t139024)])
theorem t100257_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,4,5,0,10,2] [] [] t100257 = true := by
  dsimp only [t100257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139021_ok,t139022_ok,t139023_ok,t139024_ok]
  decide +kernel
def t100256 : CertTree := (.dual 10001 [(811,p 0xb96a48b5205a8e4c831478c41852082902),(270,p 0x2e5a922d4816a39320c5162906)] [])
theorem t100256_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,4,5,10,0,2] [] [] t100256 = true := by
  decide +kernel
def t100255 : CertTree := (.conflictDup 0 3 5 7)
theorem t100255_ok : checkTreeNode 12 85 11 [1,7,6,0,3,10,4,5,0,0,2] [] [] t100255 = true := by
  decide +kernel
def t100254 : CertTree := (.conflictDup 1 3 3 5)
theorem t100254_ok : checkTreeNode 12 85 11 [1,7,6,10,3,0,4,5,0,0,2] [] [] t100254 = true := by
  decide +kernel
def t100253 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t100253_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,4,5,0,0,2] [10] [] t100253 = true := by
  decide +kernel
def t100252 : CertTree := (.branch false t139016 [(2,t139017),(3,t139018),(5,t139019),(8,t139020)])
theorem t100252_ok : checkTreeNode 12 85 11 [1,6,0,0,3,0,4,5,0,8,2] [] [] t100252 = true := by
  dsimp only [t100252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139016_ok,t139017_ok,t139018_ok,t139019_ok,t139020_ok]
  decide +kernel
def t100251 : CertTree := (.branch false t139012 [(3,t139013),(5,t139014),(8,t139015)])
theorem t100251_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,4,5,0,10,2] [] [] t100251 = true := by
  dsimp only [t100251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139012_ok,t139013_ok,t139014_ok,t139015_ok]
  decide +kernel
def t100250 : CertTree := (.conflictDup 0 3 7 9)
theorem t100250_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,4,5,10,0,2] [] [] t100250 = true := by
  decide +kernel
def t100249 : CertTree := (.conflictDup 1 3 5 7)
theorem t100249_ok : checkTreeNode 12 85 11 [1,6,8,0,3,10,4,5,0,0,2] [] [] t100249 = true := by
  decide +kernel
def t100248 : CertTree := (.dual 10000 [(1250,p 0x175cb4a0524e4483143188),(1250,p 0xa528318c)] [])
theorem t100248_ok : checkTreeNode 12 85 11 [1,6,8,10,3,0,4,5,0,0,2] [] [] t100248 = true := by
  decide +kernel
def t100247 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t100247_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,4,5,0,0,2] [10] [] t100247 = true := by
  decide +kernel
def t100246 : CertTree := (.dual 10003 [(526,p 0x99062883106962882),(527,p 0x89062873105962882)] [])
theorem t100246_ok : checkTreeNode 12 85 11 [1,0,0,5,3,0,4,10,6,7,2] [] [] t100246 = true := by
  decide +kernel
def t100245 : CertTree := (.conflictDup 4 6 8 10)
theorem t100245_ok : checkTreeNode 12 85 11 [1,0,0,5,3,10,4,0,6,7,2] [] [] t100245 = true := by
  decide +kernel
def t100244 : CertTree := (.conflictDup 2 4 8 11)
theorem t100244_ok : checkTreeNode 12 85 11 [1,0,10,5,3,0,4,0,6,7,2] [] [] t100244 = true := by
  decide +kernel
def t100243 : CertTree := (.advance 0 2 t139011)
theorem t100243_ok : checkTreeNode 12 85 11 [1,10,0,5,3,0,4,0,6,7,2] [] [] t100243 = true := by
  dsimp only [t100243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139011_ok]
  decide +kernel
def t100242 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t100242_ok : checkTreeNode 12 85 11 [1,0,0,5,3,0,4,0,6,7,2] [10] [] t100242 = true := by
  decide +kernel
def t100241 : CertTree := (.advance 6 8 t139010)
theorem t100241_ok : checkTreeNode 12 85 11 [1,9,5,0,3,0,4,7,0,6,2] [] [] t100241 = true := by
  dsimp only [t100241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139010_ok]
  decide +kernel
def t100240 : CertTree := (.dual 9999 [(714,p 0x44731458a41852082902),(2143,p 0x3c63142908)] [])
theorem t100240_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,4,10,6,9,2] [] [] t100240 = true := by
  decide +kernel
def t100239 : CertTree := (.conflictDup 4 7 8 11)
theorem t100239_ok : checkTreeNode 12 85 11 [1,7,5,0,3,10,4,0,6,9,2] [] [] t100239 = true := by
  decide +kernel
def t100238 : CertTree := (.conflictDup 2 4 8 10)
theorem t100238_ok : checkTreeNode 12 85 11 [1,7,5,10,3,0,4,0,6,9,2] [] [] t100238 = true := by
  decide +kernel
def t100237 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t100237_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,4,0,6,9,2] [10] [] t100237 = true := by
  decide +kernel
def t100236 : CertTree := (.advance 9 11 t139009)
theorem t100236_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,4,6,0,9,2] [] [] t100236 = true := by
  dsimp only [t100236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139009_ok]
  decide +kernel
def t100235 : CertTree := (.advance 1 3 t139008)
theorem t100235_ok : checkTreeNode 12 85 11 [1,6,5,0,3,0,4,0,9,8,2] [] [] t100235 = true := by
  dsimp only [t100235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139008_ok]
  decide +kernel
def t100234 : CertTree := (.advance 1 3 t139007)
theorem t100234_ok : checkTreeNode 12 85 11 [1,6,5,0,3,0,4,9,0,8,2] [] [] t100234 = true := by
  dsimp only [t100234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139007_ok]
  decide +kernel
def t100233 : CertTree := (.conflictDup 0 3 9 11)
theorem t100233_ok : checkTreeNode 12 85 11 [1,6,5,0,3,0,4,9,8,10,2] [] [] t100233 = true := by
  decide +kernel
def t100232 : CertTree := (.conflictDup 4 7 7 9)
theorem t100232_ok : checkTreeNode 12 85 11 [1,6,5,0,3,10,4,9,8,0,2] [] [] t100232 = true := by
  decide +kernel
def t100231 : CertTree := (.conflictDup 1 4 6 9)
theorem t100231_ok : checkTreeNode 12 85 11 [1,6,5,10,3,0,4,9,8,0,2] [] [] t100231 = true := by
  decide +kernel
def t100230 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t100230_ok : checkTreeNode 12 85 11 [1,6,5,0,3,0,4,9,8,0,2] [10] [] t100230 = true := by
  decide +kernel
def t62336 : CertTree := (.branch false t100258 [(1,t100259),(3,t100260),(5,t100261),(8,t100262)])
theorem t62336_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,4,5,0,6,2] [] [] t62336 = true := by
  dsimp only [t62336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100258_ok,t100259_ok,t100260_ok,t100261_ok,t100262_ok]
  decide +kernel
def t62335 : CertTree := (.branch false t100253 [(3,t100254),(5,t100255),(8,t100256),(9,t100257)])
theorem t62335_ok : checkTreeNode 12 85 10 [1,7,6,0,3,0,4,5,0,0,2] [] [] t62335 = true := by
  dsimp only [t62335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100253_ok,t100254_ok,t100255_ok,t100256_ok,t100257_ok]
  decide +kernel
def t62334 : CertTree := (.advance 9 11 t100252)
theorem t62334_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,4,5,0,8,2] [] [] t62334 = true := by
  dsimp only [t62334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100252_ok]
  decide +kernel
def t62333 : CertTree := (.branch false t100247 [(3,t100248),(5,t100249),(8,t100250),(9,t100251)])
theorem t62333_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,4,5,0,0,2] [] [] t62333 = true := by
  dsimp only [t62333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100247_ok,t100248_ok,t100249_ok,t100250_ok,t100251_ok]
  decide +kernel
def t62332 : CertTree := (.branch false t100242 [(1,t100243),(2,t100244),(5,t100245),(7,t100246)])
theorem t62332_ok : checkTreeNode 12 85 10 [1,0,0,5,3,0,4,0,6,7,2] [] [] t62332 = true := by
  dsimp only [t62332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100242_ok,t100243_ok,t100244_ok,t100245_ok,t100246_ok]
  decide +kernel
def t62331 : CertTree := (.conflictDup 6 8 8 10)
theorem t62331_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,4,9,7,6,2] [] [] t62331 = true := by
  decide +kernel
def t62330 : CertTree := (.conflictDup 5 7 8 10)
theorem t62330_ok : checkTreeNode 12 85 10 [1,0,5,0,3,9,4,0,7,6,2] [] [] t62330 = true := by
  decide +kernel
def t62329 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t62329_ok : checkTreeNode 12 85 10 [1,0,5,9,3,0,4,0,7,6,2] [] [] t62329 = true := by
  decide +kernel
def t62328 : CertTree := (.conflictDup 0 3 8 11)
theorem t62328_ok : checkTreeNode 12 85 10 [1,9,5,0,3,0,4,0,7,6,2] [] [] t62328 = true := by
  decide +kernel
def t62327 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62327_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,4,0,7,6,2] [9] [] t62327 = true := by
  decide +kernel
def t62326 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t62326_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,4,7,9,6,2] [] [] t62326 = true := by
  decide +kernel
def t62325 : CertTree := (.dual 100 [(3,p 0x5cb4a05a4e2d2616929120831e3882),(3,p 0x5cb4a05a4e2d2616928f1c83162882),(10,p 0x4a5210840e1882)] [])
theorem t62325_ok : checkTreeNode 12 85 10 [1,0,5,0,3,9,4,7,0,6,2] [] [] t62325 = true := by
  decide +kernel
def t62324 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162882)] [])
theorem t62324_ok : checkTreeNode 12 85 10 [1,0,5,9,3,0,4,7,0,6,2] [] [] t62324 = true := by
  decide +kernel
def t62323 : CertTree := (.advance 0 2 t100241)
theorem t62323_ok : checkTreeNode 12 85 10 [1,9,5,0,3,0,4,7,0,6,2] [] [] t62323 = true := by
  dsimp only [t62323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100241_ok]
  decide +kernel
def t62322 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62322_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,4,7,0,6,2] [9] [] t62322 = true := by
  decide +kernel
def t62321 : CertTree := (.branch false t100237 [(3,t100238),(5,t100239),(7,t100240)])
theorem t62321_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,4,0,6,9,2] [] [] t62321 = true := by
  dsimp only [t62321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100237_ok,t100238_ok,t100239_ok,t100240_ok]
  decide +kernel
def t62320 : CertTree := (.conflictDup 0 3 6 8)
theorem t62320_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,4,9,6,0,2] [] [] t62320 = true := by
  decide +kernel
def t62319 : CertTree := (.conflictDup 0 3 5 7)
theorem t62319_ok : checkTreeNode 12 85 10 [1,7,5,0,3,9,4,0,6,0,2] [] [] t62319 = true := by
  decide +kernel
def t62318 : CertTree := (.conflictDup 1 3 3 5)
theorem t62318_ok : checkTreeNode 12 85 10 [1,7,5,9,3,0,4,0,6,0,2] [] [] t62318 = true := by
  decide +kernel
def t62317 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62317_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,4,0,6,0,2] [9] [] t62317 = true := by
  decide +kernel
def t62316 : CertTree := (.advance 6 8 t100236)
theorem t62316_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,4,6,0,9,2] [] [] t62316 = true := by
  dsimp only [t62316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100236_ok]
  decide +kernel
def t62315 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t62315_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,4,6,9,0,2] [] [] t62315 = true := by
  decide +kernel
def t62314 : CertTree := (.conflictDup 0 3 5 7)
theorem t62314_ok : checkTreeNode 12 85 10 [1,7,5,0,3,9,4,6,0,0,2] [] [] t62314 = true := by
  decide +kernel
def t62313 : CertTree := (.conflictDup 1 3 3 5)
theorem t62313_ok : checkTreeNode 12 85 10 [1,7,5,9,3,0,4,6,0,0,2] [] [] t62313 = true := by
  decide +kernel
def t62312 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t62312_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,4,6,0,0,2] [9] [] t62312 = true := by
  decide +kernel
def t62311 : CertTree := (.advance 9 11 t100235)
theorem t62311_ok : checkTreeNode 12 85 10 [1,6,5,0,3,0,4,0,9,8,2] [] [] t62311 = true := by
  dsimp only [t62311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100235_ok]
  decide +kernel
def t62310 : CertTree := (.advance 9 11 t100234)
theorem t62310_ok : checkTreeNode 12 85 10 [1,6,5,0,3,0,4,9,0,8,2] [] [] t62310 = true := by
  dsimp only [t62310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100234_ok]
  decide +kernel
def t62309 : CertTree := (.conflictDup 0 3 4 6)
theorem t62309_ok : checkTreeNode 12 85 10 [1,6,5,0,3,9,4,0,0,8,2] [] [] t62309 = true := by
  decide +kernel
def t62308 : CertTree := (.conflictDup 0 3 3 5)
theorem t62308_ok : checkTreeNode 12 85 10 [1,6,5,9,3,0,4,0,0,8,2] [] [] t62308 = true := by
  decide +kernel
def t62307 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t62307_ok : checkTreeNode 12 85 10 [1,6,5,0,3,0,4,0,0,8,2] [9] [] t62307 = true := by
  decide +kernel
def t62306 : CertTree := (.conflictDup 1 3 9 11)
theorem t62306_ok : checkTreeNode 12 85 10 [1,6,5,0,3,0,4,0,8,9,2] [] [] t62306 = true := by
  decide +kernel
def t62305 : CertTree := (.branch false t100230 [(3,t100231),(5,t100232),(9,t100233)])
theorem t62305_ok : checkTreeNode 12 85 10 [1,6,5,0,3,0,4,9,8,0,2] [] [] t62305 = true := by
  dsimp only [t62305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100230_ok,t100231_ok,t100232_ok,t100233_ok]
  decide +kernel
def t62304 : CertTree := (.conflictDup 0 3 4 6)
theorem t62304_ok : checkTreeNode 12 85 10 [1,6,5,0,3,9,4,0,8,0,2] [] [] t62304 = true := by
  decide +kernel
def t62303 : CertTree := (.conflictDup 0 3 3 5)
theorem t62303_ok : checkTreeNode 12 85 10 [1,6,5,9,3,0,4,0,8,0,2] [] [] t62303 = true := by
  decide +kernel
def t62302 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62302_ok : checkTreeNode 12 85 10 [1,6,5,0,3,0,4,0,8,0,2] [9] [] t62302 = true := by
  decide +kernel
def t33169 : CertTree := (.advance 6 8 t62336)
theorem t33169_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,4,5,0,6,2] [] [] t33169 = true := by
  dsimp only [t33169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62336_ok]
  decide +kernel
def t33168 : CertTree := (.advance 6 8 t62335)
theorem t33168_ok : checkTreeNode 12 85 9 [1,7,6,0,3,0,4,5,0,0,2] [] [] t33168 = true := by
  dsimp only [t33168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62335_ok]
  decide +kernel
def t33167 : CertTree := (.advance 6 8 t62334)
theorem t33167_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,4,5,0,8,2] [] [] t33167 = true := by
  dsimp only [t33167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62334_ok]
  decide +kernel
def t33166 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c990628d2c518828c2),(1,p 0x172d4916a40b51c990628d2c418820c2)] [])
theorem t33166_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,4,5,8,0,2] [] [] t33166 = true := by
  decide +kernel
def t33165 : CertTree := (.dual 10003 [(278,p 0x175cb4a05a4e2d261692913c718838c2),(972,p 0x2eb92940d1c318818c2),(417,p 0xb96948d1c318818c2),(555,p 0xb92948b1c318818c2)] [])
theorem t33165_ok : checkTreeNode 12 85 9 [1,6,0,0,3,8,4,5,0,0,2] [] [] t33165 = true := by
  decide +kernel
def t33164 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t33164_ok : checkTreeNode 12 85 9 [1,6,0,8,3,0,4,5,0,0,2] [] [] t33164 = true := by
  decide +kernel
def t33163 : CertTree := (.advance 6 8 t62333)
theorem t33163_ok : checkTreeNode 12 85 9 [1,6,8,0,3,0,4,5,0,0,2] [] [] t33163 = true := by
  dsimp only [t33163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62333_ok]
  decide +kernel
def t33162 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t33162_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,4,5,0,0,2] [8] [] t33162 = true := by
  decide +kernel
def t33161 : CertTree := (.advance 9 11 t62332)
theorem t33161_ok : checkTreeNode 12 85 9 [1,0,0,5,3,0,4,0,6,7,2] [] [] t33161 = true := by
  dsimp only [t33161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62332_ok]
  decide +kernel
def t33160 : CertTree := (.branch false t62327 [(1,t62328),(3,t62329),(5,t62330),(7,t62331)])
theorem t33160_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,4,0,7,6,2] [] [] t33160 = true := by
  dsimp only [t33160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62327_ok,t62328_ok,t62329_ok,t62330_ok,t62331_ok]
  decide +kernel
def t33159 : CertTree := (.branch false t62322 [(1,t62323),(3,t62324),(5,t62325),(8,t62326)])
theorem t33159_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,4,7,0,6,2] [] [] t33159 = true := by
  dsimp only [t33159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62322_ok,t62323_ok,t62324_ok,t62325_ok,t62326_ok]
  decide +kernel
def t33158 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33158_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,4,8,6,7,2] [] [] t33158 = true := by
  decide +kernel
def t33157 : CertTree := (.conflictDup 4 7 8 11)
theorem t33157_ok : checkTreeNode 12 85 9 [1,0,5,0,3,8,4,0,6,7,2] [] [] t33157 = true := by
  decide +kernel
def t33156 : CertTree := (.conflictDup 2 4 8 10)
theorem t33156_ok : checkTreeNode 12 85 9 [1,0,5,8,3,0,4,0,6,7,2] [] [] t33156 = true := by
  decide +kernel
def t33155 : CertTree := (.conflictDup 0 2 9 11)
theorem t33155_ok : checkTreeNode 12 85 9 [1,8,5,0,3,0,4,0,6,7,2] [] [] t33155 = true := by
  decide +kernel
def t33154 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33154_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,4,0,6,7,2] [8] [] t33154 = true := by
  decide +kernel
def t33153 : CertTree := (.branch false t62317 [(3,t62318),(5,t62319),(7,t62320),(9,t62321)])
theorem t33153_ok : checkTreeNode 12 85 9 [1,7,5,0,3,0,4,0,6,0,2] [] [] t33153 = true := by
  dsimp only [t33153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62317_ok,t62318_ok,t62319_ok,t62320_ok,t62321_ok]
  decide +kernel
def t33152 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33152_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,4,6,8,7,2] [] [] t33152 = true := by
  decide +kernel
def t33151 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2616929120831a3082),(277,p 0x17292812938b14830e1882),(834,p 0xe1882)] [])
theorem t33151_ok : checkTreeNode 12 85 9 [1,0,5,0,3,8,4,6,0,7,2] [] [] t33151 = true := by
  decide +kernel
def t33150 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e448314318818c3162882),(1,p 0x5cb4a04a4e448314318818c3162882)] [])
theorem t33150_ok : checkTreeNode 12 85 9 [1,0,5,8,3,0,4,6,0,7,2] [] [] t33150 = true := by
  decide +kernel
def t33149 : CertTree := (.conflictDup 0 2 9 11)
theorem t33149_ok : checkTreeNode 12 85 9 [1,8,5,0,3,0,4,6,0,7,2] [] [] t33149 = true := by
  decide +kernel
def t33148 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33148_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,4,6,0,7,2] [8] [] t33148 = true := by
  decide +kernel
def t33147 : CertTree := (.branch false t62312 [(3,t62313),(5,t62314),(8,t62315),(9,t62316)])
theorem t33147_ok : checkTreeNode 12 85 9 [1,7,5,0,3,0,4,6,0,0,2] [] [] t33147 = true := by
  dsimp only [t33147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62312_ok,t62313_ok,t62314_ok,t62315_ok,t62316_ok]
  decide +kernel
def t33146 : CertTree := (.branch false t62307 [(3,t62308),(5,t62309),(7,t62310),(8,t62311)])
theorem t33146_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,4,0,0,8,2] [] [] t33146 = true := by
  dsimp only [t33146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62307_ok,t62308_ok,t62309_ok,t62310_ok,t62311_ok]
  decide +kernel
def t33145 : CertTree := (.branch false t62302 [(3,t62303),(5,t62304),(7,t62305),(9,t62306)])
theorem t33145_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,4,0,8,0,2] [] [] t33145 = true := by
  dsimp only [t33145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62302_ok,t62303_ok,t62304_ok,t62305_ok,t62306_ok]
  decide +kernel
def t33144 : CertTree := (.conflictDup 0 3 6 8)
theorem t33144_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,4,8,0,0,2] [] [] t33144 = true := by
  decide +kernel
def t33143 : CertTree := (.conflictDup 0 3 5 7)
theorem t33143_ok : checkTreeNode 12 85 9 [1,6,5,0,3,8,4,0,0,0,2] [] [] t33143 = true := by
  decide +kernel
def t33142 : CertTree := (.conflictDup 1 3 3 5)
theorem t33142_ok : checkTreeNode 12 85 9 [1,6,5,8,3,0,4,0,0,0,2] [] [] t33142 = true := by
  decide +kernel
def t33141 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t33141_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,4,0,0,0,2] [8] [] t33141 = true := by
  decide +kernel
def t16633 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t16633_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,4,5,7,6,2] [] [] t16633 = true := by
  decide +kernel
def t16632 : CertTree := (.dual 10000 [(455,p 0x5cb4a05a4e29261e6922082),(454,p 0x5cb4a05a4e29261e5922082),(2273,p 0x1238a1082)] [])
theorem t16632_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,4,5,0,6,2] [] [] t16632 = true := by
  decide +kernel
def t16631 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t16631_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,4,5,0,6,2] [] [] t16631 = true := by
  decide +kernel
def t16630 : CertTree := (.advance 9 11 t33169)
theorem t16630_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,4,5,0,6,2] [] [] t16630 = true := by
  dsimp only [t16630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33169_ok]
  decide +kernel
def t16629 : CertTree := (.conflictDup 0 2 9 11)
theorem t16629_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,4,5,0,6,2] [] [] t16629 = true := by
  decide +kernel
def t16628 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t16628_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,4,5,0,6,2] [7] [] t16628 = true := by
  decide +kernel
def t16627 : CertTree := (.conflictDup 6 8 9 11)
theorem t16627_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,4,5,0,7,2] [] [] t16627 = true := by
  decide +kernel
def t16626 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16626_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,4,5,7,0,2] [] [] t16626 = true := by
  decide +kernel
def t16625 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t16625_ok : checkTreeNode 12 85 8 [1,0,6,0,3,7,4,5,0,0,2] [] [] t16625 = true := by
  decide +kernel
def t16624 : CertTree := (.dual 10002 [(531,p 0x175cb4a05a4e4c8314398818c3162882),(439,p 0x175cb4a04a4e447314398818c3162882),(151,p 0x5d729281a318a18c40a1082),(19,p 0x5d725281a318a18c40a1082),(15,p 0x5d525281a318a18c40a1082),(19,p 0x1729291a318a18c40a1082),(351,p 0x2e525218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t16624_ok : checkTreeNode 12 85 8 [1,0,6,7,3,0,4,5,0,0,2] [] [] t16624 = true := by
  decide +kernel
def t16623 : CertTree := (.advance 0 2 t33168)
theorem t16623_ok : checkTreeNode 12 85 8 [1,7,6,0,3,0,4,5,0,0,2] [] [] t16623 = true := by
  dsimp only [t16623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33168_ok]
  decide +kernel
def t16622 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t16622_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,4,5,0,0,2] [7] [] t16622 = true := by
  decide +kernel
def t16621 : CertTree := (.branch false t33162 [(2,t33163),(3,t33164),(5,t33165),(8,t33166),(9,t33167)])
theorem t16621_ok : checkTreeNode 12 85 8 [1,6,0,0,3,0,4,5,0,0,2] [] [] t16621 = true := by
  dsimp only [t16621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33162_ok,t33163_ok,t33164_ok,t33165_ok,t33166_ok,t33167_ok]
  decide +kernel
def t16620 : CertTree := (.advance 3 5 t33161)
theorem t16620_ok : checkTreeNode 12 85 8 [1,0,0,5,3,0,4,0,6,7,2] [] [] t16620 = true := by
  dsimp only [t16620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33161_ok]
  decide +kernel
def t16619 : CertTree := (.dual 10002 [(531,p 0x172d4916a40b51c99062873106962882),(439,p 0xb96a48b52088e62873106962882),(151,p 0xb96a48a52068c628631048a1082),(19,p 0x172d491a318a18c40a1082),(34,p 0x1729491a318a18c40a1082),(351,p 0x2e529218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t16619_ok : checkTreeNode 12 85 8 [1,0,0,5,3,0,4,7,6,0,2] [] [] t16619 = true := by
  decide +kernel
def t16618 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t16618_ok : checkTreeNode 12 85 8 [1,0,0,5,3,7,4,0,6,0,2] [] [] t16618 = true := by
  decide +kernel
def t16617 : CertTree := (.dual 10002 [(531,p 0x172d492e5a0e4c8314398818c3162882),(439,p 0x172d492e4a0e447314398818c3162882),(151,p 0x2e5a9229081a318a18c40a1082),(19,p 0x2e5a9225081a318a18c40a1082),(15,p 0x2e529225081a318a18c40a1082),(19,p 0x2e529221081a318a18c40a1082),(351,p 0x5ca524421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t16617_ok : checkTreeNode 12 85 8 [1,0,7,5,3,0,4,0,6,0,2] [] [] t16617 = true := by
  decide +kernel
def t16616 : CertTree := (.conflictDup 0 2 3 5)
theorem t16616_ok : checkTreeNode 12 85 8 [1,7,0,5,3,0,4,0,6,0,2] [] [] t16616 = true := by
  decide +kernel
def t16615 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t16615_ok : checkTreeNode 12 85 8 [1,0,0,5,3,0,4,0,6,0,2] [7] [] t16615 = true := by
  decide +kernel
def t16614 : CertTree := (.advance 9 11 t33160)
theorem t16614_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,4,0,7,6,2] [] [] t16614 = true := by
  dsimp only [t16614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33160_ok]
  decide +kernel
def t16613 : CertTree := (.advance 9 11 t33159)
theorem t16613_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,4,7,0,6,2] [] [] t16613 = true := by
  dsimp only [t16613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33159_ok]
  decide +kernel
def t16612 : CertTree := (.dual 10000 [(245,p 0xbae5a0e2d0616829120831e3882),(147,p 0xbae5a0e2d0612828f1c83162882),(588,p 0x5d1210710830b10830e1882),(295,p 0x2e890838b10830e1882),(588,p 0x2e890838910830e1882)] [])
theorem t16612_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,4,0,0,6,2] [] [] t16612 = true := by
  decide +kernel
def t16611 : CertTree := (.dual 10001 [(156,p 0xbae5a0e44831439881cc3162882),(313,p 0xbae5a0e44731439881cc3162882),(312,p 0xbae520e447314398818c3162882),(157,p 0xbae520e447314318818c3162882),(156,p 0xbae4a0e447314318818c3162882),(156,p 0xbae420e3c7314318818c3162882)] [])
theorem t16611_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,4,0,0,6,2] [] [] t16611 = true := by
  decide +kernel
def t16610 : CertTree := (.conflictDup 0 2 9 11)
theorem t16610_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,4,0,0,6,2] [] [] t16610 = true := by
  decide +kernel
def t16609 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t16609_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,4,0,0,6,2] [7] [] t16609 = true := by
  decide +kernel
def t16608 : CertTree := (.branch false t33154 [(1,t33155),(3,t33156),(5,t33157),(7,t33158)])
theorem t16608_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,4,0,6,7,2] [] [] t16608 = true := by
  dsimp only [t16608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33154_ok,t33155_ok,t33156_ok,t33157_ok,t33158_ok]
  decide +kernel
def t16607 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16607_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,4,7,6,0,2] [] [] t16607 = true := by
  decide +kernel
def t16606 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16606_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,4,0,6,0,2] [] [] t16606 = true := by
  decide +kernel
def t16605 : CertTree := (.dual 10001 [(455,p 0x172d492e5a0e4c8314398818c3162882),(454,p 0xb96a497250722398a18c4122082),(909,p 0x5cb524890838f18c50e1882)] [])
theorem t16605_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,4,0,6,0,2] [] [] t16605 = true := by
  decide +kernel
def t16604 : CertTree := (.advance 0 2 t33153)
theorem t16604_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,4,0,6,0,2] [] [] t16604 = true := by
  dsimp only [t16604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33153_ok]
  decide +kernel
def t16603 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t16603_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,4,0,6,0,2] [7] [] t16603 = true := by
  decide +kernel
def t16602 : CertTree := (.branch false t33148 [(1,t33149),(3,t33150),(5,t33151),(8,t33152)])
theorem t16602_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,4,6,0,7,2] [] [] t16602 = true := by
  dsimp only [t16602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33148_ok,t33149_ok,t33150_ok,t33151_ok,t33152_ok]
  decide +kernel
def t16601 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16601_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,4,6,7,0,2] [] [] t16601 = true := by
  decide +kernel
def t16600 : CertTree := (.conflictDup 4 6 6 8)
theorem t16600_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,4,6,0,0,2] [] [] t16600 = true := by
  decide +kernel
def t16599 : CertTree := (.conflictDup 3 5 6 8)
theorem t16599_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,4,6,0,0,2] [] [] t16599 = true := by
  decide +kernel
def t16598 : CertTree := (.advance 0 2 t33147)
theorem t16598_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,4,6,0,0,2] [] [] t16598 = true := by
  dsimp only [t16598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33147_ok]
  decide +kernel
def t16597 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t16597_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,4,6,0,0,2] [7] [] t16597 = true := by
  decide +kernel
def t16596 : CertTree := (.branch false t33141 [(3,t33142),(5,t33143),(7,t33144),(8,t33145),(9,t33146)])
theorem t16596_ok : checkTreeNode 12 85 8 [1,6,5,0,3,0,4,0,0,0,2] [] [] t16596 = true := by
  dsimp only [t16596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33141_ok,t33142_ok,t33143_ok,t33144_ok,t33145_ok,t33146_ok]
  decide +kernel
def t7712 : CertTree := (.branch false t16628 [(1,t16629),(2,t16630),(3,t16631),(5,t16632),(8,t16633)])
theorem t7712_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,5,0,6,2] [] [] t7712 = true := by
  dsimp only [t7712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16628_ok,t16629_ok,t16630_ok,t16631_ok,t16632_ok,t16633_ok]
  decide +kernel
def t7711 : CertTree := (.dual 10002 [(93,p 0x2e5a922d4816a39324c51e6962882),(561,p 0x2e5a922d4816a39320c51e6962882),(94,p 0x2e5a922d4816a39320c51e5962882),(327,p 0xb96a48f1cc51638e1882),(514,p 0xb96a48d18c51638e1882),(93,p 0xb96a48d18c51638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t7711_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,5,6,0,2] [] [] t7711 = true := by
  decide +kernel
def t7710 : CertTree := (.conflictDup 4 6 6 8)
theorem t7710_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,4,5,0,0,2] [] [] t7710 = true := by
  decide +kernel
def t7709 : CertTree := (.conflictDup 3 5 6 8)
theorem t7709_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,4,5,0,0,2] [] [] t7709 = true := by
  decide +kernel
def t7708 : CertTree := (.branch false t16622 [(1,t16623),(3,t16624),(5,t16625),(8,t16626),(9,t16627)])
theorem t7708_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,4,5,0,0,2] [] [] t7708 = true := by
  dsimp only [t7708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16622_ok,t16623_ok,t16624_ok,t16625_ok,t16626_ok,t16627_ok]
  decide +kernel
def t7707 : CertTree := (.advance 0 2 t16621)
theorem t7707_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,4,5,0,0,2] [] [] t7707 = true := by
  dsimp only [t7707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16621_ok]
  decide +kernel
def t7706 : CertTree := (.dual 48 [(2,p 0x5d72d2816939320c51e6962882),(1,p 0x5d72d281293911cc51a5922082),(2,p 0x2eb9694111cc51a4922082),(3,p 0xb96948f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t7706_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,5,0,0,2] [6] [] t7706 = true := by
  decide +kernel
def t7705 : CertTree := (.conflictDup 3 5 9 11)
theorem t7705_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,4,0,0,6,2] [] [] t7705 = true := by
  decide +kernel
def t7704 : CertTree := (.branch false t16615 [(1,t16616),(2,t16617),(5,t16618),(7,t16619),(9,t16620)])
theorem t7704_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,4,0,6,0,2] [] [] t7704 = true := by
  dsimp only [t7704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16615_ok,t16616_ok,t16617_ok,t16618_ok,t16619_ok,t16620_ok]
  decide +kernel
def t7703 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c99062873106962882)] [])
theorem t7703_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,4,6,0,0,2] [] [] t7703 = true := by
  decide +kernel
def t7702 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e290614828841079a3082),(294,p 0x175d7290712830941469a3082),(294,p 0x5d74c841c38e1882),(294,p 0x175c942038e1882),(883,p 0x174c842038a1082),(882,p 0x5294)] [])
theorem t7702_ok : checkTreeNode 12 85 7 [1,0,0,5,3,6,4,0,0,0,2] [] [] t7702 = true := by
  decide +kernel
def t7701 : CertTree := (.dual 10002 [(531,p 0x2ebae5a0e4c8314398818c3162882),(439,p 0x2ebae4a0e447314398818c3162882),(151,p 0x5d729081a318a18c40a1082),(19,p 0x5d725081a318a18c40a1082),(15,p 0x5d525081a318a18c40a1082),(19,p 0x5d521081a318a18c40a1082),(351,p 0xbaa421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t7701_ok : checkTreeNode 12 85 7 [1,0,6,5,3,0,4,0,0,0,2] [] [] t7701 = true := by
  decide +kernel
def t7700 : CertTree := (.dual 10004 [(488,p 0x2ebae5a0e4c831441883c518828c2),(244,p 0x2ebae5a0e448314418834518828c2),(244,p 0x2ebaa4a0e44731439882c518828c2),(1463,p 0x2e4a52)] [])
theorem t7700_ok : checkTreeNode 12 85 7 [1,6,0,5,3,0,4,0,0,0,2] [] [] t7700 = true := by
  decide +kernel
def t7699 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873106962882),(1,p 0x5d75c941c88e62863105922082),(2,p 0x5d75c841c88e62863104922082),(3,p 0x2eba2420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t7699_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,4,0,0,0,2] [6] [] t7699 = true := by
  decide +kernel
def t7698 : CertTree := (.branch false t16609 [(1,t16610),(3,t16611),(5,t16612),(7,t16613),(8,t16614)])
theorem t7698_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,4,0,0,6,2] [] [] t7698 = true := by
  dsimp only [t7698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16609_ok,t16610_ok,t16611_ok,t16612_ok,t16613_ok,t16614_ok]
  decide +kernel
def t7697 : CertTree := (.branch false t16603 [(1,t16604),(3,t16605),(5,t16606),(7,t16607),(9,t16608)])
theorem t7697_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,4,0,6,0,2] [] [] t7697 = true := by
  dsimp only [t7697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16603_ok,t16604_ok,t16605_ok,t16606_ok,t16607_ok,t16608_ok]
  decide +kernel
def t7696 : CertTree := (.branch false t16597 [(1,t16598),(3,t16599),(5,t16600),(8,t16601),(9,t16602)])
theorem t7696_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,4,6,0,0,2] [] [] t7696 = true := by
  dsimp only [t7696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16597_ok,t16598_ok,t16599_ok,t16600_ok,t16601_ok,t16602_ok]
  decide +kernel
def t7695 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7695_ok : checkTreeNode 12 85 7 [1,0,5,0,3,6,4,0,0,0,2] [] [] t7695 = true := by
  decide +kernel
def t7694 : CertTree := (.dual 10000 [(106,p 0x2ebae5a0e5cb314418820c31e3882),(639,p 0x175d72d0722418a1cc4162882),(851,p 0xbae890838f18c50e1882),(106,p 0x1725290a1082)] [])
theorem t7694_ok : checkTreeNode 12 85 7 [1,0,5,6,3,0,4,0,0,0,2] [] [] t7694 = true := by
  decide +kernel
def t7693 : CertTree := (.advance 0 2 t16596)
theorem t7693_ok : checkTreeNode 12 85 7 [1,6,5,0,3,0,4,0,0,0,2] [] [] t7693 = true := by
  dsimp only [t7693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16596_ok]
  decide +kernel
def t7692 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t7692_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,4,0,0,0,2] [6] [] t7692 = true := by
  decide +kernel
def t2983 : CertTree := (.branch false t7706 [(1,t7707),(2,t7708),(3,t7709),(5,t7710),(8,t7711),(9,t7712)])
theorem t2983_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,4,5,0,0,2] [] [] t2983 = true := by
  dsimp only [t2983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7706_ok,t7707_ok,t7708_ok,t7709_ok,t7710_ok,t7711_ok,t7712_ok]
  decide +kernel
def t2982 : CertTree := (.dual 9998 [(185,p 0x5d75cb41c5a0c2d052e8a24082),(185,p 0x5d75cb41c5a0c2d052279e3882),(1297,p 0x175d121071638e1882)] [])
theorem t2982_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,4,0,0,0,2] [] [] t2982 = true := by
  decide +kernel
def t2981 : CertTree := (.branch false t7699 [(1,t7700),(2,t7701),(5,t7702),(7,t7703),(8,t7704),(9,t7705)])
theorem t2981_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,4,0,0,0,2] [] [] t2981 = true := by
  dsimp only [t2981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7699_ok,t7700_ok,t7701_ok,t7702_ok,t7703_ok,t7704_ok,t7705_ok]
  decide +kernel
def t2980 : CertTree := (.branch false t7692 [(1,t7693),(3,t7694),(5,t7695),(7,t7696),(8,t7697),(9,t7698)])
theorem t2980_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,4,0,0,0,2] [] [] t2980 = true := by
  dsimp only [t2980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7692_ok,t7693_ok,t7694_ok,t7695_ok,t7696_ok,t7697_ok,t7698_ok]
  decide +kernel
end Pure12L85
