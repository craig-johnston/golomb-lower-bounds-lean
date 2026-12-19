import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208341 : CertTree := (.conflictDup 3 7 7 10)
theorem t208341_ok : checkTreeNode 12 85 16 [1,6,0,2,11,10,4,15,9,3,5] [] [] t208341 = true := by
  decide +kernel
def t208340 : CertTree := (.conflictDup 2 4 8 11)
theorem t208340_ok : checkTreeNode 12 85 16 [1,6,15,2,11,10,4,0,9,3,5] [] [] t208340 = true := by
  decide +kernel
def t208339 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208339_ok : checkTreeNode 12 85 16 [1,6,0,2,11,10,4,0,9,3,5] [15] [] t208339 = true := by
  decide +kernel
def t202082 : CertTree := (.conflictDup 0 3 7 9)
theorem t202082_ok : checkTreeNode 12 85 15 [1,7,12,11,2,0,3,14,6,4,5] [] [] t202082 = true := by
  decide +kernel
def t202081 : CertTree := (.conflictDup 1 3 4 7)
theorem t202081_ok : checkTreeNode 12 85 15 [1,7,12,11,2,14,3,0,6,4,5] [] [] t202081 = true := by
  decide +kernel
def t202080 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202080_ok : checkTreeNode 12 85 15 [1,7,12,11,2,0,3,0,6,4,5] [14] [] t202080 = true := by
  decide +kernel
def t201973 : CertTree := (.branch false t208339 [(2,t208340),(7,t208341)])
theorem t201973_ok : checkTreeNode 12 85 15 [1,6,0,2,11,10,4,0,9,3,5] [] [] t201973 = true := by
  dsimp only [t201973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208339_ok,t208340_ok,t208341_ok]
  decide +kernel
def t187855 : CertTree := (.branch false t202080 [(5,t202081),(7,t202082)])
theorem t187855_ok : checkTreeNode 12 85 14 [1,7,12,11,2,0,3,0,6,4,5] [] [] t187855 = true := by
  dsimp only [t187855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202080_ok,t202081_ok,t202082_ok]
  decide +kernel
def t187854 : CertTree := (.conflictDup 2 4 7 10)
theorem t187854_ok : checkTreeNode 12 85 14 [1,7,11,12,2,0,3,13,6,4,5] [] [] t187854 = true := by
  decide +kernel
def t187853 : CertTree := (.conflictDup 4 6 8 11)
theorem t187853_ok : checkTreeNode 12 85 14 [1,7,11,12,2,13,3,0,6,4,5] [] [] t187853 = true := by
  decide +kernel
def t187852 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t187852_ok : checkTreeNode 12 85 14 [1,7,11,12,2,0,3,0,6,4,5] [13] [] t187852 = true := by
  decide +kernel
def t187520 : CertTree := (.advance 5 7 t201973)
theorem t187520_ok : checkTreeNode 12 85 14 [1,6,0,2,11,10,4,0,9,3,5] [] [] t187520 = true := by
  dsimp only [t187520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201973_ok]
  decide +kernel
def t187519 : CertTree := (.conflictDup 3 7 7 9)
theorem t187519_ok : checkTreeNode 12 85 14 [1,6,0,2,9,10,4,13,12,3,5] [] [] t187519 = true := by
  decide +kernel
def t187518 : CertTree := (.conflictDup 0 3 8 11)
theorem t187518_ok : checkTreeNode 12 85 14 [1,6,13,2,9,10,4,0,12,3,5] [] [] t187518 = true := by
  decide +kernel
def t187517 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187517_ok : checkTreeNode 12 85 14 [1,6,0,2,9,10,4,0,12,3,5] [13] [] t187517 = true := by
  decide +kernel
def t160524 : CertTree := (.conflictDup 6 8 8 11)
theorem t160524_ok : checkTreeNode 12 85 13 [1,7,0,11,2,0,3,12,6,4,5] [] [] t160524 = true := by
  decide +kernel
def t160523 : CertTree := (.conflictDup 5 7 8 11)
theorem t160523_ok : checkTreeNode 12 85 13 [1,7,0,11,2,12,3,0,6,4,5] [] [] t160523 = true := by
  decide +kernel
def t160522 : CertTree := (.advance 3 5 t187855)
theorem t160522_ok : checkTreeNode 12 85 13 [1,7,12,11,2,0,3,0,6,4,5] [] [] t160522 = true := by
  dsimp only [t160522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187855_ok]
  decide +kernel
def t160521 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160521_ok : checkTreeNode 12 85 13 [1,7,0,11,2,0,3,0,6,4,5] [12] [] t160521 = true := by
  decide +kernel
def t160520 : CertTree := (.conflictDup 6 8 8 11)
theorem t160520_ok : checkTreeNode 12 85 13 [1,7,11,0,2,0,3,12,6,4,5] [] [] t160520 = true := by
  decide +kernel
def t160519 : CertTree := (.conflictDup 5 7 8 11)
theorem t160519_ok : checkTreeNode 12 85 13 [1,7,11,0,2,12,3,0,6,4,5] [] [] t160519 = true := by
  decide +kernel
def t160518 : CertTree := (.branch false t187852 [(5,t187853),(7,t187854)])
theorem t160518_ok : checkTreeNode 12 85 13 [1,7,11,12,2,0,3,0,6,4,5] [] [] t160518 = true := by
  dsimp only [t160518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187852_ok,t187853_ok,t187854_ok]
  decide +kernel
def t160517 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t160517_ok : checkTreeNode 12 85 13 [1,7,11,0,2,0,3,0,6,4,5] [12] [] t160517 = true := by
  decide +kernel
def t159961 : CertTree := (.advance 3 5 t187520)
theorem t159961_ok : checkTreeNode 12 85 13 [1,6,0,2,11,10,4,0,9,3,5] [] [] t159961 = true := by
  dsimp only [t159961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187520_ok]
  decide +kernel
def t159960 : CertTree := (.branch false t187517 [(2,t187518),(7,t187519)])
theorem t159960_ok : checkTreeNode 12 85 13 [1,6,0,2,9,10,4,0,12,3,5] [] [] t159960 = true := by
  dsimp only [t159960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187517_ok,t187518_ok,t187519_ok]
  decide +kernel
def t159959 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t159959_ok : checkTreeNode 12 85 13 [1,6,0,2,9,10,4,12,0,3,5] [] [] t159959 = true := by
  decide +kernel
def t159958 : CertTree := (.conflictDup 2 4 5 7)
theorem t159958_ok : checkTreeNode 12 85 13 [1,6,12,2,9,10,4,0,0,3,5] [] [] t159958 = true := by
  decide +kernel
def t159957 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t159957_ok : checkTreeNode 12 85 13 [1,6,0,2,9,10,4,0,0,3,5] [12] [] t159957 = true := by
  decide +kernel
def t122198 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122198_ok : checkTreeNode 12 85 12 [1,7,0,0,2,0,3,11,6,4,5] [] [] t122198 = true := by
  decide +kernel
def t122197 : CertTree := (.dual 4 [(1,p 0x890838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t122197_ok : checkTreeNode 12 85 12 [1,7,0,0,2,11,3,0,6,4,5] [] [] t122197 = true := by
  decide +kernel
def t122196 : CertTree := (.branch false t160521 [(2,t160522),(5,t160523),(7,t160524)])
theorem t122196_ok : checkTreeNode 12 85 12 [1,7,0,11,2,0,3,0,6,4,5] [] [] t122196 = true := by
  dsimp only [t122196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160521_ok,t160522_ok,t160523_ok,t160524_ok]
  decide +kernel
def t122195 : CertTree := (.branch false t160517 [(3,t160518),(5,t160519),(7,t160520)])
theorem t122195_ok : checkTreeNode 12 85 12 [1,7,11,0,2,0,3,0,6,4,5] [] [] t122195 = true := by
  dsimp only [t122195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160517_ok,t160518_ok,t160519_ok,t160520_ok]
  decide +kernel
def t122194 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t122194_ok : checkTreeNode 12 85 12 [1,7,0,0,2,0,3,0,6,4,5] [11] [] t122194 = true := by
  decide +kernel
def t122193 : CertTree := (.conflictDup 0 3 8 10)
theorem t122193_ok : checkTreeNode 12 85 12 [1,6,8,0,2,0,3,10,11,4,5] [] [] t122193 = true := by
  decide +kernel
def t122192 : CertTree := (.conflictDup 4 6 6 8)
theorem t122192_ok : checkTreeNode 12 85 12 [1,6,8,0,2,11,3,10,0,4,5] [] [] t122192 = true := by
  decide +kernel
def t122191 : CertTree := (.conflictDup 3 5 6 8)
theorem t122191_ok : checkTreeNode 12 85 12 [1,6,8,11,2,0,3,10,0,4,5] [] [] t122191 = true := by
  decide +kernel
def t122190 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122190_ok : checkTreeNode 12 85 12 [1,6,8,0,2,0,3,10,0,4,5] [11] [] t122190 = true := by
  decide +kernel
def t121370 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t121370_ok : checkTreeNode 12 85 12 [1,6,0,2,0,10,4,11,9,3,5] [] [] t121370 = true := by
  decide +kernel
def t121369 : CertTree := (.advance 8 10 t159961)
theorem t121369_ok : checkTreeNode 12 85 12 [1,6,0,2,11,10,4,0,9,3,5] [] [] t121369 = true := by
  dsimp only [t121369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159961_ok]
  decide +kernel
def t121368 : CertTree := (.conflictDup 1 3 8 11)
theorem t121368_ok : checkTreeNode 12 85 12 [1,6,11,2,0,10,4,0,9,3,5] [] [] t121368 = true := by
  decide +kernel
def t121367 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121367_ok : checkTreeNode 12 85 12 [1,6,0,2,0,10,4,0,9,3,5] [11] [] t121367 = true := by
  decide +kernel
def t121366 : CertTree := (.conflictDup 5 7 8 10)
theorem t121366_ok : checkTreeNode 12 85 12 [1,6,0,2,0,10,4,9,11,3,5] [] [] t121366 = true := by
  decide +kernel
def t121365 : CertTree := (.conflictDup 3 5 6 8)
theorem t121365_ok : checkTreeNode 12 85 12 [1,6,0,2,11,10,4,9,0,3,5] [] [] t121365 = true := by
  decide +kernel
def t121364 : CertTree := (.conflictDup 2 4 6 8)
theorem t121364_ok : checkTreeNode 12 85 12 [1,6,11,2,0,10,4,9,0,3,5] [] [] t121364 = true := by
  decide +kernel
def t121363 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121363_ok : checkTreeNode 12 85 12 [1,6,0,2,0,10,4,9,0,3,5] [11] [] t121363 = true := by
  decide +kernel
def t121362 : CertTree := (.conflictDup 6 8 8 10)
theorem t121362_ok : checkTreeNode 12 85 12 [1,6,0,2,0,9,4,10,11,3,5] [] [] t121362 = true := by
  decide +kernel
def t121361 : CertTree := (.conflictDup 3 5 5 7)
theorem t121361_ok : checkTreeNode 12 85 12 [1,6,0,2,11,9,4,10,0,3,5] [] [] t121361 = true := by
  decide +kernel
def t121360 : CertTree := (.conflictDup 2 4 5 7)
theorem t121360_ok : checkTreeNode 12 85 12 [1,6,11,2,0,9,4,10,0,3,5] [] [] t121360 = true := by
  decide +kernel
def t121359 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121359_ok : checkTreeNode 12 85 12 [1,6,0,2,0,9,4,10,0,3,5] [11] [] t121359 = true := by
  decide +kernel
def t121358 : CertTree := (.conflictDup 4 6 8 11)
theorem t121358_ok : checkTreeNode 12 85 12 [1,6,0,2,10,9,4,0,11,3,5] [] [] t121358 = true := by
  decide +kernel
def t121357 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e2c518828c2),(1,p 0x4a52)] [])
theorem t121357_ok : checkTreeNode 12 85 12 [1,6,0,2,10,9,4,11,0,3,5] [] [] t121357 = true := by
  decide +kernel
def t121356 : CertTree := (.conflictDup 2 4 5 7)
theorem t121356_ok : checkTreeNode 12 85 12 [1,6,11,2,10,9,4,0,0,3,5] [] [] t121356 = true := by
  decide +kernel
def t121355 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t121355_ok : checkTreeNode 12 85 12 [1,6,0,2,10,9,4,0,0,3,5] [11] [] t121355 = true := by
  decide +kernel
def t121354 : CertTree := (.branch false t159957 [(2,t159958),(7,t159959),(8,t159960)])
theorem t121354_ok : checkTreeNode 12 85 12 [1,6,0,2,9,10,4,0,0,3,5] [] [] t121354 = true := by
  dsimp only [t121354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159957_ok,t159958_ok,t159959_ok,t159960_ok]
  decide +kernel
def t85228 : CertTree := (.branch false t122194 [(2,t122195),(3,t122196),(5,t122197),(7,t122198)])
theorem t85228_ok : checkTreeNode 12 85 11 [1,7,0,0,2,0,3,0,6,4,5] [] [] t85228 = true := by
  dsimp only [t85228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122194_ok,t122195_ok,t122196_ok,t122197_ok,t122198_ok]
  decide +kernel
def t85227 : CertTree := (.conflictDup 0 3 8 10)
theorem t85227_ok : checkTreeNode 12 85 11 [1,7,6,0,2,0,3,0,10,4,5] [] [] t85227 = true := by
  decide +kernel
def t85226 : CertTree := (.conflictDup 1 3 6 8)
theorem t85226_ok : checkTreeNode 12 85 11 [1,7,6,0,2,0,3,10,0,4,5] [] [] t85226 = true := by
  decide +kernel
def t85225 : CertTree := (.conflictDup 1 3 5 7)
theorem t85225_ok : checkTreeNode 12 85 11 [1,7,6,0,2,10,3,0,0,4,5] [] [] t85225 = true := by
  decide +kernel
def t85224 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t85224_ok : checkTreeNode 12 85 11 [1,7,6,10,2,0,3,0,0,4,5] [] [] t85224 = true := by
  decide +kernel
def t85223 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85223_ok : checkTreeNode 12 85 11 [1,7,6,0,2,0,3,0,0,4,5] [10] [] t85223 = true := by
  decide +kernel
def t85222 : CertTree := (.dual 10000 [(625,p 0x890628f2c518828c2),(1250,p 0x78c628b1c318818c2),(208,p 0x68c628b1c318818c2),(417,p 0x3463142908)] [])
theorem t85222_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,3,10,8,4,5] [] [] t85222 = true := by
  decide +kernel
def t85221 : CertTree := (.conflictDup 4 6 8 10)
theorem t85221_ok : checkTreeNode 12 85 11 [1,6,0,0,2,10,3,0,8,4,5] [] [] t85221 = true := by
  decide +kernel
def t85220 : CertTree := (.conflictDup 3 5 8 10)
theorem t85220_ok : checkTreeNode 12 85 11 [1,6,0,10,2,0,3,0,8,4,5] [] [] t85220 = true := by
  decide +kernel
def t85219 : CertTree := (.conflictDup 0 3 8 11)
theorem t85219_ok : checkTreeNode 12 85 11 [1,6,10,0,2,0,3,0,8,4,5] [] [] t85219 = true := by
  decide +kernel
def t85218 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85218_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,3,0,8,4,5] [10] [] t85218 = true := by
  decide +kernel
def t85217 : CertTree := (.conflictDup 1 3 8 10)
theorem t85217_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,3,0,10,4,5] [] [] t85217 = true := by
  decide +kernel
def t85216 : CertTree := (.branch false t122190 [(3,t122191),(5,t122192),(8,t122193)])
theorem t85216_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,3,10,0,4,5] [] [] t85216 = true := by
  dsimp only [t85216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122190_ok,t122191_ok,t122192_ok,t122193_ok]
  decide +kernel
def t85215 : CertTree := (.conflictDup 0 3 4 7)
theorem t85215_ok : checkTreeNode 12 85 11 [1,6,8,0,2,10,3,0,0,4,5] [] [] t85215 = true := by
  decide +kernel
def t85214 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t85214_ok : checkTreeNode 12 85 11 [1,6,8,10,2,0,3,0,0,4,5] [] [] t85214 = true := by
  decide +kernel
def t85213 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85213_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,3,0,0,4,5] [10] [] t85213 = true := by
  decide +kernel
def t84381 : CertTree := (.dual 10000 [(256,p 0x89e39482c418820c2),(1026,p 0x89e31482c418820c2),(513,p 0xf34629020c6)] [])
theorem t84381_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,4,10,9,3,5] [] [] t84381 = true := by
  decide +kernel
def t84380 : CertTree := (.branch false t121367 [(2,t121368),(4,t121369),(7,t121370)])
theorem t84380_ok : checkTreeNode 12 85 11 [1,6,0,2,0,10,4,0,9,3,5] [] [] t84380 = true := by
  dsimp only [t84380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121367_ok,t121368_ok,t121369_ok,t121370_ok]
  decide +kernel
def t84379 : CertTree := (.conflictDup 3 5 8 10)
theorem t84379_ok : checkTreeNode 12 85 11 [1,6,0,2,10,0,4,0,9,3,5] [] [] t84379 = true := by
  decide +kernel
def t84378 : CertTree := (.conflictDup 0 3 8 11)
theorem t84378_ok : checkTreeNode 12 85 11 [1,6,10,2,0,0,4,0,9,3,5] [] [] t84378 = true := by
  decide +kernel
def t84377 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t84377_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,4,0,9,3,5] [10] [] t84377 = true := by
  decide +kernel
def t84376 : CertTree := (.conflictDup 6 8 8 10)
theorem t84376_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,4,9,10,3,5] [] [] t84376 = true := by
  decide +kernel
def t84375 : CertTree := (.branch false t121363 [(2,t121364),(4,t121365),(8,t121366)])
theorem t84375_ok : checkTreeNode 12 85 11 [1,6,0,2,0,10,4,9,0,3,5] [] [] t84375 = true := by
  dsimp only [t84375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121363_ok,t121364_ok,t121365_ok,t121366_ok]
  decide +kernel
def t84374 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t84374_ok : checkTreeNode 12 85 11 [1,6,0,2,10,0,4,9,0,3,5] [] [] t84374 = true := by
  decide +kernel
def t84373 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t84373_ok : checkTreeNode 12 85 11 [1,6,10,2,0,0,4,9,0,3,5] [] [] t84373 = true := by
  decide +kernel
def t84372 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84372_ok : checkTreeNode 12 85 11 [1,6,0,2,0,0,4,9,0,3,5] [10] [] t84372 = true := by
  decide +kernel
def t84371 : CertTree := (.conflictDup 5 7 8 10)
theorem t84371_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,4,0,10,3,5] [] [] t84371 = true := by
  decide +kernel
def t84370 : CertTree := (.branch false t121359 [(2,t121360),(4,t121361),(8,t121362)])
theorem t84370_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,4,10,0,3,5] [] [] t84370 = true := by
  dsimp only [t84370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121359_ok,t121360_ok,t121361_ok,t121362_ok]
  decide +kernel
def t84369 : CertTree := (.branch false t121355 [(2,t121356),(7,t121357),(8,t121358)])
theorem t84369_ok : checkTreeNode 12 85 11 [1,6,0,2,10,9,4,0,0,3,5] [] [] t84369 = true := by
  dsimp only [t84369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121355_ok,t121356_ok,t121357_ok,t121358_ok]
  decide +kernel
def t84368 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t84368_ok : checkTreeNode 12 85 11 [1,6,10,2,0,9,4,0,0,3,5] [] [] t84368 = true := by
  decide +kernel
def t84367 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84367_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,4,0,0,3,5] [10] [] t84367 = true := by
  decide +kernel
def t84366 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t84366_ok : checkTreeNode 12 85 11 [1,6,0,2,9,0,4,0,10,3,5] [] [] t84366 = true := by
  decide +kernel
def t84365 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e44731439882c518820c2),(1,p 0x318c)] [])
theorem t84365_ok : checkTreeNode 12 85 11 [1,6,0,2,9,0,4,10,0,3,5] [] [] t84365 = true := by
  decide +kernel
def t84364 : CertTree := (.advance 3 5 t121354)
theorem t84364_ok : checkTreeNode 12 85 11 [1,6,0,2,9,10,4,0,0,3,5] [] [] t84364 = true := by
  dsimp only [t84364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121354_ok]
  decide +kernel
def t84363 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t84363_ok : checkTreeNode 12 85 11 [1,6,10,2,9,0,4,0,0,3,5] [] [] t84363 = true := by
  decide +kernel
def t84362 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t84362_ok : checkTreeNode 12 85 11 [1,6,0,2,9,0,4,0,0,3,5] [10] [] t84362 = true := by
  decide +kernel
def t49303 : CertTree := (.advance 8 10 t85228)
theorem t49303_ok : checkTreeNode 12 85 10 [1,7,0,0,2,0,3,0,6,4,5] [] [] t49303 = true := by
  dsimp only [t49303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85228_ok]
  decide +kernel
def t49302 : CertTree := (.branch false t85223 [(3,t85224),(5,t85225),(7,t85226),(8,t85227)])
theorem t49302_ok : checkTreeNode 12 85 10 [1,7,6,0,2,0,3,0,0,4,5] [] [] t49302 = true := by
  dsimp only [t49302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85223_ok,t85224_ok,t85225_ok,t85226_ok,t85227_ok]
  decide +kernel
def t49301 : CertTree := (.branch false t85218 [(2,t85219),(3,t85220),(5,t85221),(7,t85222)])
theorem t49301_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,3,0,8,4,5] [] [] t49301 = true := by
  dsimp only [t49301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85218_ok,t85219_ok,t85220_ok,t85221_ok,t85222_ok]
  decide +kernel
def t49300 : CertTree := (.branch false t85213 [(3,t85214),(5,t85215),(7,t85216),(8,t85217)])
theorem t49300_ok : checkTreeNode 12 85 10 [1,6,8,0,2,0,3,0,0,4,5] [] [] t49300 = true := by
  dsimp only [t49300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85213_ok,t85214_ok,t85215_ok,t85216_ok,t85217_ok]
  decide +kernel
def t48422 : CertTree := (.branch false t84377 [(2,t84378),(4,t84379),(5,t84380),(7,t84381)])
theorem t48422_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,4,0,9,3,5] [] [] t48422 = true := by
  dsimp only [t48422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84377_ok,t84378_ok,t84379_ok,t84380_ok,t84381_ok]
  decide +kernel
def t48421 : CertTree := (.branch false t84372 [(2,t84373),(4,t84374),(5,t84375),(8,t84376)])
theorem t48421_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,4,9,0,3,5] [] [] t48421 = true := by
  dsimp only [t48421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84372_ok,t84373_ok,t84374_ok,t84375_ok,t84376_ok]
  decide +kernel
def t48420 : CertTree := (.branch false t84367 [(2,t84368),(4,t84369),(7,t84370),(8,t84371)])
theorem t48420_ok : checkTreeNode 12 85 10 [1,6,0,2,0,9,4,0,0,3,5] [] [] t48420 = true := by
  dsimp only [t48420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84367_ok,t84368_ok,t84369_ok,t84370_ok,t84371_ok]
  decide +kernel
def t48419 : CertTree := (.branch false t84362 [(2,t84363),(5,t84364),(7,t84365),(8,t84366)])
theorem t48419_ok : checkTreeNode 12 85 10 [1,6,0,2,9,0,4,0,0,3,5] [] [] t48419 = true := by
  dsimp only [t48419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84362_ok,t84363_ok,t84364_ok,t84365_ok,t84366_ok]
  decide +kernel
def t48418 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t48418_ok : checkTreeNode 12 85 10 [1,6,9,2,0,0,4,0,0,3,5] [] [] t48418 = true := by
  decide +kernel
def t48417 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48417_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,4,0,0,3,5] [9] [] t48417 = true := by
  decide +kernel
def t25421 : CertTree := (.advance 9 11 t49303)
theorem t25421_ok : checkTreeNode 12 85 9 [1,7,0,0,2,0,3,0,6,4,5] [] [] t25421 = true := by
  dsimp only [t25421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49303_ok]
  decide +kernel
def t25420 : CertTree := (.advance 9 11 t49302)
theorem t25420_ok : checkTreeNode 12 85 9 [1,7,6,0,2,0,3,0,0,4,5] [] [] t25420 = true := by
  dsimp only [t25420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49302_ok]
  decide +kernel
def t25419 : CertTree := (.advance 9 11 t49301)
theorem t25419_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,3,0,8,4,5] [] [] t25419 = true := by
  dsimp only [t25419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49301_ok]
  decide +kernel
def t25418 : CertTree := (.dual 10001 [(909,p 0xb96940b49c990628f2c518828c2),(455,p 0xa4a478e628b1c318818c2),(454,p 0x18c6)] [])
theorem t25418_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,3,8,0,4,5] [] [] t25418 = true := by
  decide +kernel
def t25417 : CertTree := (.dual 25 [(1,p 0xbae5a0e29061482913c618830c2),(2,p 0x2e990838d1c318818c2),(2,p 0x2a890838b1c318818c2)] [])
theorem t25417_ok : checkTreeNode 12 85 9 [1,6,0,0,2,8,3,0,0,4,5] [] [] t25417 = true := by
  decide +kernel
def t25416 : CertTree := (.dual 20 [(1,p 0xbae5a0e4c831441883c518828c2),(1,p 0xbae520e44731439882c518828c2),(1,p 0x94a4318c),(1,p 0x4a52)] [])
theorem t25416_ok : checkTreeNode 12 85 9 [1,6,0,8,2,0,3,0,0,4,5] [] [] t25416 = true := by
  decide +kernel
def t25415 : CertTree := (.advance 9 11 t49300)
theorem t25415_ok : checkTreeNode 12 85 9 [1,6,8,0,2,0,3,0,0,4,5] [] [] t25415 = true := by
  dsimp only [t25415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49300_ok]
  decide +kernel
def t25414 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t25414_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,3,0,0,4,5] [8] [] t25414 = true := by
  decide +kernel
def t24855 : CertTree := (.branch false t48417 [(2,t48418),(4,t48419),(5,t48420),(7,t48421),(8,t48422)])
theorem t24855_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,4,0,0,3,5] [] [] t24855 = true := by
  dsimp only [t24855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48417_ok,t48418_ok,t48419_ok,t48420_ok,t48421_ok,t48422_ok]
  decide +kernel
def t12441 : CertTree := (.conflictDup 6 8 8 10)
theorem t12441_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,3,7,6,4,5] [] [] t12441 = true := by
  decide +kernel
def t12440 : CertTree := (.conflictDup 4 6 9 11)
theorem t12440_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,3,0,6,4,5] [] [] t12440 = true := by
  decide +kernel
def t12439 : CertTree := (.conflictDup 3 5 9 11)
theorem t12439_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,3,0,6,4,5] [] [] t12439 = true := by
  decide +kernel
def t12438 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12438_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,3,0,6,4,5] [] [] t12438 = true := by
  decide +kernel
def t12437 : CertTree := (.advance 0 2 t25421)
theorem t12437_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,3,0,6,4,5] [] [] t12437 = true := by
  dsimp only [t12437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25421_ok]
  decide +kernel
def t12436 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12436_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,3,0,6,4,5] [7] [] t12436 = true := by
  decide +kernel
def t12435 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12435_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,3,0,7,4,5] [] [] t12435 = true := by
  decide +kernel
def t12434 : CertTree := (.dual 10000 [(909,p 0xb96940b49c890628d1883162882),(227,p 0xb94940949c890628b14830e1882),(455,p 0x12948f18c50e1882)] [])
theorem t12434_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,3,7,0,4,5] [] [] t12434 = true := by
  decide +kernel
def t12433 : CertTree := (.conflictDup 4 6 9 11)
theorem t12433_ok : checkTreeNode 12 85 8 [1,0,6,0,2,7,3,0,0,4,5] [] [] t12433 = true := by
  decide +kernel
def t12432 : CertTree := (.conflictDup 3 5 9 11)
theorem t12432_ok : checkTreeNode 12 85 8 [1,0,6,7,2,0,3,0,0,4,5] [] [] t12432 = true := by
  decide +kernel
def t12431 : CertTree := (.advance 0 2 t25420)
theorem t12431_ok : checkTreeNode 12 85 8 [1,7,6,0,2,0,3,0,0,4,5] [] [] t12431 = true := by
  dsimp only [t12431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25420_ok]
  decide +kernel
def t12430 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12430_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,3,0,0,4,5] [7] [] t12430 = true := by
  decide +kernel
def t12429 : CertTree := (.branch false t25414 [(2,t25415),(3,t25416),(5,t25417),(7,t25418),(8,t25419)])
theorem t12429_ok : checkTreeNode 12 85 8 [1,6,0,0,2,0,3,0,0,4,5] [] [] t12429 = true := by
  dsimp only [t12429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25414_ok,t25415_ok,t25416_ok,t25417_ok,t25418_ok,t25419_ok]
  decide +kernel
def t12116 : CertTree := (.advance 9 11 t24855)
theorem t12116_ok : checkTreeNode 12 85 8 [1,6,0,2,0,0,4,0,0,3,5] [] [] t12116 = true := by
  dsimp only [t12116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24855_ok]
  decide +kernel
def t5291 : CertTree := (.branch false t12436 [(1,t12437),(2,t12438),(3,t12439),(5,t12440),(7,t12441)])
theorem t5291_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,3,0,6,4,5] [] [] t5291 = true := by
  dsimp only [t5291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12436_ok,t12437_ok,t12438_ok,t12439_ok,t12440_ok,t12441_ok]
  decide +kernel
def t5290 : CertTree := (.conflictDup 6 8 9 11)
theorem t5290_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,3,6,0,4,5] [] [] t5290 = true := by
  decide +kernel
def t5289 : CertTree := (.conflictDup 5 7 9 11)
theorem t5289_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,3,0,0,4,5] [] [] t5289 = true := by
  decide +kernel
def t5288 : CertTree := (.dual 20 [(1,p 0x175cb41c89062883106962882),(1,p 0x175cb41c88e62873106962882),(2,p 0x4a5218c60a1082)] [])
theorem t5288_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,3,0,0,4,5] [] [] t5288 = true := by
  decide +kernel
def t5287 : CertTree := (.branch false t12430 [(1,t12431),(3,t12432),(5,t12433),(7,t12434),(8,t12435)])
theorem t5287_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,3,0,0,4,5] [] [] t5287 = true := by
  dsimp only [t5287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12430_ok,t12431_ok,t12432_ok,t12433_ok,t12434_ok,t12435_ok]
  decide +kernel
def t5286 : CertTree := (.advance 0 2 t12429)
theorem t5286_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,3,0,0,4,5] [] [] t5286 = true := by
  dsimp only [t5286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12429_ok]
  decide +kernel
def t5285 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t5285_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,3,0,0,4,5] [6] [] t5285 = true := by
  decide +kernel
def t5071 : CertTree := (.dual 9999 [(323,p 0xb9683933c72905922082),(967,p 0xb94838f3c72905922082),(484,p 0xf2c529048a1082),(645,p 0x18c60a1082)] [])
theorem t5071_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,4,0,6,3,5] [] [] t5071 = true := by
  decide +kernel
def t5070 : CertTree := (.dual 9997 [(588,p 0x172d281693934482906962882),(588,p 0x172d281293913462905922082),(589,p 0x18c60a1082)] [])
theorem t5070_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,4,6,0,3,5] [] [] t5070 = true := by
  decide +kernel
def t5069 : CertTree := (.dual 10003 [(714,p 0x175ca41c420c3c72905922082),(715,p 0x1754941c420c3c72905922082),(714,p 0xa1082)] [])
theorem t5069_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,4,0,0,3,5] [] [] t5069 = true := by
  decide +kernel
def t5068 : CertTree := (.conflictDup 3 5 9 11)
theorem t5068_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,4,0,0,3,5] [] [] t5068 = true := by
  decide +kernel
def t5067 : CertTree := (.conflictDup 2 4 9 11)
theorem t5067_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,4,0,0,3,5] [] [] t5067 = true := by
  decide +kernel
def t5066 : CertTree := (.advance 0 2 t12116)
theorem t5066_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,4,0,0,3,5] [] [] t5066 = true := by
  dsimp only [t5066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12116_ok]
  decide +kernel
def t5065 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t5065_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,4,0,0,3,5] [6] [] t5065 = true := by
  decide +kernel
def t1881 : CertTree := (.branch false t5285 [(1,t5286),(2,t5287),(3,t5288),(5,t5289),(7,t5290),(8,t5291)])
theorem t1881_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,3,0,0,4,5] [] [] t1881 = true := by
  dsimp only [t1881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5285_ok,t5286_ok,t5287_ok,t5288_ok,t5289_ok,t5290_ok,t5291_ok]
  decide +kernel
def t1880 : CertTree := (.dual 9999 [(288,p 0xb96b50b5a4b96839320c51e6962882),(385,p 0xb96b50b5a4b9683931cc51e5962882),(385,p 0xb96b50b5a4992838f1cc51648e1882),(480,p 0xb96b50b5a4990838f1cc51648e1882),(193,p 0x172d6a16b48f18c51638a1082),(384,p 0x2d6b0a1082)] [])
theorem t1880_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,3,0,5,4,0] [] [] t1880 = true := by
  decide +kernel
def t1879 : CertTree := (.dual 9999 [(165,p 0xb96b5172d2816939520c5226962882),(331,p 0xb96b5172d2816939120c51e5962882),(578,p 0xb96b5172d2816939120c51a5922082),(83,p 0x2e5ad41cc61238e1082),(579,p 0x2e5ad418c61238a1082),(578,p 0xb96b50631838a1082)] [])
theorem t1879_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,3,5,0,4,0] [] [] t1879 = true := by
  decide +kernel
def t1878 : CertTree := (.dual 10005 [(333,p 0xb96b5175cb41c5a0c21051e7962882),(223,p 0xb96b5175cb41c520c21051e6922082),(1000,p 0x5cb5a8ba2420e21061648e1882),(555,p 0x2e5ad425291238a1082),(445,p 0x2e5ad410840a1082)] [])
theorem t1878_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,3,0,0,4,0] [] [] t1878 = true := by
  decide +kernel
def t1877 : CertTree := (.dual 10003 [(1429,p 0xb96b51754a41c88e62873105922082),(714,p 0x2d6b0a1082)] [])
theorem t1877_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,3,0,0,4,0] [] [] t1877 = true := by
  decide +kernel
def t1876 : CertTree := (.dual 10003 [(667,p 0xb96b5175cb41c990628f1883162882),(500,p 0xb96b5174c941c78e628b14830e1882),(166,p 0xb96b51744841c78e628b14830e1882),(167,p 0x172d6a2a890838f1cc50e1882),(667,p 0x2d6b0a1082),(833,p 0x5ad6)] [])
theorem t1876_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,3,0,0,4,0] [] [] t1876 = true := by
  decide +kernel
def t1875 : CertTree := (.dual 10000 [(833,p 0xb96b5175ca41c890628f2c518828c2),(834,p 0xb96b5174c841c78e628b1c318818c2),(833,p 0x5ad6)] [])
theorem t1875_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,3,0,0,4,0] [] [] t1875 = true := by
  decide +kernel
def t1874 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839320c51e6962882),(1,p 0x172d6a2eb9283911cc51a5922082),(2,p 0x172d6a2eb9083911cc51a4922082),(3,p 0x172d6a2e890838f18c51638e1882),(1,p 0xb96b508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t1874_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,3,0,0,4,0] [5] [] t1874 = true := by
  decide +kernel
def t1799 : CertTree := (.branch false t5065 [(1,t5066),(2,t5067),(4,t5068),(5,t5069),(7,t5070),(8,t5071)])
theorem t1799_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,4,0,0,3,5] [] [] t1799 = true := by
  dsimp only [t1799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5065_ok,t5066_ok,t5067_ok,t5068_ok,t5069_ok,t5070_ok,t5071_ok]
  decide +kernel
def t1798 : CertTree := (.dual 10002 [(682,p 0xb96b50b5a4b9483913c72905922082),(454,p 0xb96b50b5a4b92838f3c72905922082),(228,p 0xb96b50b5a4b90838f3462905922082),(227,p 0x2e5ad42d6914840f34629048a1082),(682,p 0x2e5ad418c60a1082)] [])
theorem t1798_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,4,0,5,3,0] [] [] t1798 = true := by
  decide +kernel
def t1797 : CertTree := (.dual 9999 [(165,p 0xb96b5172d281693954482906962882),(331,p 0xb96b5172d281693914472905962882),(578,p 0xb96b5172d281693914462905922082),(83,p 0x2e5ad43c529438e1082),(579,p 0x2e5ad434529438a1082),(578,p 0xb96b50631838a1082)] [])
theorem t1797_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,4,5,0,3,0] [] [] t1797 = true := by
  decide +kernel
def t1796 : CertTree := (.dual 10003 [(1429,p 0xb96b51754a41c420c3c72905922082),(714,p 0x2d6b0a1082)] [])
theorem t1796_ok : checkTreeNode 12 85 6 [1,0,0,2,0,5,4,0,0,3,0] [] [] t1796 = true := by
  decide +kernel
def t1795 : CertTree := (.dual 10003 [(1429,p 0xb96b51754a41c88e62873105922082),(714,p 0x2d6b0a1082)] [])
theorem t1795_ok : checkTreeNode 12 85 6 [1,0,0,2,5,0,4,0,0,3,0] [] [] t1795 = true := by
  decide +kernel
def t1794 : CertTree := (.dual 10003 [(1429,p 0xb96b51754a41c89e394814a3122082),(714,p 0x2d6b0a1082)] [])
theorem t1794_ok : checkTreeNode 12 85 6 [1,0,5,2,0,0,4,0,0,3,0] [] [] t1794 = true := by
  decide +kernel
def t1793 : CertTree := (.dual 9999 [(667,p 0xb96b5175ca41c99e39482c518828c2),(666,p 0xb96b51754941c89e394824418820c2),(2000,p 0x5ad6)] [])
theorem t1793_ok : checkTreeNode 12 85 6 [1,5,0,2,0,0,4,0,0,3,0] [] [] t1793 = true := by
  decide +kernel
def t1792 : CertTree := (.dual 48 [(2,p 0x172d6a2eb9683934472906962882),(1,p 0x172d6a2eb9283913c62905922082),(2,p 0x172d6a2eb9083913c62904922082),(3,p 0x172d6a2e890838f34529038e1882),(1,p 0x172d6a10840d14a50a1082),(15,p 0x5ad6)] [])
theorem t1792_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,4,0,0,3,0] [5] [] t1792 = true := by
  decide +kernel
def t524 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905d320c51a5922082),(1072,p 0x175cb5245a904d11cc51a5922082),(357,p 0xb94a50d18c50a1082),(357,p 0x17294a0a1082)] [])
theorem t524_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,3,4,0,0] [] [] t524 = true := by
  decide +kernel
def t523 : CertTree := (.dual 10002 [(881,p 0x175d72d2816939320c51e6962882),(103,p 0x175d72d2816939120c51648e1882),(95,p 0xbae4a5244831438e1882),(165,p 0x175c94a438e1882)] [])
theorem t523_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,4,3,0,0,0] [] [] t523 = true := by
  decide +kernel
def t522 : CertTree := (.dual 9998 [(294,p 0x175d72d282e51cc28e52279a3082),(294,p 0x175d72d282a49cc24e51e69a3082),(294,p 0x175d725282239cc1ce51a38e1882),(294,p 0x175d725281e39cc1ce51a38e1882),(883,p 0x175c94a438a1082),(882,p 0x2e5294)] [])
theorem t522_ok : checkTreeNode 12 85 5 [1,0,0,0,2,4,0,3,0,0,0] [] [] t522 = true := by
  decide +kernel
def t521 : CertTree := (.dual 25 [(1,p 0x175d72d282ea90628831069a2882),(2,p 0x175d72d282688e62863105922082),(2,p 0x17294a0a1082)] [])
theorem t521_ok : checkTreeNode 12 85 5 [1,0,0,4,2,0,0,3,0,0,0] [] [] t521 = true := by
  decide +kernel
def t520 : CertTree := (.dual 20 [(2,p 0x175d72d282e990628d1883162882),(1,p 0xb96a50d18c50e1882),(2,p 0x2e5294)] [])
theorem t520_ok : checkTreeNode 12 85 5 [1,0,4,0,2,0,0,3,0,0,0] [] [] t520 = true := by
  decide +kernel
def t519 : CertTree := (.dual 10000 [(833,p 0x175d72d282a890628d2c518828c2),(417,p 0x175d72d282a890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t519_ok : checkTreeNode 12 85 5 [1,4,0,0,2,0,0,3,0,0,0] [] [] t519 = true := by
  decide +kernel
def t518 : CertTree := (.dual 48 [(2,p 0x2ebae5a505d320c51e6962882),(1,p 0x2ebae5a504d11cc51a5922082),(2,p 0x2ebae5a504511cc51a4922082),(3,p 0xbae5a5244f18c51638e1882),(1,p 0x172d4a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t518_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,3,0,0,0] [4] [] t518 = true := by
  decide +kernel
def t516 : CertTree := (.branch false t1874 [(1,t1875),(2,t1876),(3,t1877),(5,t1878),(7,t1879),(8,t1880),(10,t1881)])
theorem t516_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,3,0,0,4,0] [] [] t516 = true := by
  dsimp only [t516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1874_ok,t1875_ok,t1876_ok,t1877_ok,t1878_ok,t1879_ok,t1880_ok,t1881_ok]
  decide +kernel
def t515 : CertTree := (.dual 10000 [(714,p 0x175cb524b96839320c51e6962882),(357,p 0x175cb524990838f1cc51658e1882),(358,p 0x175cb524990838f1cc51638e1882),(714,p 0x17294a0a1082),(714,p 0x2e5294)] [])
theorem t515_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,3,0,4,0,0] [] [] t515 = true := by
  decide +kernel
def t514 : CertTree := (.dual 10002 [(881,p 0x175d72d2816939320c51e6962882),(103,p 0x175d72d2816939120c51648e1882),(95,p 0xbae4a5244831438e1882),(165,p 0x175c94a438e1882)] [])
theorem t514_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,3,4,0,0,0] [] [] t514 = true := by
  decide +kernel
def t513 : CertTree := (.dual 10005 [(110,p 0x175d75cb41c5a0c29052689e3882),(74,p 0x175d75cb41c5a0c29052679e3882),(111,p 0x175d75cb41c5a0c29052279e3882),(92,p 0x175d75cb41c5a0c21051e6922082),(129,p 0xbaebae520e29061e4922082),(792,p 0xbaeba2420e2106124921882),(128,p 0x2ebaa421010840a1082),(332,p 0xbae525210840a1082),(129,p 0x2e5a9410840a1082),(3609,p 0x5ad6)] [])
theorem t513_ok : checkTreeNode 12 85 5 [1,0,0,0,2,4,3,0,0,0,0] [] [] t513 = true := by
  decide +kernel
def t512 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c88e62873105922082),(477,p 0x175d74c941c88e62873105922082),(1428,p 0x5ca5281084)] [])
theorem t512_ok : checkTreeNode 12 85 5 [1,0,0,4,2,0,3,0,0,0,0] [] [] t512 = true := by
  decide +kernel
def t511 : CertTree := (.dual 10003 [(667,p 0x175d75cb41c990628f1883162882),(500,p 0x175d74c941c78e628b14830e1882),(166,p 0x175d744841c78e628b14830e1882),(167,p 0x2ebaa890838f1cc50e1882),(667,p 0x17294a0a1082),(833,p 0x2e5294)] [])
theorem t511_ok : checkTreeNode 12 85 5 [1,0,4,0,2,0,3,0,0,0,0] [] [] t511 = true := by
  decide +kernel
def t510 : CertTree := (.dual 10000 [(833,p 0x175d75cb41c890628f2c518828c2),(834,p 0x175d744841c78e628b1c318818c2),(3333,p 0x5ad6)] [])
theorem t510_ok : checkTreeNode 12 85 5 [1,4,0,0,2,0,3,0,0,0,0] [] [] t510 = true := by
  decide +kernel
def t509 : CertTree := (.dual 48 [(2,p 0x2ebaeb96839320c51e6962882),(1,p 0x2ebaeb9283911cc51a5922082),(2,p 0x2ebaeb9083911cc51a4922082),(3,p 0x2ebae890838f18c51638e1882),(1,p 0xb96a508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t509_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,3,0,0,0,0] [4] [] t509 = true := by
  decide +kernel
def t493 : CertTree := (.dual 400 [(22,p 0xbaebae89062883106962882),(2,p 0xbaebae88e62873105962882),(18,p 0xbaeba678e62873105962882),(13,p 0x2eba279a318a18c40a1082),(19,p 0x5d344f18c60a1082)] [])
theorem t493_ok : checkTreeNode 12 85 5 [1,0,0,2,4,0,0,0,0,0,3] [] [] t493 = true := by
  decide +kernel
def t492 : CertTree := (.dual 10001 [(60,p 0xbaeba689e39481ca3162882),(181,p 0xbaeba689e39481ca3122082),(964,p 0xbaeba689e314814a3122082),(60,p 0xbaeaa689e314814a3122082),(181,p 0xbae9a289e314814a3122082),(120,p 0x5d74513cd14a4122082),(121,p 0x174d144f14a50e1882)] [])
theorem t492_ok : checkTreeNode 12 85 5 [1,0,4,2,0,0,0,0,0,0,3] [] [] t492 = true := by
  decide +kernel
def t490 : CertTree := (.dual 48 [(2,p 0x175d75d34472906962882),(1,p 0x175d74d13c62905922082),(2,p 0x175d74513c62904922082),(3,p 0x175d144f34529038e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t490_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,0,0,0,3] [4] [] t490 = true := by
  decide +kernel
def t488 : CertTree := (.dual 10002 [(682,p 0x172d6a16b4975513c72905922082),(454,p 0x172d6a16b4974cf3c72905922082),(228,p 0x172d6a16b49744f3462905922082),(227,p 0x172d6a16b4953cf34629048a1082),(682,p 0xb96b50f18c60a1082)] [])
theorem t488_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,0,4,3,0] [] [] t488 = true := by
  decide +kernel
def t487 : CertTree := (.dual 9998 [(588,p 0x172d6a2e5a505d34482906962882),(588,p 0x172d6a2e5a504d13462905922082),(589,p 0x2e5ad418c60a1082),(294,p 0x2d6b0a1082)] [])
theorem t487_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,4,0,3,0] [] [] t487 = true := by
  decide +kernel
def t486 : CertTree := (.branch false t1792 [(1,t1793),(2,t1794),(4,t1795),(5,t1796),(7,t1797),(8,t1798),(10,t1799)])
theorem t486_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,4,0,0,3,0] [] [] t486 = true := by
  dsimp only [t486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1792_ok,t1793_ok,t1794_ok,t1795_ok,t1796_ok,t1797_ok,t1798_ok,t1799_ok]
  decide +kernel
end Pure12L85
