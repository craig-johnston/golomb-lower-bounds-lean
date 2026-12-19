import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211022 : CertTree := (.conflictDup 0 4 6 9)
theorem t211022_ok : checkTreeNode 12 85 18 [1,7,17,3,9,11,13,5,10,4,2] [] [] t211022 = true := by
  decide +kernel
def t211021 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211021_ok : checkTreeNode 12 85 18 [1,7,0,3,9,11,13,5,10,4,2] [17] [] t211021 = true := by
  decide +kernel
def t210568 : CertTree := (.branch false t211021 [(2,t211022)])
theorem t210568_ok : checkTreeNode 12 85 17 [1,7,0,3,9,11,13,5,10,4,2] [] [] t210568 = true := by
  dsimp only [t210568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211021_ok,t211022_ok]
  decide +kernel
def t210567 : CertTree := (.conflictDup 0 4 8 11)
theorem t210567_ok : checkTreeNode 12 85 17 [1,8,10,3,11,15,5,7,16,4,2] [] [] t210567 = true := by
  decide +kernel
def t210566 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210566_ok : checkTreeNode 12 85 17 [1,8,10,3,11,15,5,7,0,4,2] [16] [] t210566 = true := by
  decide +kernel
def t209241 : CertTree := (.advance 8 11 t210568)
theorem t209241_ok : checkTreeNode 12 85 16 [1,7,0,3,9,11,13,5,10,4,2] [] [] t209241 = true := by
  dsimp only [t209241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210568_ok]
  decide +kernel
def t209240 : CertTree := (.conflictDup 0 4 8 11)
theorem t209240_ok : checkTreeNode 12 85 16 [1,9,8,3,13,14,5,7,15,4,2] [] [] t209240 = true := by
  decide +kernel
def t209239 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209239_ok : checkTreeNode 12 85 16 [1,9,8,3,13,14,5,7,0,4,2] [15] [] t209239 = true := by
  decide +kernel
def t209238 : CertTree := (.conflictDup 1 3 8 10)
theorem t209238_ok : checkTreeNode 12 85 16 [1,8,11,3,10,0,5,7,15,4,2] [] [] t209238 = true := by
  decide +kernel
def t209237 : CertTree := (.conflictDup 0 3 5 7)
theorem t209237_ok : checkTreeNode 12 85 16 [1,8,11,3,10,15,5,7,0,4,2] [] [] t209237 = true := by
  decide +kernel
def t209236 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t209236_ok : checkTreeNode 12 85 16 [1,8,11,3,10,0,5,7,0,4,2] [15] [] t209236 = true := by
  decide +kernel
def t209235 : CertTree := (.conflictDup 1 4 8 11)
theorem t209235_ok : checkTreeNode 12 85 16 [1,8,10,3,14,11,5,7,15,4,2] [] [] t209235 = true := by
  decide +kernel
def t209234 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209234_ok : checkTreeNode 12 85 16 [1,8,10,3,14,11,5,7,0,4,2] [15] [] t209234 = true := by
  decide +kernel
def t209233 : CertTree := (.conflictDup 1 4 8 11)
theorem t209233_ok : checkTreeNode 12 85 16 [1,8,10,3,11,0,5,7,15,4,2] [] [] t209233 = true := by
  decide +kernel
def t209232 : CertTree := (.branch false t210566 [(8,t210567)])
theorem t209232_ok : checkTreeNode 12 85 16 [1,8,10,3,11,15,5,7,0,4,2] [] [] t209232 = true := by
  dsimp only [t209232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210566_ok,t210567_ok]
  decide +kernel
def t209231 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t209231_ok : checkTreeNode 12 85 16 [1,8,10,3,11,0,5,7,0,4,2] [15] [] t209231 = true := by
  decide +kernel
def t205106 : CertTree := (.advance 7 9 t209241)
theorem t205106_ok : checkTreeNode 12 85 15 [1,7,0,3,9,11,13,5,10,4,2] [] [] t205106 = true := by
  dsimp only [t205106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209241_ok]
  decide +kernel
def t205105 : CertTree := (.conflictDup 2 4 8 10)
theorem t205105_ok : checkTreeNode 12 85 15 [1,7,14,3,9,11,10,5,13,4,2] [] [] t205105 = true := by
  decide +kernel
def t205104 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t205104_ok : checkTreeNode 12 85 15 [1,7,0,3,9,11,10,5,13,4,2] [14] [] t205104 = true := by
  decide +kernel
def t205103 : CertTree := (.conflictDup 1 4 8 11)
theorem t205103_ok : checkTreeNode 12 85 15 [1,9,8,3,13,0,5,7,14,4,2] [] [] t205103 = true := by
  decide +kernel
def t205102 : CertTree := (.branch false t209239 [(8,t209240)])
theorem t205102_ok : checkTreeNode 12 85 15 [1,9,8,3,13,14,5,7,0,4,2] [] [] t205102 = true := by
  dsimp only [t205102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209239_ok,t209240_ok]
  decide +kernel
def t205101 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205101_ok : checkTreeNode 12 85 15 [1,9,8,3,13,0,5,7,0,4,2] [14] [] t205101 = true := by
  decide +kernel
def t205100 : CertTree := (.conflictDup 4 6 7 9)
theorem t205100_ok : checkTreeNode 12 85 15 [1,8,0,3,10,11,5,7,14,4,2] [] [] t205100 = true := by
  decide +kernel
def t205099 : CertTree := (.conflictDup 0 3 5 8)
theorem t205099_ok : checkTreeNode 12 85 15 [1,8,14,3,10,11,5,7,0,4,2] [] [] t205099 = true := by
  decide +kernel
def t205098 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205098_ok : checkTreeNode 12 85 15 [1,8,0,3,10,11,5,7,0,4,2] [14] [] t205098 = true := by
  decide +kernel
def t205097 : CertTree := (.branch false t209236 [(5,t209237),(8,t209238)])
theorem t205097_ok : checkTreeNode 12 85 15 [1,8,11,3,10,0,5,7,0,4,2] [] [] t205097 = true := by
  dsimp only [t205097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209236_ok,t209237_ok,t209238_ok]
  decide +kernel
def t205096 : CertTree := (.conflictDup 1 3 8 10)
theorem t205096_ok : checkTreeNode 12 85 15 [1,8,10,3,0,11,5,7,14,4,2] [] [] t205096 = true := by
  decide +kernel
def t205095 : CertTree := (.branch false t209234 [(8,t209235)])
theorem t205095_ok : checkTreeNode 12 85 15 [1,8,10,3,14,11,5,7,0,4,2] [] [] t205095 = true := by
  dsimp only [t205095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209234_ok,t209235_ok]
  decide +kernel
def t205094 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t205094_ok : checkTreeNode 12 85 15 [1,8,10,3,0,11,5,7,0,4,2] [14] [] t205094 = true := by
  decide +kernel
def t205093 : CertTree := (.branch false t209231 [(5,t209232),(8,t209233)])
theorem t205093_ok : checkTreeNode 12 85 15 [1,8,10,3,11,0,5,7,0,4,2] [] [] t205093 = true := by
  dsimp only [t205093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209231_ok,t209232_ok,t209233_ok]
  decide +kernel
def t205092 : CertTree := (.conflictDup 3 6 8 11)
theorem t205092_ok : checkTreeNode 12 85 15 [1,8,0,3,10,7,5,11,14,4,2] [] [] t205092 = true := by
  decide +kernel
def t205091 : CertTree := (.conflictDup 0 3 5 8)
theorem t205091_ok : checkTreeNode 12 85 15 [1,8,14,3,10,7,5,11,0,4,2] [] [] t205091 = true := by
  decide +kernel
def t205090 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205090_ok : checkTreeNode 12 85 15 [1,8,0,3,10,7,5,11,0,4,2] [14] [] t205090 = true := by
  decide +kernel
def t205089 : CertTree := (.conflictDup 0 3 6 8)
theorem t205089_ok : checkTreeNode 12 85 15 [1,8,10,3,0,7,5,14,11,4,2] [] [] t205089 = true := by
  decide +kernel
def t205088 : CertTree := (.conflictDup 3 5 8 11)
theorem t205088_ok : checkTreeNode 12 85 15 [1,8,10,3,14,7,5,0,11,4,2] [] [] t205088 = true := by
  decide +kernel
def t205087 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205087_ok : checkTreeNode 12 85 15 [1,8,10,3,0,7,5,0,11,4,2] [14] [] t205087 = true := by
  decide +kernel
def t205086 : CertTree := (.conflictDup 1 3 8 10)
theorem t205086_ok : checkTreeNode 12 85 15 [1,8,10,3,0,7,5,11,14,4,2] [] [] t205086 = true := by
  decide +kernel
def t205085 : CertTree := (.conflictDup 1 4 4 6)
theorem t205085_ok : checkTreeNode 12 85 15 [1,8,10,3,14,7,5,11,0,4,2] [] [] t205085 = true := by
  decide +kernel
def t205084 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t205084_ok : checkTreeNode 12 85 15 [1,8,10,3,0,7,5,11,0,4,2] [14] [] t205084 = true := by
  decide +kernel
def t194217 : CertTree := (.advance 8 10 t205106)
theorem t194217_ok : checkTreeNode 12 85 14 [1,7,0,3,9,11,13,5,10,4,2] [] [] t194217 = true := by
  dsimp only [t194217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205106_ok]
  decide +kernel
def t194216 : CertTree := (.conflictDup 2 4 8 11)
theorem t194216_ok : checkTreeNode 12 85 14 [1,7,13,3,9,11,0,5,10,4,2] [] [] t194216 = true := by
  decide +kernel
def t194215 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194215_ok : checkTreeNode 12 85 14 [1,7,0,3,9,11,0,5,10,4,2] [13] [] t194215 = true := by
  decide +kernel
def t194214 : CertTree := (.branch false t205104 [(2,t205105)])
theorem t194214_ok : checkTreeNode 12 85 14 [1,7,0,3,9,11,10,5,13,4,2] [] [] t194214 = true := by
  dsimp only [t194214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205104_ok,t205105_ok]
  decide +kernel
def t194213 : CertTree := (.conflictDup 0 3 5 7)
theorem t194213_ok : checkTreeNode 12 85 14 [1,7,13,3,9,11,10,5,0,4,2] [] [] t194213 = true := by
  decide +kernel
def t194212 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194212_ok : checkTreeNode 12 85 14 [1,7,0,3,9,11,10,5,0,4,2] [13] [] t194212 = true := by
  decide +kernel
def t194211 : CertTree := (.conflictDup 0 3 8 11)
theorem t194211_ok : checkTreeNode 12 85 14 [1,7,11,3,9,0,10,5,13,4,2] [] [] t194211 = true := by
  decide +kernel
def t194210 : CertTree := (.conflictDup 2 5 5 7)
theorem t194210_ok : checkTreeNode 12 85 14 [1,7,11,3,9,13,10,5,0,4,2] [] [] t194210 = true := by
  decide +kernel
def t194209 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194209_ok : checkTreeNode 12 85 14 [1,7,11,3,9,0,10,5,0,4,2] [13] [] t194209 = true := by
  decide +kernel
def t194208 : CertTree := (.conflictDup 4 6 8 11)
theorem t194208_ok : checkTreeNode 12 85 14 [1,7,0,3,9,10,11,5,13,4,2] [] [] t194208 = true := by
  decide +kernel
def t194207 : CertTree := (.conflictDup 2 4 6 8)
theorem t194207_ok : checkTreeNode 12 85 14 [1,7,13,3,9,10,11,5,0,4,2] [] [] t194207 = true := by
  decide +kernel
def t194206 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194206_ok : checkTreeNode 12 85 14 [1,7,0,3,9,10,11,5,0,4,2] [13] [] t194206 = true := by
  decide +kernel
def t194205 : CertTree := (.conflictDup 1 4 8 11)
theorem t194205_ok : checkTreeNode 12 85 14 [1,7,9,3,0,11,10,5,13,4,2] [] [] t194205 = true := by
  decide +kernel
def t194204 : CertTree := (.conflictDup 1 3 3 5)
theorem t194204_ok : checkTreeNode 12 85 14 [1,7,9,3,13,11,10,5,0,4,2] [] [] t194204 = true := by
  decide +kernel
def t194203 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t194203_ok : checkTreeNode 12 85 14 [1,7,9,3,0,11,10,5,0,4,2] [13] [] t194203 = true := by
  decide +kernel
def t194202 : CertTree := (.conflictDup 1 3 8 10)
theorem t194202_ok : checkTreeNode 12 85 14 [1,9,8,3,0,0,5,7,13,4,2] [] [] t194202 = true := by
  decide +kernel
def t194201 : CertTree := (.conflictDup 0 3 5 7)
theorem t194201_ok : checkTreeNode 12 85 14 [1,9,8,3,0,13,5,7,0,4,2] [] [] t194201 = true := by
  decide +kernel
def t194200 : CertTree := (.branch false t205101 [(5,t205102),(8,t205103)])
theorem t194200_ok : checkTreeNode 12 85 14 [1,9,8,3,13,0,5,7,0,4,2] [] [] t194200 = true := by
  dsimp only [t194200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205101_ok,t205102_ok,t205103_ok]
  decide +kernel
def t194199 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t194199_ok : checkTreeNode 12 85 14 [1,9,8,3,0,0,5,7,0,4,2] [13] [] t194199 = true := by
  decide +kernel
def t194198 : CertTree := (.conflictDup 4 7 7 11)
theorem t194198_ok : checkTreeNode 12 85 14 [1,8,0,3,11,10,5,7,13,4,2] [] [] t194198 = true := by
  decide +kernel
def t194197 : CertTree := (.conflictDup 0 3 5 8)
theorem t194197_ok : checkTreeNode 12 85 14 [1,8,13,3,11,10,5,7,0,4,2] [] [] t194197 = true := by
  decide +kernel
def t194196 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194196_ok : checkTreeNode 12 85 14 [1,8,0,3,11,10,5,7,0,4,2] [13] [] t194196 = true := by
  decide +kernel
def t194195 : CertTree := (.branch false t205098 [(2,t205099),(8,t205100)])
theorem t194195_ok : checkTreeNode 12 85 14 [1,8,0,3,10,11,5,7,0,4,2] [] [] t194195 = true := by
  dsimp only [t194195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205098_ok,t205099_ok,t205100_ok]
  decide +kernel
def t194194 : CertTree := (.advance 2 4 t205097)
theorem t194194_ok : checkTreeNode 12 85 14 [1,8,11,3,10,0,5,7,0,4,2] [] [] t194194 = true := by
  dsimp only [t194194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205097_ok]
  decide +kernel
def t194193 : CertTree := (.branch false t205094 [(4,t205095),(8,t205096)])
theorem t194193_ok : checkTreeNode 12 85 14 [1,8,10,3,0,11,5,7,0,4,2] [] [] t194193 = true := by
  dsimp only [t194193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205094_ok,t205095_ok,t205096_ok]
  decide +kernel
def t194192 : CertTree := (.advance 3 5 t205093)
theorem t194192_ok : checkTreeNode 12 85 14 [1,8,10,3,11,0,5,7,0,4,2] [] [] t194192 = true := by
  dsimp only [t194192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205093_ok]
  decide +kernel
def t194191 : CertTree := (.dual 2 [(1,p 0x44841c20c6)] [])
theorem t194191_ok : checkTreeNode 12 85 14 [1,9,0,3,8,7,5,0,13,4,2] [] [] t194191 = true := by
  decide +kernel
def t194190 : CertTree := (.conflictDup 3 6 6 8)
theorem t194190_ok : checkTreeNode 12 85 14 [1,9,0,3,8,7,5,13,0,4,2] [] [] t194190 = true := by
  decide +kernel
def t194189 : CertTree := (.conflictDup 0 3 3 7)
theorem t194189_ok : checkTreeNode 12 85 14 [1,9,13,3,8,7,5,0,0,4,2] [] [] t194189 = true := by
  decide +kernel
def t194188 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t194188_ok : checkTreeNode 12 85 14 [1,9,0,3,8,7,5,0,0,4,2] [13] [] t194188 = true := by
  decide +kernel
def t194187 : CertTree := (.conflictDup 1 3 8 10)
theorem t194187_ok : checkTreeNode 12 85 14 [1,9,8,3,0,7,5,0,13,4,2] [] [] t194187 = true := by
  decide +kernel
def t194186 : CertTree := (.conflictDup 0 3 6 8)
theorem t194186_ok : checkTreeNode 12 85 14 [1,9,8,3,0,7,5,13,0,4,2] [] [] t194186 = true := by
  decide +kernel
def t194185 : CertTree := (.conflictDup 1 4 4 6)
theorem t194185_ok : checkTreeNode 12 85 14 [1,9,8,3,13,7,5,0,0,4,2] [] [] t194185 = true := by
  decide +kernel
def t194184 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t194184_ok : checkTreeNode 12 85 14 [1,9,8,3,0,7,5,0,0,4,2] [13] [] t194184 = true := by
  decide +kernel
def t194183 : CertTree := (.conflictDup 4 7 7 9)
theorem t194183_ok : checkTreeNode 12 85 14 [1,8,0,3,11,7,5,10,13,4,2] [] [] t194183 = true := by
  decide +kernel
def t194182 : CertTree := (.conflictDup 0 3 5 8)
theorem t194182_ok : checkTreeNode 12 85 14 [1,8,13,3,11,7,5,10,0,4,2] [] [] t194182 = true := by
  decide +kernel
def t194181 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194181_ok : checkTreeNode 12 85 14 [1,8,0,3,11,7,5,10,0,4,2] [13] [] t194181 = true := by
  decide +kernel
def t194180 : CertTree := (.branch false t205090 [(2,t205091),(8,t205092)])
theorem t194180_ok : checkTreeNode 12 85 14 [1,8,0,3,10,7,5,11,0,4,2] [] [] t194180 = true := by
  dsimp only [t194180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205090_ok,t205091_ok,t205092_ok]
  decide +kernel
def t194179 : CertTree := (.branch false t205087 [(4,t205088),(7,t205089)])
theorem t194179_ok : checkTreeNode 12 85 14 [1,8,10,3,0,7,5,0,11,4,2] [] [] t194179 = true := by
  dsimp only [t194179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205087_ok,t205088_ok,t205089_ok]
  decide +kernel
def t194178 : CertTree := (.branch false t205084 [(4,t205085),(8,t205086)])
theorem t194178_ok : checkTreeNode 12 85 14 [1,8,10,3,0,7,5,11,0,4,2] [] [] t194178 = true := by
  dsimp only [t194178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205084_ok,t205085_ok,t205086_ok]
  decide +kernel
def t172567 : CertTree := (.conflictDup 3 5 8 10)
theorem t172567_ok : checkTreeNode 12 85 13 [1,7,0,3,12,10,9,5,11,4,2] [] [] t172567 = true := by
  decide +kernel
def t172566 : CertTree := (.conflictDup 2 4 8 10)
theorem t172566_ok : checkTreeNode 12 85 13 [1,7,12,3,0,10,9,5,11,4,2] [] [] t172566 = true := by
  decide +kernel
def t172565 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172565_ok : checkTreeNode 12 85 13 [1,7,0,3,0,10,9,5,11,4,2] [12] [] t172565 = true := by
  decide +kernel
def t172564 : CertTree := (.conflictDup 4 6 7 11)
theorem t172564_ok : checkTreeNode 12 85 13 [1,7,0,3,10,12,9,5,11,4,2] [] [] t172564 = true := by
  decide +kernel
def t172563 : CertTree := (.conflictDup 2 4 8 10)
theorem t172563_ok : checkTreeNode 12 85 13 [1,7,12,3,10,0,9,5,11,4,2] [] [] t172563 = true := by
  decide +kernel
def t172562 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172562_ok : checkTreeNode 12 85 13 [1,7,0,3,10,0,9,5,11,4,2] [12] [] t172562 = true := by
  decide +kernel
def t172561 : CertTree := (.conflictDup 4 6 7 10)
theorem t172561_ok : checkTreeNode 12 85 13 [1,7,0,3,10,11,9,5,12,4,2] [] [] t172561 = true := by
  decide +kernel
def t172560 : CertTree := (.conflictDup 2 5 5 8)
theorem t172560_ok : checkTreeNode 12 85 13 [1,7,12,3,10,11,9,5,0,4,2] [] [] t172560 = true := by
  decide +kernel
def t172559 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172559_ok : checkTreeNode 12 85 13 [1,7,0,3,10,11,9,5,0,4,2] [12] [] t172559 = true := by
  decide +kernel
def t172558 : CertTree := (.conflictDup 3 6 7 11)
theorem t172558_ok : checkTreeNode 12 85 13 [1,7,0,3,11,9,10,5,12,4,2] [] [] t172558 = true := by
  decide +kernel
def t172557 : CertTree := (.conflictDup 2 4 6 8)
theorem t172557_ok : checkTreeNode 12 85 13 [1,7,12,3,11,9,10,5,0,4,2] [] [] t172557 = true := by
  decide +kernel
def t172556 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172556_ok : checkTreeNode 12 85 13 [1,7,0,3,11,9,10,5,0,4,2] [12] [] t172556 = true := by
  decide +kernel
def t172555 : CertTree := (.conflictDup 6 8 8 10)
theorem t172555_ok : checkTreeNode 12 85 13 [1,7,0,3,10,9,11,5,12,4,2] [] [] t172555 = true := by
  decide +kernel
def t172554 : CertTree := (.conflictDup 2 5 5 8)
theorem t172554_ok : checkTreeNode 12 85 13 [1,7,12,3,10,9,11,5,0,4,2] [] [] t172554 = true := by
  decide +kernel
def t172553 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172553_ok : checkTreeNode 12 85 13 [1,7,0,3,10,9,11,5,0,4,2] [12] [] t172553 = true := by
  decide +kernel
def t172552 : CertTree := (.branch false t194215 [(2,t194216),(6,t194217)])
theorem t172552_ok : checkTreeNode 12 85 13 [1,7,0,3,9,11,0,5,10,4,2] [] [] t172552 = true := by
  dsimp only [t172552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194215_ok,t194216_ok,t194217_ok]
  decide +kernel
def t172551 : CertTree := (.branch false t194212 [(2,t194213),(8,t194214)])
theorem t172551_ok : checkTreeNode 12 85 13 [1,7,0,3,9,11,10,5,0,4,2] [] [] t172551 = true := by
  dsimp only [t172551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194212_ok,t194213_ok,t194214_ok]
  decide +kernel
def t172550 : CertTree := (.branch false t194209 [(5,t194210),(8,t194211)])
theorem t172550_ok : checkTreeNode 12 85 13 [1,7,11,3,9,0,10,5,0,4,2] [] [] t172550 = true := by
  dsimp only [t172550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194209_ok,t194210_ok,t194211_ok]
  decide +kernel
def t172549 : CertTree := (.branch false t194206 [(2,t194207),(8,t194208)])
theorem t172549_ok : checkTreeNode 12 85 13 [1,7,0,3,9,10,11,5,0,4,2] [] [] t172549 = true := by
  dsimp only [t172549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194206_ok,t194207_ok,t194208_ok]
  decide +kernel
def t172548 : CertTree := (.branch false t194203 [(4,t194204),(8,t194205)])
theorem t172548_ok : checkTreeNode 12 85 13 [1,7,9,3,0,11,10,5,0,4,2] [] [] t172548 = true := by
  dsimp only [t172548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194203_ok,t194204_ok,t194205_ok]
  decide +kernel
def t172547 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t172547_ok : checkTreeNode 12 85 13 [1,8,0,3,0,10,5,12,7,4,2] [] [] t172547 = true := by
  decide +kernel
def t172546 : CertTree := (.conflictDup 3 5 5 7)
theorem t172546_ok : checkTreeNode 12 85 13 [1,8,0,3,12,10,5,0,7,4,2] [] [] t172546 = true := by
  decide +kernel
def t172545 : CertTree := (.conflictDup 2 4 5 7)
theorem t172545_ok : checkTreeNode 12 85 13 [1,8,12,3,0,10,5,0,7,4,2] [] [] t172545 = true := by
  decide +kernel
def t172544 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172544_ok : checkTreeNode 12 85 13 [1,8,0,3,0,10,5,0,7,4,2] [12] [] t172544 = true := by
  decide +kernel
def t172543 : CertTree := (.branch false t194199 [(4,t194200),(5,t194201),(8,t194202)])
theorem t172543_ok : checkTreeNode 12 85 13 [1,9,8,3,0,0,5,7,0,4,2] [] [] t172543 = true := by
  dsimp only [t172543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194199_ok,t194200_ok,t194201_ok,t194202_ok]
  decide +kernel
def t172542 : CertTree := (.branch false t194196 [(2,t194197),(8,t194198)])
theorem t172542_ok : checkTreeNode 12 85 13 [1,8,0,3,11,10,5,7,0,4,2] [] [] t172542 = true := by
  dsimp only [t172542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194196_ok,t194197_ok,t194198_ok]
  decide +kernel
def t172541 : CertTree := (.advance 3 5 t194195)
theorem t172541_ok : checkTreeNode 12 85 13 [1,8,0,3,10,11,5,7,0,4,2] [] [] t172541 = true := by
  dsimp only [t172541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194195_ok]
  decide +kernel
def t172540 : CertTree := (.advance 3 5 t194194)
theorem t172540_ok : checkTreeNode 12 85 13 [1,8,11,3,10,0,5,7,0,4,2] [] [] t172540 = true := by
  dsimp only [t172540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194194_ok]
  decide +kernel
def t172539 : CertTree := (.advance 2 4 t194193)
theorem t172539_ok : checkTreeNode 12 85 13 [1,8,10,3,0,11,5,7,0,4,2] [] [] t172539 = true := by
  dsimp only [t172539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194193_ok]
  decide +kernel
def t172538 : CertTree := (.advance 2 4 t194192)
theorem t172538_ok : checkTreeNode 12 85 13 [1,8,10,3,11,0,5,7,0,4,2] [] [] t172538 = true := by
  dsimp only [t172538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194192_ok]
  decide +kernel
def t172537 : CertTree := (.branch false t194188 [(2,t194189),(7,t194190),(8,t194191)])
theorem t172537_ok : checkTreeNode 12 85 13 [1,9,0,3,8,7,5,0,0,4,2] [] [] t172537 = true := by
  dsimp only [t172537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194188_ok,t194189_ok,t194190_ok,t194191_ok]
  decide +kernel
def t172536 : CertTree := (.branch false t194184 [(4,t194185),(7,t194186),(8,t194187)])
theorem t172536_ok : checkTreeNode 12 85 13 [1,9,8,3,0,7,5,0,0,4,2] [] [] t172536 = true := by
  dsimp only [t172536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194184_ok,t194185_ok,t194186_ok,t194187_ok]
  decide +kernel
def t172535 : CertTree := (.branch false t194181 [(2,t194182),(8,t194183)])
theorem t172535_ok : checkTreeNode 12 85 13 [1,8,0,3,11,7,5,10,0,4,2] [] [] t172535 = true := by
  dsimp only [t172535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194181_ok,t194182_ok,t194183_ok]
  decide +kernel
def t172534 : CertTree := (.advance 3 5 t194180)
theorem t172534_ok : checkTreeNode 12 85 13 [1,8,0,3,10,7,5,11,0,4,2] [] [] t172534 = true := by
  dsimp only [t172534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194180_ok]
  decide +kernel
def t172533 : CertTree := (.advance 2 4 t194179)
theorem t172533_ok : checkTreeNode 12 85 13 [1,8,10,3,0,7,5,0,11,4,2] [] [] t172533 = true := by
  dsimp only [t172533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194179_ok]
  decide +kernel
def t172532 : CertTree := (.advance 2 4 t194178)
theorem t172532_ok : checkTreeNode 12 85 13 [1,8,10,3,0,7,5,11,0,4,2] [] [] t172532 = true := by
  dsimp only [t172532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194178_ok]
  decide +kernel
def t138220 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t138220_ok : checkTreeNode 12 85 12 [1,7,0,3,0,10,11,5,9,4,2] [] [] t138220 = true := by
  decide +kernel
def t138219 : CertTree := (.conflictDup 3 5 7 9)
theorem t138219_ok : checkTreeNode 12 85 12 [1,7,0,3,11,10,0,5,9,4,2] [] [] t138219 = true := by
  decide +kernel
def t138218 : CertTree := (.conflictDup 1 3 7 10)
theorem t138218_ok : checkTreeNode 12 85 12 [1,7,11,3,0,10,0,5,9,4,2] [] [] t138218 = true := by
  decide +kernel
def t138217 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138217_ok : checkTreeNode 12 85 12 [1,7,0,3,0,10,0,5,9,4,2] [11] [] t138217 = true := by
  decide +kernel
def t138216 : CertTree := (.branch false t172565 [(2,t172566),(4,t172567)])
theorem t138216_ok : checkTreeNode 12 85 12 [1,7,0,3,0,10,9,5,11,4,2] [] [] t138216 = true := by
  dsimp only [t138216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172565_ok,t172566_ok,t172567_ok]
  decide +kernel
def t138215 : CertTree := (.conflictDup 3 5 6 8)
theorem t138215_ok : checkTreeNode 12 85 12 [1,7,0,3,11,10,9,5,0,4,2] [] [] t138215 = true := by
  decide +kernel
def t138214 : CertTree := (.conflictDup 2 4 6 8)
theorem t138214_ok : checkTreeNode 12 85 12 [1,7,11,3,0,10,9,5,0,4,2] [] [] t138214 = true := by
  decide +kernel
def t138213 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138213_ok : checkTreeNode 12 85 12 [1,7,0,3,0,10,9,5,0,4,2] [11] [] t138213 = true := by
  decide +kernel
def t138212 : CertTree := (.branch false t172562 [(2,t172563),(5,t172564)])
theorem t138212_ok : checkTreeNode 12 85 12 [1,7,0,3,10,0,9,5,11,4,2] [] [] t138212 = true := by
  dsimp only [t138212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172562_ok,t172563_ok,t172564_ok]
  decide +kernel
def t138211 : CertTree := (.branch false t172559 [(2,t172560),(8,t172561)])
theorem t138211_ok : checkTreeNode 12 85 12 [1,7,0,3,10,11,9,5,0,4,2] [] [] t138211 = true := by
  dsimp only [t138211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172559_ok,t172560_ok,t172561_ok]
  decide +kernel
def t138210 : CertTree := (.conflictDup 2 4 6 8)
theorem t138210_ok : checkTreeNode 12 85 12 [1,7,11,3,10,0,9,5,0,4,2] [] [] t138210 = true := by
  decide +kernel
def t138209 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138209_ok : checkTreeNode 12 85 12 [1,7,0,3,10,0,9,5,0,4,2] [11] [] t138209 = true := by
  decide +kernel
def t138208 : CertTree := (.conflictDup 1 3 8 11)
theorem t138208_ok : checkTreeNode 12 85 12 [1,7,10,3,0,0,9,5,11,4,2] [] [] t138208 = true := by
  decide +kernel
def t138207 : CertTree := (.conflictDup 1 4 5 7)
theorem t138207_ok : checkTreeNode 12 85 12 [1,7,10,3,0,11,9,5,0,4,2] [] [] t138207 = true := by
  decide +kernel
def t138206 : CertTree := (.conflictDup 3 5 6 8)
theorem t138206_ok : checkTreeNode 12 85 12 [1,7,10,3,11,0,9,5,0,4,2] [] [] t138206 = true := by
  decide +kernel
def t138205 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t138205_ok : checkTreeNode 12 85 12 [1,7,10,3,0,0,9,5,0,4,2] [11] [] t138205 = true := by
  decide +kernel
def t138204 : CertTree := (.conflictDup 6 8 8 11)
theorem t138204_ok : checkTreeNode 12 85 12 [1,7,0,3,0,9,11,5,10,4,2] [] [] t138204 = true := by
  decide +kernel
def t138203 : CertTree := (.conflictDup 3 5 8 10)
theorem t138203_ok : checkTreeNode 12 85 12 [1,7,0,3,11,9,0,5,10,4,2] [] [] t138203 = true := by
  decide +kernel
def t138202 : CertTree := (.conflictDup 2 4 8 10)
theorem t138202_ok : checkTreeNode 12 85 12 [1,7,11,3,0,9,0,5,10,4,2] [] [] t138202 = true := by
  decide +kernel
def t138201 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138201_ok : checkTreeNode 12 85 12 [1,7,0,3,0,9,0,5,10,4,2] [11] [] t138201 = true := by
  decide +kernel
def t138200 : CertTree := (.conflictDup 6 8 8 10)
theorem t138200_ok : checkTreeNode 12 85 12 [1,7,0,3,0,9,10,5,11,4,2] [] [] t138200 = true := by
  decide +kernel
def t138199 : CertTree := (.branch false t172556 [(2,t172557),(8,t172558)])
theorem t138199_ok : checkTreeNode 12 85 12 [1,7,0,3,11,9,10,5,0,4,2] [] [] t138199 = true := by
  dsimp only [t138199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172556_ok,t172557_ok,t172558_ok]
  decide +kernel
def t138198 : CertTree := (.conflictDup 0 3 5 7)
theorem t138198_ok : checkTreeNode 12 85 12 [1,7,11,3,0,9,10,5,0,4,2] [] [] t138198 = true := by
  decide +kernel
def t138197 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138197_ok : checkTreeNode 12 85 12 [1,7,0,3,0,9,10,5,0,4,2] [11] [] t138197 = true := by
  decide +kernel
def t138196 : CertTree := (.conflictDup 3 6 7 11)
theorem t138196_ok : checkTreeNode 12 85 12 [1,7,0,3,10,9,0,5,11,4,2] [] [] t138196 = true := by
  decide +kernel
def t138195 : CertTree := (.branch false t172553 [(2,t172554),(8,t172555)])
theorem t138195_ok : checkTreeNode 12 85 12 [1,7,0,3,10,9,11,5,0,4,2] [] [] t138195 = true := by
  dsimp only [t138195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172553_ok,t172554_ok,t172555_ok]
  decide +kernel
def t138194 : CertTree := (.conflictDup 0 3 4 6)
theorem t138194_ok : checkTreeNode 12 85 12 [1,7,11,3,10,9,0,5,0,4,2] [] [] t138194 = true := by
  decide +kernel
def t138193 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t138193_ok : checkTreeNode 12 85 12 [1,7,0,3,10,9,0,5,0,4,2] [11] [] t138193 = true := by
  decide +kernel
def t138192 : CertTree := (.conflictDup 1 3 8 11)
theorem t138192_ok : checkTreeNode 12 85 12 [1,7,10,3,0,9,0,5,11,4,2] [] [] t138192 = true := by
  decide +kernel
def t138191 : CertTree := (.conflictDup 1 4 5 7)
theorem t138191_ok : checkTreeNode 12 85 12 [1,7,10,3,0,9,11,5,0,4,2] [] [] t138191 = true := by
  decide +kernel
def t138190 : CertTree := (.conflictDup 1 4 4 6)
theorem t138190_ok : checkTreeNode 12 85 12 [1,7,10,3,11,9,0,5,0,4,2] [] [] t138190 = true := by
  decide +kernel
def t138189 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t138189_ok : checkTreeNode 12 85 12 [1,7,10,3,0,9,0,5,0,4,2] [11] [] t138189 = true := by
  decide +kernel
def t138188 : CertTree := (.conflictDup 6 8 8 11)
theorem t138188_ok : checkTreeNode 12 85 12 [1,7,0,3,9,0,11,5,10,4,2] [] [] t138188 = true := by
  decide +kernel
def t138187 : CertTree := (.advance 3 5 t172552)
theorem t138187_ok : checkTreeNode 12 85 12 [1,7,0,3,9,11,0,5,10,4,2] [] [] t138187 = true := by
  dsimp only [t138187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172552_ok]
  decide +kernel
def t138186 : CertTree := (.conflictDup 2 4 8 10)
theorem t138186_ok : checkTreeNode 12 85 12 [1,7,11,3,9,0,0,5,10,4,2] [] [] t138186 = true := by
  decide +kernel
def t138185 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138185_ok : checkTreeNode 12 85 12 [1,7,0,3,9,0,0,5,10,4,2] [11] [] t138185 = true := by
  decide +kernel
def t138184 : CertTree := (.conflictDup 6 8 8 10)
theorem t138184_ok : checkTreeNode 12 85 12 [1,7,0,3,9,0,10,5,11,4,2] [] [] t138184 = true := by
  decide +kernel
def t138183 : CertTree := (.advance 3 5 t172551)
theorem t138183_ok : checkTreeNode 12 85 12 [1,7,0,3,9,11,10,5,0,4,2] [] [] t138183 = true := by
  dsimp only [t138183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172551_ok]
  decide +kernel
def t138182 : CertTree := (.advance 3 5 t172550)
theorem t138182_ok : checkTreeNode 12 85 12 [1,7,11,3,9,0,10,5,0,4,2] [] [] t138182 = true := by
  dsimp only [t138182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172550_ok]
  decide +kernel
def t138181 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138181_ok : checkTreeNode 12 85 12 [1,7,0,3,9,0,10,5,0,4,2] [11] [] t138181 = true := by
  decide +kernel
def t138180 : CertTree := (.conflictDup 3 6 7 11)
theorem t138180_ok : checkTreeNode 12 85 12 [1,7,0,3,9,10,0,5,11,4,2] [] [] t138180 = true := by
  decide +kernel
def t138179 : CertTree := (.advance 3 5 t172549)
theorem t138179_ok : checkTreeNode 12 85 12 [1,7,0,3,9,10,11,5,0,4,2] [] [] t138179 = true := by
  dsimp only [t138179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172549_ok]
  decide +kernel
def t138178 : CertTree := (.conflictDup 0 3 4 6)
theorem t138178_ok : checkTreeNode 12 85 12 [1,7,11,3,9,10,0,5,0,4,2] [] [] t138178 = true := by
  decide +kernel
def t138177 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t138177_ok : checkTreeNode 12 85 12 [1,7,0,3,9,10,0,5,0,4,2] [11] [] t138177 = true := by
  decide +kernel
def t138176 : CertTree := (.conflictDup 0 3 8 11)
theorem t138176_ok : checkTreeNode 12 85 12 [1,7,9,3,0,0,10,5,11,4,2] [] [] t138176 = true := by
  decide +kernel
def t138175 : CertTree := (.advance 2 4 t172548)
theorem t138175_ok : checkTreeNode 12 85 12 [1,7,9,3,0,11,10,5,0,4,2] [] [] t138175 = true := by
  dsimp only [t138175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172548_ok]
  decide +kernel
def t138174 : CertTree := (.dual 10002 [(1667,p 0x2e5a504463143188),(1666,p 0x318c)] [])
theorem t138174_ok : checkTreeNode 12 85 12 [1,7,9,3,11,0,10,5,0,4,2] [] [] t138174 = true := by
  decide +kernel
def t138173 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t138173_ok : checkTreeNode 12 85 12 [1,7,9,3,0,0,10,5,0,4,2] [11] [] t138173 = true := by
  decide +kernel
def t138172 : CertTree := (.conflictDup 0 3 8 11)
theorem t138172_ok : checkTreeNode 12 85 12 [1,7,9,3,0,10,0,5,11,4,2] [] [] t138172 = true := by
  decide +kernel
def t138171 : CertTree := (.conflictDup 1 3 6 8)
theorem t138171_ok : checkTreeNode 12 85 12 [1,7,9,3,0,10,11,5,0,4,2] [] [] t138171 = true := by
  decide +kernel
def t138170 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t138170_ok : checkTreeNode 12 85 12 [1,7,9,3,11,10,0,5,0,4,2] [] [] t138170 = true := by
  decide +kernel
def t138169 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t138169_ok : checkTreeNode 12 85 12 [1,7,9,3,0,10,0,5,0,4,2] [11] [] t138169 = true := by
  decide +kernel
def t138168 : CertTree := (.branch false t172544 [(2,t172545),(4,t172546),(7,t172547)])
theorem t138168_ok : checkTreeNode 12 85 12 [1,8,0,3,0,10,5,0,7,4,2] [] [] t138168 = true := by
  dsimp only [t138168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172544_ok,t172545_ok,t172546_ok,t172547_ok]
  decide +kernel
def t138167 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t138167_ok : checkTreeNode 12 85 12 [1,9,0,3,0,8,5,7,11,4,2] [] [] t138167 = true := by
  decide +kernel
def t138166 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c3c518828c2)] [])
theorem t138166_ok : checkTreeNode 12 85 12 [1,9,0,3,11,8,5,7,0,4,2] [] [] t138166 = true := by
  decide +kernel
def t138165 : CertTree := (.conflictDup 1 3 5 8)
theorem t138165_ok : checkTreeNode 12 85 12 [1,9,11,3,0,8,5,7,0,4,2] [] [] t138165 = true := by
  decide +kernel
def t138164 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138164_ok : checkTreeNode 12 85 12 [1,9,0,3,0,8,5,7,0,4,2] [11] [] t138164 = true := by
  decide +kernel
def t138163 : CertTree := (.advance 6 8 t172543)
theorem t138163_ok : checkTreeNode 12 85 12 [1,9,8,3,0,0,5,7,0,4,2] [] [] t138163 = true := by
  dsimp only [t138163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172543_ok]
  decide +kernel
def t138162 : CertTree := (.conflictDup 5 7 8 10)
theorem t138162_ok : checkTreeNode 12 85 12 [1,8,0,3,0,10,5,7,11,4,2] [] [] t138162 = true := by
  decide +kernel
def t138161 : CertTree := (.advance 6 8 t172542)
theorem t138161_ok : checkTreeNode 12 85 12 [1,8,0,3,11,10,5,7,0,4,2] [] [] t138161 = true := by
  dsimp only [t138161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172542_ok]
  decide +kernel
def t138160 : CertTree := (.conflictDup 1 4 5 8)
theorem t138160_ok : checkTreeNode 12 85 12 [1,8,11,3,0,10,5,7,0,4,2] [] [] t138160 = true := by
  decide +kernel
def t138159 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138159_ok : checkTreeNode 12 85 12 [1,8,0,3,0,10,5,7,0,4,2] [11] [] t138159 = true := by
  decide +kernel
def t138158 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t138158_ok : checkTreeNode 12 85 12 [1,8,0,3,10,0,5,7,11,4,2] [] [] t138158 = true := by
  decide +kernel
def t138157 : CertTree := (.advance 6 8 t172541)
theorem t138157_ok : checkTreeNode 12 85 12 [1,8,0,3,10,11,5,7,0,4,2] [] [] t138157 = true := by
  dsimp only [t138157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172541_ok]
  decide +kernel
def t138156 : CertTree := (.advance 6 8 t172540)
theorem t138156_ok : checkTreeNode 12 85 12 [1,8,11,3,10,0,5,7,0,4,2] [] [] t138156 = true := by
  dsimp only [t138156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172540_ok]
  decide +kernel
def t138155 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138155_ok : checkTreeNode 12 85 12 [1,8,0,3,10,0,5,7,0,4,2] [11] [] t138155 = true := by
  decide +kernel
def t138154 : CertTree := (.conflictDup 0 4 7 10)
theorem t138154_ok : checkTreeNode 12 85 12 [1,8,10,3,0,0,5,7,11,4,2] [] [] t138154 = true := by
  decide +kernel
def t138153 : CertTree := (.advance 6 8 t172539)
theorem t138153_ok : checkTreeNode 12 85 12 [1,8,10,3,0,11,5,7,0,4,2] [] [] t138153 = true := by
  dsimp only [t138153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172539_ok]
  decide +kernel
def t138152 : CertTree := (.advance 6 8 t172538)
theorem t138152_ok : checkTreeNode 12 85 12 [1,8,10,3,11,0,5,7,0,4,2] [] [] t138152 = true := by
  dsimp only [t138152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172538_ok]
  decide +kernel
def t138151 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t138151_ok : checkTreeNode 12 85 12 [1,8,10,3,0,0,5,7,0,4,2] [11] [] t138151 = true := by
  decide +kernel
def t138150 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t138150_ok : checkTreeNode 12 85 12 [1,9,0,3,0,7,5,8,11,4,2] [] [] t138150 = true := by
  decide +kernel
def t138149 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c3c518828c2)] [])
theorem t138149_ok : checkTreeNode 12 85 12 [1,9,0,3,11,7,5,8,0,4,2] [] [] t138149 = true := by
  decide +kernel
def t138148 : CertTree := (.conflictDup 1 3 5 8)
theorem t138148_ok : checkTreeNode 12 85 12 [1,9,11,3,0,7,5,8,0,4,2] [] [] t138148 = true := by
  decide +kernel
def t138147 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138147_ok : checkTreeNode 12 85 12 [1,9,0,3,0,7,5,8,0,4,2] [11] [] t138147 = true := by
  decide +kernel
def t138146 : CertTree := (.advance 5 7 t172537)
theorem t138146_ok : checkTreeNode 12 85 12 [1,9,0,3,8,7,5,0,0,4,2] [] [] t138146 = true := by
  dsimp only [t138146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172537_ok]
  decide +kernel
def t138145 : CertTree := (.advance 5 7 t172536)
theorem t138145_ok : checkTreeNode 12 85 12 [1,9,8,3,0,7,5,0,0,4,2] [] [] t138145 = true := by
  dsimp only [t138145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172536_ok]
  decide +kernel
def t138144 : CertTree := (.conflictDup 6 8 8 11)
theorem t138144_ok : checkTreeNode 12 85 12 [1,8,0,3,0,7,5,11,10,4,2] [] [] t138144 = true := by
  decide +kernel
def t138143 : CertTree := (.conflictDup 3 5 8 10)
theorem t138143_ok : checkTreeNode 12 85 12 [1,8,0,3,11,7,5,0,10,4,2] [] [] t138143 = true := by
  decide +kernel
def t138142 : CertTree := (.conflictDup 2 4 8 10)
theorem t138142_ok : checkTreeNode 12 85 12 [1,8,11,3,0,7,5,0,10,4,2] [] [] t138142 = true := by
  decide +kernel
def t138141 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t138141_ok : checkTreeNode 12 85 12 [1,8,0,3,0,7,5,0,10,4,2] [11] [] t138141 = true := by
  decide +kernel
def t138140 : CertTree := (.conflictDup 6 8 8 10)
theorem t138140_ok : checkTreeNode 12 85 12 [1,8,0,3,0,7,5,10,11,4,2] [] [] t138140 = true := by
  decide +kernel
def t138139 : CertTree := (.advance 5 7 t172535)
theorem t138139_ok : checkTreeNode 12 85 12 [1,8,0,3,11,7,5,10,0,4,2] [] [] t138139 = true := by
  dsimp only [t138139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172535_ok]
  decide +kernel
def t138138 : CertTree := (.conflictDup 1 4 5 8)
theorem t138138_ok : checkTreeNode 12 85 12 [1,8,11,3,0,7,5,10,0,4,2] [] [] t138138 = true := by
  decide +kernel
def t138137 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138137_ok : checkTreeNode 12 85 12 [1,8,0,3,0,7,5,10,0,4,2] [11] [] t138137 = true := by
  decide +kernel
def t138136 : CertTree := (.conflictDup 4 6 8 11)
theorem t138136_ok : checkTreeNode 12 85 12 [1,8,0,3,10,7,5,0,11,4,2] [] [] t138136 = true := by
  decide +kernel
def t138135 : CertTree := (.advance 5 7 t172534)
theorem t138135_ok : checkTreeNode 12 85 12 [1,8,0,3,10,7,5,11,0,4,2] [] [] t138135 = true := by
  dsimp only [t138135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172534_ok]
  decide +kernel
def t138134 : CertTree := (.conflictDup 1 4 4 7)
theorem t138134_ok : checkTreeNode 12 85 12 [1,8,11,3,10,7,5,0,0,4,2] [] [] t138134 = true := by
  decide +kernel
def t138133 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t138133_ok : checkTreeNode 12 85 12 [1,8,0,3,10,7,5,0,0,4,2] [11] [] t138133 = true := by
  decide +kernel
def t138132 : CertTree := (.advance 5 7 t172533)
theorem t138132_ok : checkTreeNode 12 85 12 [1,8,10,3,0,7,5,0,11,4,2] [] [] t138132 = true := by
  dsimp only [t138132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172533_ok]
  decide +kernel
def t138131 : CertTree := (.advance 5 7 t172532)
theorem t138131_ok : checkTreeNode 12 85 12 [1,8,10,3,0,7,5,11,0,4,2] [] [] t138131 = true := by
  dsimp only [t138131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172532_ok]
  decide +kernel
def t138130 : CertTree := (.conflictDup 1 3 4 6)
theorem t138130_ok : checkTreeNode 12 85 12 [1,8,10,3,11,7,5,0,0,4,2] [] [] t138130 = true := by
  decide +kernel
def t138129 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t138129_ok : checkTreeNode 12 85 12 [1,8,10,3,0,7,5,0,0,4,2] [11] [] t138129 = true := by
  decide +kernel
def t99598 : CertTree := (.conflictDup 6 8 8 11)
theorem t99598_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,10,5,9,4,2] [] [] t99598 = true := by
  decide +kernel
def t99597 : CertTree := (.branch false t138217 [(2,t138218),(4,t138219),(6,t138220)])
theorem t99597_ok : checkTreeNode 12 85 11 [1,7,0,3,0,10,0,5,9,4,2] [] [] t99597 = true := by
  dsimp only [t99597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138217_ok,t138218_ok,t138219_ok,t138220_ok]
  decide +kernel
def t99596 : CertTree := (.conflictDup 3 5 8 10)
theorem t99596_ok : checkTreeNode 12 85 11 [1,7,0,3,10,0,0,5,9,4,2] [] [] t99596 = true := by
  decide +kernel
def t99595 : CertTree := (.conflictDup 2 4 8 10)
theorem t99595_ok : checkTreeNode 12 85 11 [1,7,10,3,0,0,0,5,9,4,2] [] [] t99595 = true := by
  decide +kernel
def t99594 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t99594_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,0,5,9,4,2] [10] [] t99594 = true := by
  decide +kernel
def t99593 : CertTree := (.conflictDup 6 8 8 10)
theorem t99593_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,9,5,10,4,2] [] [] t99593 = true := by
  decide +kernel
def t99592 : CertTree := (.branch false t138213 [(2,t138214),(4,t138215),(8,t138216)])
theorem t99592_ok : checkTreeNode 12 85 11 [1,7,0,3,0,10,9,5,0,4,2] [] [] t99592 = true := by
  dsimp only [t99592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138213_ok,t138214_ok,t138215_ok,t138216_ok]
  decide +kernel
def t99591 : CertTree := (.branch false t138209 [(2,t138210),(5,t138211),(8,t138212)])
theorem t99591_ok : checkTreeNode 12 85 11 [1,7,0,3,10,0,9,5,0,4,2] [] [] t99591 = true := by
  dsimp only [t99591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138209_ok,t138210_ok,t138211_ok,t138212_ok]
  decide +kernel
def t99590 : CertTree := (.branch false t138205 [(4,t138206),(5,t138207),(8,t138208)])
theorem t99590_ok : checkTreeNode 12 85 11 [1,7,10,3,0,0,9,5,0,4,2] [] [] t99590 = true := by
  dsimp only [t99590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138205_ok,t138206_ok,t138207_ok,t138208_ok]
  decide +kernel
def t99589 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t99589_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,9,5,0,4,2] [10] [] t99589 = true := by
  decide +kernel
def t99588 : CertTree := (.branch false t138201 [(2,t138202),(4,t138203),(6,t138204)])
theorem t99588_ok : checkTreeNode 12 85 11 [1,7,0,3,0,9,0,5,10,4,2] [] [] t99588 = true := by
  dsimp only [t99588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138201_ok,t138202_ok,t138203_ok,t138204_ok]
  decide +kernel
def t99587 : CertTree := (.branch false t138197 [(2,t138198),(4,t138199),(8,t138200)])
theorem t99587_ok : checkTreeNode 12 85 11 [1,7,0,3,0,9,10,5,0,4,2] [] [] t99587 = true := by
  dsimp only [t99587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138197_ok,t138198_ok,t138199_ok,t138200_ok]
  decide +kernel
def t99586 : CertTree := (.branch false t138193 [(2,t138194),(6,t138195),(8,t138196)])
theorem t99586_ok : checkTreeNode 12 85 11 [1,7,0,3,10,9,0,5,0,4,2] [] [] t99586 = true := by
  dsimp only [t99586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138193_ok,t138194_ok,t138195_ok,t138196_ok]
  decide +kernel
def t99585 : CertTree := (.branch false t138189 [(4,t138190),(6,t138191),(8,t138192)])
theorem t99585_ok : checkTreeNode 12 85 11 [1,7,10,3,0,9,0,5,0,4,2] [] [] t99585 = true := by
  dsimp only [t99585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138189_ok,t138190_ok,t138191_ok,t138192_ok]
  decide +kernel
def t99584 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99584_ok : checkTreeNode 12 85 11 [1,7,0,3,0,9,0,5,0,4,2] [10] [] t99584 = true := by
  decide +kernel
def t99583 : CertTree := (.branch false t138185 [(2,t138186),(5,t138187),(6,t138188)])
theorem t99583_ok : checkTreeNode 12 85 11 [1,7,0,3,9,0,0,5,10,4,2] [] [] t99583 = true := by
  dsimp only [t99583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138185_ok,t138186_ok,t138187_ok,t138188_ok]
  decide +kernel
def t99582 : CertTree := (.branch false t138181 [(2,t138182),(5,t138183),(8,t138184)])
theorem t99582_ok : checkTreeNode 12 85 11 [1,7,0,3,9,0,10,5,0,4,2] [] [] t99582 = true := by
  dsimp only [t99582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138181_ok,t138182_ok,t138183_ok,t138184_ok]
  decide +kernel
def t99581 : CertTree := (.branch false t138177 [(2,t138178),(6,t138179),(8,t138180)])
theorem t99581_ok : checkTreeNode 12 85 11 [1,7,0,3,9,10,0,5,0,4,2] [] [] t99581 = true := by
  dsimp only [t99581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138177_ok,t138178_ok,t138179_ok,t138180_ok]
  decide +kernel
def t99580 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t99580_ok : checkTreeNode 12 85 11 [1,7,10,3,9,0,0,5,0,4,2] [] [] t99580 = true := by
  decide +kernel
def t99579 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t99579_ok : checkTreeNode 12 85 11 [1,7,0,3,9,0,0,5,0,4,2] [10] [] t99579 = true := by
  decide +kernel
def t99578 : CertTree := (.conflictDup 1 3 8 11)
theorem t99578_ok : checkTreeNode 12 85 11 [1,7,9,3,0,0,0,5,10,4,2] [] [] t99578 = true := by
  decide +kernel
def t99577 : CertTree := (.branch false t138173 [(4,t138174),(5,t138175),(8,t138176)])
theorem t99577_ok : checkTreeNode 12 85 11 [1,7,9,3,0,0,10,5,0,4,2] [] [] t99577 = true := by
  dsimp only [t99577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138173_ok,t138174_ok,t138175_ok,t138176_ok]
  decide +kernel
def t99576 : CertTree := (.branch false t138169 [(4,t138170),(6,t138171),(8,t138172)])
theorem t99576_ok : checkTreeNode 12 85 11 [1,7,9,3,0,10,0,5,0,4,2] [] [] t99576 = true := by
  dsimp only [t99576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138169_ok,t138170_ok,t138171_ok,t138172_ok]
  decide +kernel
def t99575 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t99575_ok : checkTreeNode 12 85 11 [1,7,9,3,10,0,0,5,0,4,2] [] [] t99575 = true := by
  decide +kernel
def t99574 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t99574_ok : checkTreeNode 12 85 11 [1,7,9,3,0,0,0,5,0,4,2] [10] [] t99574 = true := by
  decide +kernel
def t99573 : CertTree := (.dual 10003 [(357,p 0x9a239482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x6962948)] [])
theorem t99573_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,5,10,7,4,2] [] [] t99573 = true := by
  decide +kernel
def t99572 : CertTree := (.advance 8 10 t138168)
theorem t99572_ok : checkTreeNode 12 85 11 [1,8,0,3,0,10,5,0,7,4,2] [] [] t99572 = true := by
  dsimp only [t99572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138168_ok]
  decide +kernel
def t99571 : CertTree := (.conflictDup 3 5 8 11)
theorem t99571_ok : checkTreeNode 12 85 11 [1,8,0,3,10,0,5,0,7,4,2] [] [] t99571 = true := by
  decide +kernel
def t99570 : CertTree := (.conflictDup 2 4 8 11)
theorem t99570_ok : checkTreeNode 12 85 11 [1,8,10,3,0,0,5,0,7,4,2] [] [] t99570 = true := by
  decide +kernel
def t99569 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t99569_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,5,0,7,4,2] [10] [] t99569 = true := by
  decide +kernel
def t99568 : CertTree := (.branch false t138164 [(2,t138165),(4,t138166),(8,t138167)])
theorem t99568_ok : checkTreeNode 12 85 11 [1,9,0,3,0,8,5,7,0,4,2] [] [] t99568 = true := by
  dsimp only [t99568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138164_ok,t138165_ok,t138166_ok,t138167_ok]
  decide +kernel
def t99567 : CertTree := (.conflictDup 5 7 8 10)
theorem t99567_ok : checkTreeNode 12 85 11 [1,0,8,3,0,9,5,7,10,4,2] [] [] t99567 = true := by
  decide +kernel
def t99566 : CertTree := (.conflictDup 2 5 5 8)
theorem t99566_ok : checkTreeNode 12 85 11 [1,0,8,3,10,9,5,7,0,4,2] [] [] t99566 = true := by
  decide +kernel
def t99565 : CertTree := (.conflictDup 1 4 5 8)
theorem t99565_ok : checkTreeNode 12 85 11 [1,10,8,3,0,9,5,7,0,4,2] [] [] t99565 = true := by
  decide +kernel
def t99564 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t99564_ok : checkTreeNode 12 85 11 [1,0,8,3,0,9,5,7,0,4,2] [10] [] t99564 = true := by
  decide +kernel
def t99563 : CertTree := (.advance 2 4 t138163)
theorem t99563_ok : checkTreeNode 12 85 11 [1,9,8,3,0,0,5,7,0,4,2] [] [] t99563 = true := by
  dsimp only [t99563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138163_ok]
  decide +kernel
def t99562 : CertTree := (.dual 10003 [(357,p 0x9a239482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x6962948)] [])
theorem t99562_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,5,7,10,4,2] [] [] t99562 = true := by
  decide +kernel
def t99561 : CertTree := (.branch false t138159 [(2,t138160),(4,t138161),(8,t138162)])
theorem t99561_ok : checkTreeNode 12 85 11 [1,8,0,3,0,10,5,7,0,4,2] [] [] t99561 = true := by
  dsimp only [t99561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138159_ok,t138160_ok,t138161_ok,t138162_ok]
  decide +kernel
def t99560 : CertTree := (.branch false t138155 [(2,t138156),(5,t138157),(8,t138158)])
theorem t99560_ok : checkTreeNode 12 85 11 [1,8,0,3,10,0,5,7,0,4,2] [] [] t99560 = true := by
  dsimp only [t99560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138155_ok,t138156_ok,t138157_ok,t138158_ok]
  decide +kernel
def t99559 : CertTree := (.branch false t138151 [(4,t138152),(5,t138153),(8,t138154)])
theorem t99559_ok : checkTreeNode 12 85 11 [1,8,10,3,0,0,5,7,0,4,2] [] [] t99559 = true := by
  dsimp only [t99559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138151_ok,t138152_ok,t138153_ok,t138154_ok]
  decide +kernel
def t99558 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t99558_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,5,7,0,4,2] [10] [] t99558 = true := by
  decide +kernel
def t99557 : CertTree := (.branch false t138147 [(2,t138148),(4,t138149),(8,t138150)])
theorem t99557_ok : checkTreeNode 12 85 11 [1,9,0,3,0,7,5,8,0,4,2] [] [] t99557 = true := by
  dsimp only [t99557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138147_ok,t138148_ok,t138149_ok,t138150_ok]
  decide +kernel
def t99556 : CertTree := (.advance 3 5 t138146)
theorem t99556_ok : checkTreeNode 12 85 11 [1,9,0,3,8,7,5,0,0,4,2] [] [] t99556 = true := by
  dsimp only [t99556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138146_ok]
  decide +kernel
def t99555 : CertTree := (.conflictDup 6 8 8 11)
theorem t99555_ok : checkTreeNode 12 85 11 [1,0,8,3,0,7,5,10,9,4,2] [] [] t99555 = true := by
  decide +kernel
def t99554 : CertTree := (.conflictDup 3 5 8 10)
theorem t99554_ok : checkTreeNode 12 85 11 [1,0,8,3,10,7,5,0,9,4,2] [] [] t99554 = true := by
  decide +kernel
def t99553 : CertTree := (.conflictDup 0 2 2 4)
theorem t99553_ok : checkTreeNode 12 85 11 [1,10,8,3,0,7,5,0,9,4,2] [] [] t99553 = true := by
  decide +kernel
def t99552 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t99552_ok : checkTreeNode 12 85 11 [1,0,8,3,0,7,5,0,9,4,2] [10] [] t99552 = true := by
  decide +kernel
def t99551 : CertTree := (.conflictDup 6 8 8 10)
theorem t99551_ok : checkTreeNode 12 85 11 [1,0,8,3,0,7,5,9,10,4,2] [] [] t99551 = true := by
  decide +kernel
def t99550 : CertTree := (.conflictDup 2 5 5 8)
theorem t99550_ok : checkTreeNode 12 85 11 [1,0,8,3,10,7,5,9,0,4,2] [] [] t99550 = true := by
  decide +kernel
def t99549 : CertTree := (.conflictDup 1 4 5 8)
theorem t99549_ok : checkTreeNode 12 85 11 [1,10,8,3,0,7,5,9,0,4,2] [] [] t99549 = true := by
  decide +kernel
def t99548 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t99548_ok : checkTreeNode 12 85 11 [1,0,8,3,0,7,5,9,0,4,2] [10] [] t99548 = true := by
  decide +kernel
def t99547 : CertTree := (.advance 2 4 t138145)
theorem t99547_ok : checkTreeNode 12 85 11 [1,9,8,3,0,7,5,0,0,4,2] [] [] t99547 = true := by
  dsimp only [t99547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138145_ok]
  decide +kernel
def t99546 : CertTree := (.branch false t138141 [(2,t138142),(4,t138143),(7,t138144)])
theorem t99546_ok : checkTreeNode 12 85 11 [1,8,0,3,0,7,5,0,10,4,2] [] [] t99546 = true := by
  dsimp only [t99546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138141_ok,t138142_ok,t138143_ok,t138144_ok]
  decide +kernel
def t99545 : CertTree := (.branch false t138137 [(2,t138138),(4,t138139),(8,t138140)])
theorem t99545_ok : checkTreeNode 12 85 11 [1,8,0,3,0,7,5,10,0,4,2] [] [] t99545 = true := by
  dsimp only [t99545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138137_ok,t138138_ok,t138139_ok,t138140_ok]
  decide +kernel
def t99544 : CertTree := (.branch false t138133 [(2,t138134),(7,t138135),(8,t138136)])
theorem t99544_ok : checkTreeNode 12 85 11 [1,8,0,3,10,7,5,0,0,4,2] [] [] t99544 = true := by
  dsimp only [t99544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138133_ok,t138134_ok,t138135_ok,t138136_ok]
  decide +kernel
def t99543 : CertTree := (.branch false t138129 [(4,t138130),(7,t138131),(8,t138132)])
theorem t99543_ok : checkTreeNode 12 85 11 [1,8,10,3,0,7,5,0,0,4,2] [] [] t99543 = true := by
  dsimp only [t99543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138129_ok,t138130_ok,t138131_ok,t138132_ok]
  decide +kernel
def t99542 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t99542_ok : checkTreeNode 12 85 11 [1,8,0,3,0,7,5,0,0,4,2] [10] [] t99542 = true := by
  decide +kernel
def t61668 : CertTree := (.branch false t99594 [(2,t99595),(4,t99596),(5,t99597),(6,t99598)])
theorem t61668_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,0,5,9,4,2] [] [] t61668 = true := by
  dsimp only [t61668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99594_ok,t99595_ok,t99596_ok,t99597_ok,t99598_ok]
  decide +kernel
def t61667 : CertTree := (.branch false t99589 [(2,t99590),(4,t99591),(5,t99592),(8,t99593)])
theorem t61667_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,9,5,0,4,2] [] [] t61667 = true := by
  dsimp only [t61667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99589_ok,t99590_ok,t99591_ok,t99592_ok,t99593_ok]
  decide +kernel
def t61666 : CertTree := (.branch false t99584 [(2,t99585),(4,t99586),(6,t99587),(8,t99588)])
theorem t61666_ok : checkTreeNode 12 85 10 [1,7,0,3,0,9,0,5,0,4,2] [] [] t61666 = true := by
  dsimp only [t61666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99584_ok,t99585_ok,t99586_ok,t99587_ok,t99588_ok]
  decide +kernel
def t61665 : CertTree := (.branch false t99579 [(2,t99580),(5,t99581),(6,t99582),(8,t99583)])
theorem t61665_ok : checkTreeNode 12 85 10 [1,7,0,3,9,0,0,5,0,4,2] [] [] t61665 = true := by
  dsimp only [t61665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99579_ok,t99580_ok,t99581_ok,t99582_ok,t99583_ok]
  decide +kernel
def t61664 : CertTree := (.branch false t99574 [(4,t99575),(5,t99576),(6,t99577),(8,t99578)])
theorem t61664_ok : checkTreeNode 12 85 10 [1,7,9,3,0,0,0,5,0,4,2] [] [] t61664 = true := by
  dsimp only [t61664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99574_ok,t99575_ok,t99576_ok,t99577_ok,t99578_ok]
  decide +kernel
def t61663 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t61663_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,0,5,0,4,2] [9] [] t61663 = true := by
  decide +kernel
def t61662 : CertTree := (.branch false t99569 [(2,t99570),(4,t99571),(5,t99572),(7,t99573)])
theorem t61662_ok : checkTreeNode 12 85 10 [1,8,0,3,0,0,5,0,7,4,2] [] [] t61662 = true := by
  dsimp only [t61662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99569_ok,t99570_ok,t99571_ok,t99572_ok,t99573_ok]
  decide +kernel
def t61661 : CertTree := (.conflictDup 5 7 8 10)
theorem t61661_ok : checkTreeNode 12 85 10 [1,0,0,3,0,8,5,7,9,4,2] [] [] t61661 = true := by
  decide +kernel
def t61660 : CertTree := (.conflictDup 3 5 6 8)
theorem t61660_ok : checkTreeNode 12 85 10 [1,0,0,3,9,8,5,7,0,4,2] [] [] t61660 = true := by
  decide +kernel
def t61659 : CertTree := (.conflictDup 2 4 6 8)
theorem t61659_ok : checkTreeNode 12 85 10 [1,0,9,3,0,8,5,7,0,4,2] [] [] t61659 = true := by
  decide +kernel
def t61658 : CertTree := (.advance 0 2 t99568)
theorem t61658_ok : checkTreeNode 12 85 10 [1,9,0,3,0,8,5,7,0,4,2] [] [] t61658 = true := by
  dsimp only [t61658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99568_ok]
  decide +kernel
def t61657 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t61657_ok : checkTreeNode 12 85 10 [1,0,0,3,0,8,5,7,0,4,2] [9] [] t61657 = true := by
  decide +kernel
def t61656 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t61656_ok : checkTreeNode 12 85 10 [1,0,8,3,0,0,5,7,9,4,2] [] [] t61656 = true := by
  decide +kernel
def t61655 : CertTree := (.branch false t99564 [(1,t99565),(4,t99566),(8,t99567)])
theorem t61655_ok : checkTreeNode 12 85 10 [1,0,8,3,0,9,5,7,0,4,2] [] [] t61655 = true := by
  dsimp only [t61655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99564_ok,t99565_ok,t99566_ok,t99567_ok]
  decide +kernel
def t61654 : CertTree := (.conflictDup 3 5 6 8)
theorem t61654_ok : checkTreeNode 12 85 10 [1,0,8,3,9,0,5,7,0,4,2] [] [] t61654 = true := by
  decide +kernel
def t61653 : CertTree := (.advance 0 2 t99563)
theorem t61653_ok : checkTreeNode 12 85 10 [1,9,8,3,0,0,5,7,0,4,2] [] [] t61653 = true := by
  dsimp only [t61653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99563_ok]
  decide +kernel
def t61652 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t61652_ok : checkTreeNode 12 85 10 [1,0,8,3,0,0,5,7,0,4,2] [9] [] t61652 = true := by
  decide +kernel
def t61651 : CertTree := (.branch false t99558 [(2,t99559),(4,t99560),(5,t99561),(8,t99562)])
theorem t61651_ok : checkTreeNode 12 85 10 [1,8,0,3,0,0,5,7,0,4,2] [] [] t61651 = true := by
  dsimp only [t61651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99558_ok,t99559_ok,t99560_ok,t99561_ok,t99562_ok]
  decide +kernel
def t61650 : CertTree := (.conflictDup 6 8 8 10)
theorem t61650_ok : checkTreeNode 12 85 10 [1,0,0,3,0,7,5,8,9,4,2] [] [] t61650 = true := by
  decide +kernel
def t61649 : CertTree := (.conflictDup 3 5 5 7)
theorem t61649_ok : checkTreeNode 12 85 10 [1,0,0,3,9,7,5,8,0,4,2] [] [] t61649 = true := by
  decide +kernel
def t61648 : CertTree := (.conflictDup 2 4 5 7)
theorem t61648_ok : checkTreeNode 12 85 10 [1,0,9,3,0,7,5,8,0,4,2] [] [] t61648 = true := by
  decide +kernel
def t61647 : CertTree := (.advance 0 2 t99557)
theorem t61647_ok : checkTreeNode 12 85 10 [1,9,0,3,0,7,5,8,0,4,2] [] [] t61647 = true := by
  dsimp only [t61647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99557_ok]
  decide +kernel
def t61646 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t61646_ok : checkTreeNode 12 85 10 [1,0,0,3,0,7,5,8,0,4,2] [9] [] t61646 = true := by
  decide +kernel
def t61645 : CertTree := (.conflictDup 4 6 8 11)
theorem t61645_ok : checkTreeNode 12 85 10 [1,0,0,3,8,7,5,0,9,4,2] [] [] t61645 = true := by
  decide +kernel
def t61644 : CertTree := (.dual 10003 [(526,p 0x172d281693894986962882),(527,p 0xb96940b49c5962882)] [])
theorem t61644_ok : checkTreeNode 12 85 10 [1,0,0,3,8,7,5,9,0,4,2] [] [] t61644 = true := by
  decide +kernel
def t61643 : CertTree := (.conflictDup 2 4 5 7)
theorem t61643_ok : checkTreeNode 12 85 10 [1,0,9,3,8,7,5,0,0,4,2] [] [] t61643 = true := by
  decide +kernel
def t61642 : CertTree := (.advance 0 2 t99556)
theorem t61642_ok : checkTreeNode 12 85 10 [1,9,0,3,8,7,5,0,0,4,2] [] [] t61642 = true := by
  dsimp only [t61642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99556_ok]
  decide +kernel
def t61641 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t61641_ok : checkTreeNode 12 85 10 [1,0,0,3,8,7,5,0,0,4,2] [9] [] t61641 = true := by
  decide +kernel
def t61640 : CertTree := (.branch false t99552 [(1,t99553),(4,t99554),(7,t99555)])
theorem t61640_ok : checkTreeNode 12 85 10 [1,0,8,3,0,7,5,0,9,4,2] [] [] t61640 = true := by
  dsimp only [t61640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99552_ok,t99553_ok,t99554_ok,t99555_ok]
  decide +kernel
def t61639 : CertTree := (.branch false t99548 [(1,t99549),(4,t99550),(8,t99551)])
theorem t61639_ok : checkTreeNode 12 85 10 [1,0,8,3,0,7,5,9,0,4,2] [] [] t61639 = true := by
  dsimp only [t61639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99548_ok,t99549_ok,t99550_ok,t99551_ok]
  decide +kernel
def t61638 : CertTree := (.conflictDup 3 5 5 7)
theorem t61638_ok : checkTreeNode 12 85 10 [1,0,8,3,9,7,5,0,0,4,2] [] [] t61638 = true := by
  decide +kernel
def t61637 : CertTree := (.advance 0 2 t99547)
theorem t61637_ok : checkTreeNode 12 85 10 [1,9,8,3,0,7,5,0,0,4,2] [] [] t61637 = true := by
  dsimp only [t61637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99547_ok]
  decide +kernel
def t61636 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t61636_ok : checkTreeNode 12 85 10 [1,0,8,3,0,7,5,0,0,4,2] [9] [] t61636 = true := by
  decide +kernel
def t61635 : CertTree := (.branch false t99542 [(2,t99543),(4,t99544),(7,t99545),(8,t99546)])
theorem t61635_ok : checkTreeNode 12 85 10 [1,8,0,3,0,7,5,0,0,4,2] [] [] t61635 = true := by
  dsimp only [t61635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99542_ok,t99543_ok,t99544_ok,t99545_ok,t99546_ok]
  decide +kernel
def t32741 : CertTree := (.branch false t61663 [(2,t61664),(4,t61665),(5,t61666),(6,t61667),(8,t61668)])
theorem t32741_ok : checkTreeNode 12 85 9 [1,7,0,3,0,0,0,5,0,4,2] [] [] t32741 = true := by
  dsimp only [t32741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61663_ok,t61664_ok,t61665_ok,t61666_ok,t61667_ok,t61668_ok]
  decide +kernel
def t32740 : CertTree := (.conflictDup 6 8 8 11)
theorem t32740_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,5,8,7,4,2] [] [] t32740 = true := by
  decide +kernel
def t32739 : CertTree := (.conflictDup 5 7 8 11)
theorem t32739_ok : checkTreeNode 12 85 9 [1,0,0,3,0,8,5,0,7,4,2] [] [] t32739 = true := by
  decide +kernel
def t32738 : CertTree := (.conflictDup 3 5 8 10)
theorem t32738_ok : checkTreeNode 12 85 9 [1,0,0,3,8,0,5,0,7,4,2] [] [] t32738 = true := by
  decide +kernel
def t32737 : CertTree := (.conflictDup 2 4 8 10)
theorem t32737_ok : checkTreeNode 12 85 9 [1,0,8,3,0,0,5,0,7,4,2] [] [] t32737 = true := by
  decide +kernel
def t32736 : CertTree := (.advance 0 2 t61662)
theorem t32736_ok : checkTreeNode 12 85 9 [1,8,0,3,0,0,5,0,7,4,2] [] [] t32736 = true := by
  dsimp only [t32736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61662_ok]
  decide +kernel
def t32735 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t32735_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,5,0,7,4,2] [8] [] t32735 = true := by
  decide +kernel
def t32734 : CertTree := (.conflictDup 6 8 8 10)
theorem t32734_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,5,7,8,4,2] [] [] t32734 = true := by
  decide +kernel
def t32733 : CertTree := (.branch false t61657 [(1,t61658),(2,t61659),(4,t61660),(8,t61661)])
theorem t32733_ok : checkTreeNode 12 85 9 [1,0,0,3,0,8,5,7,0,4,2] [] [] t32733 = true := by
  dsimp only [t32733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61657_ok,t61658_ok,t61659_ok,t61660_ok,t61661_ok]
  decide +kernel
def t32732 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t32732_ok : checkTreeNode 12 85 9 [1,0,0,3,8,0,5,7,0,4,2] [] [] t32732 = true := by
  decide +kernel
def t32731 : CertTree := (.branch false t61652 [(1,t61653),(4,t61654),(5,t61655),(8,t61656)])
theorem t32731_ok : checkTreeNode 12 85 9 [1,0,8,3,0,0,5,7,0,4,2] [] [] t32731 = true := by
  dsimp only [t32731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61652_ok,t61653_ok,t61654_ok,t61655_ok,t61656_ok]
  decide +kernel
def t32730 : CertTree := (.advance 0 2 t61651)
theorem t32730_ok : checkTreeNode 12 85 9 [1,8,0,3,0,0,5,7,0,4,2] [] [] t32730 = true := by
  dsimp only [t32730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61651_ok]
  decide +kernel
def t32729 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t32729_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,5,7,0,4,2] [8] [] t32729 = true := by
  decide +kernel
def t32728 : CertTree := (.conflictDup 5 7 8 10)
theorem t32728_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,5,0,8,4,2] [] [] t32728 = true := by
  decide +kernel
def t32727 : CertTree := (.branch false t61646 [(1,t61647),(2,t61648),(4,t61649),(8,t61650)])
theorem t32727_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,5,8,0,4,2] [] [] t32727 = true := by
  dsimp only [t32727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61646_ok,t61647_ok,t61648_ok,t61649_ok,t61650_ok]
  decide +kernel
def t32726 : CertTree := (.branch false t61641 [(1,t61642),(2,t61643),(7,t61644),(8,t61645)])
theorem t32726_ok : checkTreeNode 12 85 9 [1,0,0,3,8,7,5,0,0,4,2] [] [] t32726 = true := by
  dsimp only [t32726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61641_ok,t61642_ok,t61643_ok,t61644_ok,t61645_ok]
  decide +kernel
def t32725 : CertTree := (.branch false t61636 [(1,t61637),(4,t61638),(7,t61639),(8,t61640)])
theorem t32725_ok : checkTreeNode 12 85 9 [1,0,8,3,0,7,5,0,0,4,2] [] [] t32725 = true := by
  dsimp only [t32725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61636_ok,t61637_ok,t61638_ok,t61639_ok,t61640_ok]
  decide +kernel
def t32724 : CertTree := (.advance 0 2 t61635)
theorem t32724_ok : checkTreeNode 12 85 9 [1,8,0,3,0,7,5,0,0,4,2] [] [] t32724 = true := by
  dsimp only [t32724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61635_ok]
  decide +kernel
def t32723 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t32723_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,5,0,0,4,2] [8] [] t32723 = true := by
  decide +kernel
def t16425 : CertTree := (.advance 0 2 t32741)
theorem t16425_ok : checkTreeNode 12 85 8 [1,7,0,3,0,0,0,5,0,4,2] [] [] t16425 = true := by
  dsimp only [t16425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32741_ok]
  decide +kernel
def t16424 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t16424_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,0,5,0,4,2] [7] [] t16424 = true := by
  decide +kernel
def t16423 : CertTree := (.branch false t32735 [(1,t32736),(2,t32737),(4,t32738),(5,t32739),(7,t32740)])
theorem t16423_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,5,0,7,4,2] [] [] t16423 = true := by
  dsimp only [t16423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32735_ok,t32736_ok,t32737_ok,t32738_ok,t32739_ok,t32740_ok]
  decide +kernel
def t16422 : CertTree := (.branch false t32729 [(1,t32730),(2,t32731),(4,t32732),(5,t32733),(8,t32734)])
theorem t16422_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,5,7,0,4,2] [] [] t16422 = true := by
  dsimp only [t16422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32729_ok,t32730_ok,t32731_ok,t32732_ok,t32733_ok,t32734_ok]
  decide +kernel
def t16421 : CertTree := (.branch false t32723 [(1,t32724),(2,t32725),(4,t32726),(7,t32727),(8,t32728)])
theorem t16421_ok : checkTreeNode 12 85 8 [1,0,0,3,0,7,5,0,0,4,2] [] [] t16421 = true := by
  dsimp only [t16421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32723_ok,t32724_ok,t32725_ok,t32726_ok,t32727_ok,t32728_ok]
  decide +kernel
end Pure12L85
