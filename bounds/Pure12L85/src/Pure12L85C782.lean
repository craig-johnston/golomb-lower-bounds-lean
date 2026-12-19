import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203986 : CertTree := (.conflictDup 5 8 8 11)
theorem t203986_ok : checkTreeNode 12 85 15 [1,9,0,11,6,7,8,4,14,2,3] [] [] t203986 = true := by
  decide +kernel
def t203985 : CertTree := (.conflictDup 2 4 4 8)
theorem t203985_ok : checkTreeNode 12 85 15 [1,9,14,11,6,7,8,4,0,2,3] [] [] t203985 = true := by
  decide +kernel
def t203984 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203984_ok : checkTreeNode 12 85 15 [1,9,0,11,6,7,8,4,0,2,3] [14] [] t203984 = true := by
  decide +kernel
def t192106 : CertTree := (.conflictDup 1 3 8 11)
theorem t192106_ok : checkTreeNode 12 85 14 [1,7,11,12,9,6,10,4,13,2,3] [] [] t192106 = true := by
  decide +kernel
def t192105 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t192105_ok : checkTreeNode 12 85 14 [1,7,11,12,9,6,10,4,0,2,3] [13] [] t192105 = true := by
  decide +kernel
def t192104 : CertTree := (.conflictDup 3 5 8 11)
theorem t192104_ok : checkTreeNode 12 85 14 [1,9,0,12,6,8,7,4,13,2,3] [] [] t192104 = true := by
  decide +kernel
def t192103 : CertTree := (.conflictDup 2 4 4 8)
theorem t192103_ok : checkTreeNode 12 85 14 [1,9,13,12,6,8,7,4,0,2,3] [] [] t192103 = true := by
  decide +kernel
def t192102 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192102_ok : checkTreeNode 12 85 14 [1,9,0,12,6,8,7,4,0,2,3] [13] [] t192102 = true := by
  decide +kernel
def t192101 : CertTree := (.conflictDup 3 5 8 11)
theorem t192101_ok : checkTreeNode 12 85 14 [1,8,0,12,6,10,7,4,13,2,3] [] [] t192101 = true := by
  decide +kernel
def t192100 : CertTree := (.conflictDup 1 3 5 8)
theorem t192100_ok : checkTreeNode 12 85 14 [1,8,13,12,6,10,7,4,0,2,3] [] [] t192100 = true := by
  decide +kernel
def t192099 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192099_ok : checkTreeNode 12 85 14 [1,8,0,12,6,10,7,4,0,2,3] [13] [] t192099 = true := by
  decide +kernel
def t192098 : CertTree := (.conflictDup 4 6 8 11)
theorem t192098_ok : checkTreeNode 12 85 14 [1,8,0,10,6,12,7,4,13,2,3] [] [] t192098 = true := by
  decide +kernel
def t192097 : CertTree := (.conflictDup 2 4 5 8)
theorem t192097_ok : checkTreeNode 12 85 14 [1,8,13,10,6,12,7,4,0,2,3] [] [] t192097 = true := by
  decide +kernel
def t192096 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192096_ok : checkTreeNode 12 85 14 [1,8,0,10,6,12,7,4,0,2,3] [13] [] t192096 = true := by
  decide +kernel
def t192095 : CertTree := (.conflictDup 2 4 7 11)
theorem t192095_ok : checkTreeNode 12 85 14 [1,8,12,10,6,0,7,4,13,2,3] [] [] t192095 = true := by
  decide +kernel
def t192094 : CertTree := (.conflictDup 1 3 5 7)
theorem t192094_ok : checkTreeNode 12 85 14 [1,8,12,10,6,13,7,4,0,2,3] [] [] t192094 = true := by
  decide +kernel
def t192093 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192093_ok : checkTreeNode 12 85 14 [1,8,12,10,6,0,7,4,0,2,3] [13] [] t192093 = true := by
  decide +kernel
def t192092 : CertTree := (.branch false t203984 [(2,t203985),(8,t203986)])
theorem t192092_ok : checkTreeNode 12 85 14 [1,9,0,11,6,7,8,4,0,2,3] [] [] t192092 = true := by
  dsimp only [t192092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203984_ok,t203985_ok,t203986_ok]
  decide +kernel
def t168223 : CertTree := (.conflictDup 3 5 7 11)
theorem t168223_ok : checkTreeNode 12 85 13 [1,7,0,11,10,6,9,4,12,2,3] [] [] t168223 = true := by
  decide +kernel
def t168222 : CertTree := (.conflictDup 1 3 5 8)
theorem t168222_ok : checkTreeNode 12 85 13 [1,7,12,11,10,6,9,4,0,2,3] [] [] t168222 = true := by
  decide +kernel
def t168221 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168221_ok : checkTreeNode 12 85 13 [1,7,0,11,10,6,9,4,0,2,3] [12] [] t168221 = true := by
  decide +kernel
def t168220 : CertTree := (.conflictDup 4 6 8 11)
theorem t168220_ok : checkTreeNode 12 85 13 [1,7,0,10,11,6,9,4,12,2,3] [] [] t168220 = true := by
  decide +kernel
def t168219 : CertTree := (.conflictDup 1 3 5 8)
theorem t168219_ok : checkTreeNode 12 85 13 [1,7,12,10,11,6,9,4,0,2,3] [] [] t168219 = true := by
  decide +kernel
def t168218 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168218_ok : checkTreeNode 12 85 13 [1,7,0,10,11,6,9,4,0,2,3] [12] [] t168218 = true := by
  decide +kernel
def t168217 : CertTree := (.conflictDup 1 3 8 11)
theorem t168217_ok : checkTreeNode 12 85 13 [1,7,10,11,0,6,9,4,12,2,3] [] [] t168217 = true := by
  decide +kernel
def t168216 : CertTree := (.conflictDup 0 3 4 6)
theorem t168216_ok : checkTreeNode 12 85 13 [1,7,10,11,12,6,9,4,0,2,3] [] [] t168216 = true := by
  decide +kernel
def t168215 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t168215_ok : checkTreeNode 12 85 13 [1,7,10,11,0,6,9,4,0,2,3] [12] [] t168215 = true := by
  decide +kernel
def t168214 : CertTree := (.conflictDup 6 8 8 10)
theorem t168214_ok : checkTreeNode 12 85 13 [1,7,11,0,9,6,10,4,12,2,3] [] [] t168214 = true := by
  decide +kernel
def t168213 : CertTree := (.branch false t192105 [(8,t192106)])
theorem t168213_ok : checkTreeNode 12 85 13 [1,7,11,12,9,6,10,4,0,2,3] [] [] t168213 = true := by
  dsimp only [t168213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192105_ok,t192106_ok]
  decide +kernel
def t168212 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t168212_ok : checkTreeNode 12 85 13 [1,7,11,0,9,6,10,4,0,2,3] [12] [] t168212 = true := by
  decide +kernel
def t168211 : CertTree := (.conflictDup 1 3 8 11)
theorem t168211_ok : checkTreeNode 12 85 13 [1,7,10,11,9,6,0,4,12,2,3] [] [] t168211 = true := by
  decide +kernel
def t168210 : CertTree := (.conflictDup 0 3 5 7)
theorem t168210_ok : checkTreeNode 12 85 13 [1,7,10,11,9,6,12,4,0,2,3] [] [] t168210 = true := by
  decide +kernel
def t168209 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168209_ok : checkTreeNode 12 85 13 [1,7,10,11,9,6,0,4,0,2,3] [12] [] t168209 = true := by
  decide +kernel
def t168208 : CertTree := (.conflictDup 5 7 8 11)
theorem t168208_ok : checkTreeNode 12 85 13 [1,7,0,9,10,6,11,4,12,2,3] [] [] t168208 = true := by
  decide +kernel
def t168207 : CertTree := (.conflictDup 2 4 5 8)
theorem t168207_ok : checkTreeNode 12 85 13 [1,7,12,9,10,6,11,4,0,2,3] [] [] t168207 = true := by
  decide +kernel
def t168206 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168206_ok : checkTreeNode 12 85 13 [1,7,0,9,10,6,11,4,0,2,3] [12] [] t168206 = true := by
  decide +kernel
def t168205 : CertTree := (.conflictDup 4 6 8 10)
theorem t168205_ok : checkTreeNode 12 85 13 [1,9,0,0,6,8,7,4,12,2,3] [] [] t168205 = true := by
  decide +kernel
def t168204 : CertTree := (.branch false t192102 [(2,t192103),(8,t192104)])
theorem t168204_ok : checkTreeNode 12 85 13 [1,9,0,12,6,8,7,4,0,2,3] [] [] t168204 = true := by
  dsimp only [t168204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192102_ok,t192103_ok,t192104_ok]
  decide +kernel
def t168203 : CertTree := (.conflictDup 1 3 4 7)
theorem t168203_ok : checkTreeNode 12 85 13 [1,9,12,0,6,8,7,4,0,2,3] [] [] t168203 = true := by
  decide +kernel
def t168202 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t168202_ok : checkTreeNode 12 85 13 [1,9,0,0,6,8,7,4,0,2,3] [12] [] t168202 = true := by
  decide +kernel
def t168201 : CertTree := (.conflictDup 1 3 8 11)
theorem t168201_ok : checkTreeNode 12 85 13 [1,9,8,0,6,0,7,4,12,2,3] [] [] t168201 = true := by
  decide +kernel
def t168200 : CertTree := (.conflictDup 0 3 4 6)
theorem t168200_ok : checkTreeNode 12 85 13 [1,9,8,0,6,12,7,4,0,2,3] [] [] t168200 = true := by
  decide +kernel
def t168199 : CertTree := (.conflictDup 0 3 3 5)
theorem t168199_ok : checkTreeNode 12 85 13 [1,9,8,12,6,0,7,4,0,2,3] [] [] t168199 = true := by
  decide +kernel
def t168198 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t168198_ok : checkTreeNode 12 85 13 [1,9,8,0,6,0,7,4,0,2,3] [12] [] t168198 = true := by
  decide +kernel
def t168197 : CertTree := (.conflictDup 5 7 8 11)
theorem t168197_ok : checkTreeNode 12 85 13 [1,8,0,0,6,10,7,4,12,2,3] [] [] t168197 = true := by
  decide +kernel
def t168196 : CertTree := (.branch false t192099 [(2,t192100),(8,t192101)])
theorem t168196_ok : checkTreeNode 12 85 13 [1,8,0,12,6,10,7,4,0,2,3] [] [] t168196 = true := by
  dsimp only [t168196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192099_ok,t192100_ok,t192101_ok]
  decide +kernel
def t168195 : CertTree := (.conflictDup 0 3 5 8)
theorem t168195_ok : checkTreeNode 12 85 13 [1,8,12,0,6,10,7,4,0,2,3] [] [] t168195 = true := by
  decide +kernel
def t168194 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t168194_ok : checkTreeNode 12 85 13 [1,8,0,0,6,10,7,4,0,2,3] [12] [] t168194 = true := by
  decide +kernel
def t168193 : CertTree := (.conflictDup 3 5 7 9)
theorem t168193_ok : checkTreeNode 12 85 13 [1,8,0,10,6,0,7,4,12,2,3] [] [] t168193 = true := by
  decide +kernel
def t168192 : CertTree := (.branch false t192096 [(2,t192097),(8,t192098)])
theorem t168192_ok : checkTreeNode 12 85 13 [1,8,0,10,6,12,7,4,0,2,3] [] [] t168192 = true := by
  dsimp only [t168192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192096_ok,t192097_ok,t192098_ok]
  decide +kernel
def t168191 : CertTree := (.branch false t192093 [(5,t192094),(8,t192095)])
theorem t168191_ok : checkTreeNode 12 85 13 [1,8,12,10,6,0,7,4,0,2,3] [] [] t168191 = true := by
  dsimp only [t168191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192093_ok,t192094_ok,t192095_ok]
  decide +kernel
def t168190 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168190_ok : checkTreeNode 12 85 13 [1,8,0,10,6,0,7,4,0,2,3] [12] [] t168190 = true := by
  decide +kernel
def t168189 : CertTree := (.conflictDup 1 3 7 10)
theorem t168189_ok : checkTreeNode 12 85 13 [1,8,10,0,6,0,7,4,12,2,3] [] [] t168189 = true := by
  decide +kernel
def t168188 : CertTree := (.conflictDup 0 3 5 7)
theorem t168188_ok : checkTreeNode 12 85 13 [1,8,10,0,6,12,7,4,0,2,3] [] [] t168188 = true := by
  decide +kernel
def t168187 : CertTree := (.conflictDup 1 3 3 5)
theorem t168187_ok : checkTreeNode 12 85 13 [1,8,10,12,6,0,7,4,0,2,3] [] [] t168187 = true := by
  decide +kernel
def t168186 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t168186_ok : checkTreeNode 12 85 13 [1,8,10,0,6,0,7,4,0,2,3] [12] [] t168186 = true := by
  decide +kernel
def t168185 : CertTree := (.advance 4 6 t192092)
theorem t168185_ok : checkTreeNode 12 85 13 [1,9,0,11,6,7,8,4,0,2,3] [] [] t168185 = true := by
  dsimp only [t168185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192092_ok]
  decide +kernel
def t168184 : CertTree := (.conflictDup 3 5 8 10)
theorem t168184_ok : checkTreeNode 12 85 13 [1,9,0,8,6,7,11,4,12,2,3] [] [] t168184 = true := by
  decide +kernel
def t168183 : CertTree := (.conflictDup 0 3 5 8)
theorem t168183_ok : checkTreeNode 12 85 13 [1,9,12,8,6,7,11,4,0,2,3] [] [] t168183 = true := by
  decide +kernel
def t168182 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168182_ok : checkTreeNode 12 85 13 [1,9,0,8,6,7,11,4,0,2,3] [12] [] t168182 = true := by
  decide +kernel
def t168181 : CertTree := (.conflictDup 5 7 8 11)
theorem t168181_ok : checkTreeNode 12 85 13 [1,8,11,0,6,7,10,4,12,2,3] [] [] t168181 = true := by
  decide +kernel
def t168180 : CertTree := (.conflictDup 2 4 4 7)
theorem t168180_ok : checkTreeNode 12 85 13 [1,8,11,12,6,7,10,4,0,2,3] [] [] t168180 = true := by
  decide +kernel
def t168179 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t168179_ok : checkTreeNode 12 85 13 [1,8,11,0,6,7,10,4,0,2,3] [12] [] t168179 = true := by
  decide +kernel
def t168178 : CertTree := (.conflictDup 5 7 7 10)
theorem t168178_ok : checkTreeNode 12 85 13 [1,8,0,10,6,7,11,4,12,2,3] [] [] t168178 = true := by
  decide +kernel
def t168177 : CertTree := (.conflictDup 2 4 5 8)
theorem t168177_ok : checkTreeNode 12 85 13 [1,8,12,10,6,7,11,4,0,2,3] [] [] t168177 = true := by
  decide +kernel
def t168176 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168176_ok : checkTreeNode 12 85 13 [1,8,0,10,6,7,11,4,0,2,3] [12] [] t168176 = true := by
  decide +kernel
def t168175 : CertTree := (.conflictDup 2 4 7 11)
theorem t168175_ok : checkTreeNode 12 85 13 [1,8,11,10,6,7,0,4,12,2,3] [] [] t168175 = true := by
  decide +kernel
def t168174 : CertTree := (.conflictDup 3 5 6 8)
theorem t168174_ok : checkTreeNode 12 85 13 [1,8,11,10,6,7,12,4,0,2,3] [] [] t168174 = true := by
  decide +kernel
def t168173 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168173_ok : checkTreeNode 12 85 13 [1,8,11,10,6,7,0,4,0,2,3] [12] [] t168173 = true := by
  decide +kernel
def t168172 : CertTree := (.conflictDup 3 5 8 11)
theorem t168172_ok : checkTreeNode 12 85 13 [1,8,10,11,6,7,0,4,12,2,3] [] [] t168172 = true := by
  decide +kernel
def t168171 : CertTree := (.conflictDup 0 3 5 7)
theorem t168171_ok : checkTreeNode 12 85 13 [1,8,10,11,6,7,12,4,0,2,3] [] [] t168171 = true := by
  decide +kernel
def t168170 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168170_ok : checkTreeNode 12 85 13 [1,8,10,11,6,7,0,4,0,2,3] [12] [] t168170 = true := by
  decide +kernel
def t168169 : CertTree := (.conflictDup 4 6 8 10)
theorem t168169_ok : checkTreeNode 12 85 13 [1,9,0,7,6,8,11,4,12,2,3] [] [] t168169 = true := by
  decide +kernel
def t168168 : CertTree := (.conflictDup 2 4 5 7)
theorem t168168_ok : checkTreeNode 12 85 13 [1,9,12,7,6,8,11,4,0,2,3] [] [] t168168 = true := by
  decide +kernel
def t168167 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168167_ok : checkTreeNode 12 85 13 [1,9,0,7,6,8,11,4,0,2,3] [12] [] t168167 = true := by
  decide +kernel
def t168166 : CertTree := (.conflictDup 4 6 8 11)
theorem t168166_ok : checkTreeNode 12 85 13 [1,8,0,7,6,11,10,4,12,2,3] [] [] t168166 = true := by
  decide +kernel
def t168165 : CertTree := (.conflictDup 2 5 5 8)
theorem t168165_ok : checkTreeNode 12 85 13 [1,8,12,7,6,11,10,4,0,2,3] [] [] t168165 = true := by
  decide +kernel
def t168164 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168164_ok : checkTreeNode 12 85 13 [1,8,0,7,6,11,10,4,0,2,3] [12] [] t168164 = true := by
  decide +kernel
def t168163 : CertTree := (.conflictDup 6 8 8 10)
theorem t168163_ok : checkTreeNode 12 85 13 [1,8,11,7,6,0,10,4,12,2,3] [] [] t168163 = true := by
  decide +kernel
def t168162 : CertTree := (.conflictDup 1 4 5 8)
theorem t168162_ok : checkTreeNode 12 85 13 [1,8,11,7,6,12,10,4,0,2,3] [] [] t168162 = true := by
  decide +kernel
def t168161 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t168161_ok : checkTreeNode 12 85 13 [1,8,11,7,6,0,10,4,0,2,3] [12] [] t168161 = true := by
  decide +kernel
def t168160 : CertTree := (.conflictDup 5 7 7 11)
theorem t168160_ok : checkTreeNode 12 85 13 [1,8,0,7,6,10,11,4,12,2,3] [] [] t168160 = true := by
  decide +kernel
def t168159 : CertTree := (.conflictDup 2 5 5 8)
theorem t168159_ok : checkTreeNode 12 85 13 [1,8,12,7,6,10,11,4,0,2,3] [] [] t168159 = true := by
  decide +kernel
def t168158 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168158_ok : checkTreeNode 12 85 13 [1,8,0,7,6,10,11,4,0,2,3] [12] [] t168158 = true := by
  decide +kernel
def t168157 : CertTree := (.conflictDup 2 4 7 10)
theorem t168157_ok : checkTreeNode 12 85 13 [1,8,11,7,6,10,0,4,12,2,3] [] [] t168157 = true := by
  decide +kernel
def t168156 : CertTree := (.conflictDup 4 6 6 8)
theorem t168156_ok : checkTreeNode 12 85 13 [1,8,11,7,6,10,12,4,0,2,3] [] [] t168156 = true := by
  decide +kernel
def t168155 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168155_ok : checkTreeNode 12 85 13 [1,8,11,7,6,10,0,4,0,2,3] [12] [] t168155 = true := by
  decide +kernel
def t168154 : CertTree := (.conflictDup 2 4 8 11)
theorem t168154_ok : checkTreeNode 12 85 13 [1,8,10,7,6,0,11,4,12,2,3] [] [] t168154 = true := by
  decide +kernel
def t168153 : CertTree := (.conflictDup 2 5 5 7)
theorem t168153_ok : checkTreeNode 12 85 13 [1,8,10,7,6,12,11,4,0,2,3] [] [] t168153 = true := by
  decide +kernel
def t168152 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t168152_ok : checkTreeNode 12 85 13 [1,8,10,7,6,0,11,4,0,2,3] [12] [] t168152 = true := by
  decide +kernel
def t168151 : CertTree := (.conflictDup 0 3 8 11)
theorem t168151_ok : checkTreeNode 12 85 13 [1,9,7,0,6,8,11,4,12,2,3] [] [] t168151 = true := by
  decide +kernel
def t168150 : CertTree := (.conflictDup 2 4 5 7)
theorem t168150_ok : checkTreeNode 12 85 13 [1,9,7,12,6,8,11,4,0,2,3] [] [] t168150 = true := by
  decide +kernel
def t168149 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t168149_ok : checkTreeNode 12 85 13 [1,9,7,0,6,8,11,4,0,2,3] [12] [] t168149 = true := by
  decide +kernel
def t168148 : CertTree := (.conflictDup 4 6 8 11)
theorem t168148_ok : checkTreeNode 12 85 13 [1,8,7,0,6,11,10,4,12,2,3] [] [] t168148 = true := by
  decide +kernel
def t168147 : CertTree := (.conflictDup 2 5 5 8)
theorem t168147_ok : checkTreeNode 12 85 13 [1,8,7,12,6,11,10,4,0,2,3] [] [] t168147 = true := by
  decide +kernel
def t168146 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t168146_ok : checkTreeNode 12 85 13 [1,8,7,0,6,11,10,4,0,2,3] [12] [] t168146 = true := by
  decide +kernel
def t168145 : CertTree := (.conflictDup 3 5 8 11)
theorem t168145_ok : checkTreeNode 12 85 13 [1,8,7,11,6,0,10,4,12,2,3] [] [] t168145 = true := by
  decide +kernel
def t168144 : CertTree := (.conflictDup 1 4 5 8)
theorem t168144_ok : checkTreeNode 12 85 13 [1,8,7,11,6,12,10,4,0,2,3] [] [] t168144 = true := by
  decide +kernel
def t168143 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t168143_ok : checkTreeNode 12 85 13 [1,8,7,11,6,0,10,4,0,2,3] [12] [] t168143 = true := by
  decide +kernel
def t132716 : CertTree := (.conflictDup 4 6 8 11)
theorem t132716_ok : checkTreeNode 12 85 12 [1,7,0,0,10,6,9,4,11,2,3] [] [] t132716 = true := by
  decide +kernel
def t132715 : CertTree := (.branch false t168221 [(2,t168222),(8,t168223)])
theorem t132715_ok : checkTreeNode 12 85 12 [1,7,0,11,10,6,9,4,0,2,3] [] [] t132715 = true := by
  dsimp only [t132715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168221_ok,t168222_ok,t168223_ok]
  decide +kernel
def t132714 : CertTree := (.conflictDup 0 3 5 8)
theorem t132714_ok : checkTreeNode 12 85 12 [1,7,11,0,10,6,9,4,0,2,3] [] [] t132714 = true := by
  decide +kernel
def t132713 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132713_ok : checkTreeNode 12 85 12 [1,7,0,0,10,6,9,4,0,2,3] [11] [] t132713 = true := by
  decide +kernel
def t132712 : CertTree := (.conflictDup 6 8 8 10)
theorem t132712_ok : checkTreeNode 12 85 12 [1,7,0,10,0,6,9,4,11,2,3] [] [] t132712 = true := by
  decide +kernel
def t132711 : CertTree := (.branch false t168218 [(2,t168219),(8,t168220)])
theorem t132711_ok : checkTreeNode 12 85 12 [1,7,0,10,11,6,9,4,0,2,3] [] [] t132711 = true := by
  dsimp only [t132711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168218_ok,t168219_ok,t168220_ok]
  decide +kernel
def t132710 : CertTree := (.conflictDup 0 3 5 8)
theorem t132710_ok : checkTreeNode 12 85 12 [1,7,11,10,0,6,9,4,0,2,3] [] [] t132710 = true := by
  decide +kernel
def t132709 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132709_ok : checkTreeNode 12 85 12 [1,7,0,10,0,6,9,4,0,2,3] [11] [] t132709 = true := by
  decide +kernel
def t132708 : CertTree := (.conflictDup 6 8 8 10)
theorem t132708_ok : checkTreeNode 12 85 12 [1,7,10,0,0,6,9,4,11,2,3] [] [] t132708 = true := by
  decide +kernel
def t132707 : CertTree := (.conflictDup 1 3 4 6)
theorem t132707_ok : checkTreeNode 12 85 12 [1,7,10,0,11,6,9,4,0,2,3] [] [] t132707 = true := by
  decide +kernel
def t132706 : CertTree := (.branch false t168215 [(4,t168216),(8,t168217)])
theorem t132706_ok : checkTreeNode 12 85 12 [1,7,10,11,0,6,9,4,0,2,3] [] [] t132706 = true := by
  dsimp only [t132706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168215_ok,t168216_ok,t168217_ok]
  decide +kernel
def t132705 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t132705_ok : checkTreeNode 12 85 12 [1,7,10,0,0,6,9,4,0,2,3] [11] [] t132705 = true := by
  decide +kernel
def t132704 : CertTree := (.conflictDup 5 7 8 11)
theorem t132704_ok : checkTreeNode 12 85 12 [1,7,0,0,9,6,10,4,11,2,3] [] [] t132704 = true := by
  decide +kernel
def t132703 : CertTree := (.conflictDup 3 5 5 8)
theorem t132703_ok : checkTreeNode 12 85 12 [1,7,0,11,9,6,10,4,0,2,3] [] [] t132703 = true := by
  decide +kernel
def t132702 : CertTree := (.branch false t168212 [(3,t168213),(8,t168214)])
theorem t132702_ok : checkTreeNode 12 85 12 [1,7,11,0,9,6,10,4,0,2,3] [] [] t132702 = true := by
  dsimp only [t132702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168212_ok,t168213_ok,t168214_ok]
  decide +kernel
def t132701 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132701_ok : checkTreeNode 12 85 12 [1,7,0,0,9,6,10,4,0,2,3] [11] [] t132701 = true := by
  decide +kernel
def t132700 : CertTree := (.conflictDup 4 6 7 9)
theorem t132700_ok : checkTreeNode 12 85 12 [1,7,0,10,9,6,0,4,11,2,3] [] [] t132700 = true := by
  decide +kernel
def t132699 : CertTree := (.conflictDup 4 6 6 8)
theorem t132699_ok : checkTreeNode 12 85 12 [1,7,0,10,9,6,11,4,0,2,3] [] [] t132699 = true := by
  decide +kernel
def t132698 : CertTree := (.conflictDup 0 3 3 5)
theorem t132698_ok : checkTreeNode 12 85 12 [1,7,11,10,9,6,0,4,0,2,3] [] [] t132698 = true := by
  decide +kernel
def t132697 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132697_ok : checkTreeNode 12 85 12 [1,7,0,10,9,6,0,4,0,2,3] [11] [] t132697 = true := by
  decide +kernel
def t132696 : CertTree := (.conflictDup 1 3 7 10)
theorem t132696_ok : checkTreeNode 12 85 12 [1,7,10,0,9,6,0,4,11,2,3] [] [] t132696 = true := by
  decide +kernel
def t132695 : CertTree := (.conflictDup 4 6 6 8)
theorem t132695_ok : checkTreeNode 12 85 12 [1,7,10,0,9,6,11,4,0,2,3] [] [] t132695 = true := by
  decide +kernel
def t132694 : CertTree := (.branch false t168209 [(6,t168210),(8,t168211)])
theorem t132694_ok : checkTreeNode 12 85 12 [1,7,10,11,9,6,0,4,0,2,3] [] [] t132694 = true := by
  dsimp only [t132694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168209_ok,t168210_ok,t168211_ok]
  decide +kernel
def t132693 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132693_ok : checkTreeNode 12 85 12 [1,7,10,0,9,6,0,4,0,2,3] [11] [] t132693 = true := by
  decide +kernel
def t132692 : CertTree := (.conflictDup 5 7 8 11)
theorem t132692_ok : checkTreeNode 12 85 12 [1,7,0,9,0,6,10,4,11,2,3] [] [] t132692 = true := by
  decide +kernel
def t132691 : CertTree := (.conflictDup 3 5 5 8)
theorem t132691_ok : checkTreeNode 12 85 12 [1,7,0,9,11,6,10,4,0,2,3] [] [] t132691 = true := by
  decide +kernel
def t132690 : CertTree := (.conflictDup 2 4 5 8)
theorem t132690_ok : checkTreeNode 12 85 12 [1,7,11,9,0,6,10,4,0,2,3] [] [] t132690 = true := by
  decide +kernel
def t132689 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132689_ok : checkTreeNode 12 85 12 [1,7,0,9,0,6,10,4,0,2,3] [11] [] t132689 = true := by
  decide +kernel
def t132688 : CertTree := (.conflictDup 4 6 8 11)
theorem t132688_ok : checkTreeNode 12 85 12 [1,7,0,9,10,6,0,4,11,2,3] [] [] t132688 = true := by
  decide +kernel
def t132687 : CertTree := (.branch false t168206 [(2,t168207),(8,t168208)])
theorem t132687_ok : checkTreeNode 12 85 12 [1,7,0,9,10,6,11,4,0,2,3] [] [] t132687 = true := by
  dsimp only [t132687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168206_ok,t168207_ok,t168208_ok]
  decide +kernel
def t132686 : CertTree := (.conflictDup 0 3 3 5)
theorem t132686_ok : checkTreeNode 12 85 12 [1,7,11,9,10,6,0,4,0,2,3] [] [] t132686 = true := by
  decide +kernel
def t132685 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132685_ok : checkTreeNode 12 85 12 [1,7,0,9,10,6,0,4,0,2,3] [11] [] t132685 = true := by
  decide +kernel
def t132684 : CertTree := (.conflictDup 1 3 7 10)
theorem t132684_ok : checkTreeNode 12 85 12 [1,7,10,9,0,6,0,4,11,2,3] [] [] t132684 = true := by
  decide +kernel
def t132683 : CertTree := (.conflictDup 1 3 5 7)
theorem t132683_ok : checkTreeNode 12 85 12 [1,7,10,9,0,6,11,4,0,2,3] [] [] t132683 = true := by
  decide +kernel
def t132682 : CertTree := (.conflictDup 1 3 4 6)
theorem t132682_ok : checkTreeNode 12 85 12 [1,7,10,9,11,6,0,4,0,2,3] [] [] t132682 = true := by
  decide +kernel
def t132681 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132681_ok : checkTreeNode 12 85 12 [1,7,10,9,0,6,0,4,0,2,3] [11] [] t132681 = true := by
  decide +kernel
def t132680 : CertTree := (.conflictDup 1 3 8 11)
theorem t132680_ok : checkTreeNode 12 85 12 [1,7,9,10,0,6,0,4,11,2,3] [] [] t132680 = true := by
  decide +kernel
def t132679 : CertTree := (.conflictDup 0 3 5 7)
theorem t132679_ok : checkTreeNode 12 85 12 [1,7,9,10,0,6,11,4,0,2,3] [] [] t132679 = true := by
  decide +kernel
def t132678 : CertTree := (.conflictDup 0 3 4 6)
theorem t132678_ok : checkTreeNode 12 85 12 [1,7,9,10,11,6,0,4,0,2,3] [] [] t132678 = true := by
  decide +kernel
def t132677 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132677_ok : checkTreeNode 12 85 12 [1,7,9,10,0,6,0,4,0,2,3] [11] [] t132677 = true := by
  decide +kernel
def t132676 : CertTree := (.branch false t168202 [(2,t168203),(3,t168204),(8,t168205)])
theorem t132676_ok : checkTreeNode 12 85 12 [1,9,0,0,6,8,7,4,0,2,3] [] [] t132676 = true := by
  dsimp only [t132676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168202_ok,t168203_ok,t168204_ok,t168205_ok]
  decide +kernel
def t132675 : CertTree := (.branch false t168198 [(3,t168199),(5,t168200),(8,t168201)])
theorem t132675_ok : checkTreeNode 12 85 12 [1,9,8,0,6,0,7,4,0,2,3] [] [] t132675 = true := by
  dsimp only [t132675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168198_ok,t168199_ok,t168200_ok,t168201_ok]
  decide +kernel
def t132674 : CertTree := (.branch false t168194 [(2,t168195),(3,t168196),(8,t168197)])
theorem t132674_ok : checkTreeNode 12 85 12 [1,8,0,0,6,10,7,4,0,2,3] [] [] t132674 = true := by
  dsimp only [t132674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168194_ok,t168195_ok,t168196_ok,t168197_ok]
  decide +kernel
def t132673 : CertTree := (.branch false t168190 [(2,t168191),(5,t168192),(8,t168193)])
theorem t132673_ok : checkTreeNode 12 85 12 [1,8,0,10,6,0,7,4,0,2,3] [] [] t132673 = true := by
  dsimp only [t132673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168190_ok,t168191_ok,t168192_ok,t168193_ok]
  decide +kernel
def t132672 : CertTree := (.branch false t168186 [(3,t168187),(5,t168188),(8,t168189)])
theorem t132672_ok : checkTreeNode 12 85 12 [1,8,10,0,6,0,7,4,0,2,3] [] [] t132672 = true := by
  dsimp only [t132672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168186_ok,t168187_ok,t168188_ok,t168189_ok]
  decide +kernel
def t132671 : CertTree := (.conflictDup 4 6 8 10)
theorem t132671_ok : checkTreeNode 12 85 12 [1,9,0,0,6,7,8,4,11,2,3] [] [] t132671 = true := by
  decide +kernel
def t132670 : CertTree := (.advance 6 8 t168185)
theorem t132670_ok : checkTreeNode 12 85 12 [1,9,0,11,6,7,8,4,0,2,3] [] [] t132670 = true := by
  dsimp only [t132670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168185_ok]
  decide +kernel
def t132669 : CertTree := (.conflictDup 0 3 4 7)
theorem t132669_ok : checkTreeNode 12 85 12 [1,9,11,0,6,7,8,4,0,2,3] [] [] t132669 = true := by
  decide +kernel
def t132668 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132668_ok : checkTreeNode 12 85 12 [1,9,0,0,6,7,8,4,0,2,3] [11] [] t132668 = true := by
  decide +kernel
def t132667 : CertTree := (.conflictDup 4 6 8 10)
theorem t132667_ok : checkTreeNode 12 85 12 [1,9,0,8,6,7,0,4,11,2,3] [] [] t132667 = true := by
  decide +kernel
def t132666 : CertTree := (.branch false t168182 [(2,t168183),(8,t168184)])
theorem t132666_ok : checkTreeNode 12 85 12 [1,9,0,8,6,7,11,4,0,2,3] [] [] t132666 = true := by
  dsimp only [t132666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168182_ok,t168183_ok,t168184_ok]
  decide +kernel
def t132665 : CertTree := (.conflictDup 0 3 3 6)
theorem t132665_ok : checkTreeNode 12 85 12 [1,9,11,8,6,7,0,4,0,2,3] [] [] t132665 = true := by
  decide +kernel
def t132664 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132664_ok : checkTreeNode 12 85 12 [1,9,0,8,6,7,0,4,0,2,3] [11] [] t132664 = true := by
  decide +kernel
def t132663 : CertTree := (.conflictDup 4 6 8 10)
theorem t132663_ok : checkTreeNode 12 85 12 [1,9,8,0,6,7,0,4,11,2,3] [] [] t132663 = true := by
  decide +kernel
def t132662 : CertTree := (.conflictDup 0 3 5 7)
theorem t132662_ok : checkTreeNode 12 85 12 [1,9,8,0,6,7,11,4,0,2,3] [] [] t132662 = true := by
  decide +kernel
def t132661 : CertTree := (.conflictDup 1 3 3 5)
theorem t132661_ok : checkTreeNode 12 85 12 [1,9,8,11,6,7,0,4,0,2,3] [] [] t132661 = true := by
  decide +kernel
def t132660 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132660_ok : checkTreeNode 12 85 12 [1,9,8,0,6,7,0,4,0,2,3] [11] [] t132660 = true := by
  decide +kernel
def t132659 : CertTree := (.conflictDup 4 6 8 10)
theorem t132659_ok : checkTreeNode 12 85 12 [1,8,0,0,6,7,10,4,11,2,3] [] [] t132659 = true := by
  decide +kernel
def t132658 : CertTree := (.conflictDup 3 5 5 7)
theorem t132658_ok : checkTreeNode 12 85 12 [1,8,0,11,6,7,10,4,0,2,3] [] [] t132658 = true := by
  decide +kernel
def t132657 : CertTree := (.branch false t168179 [(3,t168180),(8,t168181)])
theorem t132657_ok : checkTreeNode 12 85 12 [1,8,11,0,6,7,10,4,0,2,3] [] [] t132657 = true := by
  dsimp only [t132657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168179_ok,t168180_ok,t168181_ok]
  decide +kernel
def t132656 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132656_ok : checkTreeNode 12 85 12 [1,8,0,0,6,7,10,4,0,2,3] [11] [] t132656 = true := by
  decide +kernel
def t132655 : CertTree := (.conflictDup 3 5 8 11)
theorem t132655_ok : checkTreeNode 12 85 12 [1,8,0,10,6,7,0,4,11,2,3] [] [] t132655 = true := by
  decide +kernel
def t132654 : CertTree := (.branch false t168176 [(2,t168177),(8,t168178)])
theorem t132654_ok : checkTreeNode 12 85 12 [1,8,0,10,6,7,11,4,0,2,3] [] [] t132654 = true := by
  dsimp only [t132654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168176_ok,t168177_ok,t168178_ok]
  decide +kernel
def t132653 : CertTree := (.branch false t168173 [(6,t168174),(8,t168175)])
theorem t132653_ok : checkTreeNode 12 85 12 [1,8,11,10,6,7,0,4,0,2,3] [] [] t132653 = true := by
  dsimp only [t132653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168173_ok,t168174_ok,t168175_ok]
  decide +kernel
def t132652 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132652_ok : checkTreeNode 12 85 12 [1,8,0,10,6,7,0,4,0,2,3] [11] [] t132652 = true := by
  decide +kernel
def t132651 : CertTree := (.conflictDup 4 6 8 10)
theorem t132651_ok : checkTreeNode 12 85 12 [1,8,10,0,6,7,0,4,11,2,3] [] [] t132651 = true := by
  decide +kernel
def t132650 : CertTree := (.conflictDup 1 3 5 7)
theorem t132650_ok : checkTreeNode 12 85 12 [1,8,10,0,6,7,11,4,0,2,3] [] [] t132650 = true := by
  decide +kernel
def t132649 : CertTree := (.branch false t168170 [(6,t168171),(8,t168172)])
theorem t132649_ok : checkTreeNode 12 85 12 [1,8,10,11,6,7,0,4,0,2,3] [] [] t132649 = true := by
  dsimp only [t132649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168170_ok,t168171_ok,t168172_ok]
  decide +kernel
def t132648 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132648_ok : checkTreeNode 12 85 12 [1,8,10,0,6,7,0,4,0,2,3] [11] [] t132648 = true := by
  decide +kernel
def t132647 : CertTree := (.conflictDup 3 5 8 10)
theorem t132647_ok : checkTreeNode 12 85 12 [1,9,0,7,6,8,0,4,11,2,3] [] [] t132647 = true := by
  decide +kernel
def t132646 : CertTree := (.branch false t168167 [(2,t168168),(8,t168169)])
theorem t132646_ok : checkTreeNode 12 85 12 [1,9,0,7,6,8,11,4,0,2,3] [] [] t132646 = true := by
  dsimp only [t132646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168167_ok,t168168_ok,t168169_ok]
  decide +kernel
def t132645 : CertTree := (.conflictDup 0 3 3 6)
theorem t132645_ok : checkTreeNode 12 85 12 [1,9,11,7,6,8,0,4,0,2,3] [] [] t132645 = true := by
  decide +kernel
def t132644 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132644_ok : checkTreeNode 12 85 12 [1,9,0,7,6,8,0,4,0,2,3] [11] [] t132644 = true := by
  decide +kernel
def t132643 : CertTree := (.conflictDup 3 5 8 10)
theorem t132643_ok : checkTreeNode 12 85 12 [1,8,0,7,6,0,10,4,11,2,3] [] [] t132643 = true := by
  decide +kernel
def t132642 : CertTree := (.branch false t168164 [(2,t168165),(8,t168166)])
theorem t132642_ok : checkTreeNode 12 85 12 [1,8,0,7,6,11,10,4,0,2,3] [] [] t132642 = true := by
  dsimp only [t132642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168164_ok,t168165_ok,t168166_ok]
  decide +kernel
def t132641 : CertTree := (.branch false t168161 [(5,t168162),(8,t168163)])
theorem t132641_ok : checkTreeNode 12 85 12 [1,8,11,7,6,0,10,4,0,2,3] [] [] t132641 = true := by
  dsimp only [t132641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168161_ok,t168162_ok,t168163_ok]
  decide +kernel
def t132640 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132640_ok : checkTreeNode 12 85 12 [1,8,0,7,6,0,10,4,0,2,3] [11] [] t132640 = true := by
  decide +kernel
def t132639 : CertTree := (.conflictDup 4 6 8 11)
theorem t132639_ok : checkTreeNode 12 85 12 [1,8,0,7,6,10,0,4,11,2,3] [] [] t132639 = true := by
  decide +kernel
def t132638 : CertTree := (.branch false t168158 [(2,t168159),(8,t168160)])
theorem t132638_ok : checkTreeNode 12 85 12 [1,8,0,7,6,10,11,4,0,2,3] [] [] t132638 = true := by
  dsimp only [t132638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168158_ok,t168159_ok,t168160_ok]
  decide +kernel
def t132637 : CertTree := (.branch false t168155 [(6,t168156),(8,t168157)])
theorem t132637_ok : checkTreeNode 12 85 12 [1,8,11,7,6,10,0,4,0,2,3] [] [] t132637 = true := by
  dsimp only [t132637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168155_ok,t168156_ok,t168157_ok]
  decide +kernel
def t132636 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132636_ok : checkTreeNode 12 85 12 [1,8,0,7,6,10,0,4,0,2,3] [11] [] t132636 = true := by
  decide +kernel
def t132635 : CertTree := (.conflictDup 3 5 8 10)
theorem t132635_ok : checkTreeNode 12 85 12 [1,8,10,7,6,0,0,4,11,2,3] [] [] t132635 = true := by
  decide +kernel
def t132634 : CertTree := (.branch false t168152 [(5,t168153),(8,t168154)])
theorem t132634_ok : checkTreeNode 12 85 12 [1,8,10,7,6,0,11,4,0,2,3] [] [] t132634 = true := by
  dsimp only [t132634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168152_ok,t168153_ok,t168154_ok]
  decide +kernel
def t132633 : CertTree := (.conflictDup 2 4 4 6)
theorem t132633_ok : checkTreeNode 12 85 12 [1,8,10,7,6,11,0,4,0,2,3] [] [] t132633 = true := by
  decide +kernel
def t132632 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t132632_ok : checkTreeNode 12 85 12 [1,8,10,7,6,0,0,4,0,2,3] [11] [] t132632 = true := by
  decide +kernel
def t132631 : CertTree := (.conflictDup 1 3 8 11)
theorem t132631_ok : checkTreeNode 12 85 12 [1,9,7,0,6,0,8,4,11,2,3] [] [] t132631 = true := by
  decide +kernel
def t132630 : CertTree := (.conflictDup 0 3 4 6)
theorem t132630_ok : checkTreeNode 12 85 12 [1,9,7,0,6,11,8,4,0,2,3] [] [] t132630 = true := by
  decide +kernel
def t132629 : CertTree := (.conflictDup 0 3 3 5)
theorem t132629_ok : checkTreeNode 12 85 12 [1,9,7,11,6,0,8,4,0,2,3] [] [] t132629 = true := by
  decide +kernel
def t132628 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132628_ok : checkTreeNode 12 85 12 [1,9,7,0,6,0,8,4,0,2,3] [11] [] t132628 = true := by
  decide +kernel
def t132627 : CertTree := (.conflictDup 1 3 8 11)
theorem t132627_ok : checkTreeNode 12 85 12 [1,9,7,0,6,8,0,4,11,2,3] [] [] t132627 = true := by
  decide +kernel
def t132626 : CertTree := (.branch false t168149 [(3,t168150),(8,t168151)])
theorem t132626_ok : checkTreeNode 12 85 12 [1,9,7,0,6,8,11,4,0,2,3] [] [] t132626 = true := by
  dsimp only [t132626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168149_ok,t168150_ok,t168151_ok]
  decide +kernel
def t132625 : CertTree := (.conflictDup 0 3 3 5)
theorem t132625_ok : checkTreeNode 12 85 12 [1,9,7,11,6,8,0,4,0,2,3] [] [] t132625 = true := by
  decide +kernel
def t132624 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132624_ok : checkTreeNode 12 85 12 [1,9,7,0,6,8,0,4,0,2,3] [11] [] t132624 = true := by
  decide +kernel
def t132623 : CertTree := (.conflictDup 0 3 8 11)
theorem t132623_ok : checkTreeNode 12 85 12 [1,8,7,0,6,0,10,4,11,2,3] [] [] t132623 = true := by
  decide +kernel
def t132622 : CertTree := (.branch false t168146 [(3,t168147),(8,t168148)])
theorem t132622_ok : checkTreeNode 12 85 12 [1,8,7,0,6,11,10,4,0,2,3] [] [] t132622 = true := by
  dsimp only [t132622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168146_ok,t168147_ok,t168148_ok]
  decide +kernel
def t132621 : CertTree := (.branch false t168143 [(5,t168144),(8,t168145)])
theorem t132621_ok : checkTreeNode 12 85 12 [1,8,7,11,6,0,10,4,0,2,3] [] [] t132621 = true := by
  dsimp only [t132621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168143_ok,t168144_ok,t168145_ok]
  decide +kernel
def t132620 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132620_ok : checkTreeNode 12 85 12 [1,8,7,0,6,0,10,4,0,2,3] [11] [] t132620 = true := by
  decide +kernel
def t94206 : CertTree := (.conflictDup 5 7 8 11)
theorem t94206_ok : checkTreeNode 12 85 11 [1,7,0,0,0,6,9,4,10,2,3] [] [] t94206 = true := by
  decide +kernel
def t94205 : CertTree := (.branch false t132713 [(2,t132714),(3,t132715),(8,t132716)])
theorem t94205_ok : checkTreeNode 12 85 11 [1,7,0,0,10,6,9,4,0,2,3] [] [] t94205 = true := by
  dsimp only [t94205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132713_ok,t132714_ok,t132715_ok,t132716_ok]
  decide +kernel
def t94204 : CertTree := (.branch false t132709 [(2,t132710),(4,t132711),(8,t132712)])
theorem t94204_ok : checkTreeNode 12 85 11 [1,7,0,10,0,6,9,4,0,2,3] [] [] t94204 = true := by
  dsimp only [t94204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132709_ok,t132710_ok,t132711_ok,t132712_ok]
  decide +kernel
def t94203 : CertTree := (.branch false t132705 [(3,t132706),(4,t132707),(8,t132708)])
theorem t94203_ok : checkTreeNode 12 85 11 [1,7,10,0,0,6,9,4,0,2,3] [] [] t94203 = true := by
  dsimp only [t94203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132705_ok,t132706_ok,t132707_ok,t132708_ok]
  decide +kernel
def t94202 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t94202_ok : checkTreeNode 12 85 11 [1,7,0,0,0,6,9,4,0,2,3] [10] [] t94202 = true := by
  decide +kernel
def t94201 : CertTree := (.conflictDup 4 6 8 11)
theorem t94201_ok : checkTreeNode 12 85 11 [1,7,0,0,9,6,0,4,10,2,3] [] [] t94201 = true := by
  decide +kernel
def t94200 : CertTree := (.branch false t132701 [(2,t132702),(3,t132703),(8,t132704)])
theorem t94200_ok : checkTreeNode 12 85 11 [1,7,0,0,9,6,10,4,0,2,3] [] [] t94200 = true := by
  dsimp only [t94200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132701_ok,t132702_ok,t132703_ok,t132704_ok]
  decide +kernel
def t94199 : CertTree := (.branch false t132697 [(2,t132698),(6,t132699),(8,t132700)])
theorem t94199_ok : checkTreeNode 12 85 11 [1,7,0,10,9,6,0,4,0,2,3] [] [] t94199 = true := by
  dsimp only [t94199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132697_ok,t132698_ok,t132699_ok,t132700_ok]
  decide +kernel
def t94198 : CertTree := (.branch false t132693 [(3,t132694),(6,t132695),(8,t132696)])
theorem t94198_ok : checkTreeNode 12 85 11 [1,7,10,0,9,6,0,4,0,2,3] [] [] t94198 = true := by
  dsimp only [t94198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132693_ok,t132694_ok,t132695_ok,t132696_ok]
  decide +kernel
def t94197 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94197_ok : checkTreeNode 12 85 11 [1,7,0,0,9,6,0,4,0,2,3] [10] [] t94197 = true := by
  decide +kernel
def t94196 : CertTree := (.dual 4 [(1,p 0x111ce61a294824318818c2),(1,p 0x739c294a)] [])
theorem t94196_ok : checkTreeNode 12 85 11 [1,7,0,9,0,6,0,4,10,2,3] [] [] t94196 = true := by
  decide +kernel
def t94195 : CertTree := (.branch false t132689 [(2,t132690),(4,t132691),(8,t132692)])
theorem t94195_ok : checkTreeNode 12 85 11 [1,7,0,9,0,6,10,4,0,2,3] [] [] t94195 = true := by
  dsimp only [t94195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132689_ok,t132690_ok,t132691_ok,t132692_ok]
  decide +kernel
def t94194 : CertTree := (.branch false t132685 [(2,t132686),(6,t132687),(8,t132688)])
theorem t94194_ok : checkTreeNode 12 85 11 [1,7,0,9,10,6,0,4,0,2,3] [] [] t94194 = true := by
  dsimp only [t94194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132685_ok,t132686_ok,t132687_ok,t132688_ok]
  decide +kernel
def t94193 : CertTree := (.branch false t132681 [(4,t132682),(6,t132683),(8,t132684)])
theorem t94193_ok : checkTreeNode 12 85 11 [1,7,10,9,0,6,0,4,0,2,3] [] [] t94193 = true := by
  dsimp only [t94193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132681_ok,t132682_ok,t132683_ok,t132684_ok]
  decide +kernel
def t94192 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94192_ok : checkTreeNode 12 85 11 [1,7,0,9,0,6,0,4,0,2,3] [10] [] t94192 = true := by
  decide +kernel
def t94191 : CertTree := (.conflictDup 1 3 7 10)
theorem t94191_ok : checkTreeNode 12 85 11 [1,7,9,0,0,6,0,4,10,2,3] [] [] t94191 = true := by
  decide +kernel
def t94190 : CertTree := (.conflictDup 1 3 5 7)
theorem t94190_ok : checkTreeNode 12 85 11 [1,7,9,0,0,6,10,4,0,2,3] [] [] t94190 = true := by
  decide +kernel
def t94189 : CertTree := (.conflictDup 1 3 4 6)
theorem t94189_ok : checkTreeNode 12 85 11 [1,7,9,0,10,6,0,4,0,2,3] [] [] t94189 = true := by
  decide +kernel
def t94188 : CertTree := (.branch false t132677 [(4,t132678),(6,t132679),(8,t132680)])
theorem t94188_ok : checkTreeNode 12 85 11 [1,7,9,10,0,6,0,4,0,2,3] [] [] t94188 = true := by
  dsimp only [t94188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132677_ok,t132678_ok,t132679_ok,t132680_ok]
  decide +kernel
def t94187 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t94187_ok : checkTreeNode 12 85 11 [1,7,9,0,0,6,0,4,0,2,3] [10] [] t94187 = true := by
  decide +kernel
def t94186 : CertTree := (.conflictDup 5 7 8 11)
theorem t94186_ok : checkTreeNode 12 85 11 [1,0,9,0,6,8,7,4,10,2,3] [] [] t94186 = true := by
  decide +kernel
def t94185 : CertTree := (.conflictDup 2 4 5 8)
theorem t94185_ok : checkTreeNode 12 85 11 [1,0,9,10,6,8,7,4,0,2,3] [] [] t94185 = true := by
  decide +kernel
def t94184 : CertTree := (.conflictDup 0 2 6 8)
theorem t94184_ok : checkTreeNode 12 85 11 [1,10,9,0,6,8,7,4,0,2,3] [] [] t94184 = true := by
  decide +kernel
def t94183 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94183_ok : checkTreeNode 12 85 11 [1,0,9,0,6,8,7,4,0,2,3] [10] [] t94183 = true := by
  decide +kernel
def t94182 : CertTree := (.advance 6 8 t132676)
theorem t94182_ok : checkTreeNode 12 85 11 [1,9,0,0,6,8,7,4,0,2,3] [] [] t94182 = true := by
  dsimp only [t94182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132676_ok]
  decide +kernel
def t94181 : CertTree := (.conflictDup 4 6 8 11)
theorem t94181_ok : checkTreeNode 12 85 11 [1,0,8,0,6,9,7,4,10,2,3] [] [] t94181 = true := by
  decide +kernel
def t94180 : CertTree := (.conflictDup 3 5 5 7)
theorem t94180_ok : checkTreeNode 12 85 11 [1,0,8,10,6,9,7,4,0,2,3] [] [] t94180 = true := by
  decide +kernel
def t94179 : CertTree := (.conflictDup 0 2 6 8)
theorem t94179_ok : checkTreeNode 12 85 11 [1,10,8,0,6,9,7,4,0,2,3] [] [] t94179 = true := by
  decide +kernel
def t94178 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94178_ok : checkTreeNode 12 85 11 [1,0,8,0,6,9,7,4,0,2,3] [10] [] t94178 = true := by
  decide +kernel
def t94177 : CertTree := (.advance 6 8 t132675)
theorem t94177_ok : checkTreeNode 12 85 11 [1,9,8,0,6,0,7,4,0,2,3] [] [] t94177 = true := by
  dsimp only [t94177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132675_ok]
  decide +kernel
def t94176 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94176_ok : checkTreeNode 12 85 11 [1,8,0,0,6,0,7,4,10,2,3] [] [] t94176 = true := by
  decide +kernel
def t94175 : CertTree := (.advance 6 8 t132674)
theorem t94175_ok : checkTreeNode 12 85 11 [1,8,0,0,6,10,7,4,0,2,3] [] [] t94175 = true := by
  dsimp only [t94175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132674_ok]
  decide +kernel
def t94174 : CertTree := (.advance 6 8 t132673)
theorem t94174_ok : checkTreeNode 12 85 11 [1,8,0,10,6,0,7,4,0,2,3] [] [] t94174 = true := by
  dsimp only [t94174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132673_ok]
  decide +kernel
def t94173 : CertTree := (.advance 6 8 t132672)
theorem t94173_ok : checkTreeNode 12 85 11 [1,8,10,0,6,0,7,4,0,2,3] [] [] t94173 = true := by
  dsimp only [t94173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132672_ok]
  decide +kernel
def t94172 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94172_ok : checkTreeNode 12 85 11 [1,8,0,0,6,0,7,4,0,2,3] [10] [] t94172 = true := by
  decide +kernel
def t94171 : CertTree := (.conflictDup 5 7 8 11)
theorem t94171_ok : checkTreeNode 12 85 11 [1,0,9,0,6,7,8,4,10,2,3] [] [] t94171 = true := by
  decide +kernel
def t94170 : CertTree := (.conflictDup 2 4 5 8)
theorem t94170_ok : checkTreeNode 12 85 11 [1,0,9,10,6,7,8,4,0,2,3] [] [] t94170 = true := by
  decide +kernel
def t94169 : CertTree := (.conflictDup 1 3 5 8)
theorem t94169_ok : checkTreeNode 12 85 11 [1,10,9,0,6,7,8,4,0,2,3] [] [] t94169 = true := by
  decide +kernel
def t94168 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94168_ok : checkTreeNode 12 85 11 [1,0,9,0,6,7,8,4,0,2,3] [10] [] t94168 = true := by
  decide +kernel
def t94167 : CertTree := (.branch false t132668 [(2,t132669),(3,t132670),(8,t132671)])
theorem t94167_ok : checkTreeNode 12 85 11 [1,9,0,0,6,7,8,4,0,2,3] [] [] t94167 = true := by
  dsimp only [t94167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132668_ok,t132669_ok,t132670_ok,t132671_ok]
  decide +kernel
def t94166 : CertTree := (.branch false t132664 [(2,t132665),(6,t132666),(8,t132667)])
theorem t94166_ok : checkTreeNode 12 85 11 [1,9,0,8,6,7,0,4,0,2,3] [] [] t94166 = true := by
  dsimp only [t94166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132664_ok,t132665_ok,t132666_ok,t132667_ok]
  decide +kernel
def t94165 : CertTree := (.branch false t132660 [(3,t132661),(6,t132662),(8,t132663)])
theorem t94165_ok : checkTreeNode 12 85 11 [1,9,8,0,6,7,0,4,0,2,3] [] [] t94165 = true := by
  dsimp only [t94165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132660_ok,t132661_ok,t132662_ok,t132663_ok]
  decide +kernel
def t94164 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t94164_ok : checkTreeNode 12 85 11 [1,8,0,0,6,7,0,4,10,2,3] [] [] t94164 = true := by
  decide +kernel
def t94163 : CertTree := (.branch false t132656 [(2,t132657),(3,t132658),(8,t132659)])
theorem t94163_ok : checkTreeNode 12 85 11 [1,8,0,0,6,7,10,4,0,2,3] [] [] t94163 = true := by
  dsimp only [t94163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132656_ok,t132657_ok,t132658_ok,t132659_ok]
  decide +kernel
def t94162 : CertTree := (.branch false t132652 [(2,t132653),(6,t132654),(8,t132655)])
theorem t94162_ok : checkTreeNode 12 85 11 [1,8,0,10,6,7,0,4,0,2,3] [] [] t94162 = true := by
  dsimp only [t94162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132652_ok,t132653_ok,t132654_ok,t132655_ok]
  decide +kernel
def t94161 : CertTree := (.branch false t132648 [(3,t132649),(6,t132650),(8,t132651)])
theorem t94161_ok : checkTreeNode 12 85 11 [1,8,10,0,6,7,0,4,0,2,3] [] [] t94161 = true := by
  dsimp only [t94161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132648_ok,t132649_ok,t132650_ok,t132651_ok]
  decide +kernel
def t94160 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94160_ok : checkTreeNode 12 85 11 [1,8,0,0,6,7,0,4,0,2,3] [10] [] t94160 = true := by
  decide +kernel
def t94159 : CertTree := (.branch false t132644 [(2,t132645),(6,t132646),(8,t132647)])
theorem t94159_ok : checkTreeNode 12 85 11 [1,9,0,7,6,8,0,4,0,2,3] [] [] t94159 = true := by
  dsimp only [t94159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132644_ok,t132645_ok,t132646_ok,t132647_ok]
  decide +kernel
def t94158 : CertTree := (.dual 10001 [(1667,p 0x89a318a24318818c2),(3333,p 0x1134631418c6)] [])
theorem t94158_ok : checkTreeNode 12 85 11 [1,8,0,7,6,0,0,4,10,2,3] [] [] t94158 = true := by
  decide +kernel
def t94157 : CertTree := (.branch false t132640 [(2,t132641),(5,t132642),(8,t132643)])
theorem t94157_ok : checkTreeNode 12 85 11 [1,8,0,7,6,0,10,4,0,2,3] [] [] t94157 = true := by
  dsimp only [t94157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132640_ok,t132641_ok,t132642_ok,t132643_ok]
  decide +kernel
def t94156 : CertTree := (.branch false t132636 [(2,t132637),(6,t132638),(8,t132639)])
theorem t94156_ok : checkTreeNode 12 85 11 [1,8,0,7,6,10,0,4,0,2,3] [] [] t94156 = true := by
  dsimp only [t94156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132636_ok,t132637_ok,t132638_ok,t132639_ok]
  decide +kernel
def t94155 : CertTree := (.branch false t132632 [(5,t132633),(6,t132634),(8,t132635)])
theorem t94155_ok : checkTreeNode 12 85 11 [1,8,10,7,6,0,0,4,0,2,3] [] [] t94155 = true := by
  dsimp only [t94155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132632_ok,t132633_ok,t132634_ok,t132635_ok]
  decide +kernel
def t94154 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94154_ok : checkTreeNode 12 85 11 [1,8,0,7,6,0,0,4,0,2,3] [10] [] t94154 = true := by
  decide +kernel
def t94153 : CertTree := (.conflictDup 4 6 8 11)
theorem t94153_ok : checkTreeNode 12 85 11 [1,0,7,0,6,9,8,4,10,2,3] [] [] t94153 = true := by
  decide +kernel
def t94152 : CertTree := (.conflictDup 2 4 5 7)
theorem t94152_ok : checkTreeNode 12 85 11 [1,0,7,10,6,9,8,4,0,2,3] [] [] t94152 = true := by
  decide +kernel
def t94151 : CertTree := (.conflictDup 1 3 5 7)
theorem t94151_ok : checkTreeNode 12 85 11 [1,10,7,0,6,9,8,4,0,2,3] [] [] t94151 = true := by
  decide +kernel
def t94150 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94150_ok : checkTreeNode 12 85 11 [1,0,7,0,6,9,8,4,0,2,3] [10] [] t94150 = true := by
  decide +kernel
def t94149 : CertTree := (.branch false t132628 [(3,t132629),(5,t132630),(8,t132631)])
theorem t94149_ok : checkTreeNode 12 85 11 [1,9,7,0,6,0,8,4,0,2,3] [] [] t94149 = true := by
  dsimp only [t94149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132628_ok,t132629_ok,t132630_ok,t132631_ok]
  decide +kernel
def t94148 : CertTree := (.conflictDup 4 6 7 9)
theorem t94148_ok : checkTreeNode 12 85 11 [1,0,7,0,6,8,9,4,10,2,3] [] [] t94148 = true := by
  decide +kernel
def t94147 : CertTree := (.conflictDup 2 4 5 7)
theorem t94147_ok : checkTreeNode 12 85 11 [1,0,7,10,6,8,9,4,0,2,3] [] [] t94147 = true := by
  decide +kernel
def t94146 : CertTree := (.conflictDup 1 3 5 7)
theorem t94146_ok : checkTreeNode 12 85 11 [1,10,7,0,6,8,9,4,0,2,3] [] [] t94146 = true := by
  decide +kernel
def t94145 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94145_ok : checkTreeNode 12 85 11 [1,0,7,0,6,8,9,4,0,2,3] [10] [] t94145 = true := by
  decide +kernel
def t94144 : CertTree := (.branch false t132624 [(3,t132625),(6,t132626),(8,t132627)])
theorem t94144_ok : checkTreeNode 12 85 11 [1,9,7,0,6,8,0,4,0,2,3] [] [] t94144 = true := by
  dsimp only [t94144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132624_ok,t132625_ok,t132626_ok,t132627_ok]
  decide +kernel
def t94143 : CertTree := (.conflictDup 1 3 8 11)
theorem t94143_ok : checkTreeNode 12 85 11 [1,8,7,0,6,0,0,4,10,2,3] [] [] t94143 = true := by
  decide +kernel
def t94142 : CertTree := (.branch false t132620 [(3,t132621),(5,t132622),(8,t132623)])
theorem t94142_ok : checkTreeNode 12 85 11 [1,8,7,0,6,0,10,4,0,2,3] [] [] t94142 = true := by
  dsimp only [t94142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132620_ok,t132621_ok,t132622_ok,t132623_ok]
  decide +kernel
def t94141 : CertTree := (.conflictDup 0 3 4 6)
theorem t94141_ok : checkTreeNode 12 85 11 [1,8,7,0,6,10,0,4,0,2,3] [] [] t94141 = true := by
  decide +kernel
def t94140 : CertTree := (.conflictDup 0 3 3 5)
theorem t94140_ok : checkTreeNode 12 85 11 [1,8,7,10,6,0,0,4,0,2,3] [] [] t94140 = true := by
  decide +kernel
def t94139 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t94139_ok : checkTreeNode 12 85 11 [1,8,7,0,6,0,0,4,0,2,3] [10] [] t94139 = true := by
  decide +kernel
def t57338 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t57338_ok : checkTreeNode 12 85 10 [1,7,0,0,0,6,0,4,9,2,3] [] [] t57338 = true := by
  decide +kernel
def t57337 : CertTree := (.branch false t94202 [(2,t94203),(3,t94204),(4,t94205),(8,t94206)])
theorem t57337_ok : checkTreeNode 12 85 10 [1,7,0,0,0,6,9,4,0,2,3] [] [] t57337 = true := by
  dsimp only [t57337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94202_ok,t94203_ok,t94204_ok,t94205_ok,t94206_ok]
  decide +kernel
def t57336 : CertTree := (.branch false t94197 [(2,t94198),(3,t94199),(6,t94200),(8,t94201)])
theorem t57336_ok : checkTreeNode 12 85 10 [1,7,0,0,9,6,0,4,0,2,3] [] [] t57336 = true := by
  dsimp only [t57336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94197_ok,t94198_ok,t94199_ok,t94200_ok,t94201_ok]
  decide +kernel
def t57335 : CertTree := (.branch false t94192 [(2,t94193),(4,t94194),(6,t94195),(8,t94196)])
theorem t57335_ok : checkTreeNode 12 85 10 [1,7,0,9,0,6,0,4,0,2,3] [] [] t57335 = true := by
  dsimp only [t57335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94192_ok,t94193_ok,t94194_ok,t94195_ok,t94196_ok]
  decide +kernel
def t57334 : CertTree := (.branch false t94187 [(3,t94188),(4,t94189),(6,t94190),(8,t94191)])
theorem t57334_ok : checkTreeNode 12 85 10 [1,7,9,0,0,6,0,4,0,2,3] [] [] t57334 = true := by
  dsimp only [t57334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94187_ok,t94188_ok,t94189_ok,t94190_ok,t94191_ok]
  decide +kernel
def t57333 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t57333_ok : checkTreeNode 12 85 10 [1,7,0,0,0,6,0,4,0,2,3] [9] [] t57333 = true := by
  decide +kernel
def t57332 : CertTree := (.conflictDup 4 6 8 11)
theorem t57332_ok : checkTreeNode 12 85 10 [1,0,0,0,6,8,7,4,9,2,3] [] [] t57332 = true := by
  decide +kernel
def t57331 : CertTree := (.conflictDup 3 5 5 7)
theorem t57331_ok : checkTreeNode 12 85 10 [1,0,0,9,6,8,7,4,0,2,3] [] [] t57331 = true := by
  decide +kernel
def t57330 : CertTree := (.branch false t94183 [(1,t94184),(3,t94185),(8,t94186)])
theorem t57330_ok : checkTreeNode 12 85 10 [1,0,9,0,6,8,7,4,0,2,3] [] [] t57330 = true := by
  dsimp only [t57330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94183_ok,t94184_ok,t94185_ok,t94186_ok]
  decide +kernel
def t57329 : CertTree := (.advance 0 2 t94182)
theorem t57329_ok : checkTreeNode 12 85 10 [1,9,0,0,6,8,7,4,0,2,3] [] [] t57329 = true := by
  dsimp only [t57329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94182_ok]
  decide +kernel
def t57328 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t57328_ok : checkTreeNode 12 85 10 [1,0,0,0,6,8,7,4,0,2,3] [9] [] t57328 = true := by
  decide +kernel
def t57327 : CertTree := (.conflictDup 6 8 8 10)
theorem t57327_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,7,4,9,2,3] [] [] t57327 = true := by
  decide +kernel
def t57326 : CertTree := (.branch false t94178 [(1,t94179),(3,t94180),(8,t94181)])
theorem t57326_ok : checkTreeNode 12 85 10 [1,0,8,0,6,9,7,4,0,2,3] [] [] t57326 = true := by
  dsimp only [t57326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94178_ok,t94179_ok,t94180_ok,t94181_ok]
  decide +kernel
def t57325 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57325_ok : checkTreeNode 12 85 10 [1,0,8,9,6,0,7,4,0,2,3] [] [] t57325 = true := by
  decide +kernel
def t57324 : CertTree := (.advance 0 2 t94177)
theorem t57324_ok : checkTreeNode 12 85 10 [1,9,8,0,6,0,7,4,0,2,3] [] [] t57324 = true := by
  dsimp only [t57324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94177_ok]
  decide +kernel
def t57323 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57323_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,7,4,0,2,3] [9] [] t57323 = true := by
  decide +kernel
def t57322 : CertTree := (.branch false t94172 [(2,t94173),(3,t94174),(5,t94175),(8,t94176)])
theorem t57322_ok : checkTreeNode 12 85 10 [1,8,0,0,6,0,7,4,0,2,3] [] [] t57322 = true := by
  dsimp only [t57322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94172_ok,t94173_ok,t94174_ok,t94175_ok,t94176_ok]
  decide +kernel
def t57321 : CertTree := (.conflictDup 5 7 7 10)
theorem t57321_ok : checkTreeNode 12 85 10 [1,0,0,0,6,7,8,4,9,2,3] [] [] t57321 = true := by
  decide +kernel
def t57320 : CertTree := (.conflictDup 3 5 5 7)
theorem t57320_ok : checkTreeNode 12 85 10 [1,0,0,9,6,7,8,4,0,2,3] [] [] t57320 = true := by
  decide +kernel
def t57319 : CertTree := (.branch false t94168 [(1,t94169),(3,t94170),(8,t94171)])
theorem t57319_ok : checkTreeNode 12 85 10 [1,0,9,0,6,7,8,4,0,2,3] [] [] t57319 = true := by
  dsimp only [t57319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94168_ok,t94169_ok,t94170_ok,t94171_ok]
  decide +kernel
def t57318 : CertTree := (.advance 0 2 t94167)
theorem t57318_ok : checkTreeNode 12 85 10 [1,9,0,0,6,7,8,4,0,2,3] [] [] t57318 = true := by
  dsimp only [t57318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94167_ok]
  decide +kernel
def t57317 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t57317_ok : checkTreeNode 12 85 10 [1,0,0,0,6,7,8,4,0,2,3] [9] [] t57317 = true := by
  decide +kernel
def t57316 : CertTree := (.conflictDup 3 5 8 11)
theorem t57316_ok : checkTreeNode 12 85 10 [1,0,0,8,6,7,0,4,9,2,3] [] [] t57316 = true := by
  decide +kernel
def t57315 : CertTree := (.conflictDup 4 6 6 8)
theorem t57315_ok : checkTreeNode 12 85 10 [1,0,0,8,6,7,9,4,0,2,3] [] [] t57315 = true := by
  decide +kernel
def t57314 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t57314_ok : checkTreeNode 12 85 10 [1,0,9,8,6,7,0,4,0,2,3] [] [] t57314 = true := by
  decide +kernel
def t57313 : CertTree := (.advance 0 2 t94166)
theorem t57313_ok : checkTreeNode 12 85 10 [1,9,0,8,6,7,0,4,0,2,3] [] [] t57313 = true := by
  dsimp only [t57313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94166_ok]
  decide +kernel
def t57312 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t57312_ok : checkTreeNode 12 85 10 [1,0,0,8,6,7,0,4,0,2,3] [9] [] t57312 = true := by
  decide +kernel
def t57311 : CertTree := (.conflictDup 4 6 7 9)
theorem t57311_ok : checkTreeNode 12 85 10 [1,0,8,0,6,7,0,4,9,2,3] [] [] t57311 = true := by
  decide +kernel
def t57310 : CertTree := (.conflictDup 4 6 6 8)
theorem t57310_ok : checkTreeNode 12 85 10 [1,0,8,0,6,7,9,4,0,2,3] [] [] t57310 = true := by
  decide +kernel
def t57309 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t57309_ok : checkTreeNode 12 85 10 [1,0,8,9,6,7,0,4,0,2,3] [] [] t57309 = true := by
  decide +kernel
def t57308 : CertTree := (.advance 0 2 t94165)
theorem t57308_ok : checkTreeNode 12 85 10 [1,9,8,0,6,7,0,4,0,2,3] [] [] t57308 = true := by
  dsimp only [t57308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94165_ok]
  decide +kernel
def t57307 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t57307_ok : checkTreeNode 12 85 10 [1,0,8,0,6,7,0,4,0,2,3] [9] [] t57307 = true := by
  decide +kernel
def t57306 : CertTree := (.branch false t94160 [(2,t94161),(3,t94162),(6,t94163),(8,t94164)])
theorem t57306_ok : checkTreeNode 12 85 10 [1,8,0,0,6,7,0,4,0,2,3] [] [] t57306 = true := by
  dsimp only [t57306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94160_ok,t94161_ok,t94162_ok,t94163_ok,t94164_ok]
  decide +kernel
def t57305 : CertTree := (.conflictDup 4 6 8 11)
theorem t57305_ok : checkTreeNode 12 85 10 [1,0,0,7,6,8,0,4,9,2,3] [] [] t57305 = true := by
  decide +kernel
def t57304 : CertTree := (.conflictDup 3 5 6 8)
theorem t57304_ok : checkTreeNode 12 85 10 [1,0,0,7,6,8,9,4,0,2,3] [] [] t57304 = true := by
  decide +kernel
def t57303 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t57303_ok : checkTreeNode 12 85 10 [1,0,9,7,6,8,0,4,0,2,3] [] [] t57303 = true := by
  decide +kernel
def t57302 : CertTree := (.advance 0 2 t94159)
theorem t57302_ok : checkTreeNode 12 85 10 [1,9,0,7,6,8,0,4,0,2,3] [] [] t57302 = true := by
  dsimp only [t57302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94159_ok]
  decide +kernel
def t57301 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t57301_ok : checkTreeNode 12 85 10 [1,0,0,7,6,8,0,4,0,2,3] [9] [] t57301 = true := by
  decide +kernel
def t57300 : CertTree := (.branch false t94154 [(2,t94155),(5,t94156),(6,t94157),(8,t94158)])
theorem t57300_ok : checkTreeNode 12 85 10 [1,8,0,7,6,0,0,4,0,2,3] [] [] t57300 = true := by
  dsimp only [t57300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94154_ok,t94155_ok,t94156_ok,t94157_ok,t94158_ok]
  decide +kernel
def t57299 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57299_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,8,4,9,2,3] [] [] t57299 = true := by
  decide +kernel
def t57298 : CertTree := (.branch false t94150 [(1,t94151),(3,t94152),(8,t94153)])
theorem t57298_ok : checkTreeNode 12 85 10 [1,0,7,0,6,9,8,4,0,2,3] [] [] t57298 = true := by
  dsimp only [t57298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94150_ok,t94151_ok,t94152_ok,t94153_ok]
  decide +kernel
def t57297 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57297_ok : checkTreeNode 12 85 10 [1,0,7,9,6,0,8,4,0,2,3] [] [] t57297 = true := by
  decide +kernel
def t57296 : CertTree := (.advance 0 2 t94149)
theorem t57296_ok : checkTreeNode 12 85 10 [1,9,7,0,6,0,8,4,0,2,3] [] [] t57296 = true := by
  dsimp only [t57296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94149_ok]
  decide +kernel
def t57295 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57295_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,8,4,0,2,3] [9] [] t57295 = true := by
  decide +kernel
def t57294 : CertTree := (.conflictDup 4 6 8 11)
theorem t57294_ok : checkTreeNode 12 85 10 [1,0,7,0,6,8,0,4,9,2,3] [] [] t57294 = true := by
  decide +kernel
def t57293 : CertTree := (.branch false t94145 [(1,t94146),(3,t94147),(8,t94148)])
theorem t57293_ok : checkTreeNode 12 85 10 [1,0,7,0,6,8,9,4,0,2,3] [] [] t57293 = true := by
  dsimp only [t57293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94145_ok,t94146_ok,t94147_ok,t94148_ok]
  decide +kernel
def t57292 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t57292_ok : checkTreeNode 12 85 10 [1,0,7,9,6,8,0,4,0,2,3] [] [] t57292 = true := by
  decide +kernel
def t57291 : CertTree := (.advance 0 2 t94144)
theorem t57291_ok : checkTreeNode 12 85 10 [1,9,7,0,6,8,0,4,0,2,3] [] [] t57291 = true := by
  dsimp only [t57291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94144_ok]
  decide +kernel
def t57290 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t57290_ok : checkTreeNode 12 85 10 [1,0,7,0,6,8,0,4,0,2,3] [9] [] t57290 = true := by
  decide +kernel
def t57289 : CertTree := (.branch false t94139 [(3,t94140),(5,t94141),(6,t94142),(8,t94143)])
theorem t57289_ok : checkTreeNode 12 85 10 [1,8,7,0,6,0,0,4,0,2,3] [] [] t57289 = true := by
  dsimp only [t57289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94139_ok,t94140_ok,t94141_ok,t94142_ok,t94143_ok]
  decide +kernel
def t30594 : CertTree := (.branch false t57333 [(2,t57334),(3,t57335),(4,t57336),(6,t57337),(8,t57338)])
theorem t30594_ok : checkTreeNode 12 85 9 [1,7,0,0,0,6,0,4,0,2,3] [] [] t30594 = true := by
  dsimp only [t30594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57333_ok,t57334_ok,t57335_ok,t57336_ok,t57337_ok,t57338_ok]
  decide +kernel
def t30593 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t30593_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,7,4,8,2,3] [] [] t30593 = true := by
  decide +kernel
def t30592 : CertTree := (.branch false t57328 [(1,t57329),(2,t57330),(3,t57331),(8,t57332)])
theorem t30592_ok : checkTreeNode 12 85 9 [1,0,0,0,6,8,7,4,0,2,3] [] [] t30592 = true := by
  dsimp only [t30592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57328_ok,t57329_ok,t57330_ok,t57331_ok,t57332_ok]
  decide +kernel
def t30591 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30591_ok : checkTreeNode 12 85 9 [1,0,0,8,6,0,7,4,0,2,3] [] [] t30591 = true := by
  decide +kernel
def t30590 : CertTree := (.branch false t57323 [(1,t57324),(3,t57325),(5,t57326),(8,t57327)])
theorem t30590_ok : checkTreeNode 12 85 9 [1,0,8,0,6,0,7,4,0,2,3] [] [] t30590 = true := by
  dsimp only [t30590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57323_ok,t57324_ok,t57325_ok,t57326_ok,t57327_ok]
  decide +kernel
def t30589 : CertTree := (.advance 0 2 t57322)
theorem t30589_ok : checkTreeNode 12 85 9 [1,8,0,0,6,0,7,4,0,2,3] [] [] t30589 = true := by
  dsimp only [t30589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57322_ok]
  decide +kernel
def t30588 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t30588_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,7,4,0,2,3] [8] [] t30588 = true := by
  decide +kernel
def t30587 : CertTree := (.conflictDup 4 6 8 11)
theorem t30587_ok : checkTreeNode 12 85 9 [1,0,0,0,6,7,0,4,8,2,3] [] [] t30587 = true := by
  decide +kernel
def t30586 : CertTree := (.branch false t57317 [(1,t57318),(2,t57319),(3,t57320),(8,t57321)])
theorem t30586_ok : checkTreeNode 12 85 9 [1,0,0,0,6,7,8,4,0,2,3] [] [] t30586 = true := by
  dsimp only [t30586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57317_ok,t57318_ok,t57319_ok,t57320_ok,t57321_ok]
  decide +kernel
def t30585 : CertTree := (.branch false t57312 [(1,t57313),(2,t57314),(6,t57315),(8,t57316)])
theorem t30585_ok : checkTreeNode 12 85 9 [1,0,0,8,6,7,0,4,0,2,3] [] [] t30585 = true := by
  dsimp only [t30585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57312_ok,t57313_ok,t57314_ok,t57315_ok,t57316_ok]
  decide +kernel
def t30584 : CertTree := (.branch false t57307 [(1,t57308),(3,t57309),(6,t57310),(8,t57311)])
theorem t30584_ok : checkTreeNode 12 85 9 [1,0,8,0,6,7,0,4,0,2,3] [] [] t30584 = true := by
  dsimp only [t30584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57307_ok,t57308_ok,t57309_ok,t57310_ok,t57311_ok]
  decide +kernel
def t30583 : CertTree := (.advance 0 2 t57306)
theorem t30583_ok : checkTreeNode 12 85 9 [1,8,0,0,6,7,0,4,0,2,3] [] [] t30583 = true := by
  dsimp only [t30583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57306_ok]
  decide +kernel
def t30582 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t30582_ok : checkTreeNode 12 85 9 [1,0,0,0,6,7,0,4,0,2,3] [8] [] t30582 = true := by
  decide +kernel
def t30581 : CertTree := (.conflictDup 3 5 8 11)
theorem t30581_ok : checkTreeNode 12 85 9 [1,0,0,7,6,0,0,4,8,2,3] [] [] t30581 = true := by
  decide +kernel
def t30580 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30580_ok : checkTreeNode 12 85 9 [1,0,0,7,6,0,8,4,0,2,3] [] [] t30580 = true := by
  decide +kernel
def t30579 : CertTree := (.branch false t57301 [(1,t57302),(2,t57303),(6,t57304),(8,t57305)])
theorem t30579_ok : checkTreeNode 12 85 9 [1,0,0,7,6,8,0,4,0,2,3] [] [] t30579 = true := by
  dsimp only [t30579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57301_ok,t57302_ok,t57303_ok,t57304_ok,t57305_ok]
  decide +kernel
def t30578 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t30578_ok : checkTreeNode 12 85 9 [1,0,8,7,6,0,0,4,0,2,3] [] [] t30578 = true := by
  decide +kernel
def t30577 : CertTree := (.advance 0 2 t57300)
theorem t30577_ok : checkTreeNode 12 85 9 [1,8,0,7,6,0,0,4,0,2,3] [] [] t30577 = true := by
  dsimp only [t30577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57300_ok]
  decide +kernel
def t30576 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t30576_ok : checkTreeNode 12 85 9 [1,0,0,7,6,0,0,4,0,2,3] [8] [] t30576 = true := by
  decide +kernel
def t30575 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t30575_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,0,4,8,2,3] [] [] t30575 = true := by
  decide +kernel
def t30574 : CertTree := (.branch false t57295 [(1,t57296),(3,t57297),(5,t57298),(8,t57299)])
theorem t30574_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,8,4,0,2,3] [] [] t30574 = true := by
  dsimp only [t30574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57295_ok,t57296_ok,t57297_ok,t57298_ok,t57299_ok]
  decide +kernel
def t30573 : CertTree := (.branch false t57290 [(1,t57291),(3,t57292),(6,t57293),(8,t57294)])
theorem t30573_ok : checkTreeNode 12 85 9 [1,0,7,0,6,8,0,4,0,2,3] [] [] t30573 = true := by
  dsimp only [t30573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57290_ok,t57291_ok,t57292_ok,t57293_ok,t57294_ok]
  decide +kernel
def t30572 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t30572_ok : checkTreeNode 12 85 9 [1,0,7,8,6,0,0,4,0,2,3] [] [] t30572 = true := by
  decide +kernel
def t30571 : CertTree := (.advance 0 2 t57289)
theorem t30571_ok : checkTreeNode 12 85 9 [1,8,7,0,6,0,0,4,0,2,3] [] [] t30571 = true := by
  dsimp only [t30571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57289_ok]
  decide +kernel
def t30570 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t30570_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,0,4,0,2,3] [8] [] t30570 = true := by
  decide +kernel
def t15401 : CertTree := (.advance 0 2 t30594)
theorem t15401_ok : checkTreeNode 12 85 8 [1,7,0,0,0,6,0,4,0,2,3] [] [] t15401 = true := by
  dsimp only [t15401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30594_ok]
  decide +kernel
def t15400 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t15400_ok : checkTreeNode 12 85 8 [1,0,0,0,0,6,0,4,0,2,3] [7] [] t15400 = true := by
  decide +kernel
def t15399 : CertTree := (.dual 10001 [(234,p 0x5d71cc51e6922082),(351,p 0x54f1cc51a5922082),(351,p 0x4cf1cc51a58e1882),(204,p 0x4cf1cc51a48e1882),(410,p 0x3cf18c51648e1882),(146,p 0x3cf18c51648a1082),(29,p 0x3cf18c51638a1082),(1140,p 0xf18c61238a1082)] [])
theorem t15399_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,0,4,7,2,3] [] [] t15399 = true := by
  decide +kernel
def t15398 : CertTree := (.branch false t30588 [(1,t30589),(2,t30590),(3,t30591),(5,t30592),(8,t30593)])
theorem t15398_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,7,4,0,2,3] [] [] t15398 = true := by
  dsimp only [t15398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30588_ok,t30589_ok,t30590_ok,t30591_ok,t30592_ok,t30593_ok]
  decide +kernel
def t15397 : CertTree := (.branch false t30582 [(1,t30583),(2,t30584),(3,t30585),(6,t30586),(8,t30587)])
theorem t15397_ok : checkTreeNode 12 85 8 [1,0,0,0,6,7,0,4,0,2,3] [] [] t15397 = true := by
  dsimp only [t15397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30582_ok,t30583_ok,t30584_ok,t30585_ok,t30586_ok,t30587_ok]
  decide +kernel
def t15396 : CertTree := (.branch false t30576 [(1,t30577),(2,t30578),(5,t30579),(6,t30580),(8,t30581)])
theorem t15396_ok : checkTreeNode 12 85 8 [1,0,0,7,6,0,0,4,0,2,3] [] [] t15396 = true := by
  dsimp only [t15396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30576_ok,t30577_ok,t30578_ok,t30579_ok,t30580_ok,t30581_ok]
  decide +kernel
def t15395 : CertTree := (.branch false t30570 [(1,t30571),(3,t30572),(5,t30573),(6,t30574),(8,t30575)])
theorem t15395_ok : checkTreeNode 12 85 8 [1,0,7,0,6,0,0,4,0,2,3] [] [] t15395 = true := by
  dsimp only [t15395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30570_ok,t30571_ok,t30572_ok,t30573_ok,t30574_ok,t30575_ok]
  decide +kernel
end Pure12L85
