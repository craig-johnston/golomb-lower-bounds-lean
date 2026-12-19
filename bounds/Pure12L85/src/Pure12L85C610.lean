import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t197148 : CertTree := (.conflictDup 0 3 8 11)
theorem t197148_ok : checkTreeNode 12 85 14 [1,11,6,4,0,9,7,8,13,3,2] [] [] t197148 = true := by
  decide +kernel
def t197147 : CertTree := (.conflictDup 0 4 4 6)
theorem t197147_ok : checkTreeNode 12 85 14 [1,11,6,4,13,9,7,8,0,3,2] [] [] t197147 = true := by
  decide +kernel
def t197146 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197146_ok : checkTreeNode 12 85 14 [1,11,6,4,0,9,7,8,0,3,2] [13] [] t197146 = true := by
  decide +kernel
def t197145 : CertTree := (.conflictDup 0 3 8 11)
theorem t197145_ok : checkTreeNode 12 85 14 [1,11,6,4,0,8,7,9,13,3,2] [] [] t197145 = true := by
  decide +kernel
def t197144 : CertTree := (.conflictDup 1 4 4 6)
theorem t197144_ok : checkTreeNode 12 85 14 [1,11,6,4,13,8,7,9,0,3,2] [] [] t197144 = true := by
  decide +kernel
def t197143 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197143_ok : checkTreeNode 12 85 14 [1,11,6,4,0,8,7,9,0,3,2] [13] [] t197143 = true := by
  decide +kernel
def t177236 : CertTree := (.dual 10000 [(60,p 0x1e39481ca3162882),(181,p 0x1e39481ca3122082),(1205,p 0x1e314814a3122082),(120,p 0xd14a4122082),(121,p 0x14a50e1882)] [])
theorem t177236_ok : checkTreeNode 12 85 13 [1,0,6,4,0,9,7,12,8,3,2] [] [] t177236 = true := by
  decide +kernel
def t177235 : CertTree := (.conflictDup 3 5 5 7)
theorem t177235_ok : checkTreeNode 12 85 13 [1,0,6,4,12,9,7,0,8,3,2] [] [] t177235 = true := by
  decide +kernel
def t177234 : CertTree := (.conflictDup 0 2 8 11)
theorem t177234_ok : checkTreeNode 12 85 13 [1,12,6,4,0,9,7,0,8,3,2] [] [] t177234 = true := by
  decide +kernel
def t177233 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t177233_ok : checkTreeNode 12 85 13 [1,0,6,4,0,9,7,0,8,3,2] [12] [] t177233 = true := by
  decide +kernel
def t177232 : CertTree := (.branch false t197146 [(4,t197147),(8,t197148)])
theorem t177232_ok : checkTreeNode 12 85 13 [1,11,6,4,0,9,7,8,0,3,2] [] [] t177232 = true := by
  dsimp only [t177232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197146_ok,t197147_ok,t197148_ok]
  decide +kernel
def t177231 : CertTree := (.branch false t197143 [(4,t197144),(8,t197145)])
theorem t177231_ok : checkTreeNode 12 85 13 [1,11,6,4,0,8,7,9,0,3,2] [] [] t177231 = true := by
  dsimp only [t177231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197143_ok,t197144_ok,t197145_ok]
  decide +kernel
def t177230 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t177230_ok : checkTreeNode 12 85 13 [1,0,6,4,0,7,9,12,8,3,2] [] [] t177230 = true := by
  decide +kernel
def t177229 : CertTree := (.conflictDup 3 5 5 7)
theorem t177229_ok : checkTreeNode 12 85 13 [1,0,6,4,12,7,9,0,8,3,2] [] [] t177229 = true := by
  decide +kernel
def t177228 : CertTree := (.conflictDup 0 2 8 11)
theorem t177228_ok : checkTreeNode 12 85 13 [1,12,6,4,0,7,9,0,8,3,2] [] [] t177228 = true := by
  decide +kernel
def t177227 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t177227_ok : checkTreeNode 12 85 13 [1,0,6,4,0,7,9,0,8,3,2] [12] [] t177227 = true := by
  decide +kernel
def t144251 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t144251_ok : checkTreeNode 12 85 12 [1,0,6,4,0,9,8,7,11,3,2] [] [] t144251 = true := by
  decide +kernel
def t144250 : CertTree := (.conflictDup 3 5 6 8)
theorem t144250_ok : checkTreeNode 12 85 12 [1,0,6,4,11,9,8,7,0,3,2] [] [] t144250 = true := by
  decide +kernel
def t144249 : CertTree := (.conflictDup 1 3 5 7)
theorem t144249_ok : checkTreeNode 12 85 12 [1,11,6,4,0,9,8,7,0,3,2] [] [] t144249 = true := by
  decide +kernel
def t144248 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144248_ok : checkTreeNode 12 85 12 [1,0,6,4,0,9,8,7,0,3,2] [11] [] t144248 = true := by
  decide +kernel
def t144247 : CertTree := (.conflictDup 6 8 8 11)
theorem t144247_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,9,7,11,3,2] [] [] t144247 = true := by
  decide +kernel
def t144246 : CertTree := (.dual 8 [(1,p 0x2e5a502927162882)] [])
theorem t144246_ok : checkTreeNode 12 85 12 [1,0,6,4,11,8,9,7,0,3,2] [] [] t144246 = true := by
  decide +kernel
def t144245 : CertTree := (.conflictDup 1 3 5 7)
theorem t144245_ok : checkTreeNode 12 85 12 [1,11,6,4,0,8,9,7,0,3,2] [] [] t144245 = true := by
  decide +kernel
def t144244 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144244_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,9,7,0,3,2] [11] [] t144244 = true := by
  decide +kernel
def t144243 : CertTree := (.branch false t177233 [(1,t177234),(4,t177235),(7,t177236)])
theorem t144243_ok : checkTreeNode 12 85 12 [1,0,6,4,0,9,7,0,8,3,2] [] [] t144243 = true := by
  dsimp only [t144243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177233_ok,t177234_ok,t177235_ok,t177236_ok]
  decide +kernel
def t144242 : CertTree := (.conflictDup 5 7 8 11)
theorem t144242_ok : checkTreeNode 12 85 12 [1,0,6,4,0,9,7,8,11,3,2] [] [] t144242 = true := by
  decide +kernel
def t144241 : CertTree := (.conflictDup 3 5 6 8)
theorem t144241_ok : checkTreeNode 12 85 12 [1,0,6,4,11,9,7,8,0,3,2] [] [] t144241 = true := by
  decide +kernel
def t144240 : CertTree := (.advance 0 2 t177232)
theorem t144240_ok : checkTreeNode 12 85 12 [1,11,6,4,0,9,7,8,0,3,2] [] [] t144240 = true := by
  dsimp only [t144240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177232_ok]
  decide +kernel
def t144239 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144239_ok : checkTreeNode 12 85 12 [1,0,6,4,0,9,7,8,0,3,2] [11] [] t144239 = true := by
  decide +kernel
def t144238 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t144238_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,7,11,9,3,2] [] [] t144238 = true := by
  decide +kernel
def t144237 : CertTree := (.conflictDup 3 5 5 7)
theorem t144237_ok : checkTreeNode 12 85 12 [1,0,6,4,11,8,7,0,9,3,2] [] [] t144237 = true := by
  decide +kernel
def t144236 : CertTree := (.conflictDup 0 2 8 10)
theorem t144236_ok : checkTreeNode 12 85 12 [1,11,6,4,0,8,7,0,9,3,2] [] [] t144236 = true := by
  decide +kernel
def t144235 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t144235_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,7,0,9,3,2] [11] [] t144235 = true := by
  decide +kernel
def t144234 : CertTree := (.conflictDup 6 8 8 11)
theorem t144234_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,7,9,11,3,2] [] [] t144234 = true := by
  decide +kernel
def t144233 : CertTree := (.conflictDup 3 5 5 7)
theorem t144233_ok : checkTreeNode 12 85 12 [1,0,6,4,11,8,7,9,0,3,2] [] [] t144233 = true := by
  decide +kernel
def t144232 : CertTree := (.advance 0 2 t177231)
theorem t144232_ok : checkTreeNode 12 85 12 [1,11,6,4,0,8,7,9,0,3,2] [] [] t144232 = true := by
  dsimp only [t144232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177231_ok]
  decide +kernel
def t144231 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144231_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,7,9,0,3,2] [11] [] t144231 = true := by
  decide +kernel
def t144230 : CertTree := (.branch false t177227 [(1,t177228),(4,t177229),(7,t177230)])
theorem t144230_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,9,0,8,3,2] [] [] t144230 = true := by
  dsimp only [t144230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177227_ok,t177228_ok,t177229_ok,t177230_ok]
  decide +kernel
def t144229 : CertTree := (.conflictDup 5 7 8 11)
theorem t144229_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,9,8,11,3,2] [] [] t144229 = true := by
  decide +kernel
def t144228 : CertTree := (.dual 8 [(1,p 0x2e5a502927162882)] [])
theorem t144228_ok : checkTreeNode 12 85 12 [1,0,6,4,11,7,9,8,0,3,2] [] [] t144228 = true := by
  decide +kernel
def t144227 : CertTree := (.conflictDup 1 3 6 8)
theorem t144227_ok : checkTreeNode 12 85 12 [1,11,6,4,0,7,9,8,0,3,2] [] [] t144227 = true := by
  decide +kernel
def t144226 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144226_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,9,8,0,3,2] [11] [] t144226 = true := by
  decide +kernel
def t144225 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t144225_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,8,11,9,3,2] [] [] t144225 = true := by
  decide +kernel
def t144224 : CertTree := (.conflictDup 3 5 5 7)
theorem t144224_ok : checkTreeNode 12 85 12 [1,0,6,4,11,7,8,0,9,3,2] [] [] t144224 = true := by
  decide +kernel
def t144223 : CertTree := (.conflictDup 0 2 8 10)
theorem t144223_ok : checkTreeNode 12 85 12 [1,11,6,4,0,7,8,0,9,3,2] [] [] t144223 = true := by
  decide +kernel
def t144222 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t144222_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,8,0,9,3,2] [11] [] t144222 = true := by
  decide +kernel
def t144221 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t144221_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,8,9,11,3,2] [] [] t144221 = true := by
  decide +kernel
def t144220 : CertTree := (.conflictDup 3 5 5 7)
theorem t144220_ok : checkTreeNode 12 85 12 [1,0,6,4,11,7,8,9,0,3,2] [] [] t144220 = true := by
  decide +kernel
def t144219 : CertTree := (.conflictDup 1 3 6 8)
theorem t144219_ok : checkTreeNode 12 85 12 [1,11,6,4,0,7,8,9,0,3,2] [] [] t144219 = true := by
  decide +kernel
def t144218 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144218_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,8,9,0,3,2] [11] [] t144218 = true := by
  decide +kernel
def t105243 : CertTree := (.branch false t144248 [(1,t144249),(4,t144250),(8,t144251)])
theorem t105243_ok : checkTreeNode 12 85 11 [1,0,6,4,0,9,8,7,0,3,2] [] [] t105243 = true := by
  dsimp only [t105243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144248_ok,t144249_ok,t144250_ok,t144251_ok]
  decide +kernel
def t105242 : CertTree := (.branch false t144244 [(1,t144245),(4,t144246),(8,t144247)])
theorem t105242_ok : checkTreeNode 12 85 11 [1,0,6,4,0,8,9,7,0,3,2] [] [] t105242 = true := by
  dsimp only [t105242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144244_ok,t144245_ok,t144246_ok,t144247_ok]
  decide +kernel
def t105241 : CertTree := (.advance 8 10 t144243)
theorem t105241_ok : checkTreeNode 12 85 11 [1,0,6,4,0,9,7,0,8,3,2] [] [] t105241 = true := by
  dsimp only [t105241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144243_ok]
  decide +kernel
def t105240 : CertTree := (.branch false t144239 [(1,t144240),(4,t144241),(8,t144242)])
theorem t105240_ok : checkTreeNode 12 85 11 [1,0,6,4,0,9,7,8,0,3,2] [] [] t105240 = true := by
  dsimp only [t105240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144239_ok,t144240_ok,t144241_ok,t144242_ok]
  decide +kernel
def t105239 : CertTree := (.branch false t144235 [(1,t144236),(4,t144237),(7,t144238)])
theorem t105239_ok : checkTreeNode 12 85 11 [1,0,6,4,0,8,7,0,9,3,2] [] [] t105239 = true := by
  dsimp only [t105239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144235_ok,t144236_ok,t144237_ok,t144238_ok]
  decide +kernel
def t105238 : CertTree := (.branch false t144231 [(1,t144232),(4,t144233),(8,t144234)])
theorem t105238_ok : checkTreeNode 12 85 11 [1,0,6,4,0,8,7,9,0,3,2] [] [] t105238 = true := by
  dsimp only [t105238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144231_ok,t144232_ok,t144233_ok,t144234_ok]
  decide +kernel
def t105237 : CertTree := (.advance 8 10 t144230)
theorem t105237_ok : checkTreeNode 12 85 11 [1,0,6,4,0,7,9,0,8,3,2] [] [] t105237 = true := by
  dsimp only [t105237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144230_ok]
  decide +kernel
def t105236 : CertTree := (.branch false t144226 [(1,t144227),(4,t144228),(8,t144229)])
theorem t105236_ok : checkTreeNode 12 85 11 [1,0,6,4,0,7,9,8,0,3,2] [] [] t105236 = true := by
  dsimp only [t105236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144226_ok,t144227_ok,t144228_ok,t144229_ok]
  decide +kernel
def t105235 : CertTree := (.branch false t144222 [(1,t144223),(4,t144224),(7,t144225)])
theorem t105235_ok : checkTreeNode 12 85 11 [1,0,6,4,0,7,8,0,9,3,2] [] [] t105235 = true := by
  dsimp only [t105235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144222_ok,t144223_ok,t144224_ok,t144225_ok]
  decide +kernel
def t105234 : CertTree := (.branch false t144218 [(1,t144219),(4,t144220),(8,t144221)])
theorem t105234_ok : checkTreeNode 12 85 11 [1,0,6,4,0,7,8,9,0,3,2] [] [] t105234 = true := by
  dsimp only [t105234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144218_ok,t144219_ok,t144220_ok,t144221_ok]
  decide +kernel
def t67415 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67415_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,8,7,9,3,2] [] [] t67415 = true := by
  decide +kernel
def t67414 : CertTree := (.advance 2 4 t105243)
theorem t67414_ok : checkTreeNode 12 85 10 [1,0,6,4,0,9,8,7,0,3,2] [] [] t67414 = true := by
  dsimp only [t67414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105243_ok]
  decide +kernel
def t67413 : CertTree := (.dual 10000 [(185,p 0x5cb4a05a4e44831441881cc3162882),(926,p 0x5cb4a05a4e447314398818c3162882),(556,p 0x18c60a1082)] [])
theorem t67413_ok : checkTreeNode 12 85 10 [1,0,6,4,9,0,8,7,0,3,2] [] [] t67413 = true := by
  decide +kernel
def t67412 : CertTree := (.conflictDup 1 3 6 8)
theorem t67412_ok : checkTreeNode 12 85 10 [1,9,6,4,0,0,8,7,0,3,2] [] [] t67412 = true := by
  decide +kernel
def t67411 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67411_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,8,7,0,3,2] [9] [] t67411 = true := by
  decide +kernel
def t67410 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t67410_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,0,7,9,3,2] [] [] t67410 = true := by
  decide +kernel
def t67409 : CertTree := (.advance 2 4 t105242)
theorem t67409_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,9,7,0,3,2] [] [] t67409 = true := by
  dsimp only [t67409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105242_ok]
  decide +kernel
def t67408 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67408_ok : checkTreeNode 12 85 10 [1,0,6,4,9,8,0,7,0,3,2] [] [] t67408 = true := by
  decide +kernel
def t67407 : CertTree := (.conflictDup 0 2 2 4)
theorem t67407_ok : checkTreeNode 12 85 10 [1,9,6,4,0,8,0,7,0,3,2] [] [] t67407 = true := by
  decide +kernel
def t67406 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67406_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,0,7,0,3,2] [9] [] t67406 = true := by
  decide +kernel
def t67405 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67405_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,7,9,8,3,2] [] [] t67405 = true := by
  decide +kernel
def t67404 : CertTree := (.advance 2 4 t105241)
theorem t67404_ok : checkTreeNode 12 85 10 [1,0,6,4,0,9,7,0,8,3,2] [] [] t67404 = true := by
  dsimp only [t67404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105241_ok]
  decide +kernel
def t67403 : CertTree := (.conflictDup 3 5 8 11)
theorem t67403_ok : checkTreeNode 12 85 10 [1,0,6,4,9,0,7,0,8,3,2] [] [] t67403 = true := by
  decide +kernel
def t67402 : CertTree := (.conflictDup 0 2 2 4)
theorem t67402_ok : checkTreeNode 12 85 10 [1,9,6,4,0,0,7,0,8,3,2] [] [] t67402 = true := by
  decide +kernel
def t67401 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t67401_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,7,0,8,3,2] [9] [] t67401 = true := by
  decide +kernel
def t67400 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67400_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,7,8,9,3,2] [] [] t67400 = true := by
  decide +kernel
def t67399 : CertTree := (.advance 2 4 t105240)
theorem t67399_ok : checkTreeNode 12 85 10 [1,0,6,4,0,9,7,8,0,3,2] [] [] t67399 = true := by
  dsimp only [t67399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105240_ok]
  decide +kernel
def t67398 : CertTree := (.dual 10000 [(185,p 0x5cb4a05a4e44831441881cc3162882),(926,p 0x5cb4a05a4e447314398818c3162882),(556,p 0x18c60a1082)] [])
theorem t67398_ok : checkTreeNode 12 85 10 [1,0,6,4,9,0,7,8,0,3,2] [] [] t67398 = true := by
  decide +kernel
def t67397 : CertTree := (.conflictDup 1 3 6 8)
theorem t67397_ok : checkTreeNode 12 85 10 [1,9,6,4,0,0,7,8,0,3,2] [] [] t67397 = true := by
  decide +kernel
def t67396 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67396_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,7,8,0,3,2] [9] [] t67396 = true := by
  decide +kernel
def t67395 : CertTree := (.advance 2 4 t105239)
theorem t67395_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,7,0,9,3,2] [] [] t67395 = true := by
  dsimp only [t67395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105239_ok]
  decide +kernel
def t67394 : CertTree := (.advance 2 4 t105238)
theorem t67394_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,7,9,0,3,2] [] [] t67394 = true := by
  dsimp only [t67394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105238_ok]
  decide +kernel
def t67393 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t67393_ok : checkTreeNode 12 85 10 [1,0,6,4,9,8,7,0,0,3,2] [] [] t67393 = true := by
  decide +kernel
def t67392 : CertTree := (.conflictDup 1 3 5 7)
theorem t67392_ok : checkTreeNode 12 85 10 [1,9,6,4,0,8,7,0,0,3,2] [] [] t67392 = true := by
  decide +kernel
def t67391 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t67391_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,7,0,0,3,2] [9] [] t67391 = true := by
  decide +kernel
def t67390 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t67390_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,0,9,8,3,2] [] [] t67390 = true := by
  decide +kernel
def t67389 : CertTree := (.advance 2 4 t105237)
theorem t67389_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,9,0,8,3,2] [] [] t67389 = true := by
  dsimp only [t67389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105237_ok]
  decide +kernel
def t67388 : CertTree := (.conflictDup 3 5 8 11)
theorem t67388_ok : checkTreeNode 12 85 10 [1,0,6,4,9,7,0,0,8,3,2] [] [] t67388 = true := by
  decide +kernel
def t67387 : CertTree := (.conflictDup 0 2 2 4)
theorem t67387_ok : checkTreeNode 12 85 10 [1,9,6,4,0,7,0,0,8,3,2] [] [] t67387 = true := by
  decide +kernel
def t67386 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t67386_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,0,0,8,3,2] [9] [] t67386 = true := by
  decide +kernel
def t67385 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t67385_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,0,8,9,3,2] [] [] t67385 = true := by
  decide +kernel
def t67384 : CertTree := (.advance 2 4 t105236)
theorem t67384_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,9,8,0,3,2] [] [] t67384 = true := by
  dsimp only [t67384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105236_ok]
  decide +kernel
def t67383 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67383_ok : checkTreeNode 12 85 10 [1,0,6,4,9,7,0,8,0,3,2] [] [] t67383 = true := by
  decide +kernel
def t67382 : CertTree := (.conflictDup 0 2 2 4)
theorem t67382_ok : checkTreeNode 12 85 10 [1,9,6,4,0,7,0,8,0,3,2] [] [] t67382 = true := by
  decide +kernel
def t67381 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67381_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,0,8,0,3,2] [9] [] t67381 = true := by
  decide +kernel
def t67380 : CertTree := (.advance 2 4 t105235)
theorem t67380_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,8,0,9,3,2] [] [] t67380 = true := by
  dsimp only [t67380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105235_ok]
  decide +kernel
def t67379 : CertTree := (.advance 2 4 t105234)
theorem t67379_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,8,9,0,3,2] [] [] t67379 = true := by
  dsimp only [t67379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105234_ok]
  decide +kernel
def t67378 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t67378_ok : checkTreeNode 12 85 10 [1,0,6,4,9,7,8,0,0,3,2] [] [] t67378 = true := by
  decide +kernel
def t67377 : CertTree := (.conflictDup 1 3 5 7)
theorem t67377_ok : checkTreeNode 12 85 10 [1,9,6,4,0,7,8,0,0,3,2] [] [] t67377 = true := by
  decide +kernel
def t67376 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t67376_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,8,0,0,3,2] [9] [] t67376 = true := by
  decide +kernel
def t36269 : CertTree := (.dual 6 [(1,p 0x2689e314814a3122082)] [])
theorem t36269_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,0,7,8,3,2] [] [] t36269 = true := by
  decide +kernel
def t36268 : CertTree := (.branch false t67411 [(1,t67412),(4,t67413),(5,t67414),(8,t67415)])
theorem t36268_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,8,7,0,3,2] [] [] t36268 = true := by
  dsimp only [t36268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67411_ok,t67412_ok,t67413_ok,t67414_ok,t67415_ok]
  decide +kernel
def t36267 : CertTree := (.branch false t67406 [(1,t67407),(4,t67408),(6,t67409),(8,t67410)])
theorem t36267_ok : checkTreeNode 12 85 9 [1,0,6,4,0,8,0,7,0,3,2] [] [] t36267 = true := by
  dsimp only [t36267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67406_ok,t67407_ok,t67408_ok,t67409_ok,t67410_ok]
  decide +kernel
def t36266 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t36266_ok : checkTreeNode 12 85 9 [1,0,6,4,8,0,0,7,0,3,2] [] [] t36266 = true := by
  decide +kernel
def t36265 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513452902946),(3333,p 0x79a294a)] [])
theorem t36265_ok : checkTreeNode 12 85 9 [1,8,6,4,0,0,0,7,0,3,2] [] [] t36265 = true := by
  decide +kernel
def t36264 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t36264_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,0,7,0,3,2] [8] [] t36264 = true := by
  decide +kernel
def t36263 : CertTree := (.branch false t67401 [(1,t67402),(4,t67403),(5,t67404),(7,t67405)])
theorem t36263_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,7,0,8,3,2] [] [] t36263 = true := by
  dsimp only [t36263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67401_ok,t67402_ok,t67403_ok,t67404_ok,t67405_ok]
  decide +kernel
def t36262 : CertTree := (.branch false t67396 [(1,t67397),(4,t67398),(5,t67399),(8,t67400)])
theorem t36262_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,7,8,0,3,2] [] [] t36262 = true := by
  dsimp only [t36262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67396_ok,t67397_ok,t67398_ok,t67399_ok,t67400_ok]
  decide +kernel
def t36261 : CertTree := (.branch false t67391 [(1,t67392),(4,t67393),(7,t67394),(8,t67395)])
theorem t36261_ok : checkTreeNode 12 85 9 [1,0,6,4,0,8,7,0,0,3,2] [] [] t36261 = true := by
  dsimp only [t36261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67391_ok,t67392_ok,t67393_ok,t67394_ok,t67395_ok]
  decide +kernel
def t36260 : CertTree := (.dual 9999 [(333,p 0xbae5a0e44831439881cc3162882),(334,p 0xbae5a0e44731439881cc3162882),(333,p 0xbae5a0e447314398818c3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t36260_ok : checkTreeNode 12 85 9 [1,0,6,4,8,0,7,0,0,3,2] [] [] t36260 = true := by
  decide +kernel
def t36259 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t36259_ok : checkTreeNode 12 85 9 [1,8,6,4,0,0,7,0,0,3,2] [] [] t36259 = true := by
  decide +kernel
def t36258 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t36258_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,7,0,0,3,2] [8] [] t36258 = true := by
  decide +kernel
def t36257 : CertTree := (.branch false t67386 [(1,t67387),(4,t67388),(6,t67389),(7,t67390)])
theorem t36257_ok : checkTreeNode 12 85 9 [1,0,6,4,0,7,0,0,8,3,2] [] [] t36257 = true := by
  dsimp only [t36257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67386_ok,t67387_ok,t67388_ok,t67389_ok,t67390_ok]
  decide +kernel
def t36256 : CertTree := (.branch false t67381 [(1,t67382),(4,t67383),(6,t67384),(8,t67385)])
theorem t36256_ok : checkTreeNode 12 85 9 [1,0,6,4,0,7,0,8,0,3,2] [] [] t36256 = true := by
  dsimp only [t36256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67381_ok,t67382_ok,t67383_ok,t67384_ok,t67385_ok]
  decide +kernel
def t36255 : CertTree := (.branch false t67376 [(1,t67377),(4,t67378),(7,t67379),(8,t67380)])
theorem t36255_ok : checkTreeNode 12 85 9 [1,0,6,4,0,7,8,0,0,3,2] [] [] t36255 = true := by
  dsimp only [t36255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67376_ok,t67377_ok,t67378_ok,t67379_ok,t67380_ok]
  decide +kernel
def t36254 : CertTree := (.dual 10001 [(60,p 0xbae990730739439c81ce3162882),(181,p 0xbae990730739439c81ce3122082),(964,p 0x2eba641cc1ce5122082),(60,p 0x2eaa641cc1ce5122082),(181,p 0x2e9a241cc1ce5122082),(120,p 0x174511ce6122082),(121,p 0x134511ce60e1882)] [])
theorem t36254_ok : checkTreeNode 12 85 9 [1,0,6,4,8,7,0,0,0,3,2] [] [] t36254 = true := by
  decide +kernel
def t36253 : CertTree := (.dual 4 [(1,p 0x174d120e61a3148)] [])
theorem t36253_ok : checkTreeNode 12 85 9 [1,8,6,4,0,7,0,0,0,3,2] [] [] t36253 = true := by
  decide +kernel
def t36252 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t36252_ok : checkTreeNode 12 85 9 [1,0,6,4,0,7,0,0,0,3,2] [8] [] t36252 = true := by
  decide +kernel
def t18415 : CertTree := (.conflictDup 2 4 8 10)
theorem t18415_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,0,0,7,3,2] [] [] t18415 = true := by
  decide +kernel
def t18414 : CertTree := (.branch false t36264 [(1,t36265),(4,t36266),(5,t36267),(6,t36268),(8,t36269)])
theorem t18414_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,0,7,0,3,2] [] [] t18414 = true := by
  dsimp only [t18414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36264_ok,t36265_ok,t36266_ok,t36267_ok,t36268_ok,t36269_ok]
  decide +kernel
def t18413 : CertTree := (.branch false t36258 [(1,t36259),(4,t36260),(5,t36261),(7,t36262),(8,t36263)])
theorem t18413_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,7,0,0,3,2] [] [] t18413 = true := by
  dsimp only [t18413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36258_ok,t36259_ok,t36260_ok,t36261_ok,t36262_ok,t36263_ok]
  decide +kernel
def t18412 : CertTree := (.branch false t36252 [(1,t36253),(4,t36254),(6,t36255),(7,t36256),(8,t36257)])
theorem t18412_ok : checkTreeNode 12 85 8 [1,0,6,4,0,7,0,0,0,3,2] [] [] t18412 = true := by
  dsimp only [t18412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36252_ok,t36253_ok,t36254_ok,t36255_ok,t36256_ok,t36257_ok]
  decide +kernel
def t18411 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t18411_ok : checkTreeNode 12 85 8 [1,0,6,4,7,0,0,0,0,3,2] [] [] t18411 = true := by
  decide +kernel
def t18410 : CertTree := (.dual 3 [(1,p 0x2e8a279a2948)] [])
theorem t18410_ok : checkTreeNode 12 85 8 [1,7,6,4,0,0,0,0,0,3,2] [] [] t18410 = true := by
  decide +kernel
def t18409 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394818a3162882),(1,p 0x2eba689e314814a3122082),(2,p 0x175d144f18a4122082),(3,p 0x174513cd14a40e1882),(1,p 0x113cd14a50a1082)] [])
theorem t18409_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,0,0,0,3,2] [7] [] t18409 = true := by
  decide +kernel
def t8614 : CertTree := (.branch false t18409 [(1,t18410),(4,t18411),(5,t18412),(6,t18413),(7,t18414),(8,t18415)])
theorem t8614_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,0,0,0,3,2] [] [] t8614 = true := by
  dsimp only [t8614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18409_ok,t18410_ok,t18411_ok,t18412_ok,t18413_ok,t18414_ok,t18415_ok]
  decide +kernel
end Pure12L85
