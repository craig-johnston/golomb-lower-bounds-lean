import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t191094 : CertTree := (.conflictDup 0 3 8 11)
theorem t191094_ok : checkTreeNode 12 85 14 [1,11,6,4,0,9,7,8,13,2,3] [] [] t191094 = true := by
  decide +kernel
def t191093 : CertTree := (.conflictDup 0 4 4 6)
theorem t191093_ok : checkTreeNode 12 85 14 [1,11,6,4,13,9,7,8,0,2,3] [] [] t191093 = true := by
  decide +kernel
def t191092 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191092_ok : checkTreeNode 12 85 14 [1,11,6,4,0,9,7,8,0,2,3] [13] [] t191092 = true := by
  decide +kernel
def t191091 : CertTree := (.conflictDup 0 3 8 11)
theorem t191091_ok : checkTreeNode 12 85 14 [1,11,6,4,0,8,7,9,13,2,3] [] [] t191091 = true := by
  decide +kernel
def t191090 : CertTree := (.conflictDup 1 4 4 6)
theorem t191090_ok : checkTreeNode 12 85 14 [1,11,6,4,13,8,7,9,0,2,3] [] [] t191090 = true := by
  decide +kernel
def t191089 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191089_ok : checkTreeNode 12 85 14 [1,11,6,4,0,8,7,9,0,2,3] [13] [] t191089 = true := by
  decide +kernel
def t166240 : CertTree := (.branch false t191092 [(4,t191093),(8,t191094)])
theorem t166240_ok : checkTreeNode 12 85 13 [1,11,6,4,0,9,7,8,0,2,3] [] [] t166240 = true := by
  dsimp only [t166240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191092_ok,t191093_ok,t191094_ok]
  decide +kernel
def t166239 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t166239_ok : checkTreeNode 12 85 13 [1,0,6,4,0,8,7,12,9,2,3] [] [] t166239 = true := by
  decide +kernel
def t166238 : CertTree := (.dual 10001 [(60,p 0x2e4a0e2106162882),(1145,p 0x2e4a0e2106122082),(60,p 0x2a4a0e2106122082),(181,p 0x26420e2106122082),(120,p 0x112107122082),(121,p 0x1121070e1882)] [])
theorem t166238_ok : checkTreeNode 12 85 13 [1,0,6,4,12,8,7,0,9,2,3] [] [] t166238 = true := by
  decide +kernel
def t166237 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t166237_ok : checkTreeNode 12 85 13 [1,12,6,4,0,8,7,0,9,2,3] [] [] t166237 = true := by
  decide +kernel
def t166236 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t166236_ok : checkTreeNode 12 85 13 [1,0,6,4,0,8,7,0,9,2,3] [12] [] t166236 = true := by
  decide +kernel
def t166235 : CertTree := (.branch false t191089 [(4,t191090),(8,t191091)])
theorem t166235_ok : checkTreeNode 12 85 13 [1,11,6,4,0,8,7,9,0,2,3] [] [] t166235 = true := by
  dsimp only [t166235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191089_ok,t191090_ok,t191091_ok]
  decide +kernel
def t166234 : CertTree := (.dual 10000 [(60,p 0x1e39481ca3162882),(181,p 0x1e39481ca3122082),(1205,p 0x1e314814a3122082),(120,p 0xd14a4122082),(121,p 0x14a50e1882)] [])
theorem t166234_ok : checkTreeNode 12 85 13 [1,0,6,4,0,7,8,12,9,2,3] [] [] t166234 = true := by
  decide +kernel
def t166233 : CertTree := (.dual 10001 [(60,p 0x2e4a0e2106162882),(1145,p 0x2e4a0e2106122082),(60,p 0x2a4a0e2106122082),(181,p 0x26420e2106122082),(120,p 0x112107122082),(121,p 0x1121070e1882)] [])
theorem t166233_ok : checkTreeNode 12 85 13 [1,0,6,4,12,7,8,0,9,2,3] [] [] t166233 = true := by
  decide +kernel
def t166232 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t166232_ok : checkTreeNode 12 85 13 [1,12,6,4,0,7,8,0,9,2,3] [] [] t166232 = true := by
  decide +kernel
def t166231 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t166231_ok : checkTreeNode 12 85 13 [1,0,6,4,0,7,8,0,9,2,3] [12] [] t166231 = true := by
  decide +kernel
def t130233 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t130233_ok : checkTreeNode 12 85 12 [1,0,6,4,0,9,8,7,11,2,3] [] [] t130233 = true := by
  decide +kernel
def t130232 : CertTree := (.conflictDup 3 5 6 8)
theorem t130232_ok : checkTreeNode 12 85 12 [1,0,6,4,11,9,8,7,0,2,3] [] [] t130232 = true := by
  decide +kernel
def t130231 : CertTree := (.conflictDup 1 3 5 7)
theorem t130231_ok : checkTreeNode 12 85 12 [1,11,6,4,0,9,8,7,0,2,3] [] [] t130231 = true := by
  decide +kernel
def t130230 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t130230_ok : checkTreeNode 12 85 12 [1,0,6,4,0,9,8,7,0,2,3] [11] [] t130230 = true := by
  decide +kernel
def t130229 : CertTree := (.conflictDup 6 8 8 11)
theorem t130229_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,9,7,11,2,3] [] [] t130229 = true := by
  decide +kernel
def t130228 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t130228_ok : checkTreeNode 12 85 12 [1,0,6,4,11,8,9,7,0,2,3] [] [] t130228 = true := by
  decide +kernel
def t130227 : CertTree := (.conflictDup 1 3 5 7)
theorem t130227_ok : checkTreeNode 12 85 12 [1,11,6,4,0,8,9,7,0,2,3] [] [] t130227 = true := by
  decide +kernel
def t130226 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t130226_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,9,7,0,2,3] [11] [] t130226 = true := by
  decide +kernel
def t130225 : CertTree := (.conflictDup 5 7 8 11)
theorem t130225_ok : checkTreeNode 12 85 12 [1,0,6,4,0,9,7,8,11,2,3] [] [] t130225 = true := by
  decide +kernel
def t130224 : CertTree := (.conflictDup 3 5 6 8)
theorem t130224_ok : checkTreeNode 12 85 12 [1,0,6,4,11,9,7,8,0,2,3] [] [] t130224 = true := by
  decide +kernel
def t130223 : CertTree := (.advance 0 2 t166240)
theorem t130223_ok : checkTreeNode 12 85 12 [1,11,6,4,0,9,7,8,0,2,3] [] [] t130223 = true := by
  dsimp only [t130223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166240_ok]
  decide +kernel
def t130222 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t130222_ok : checkTreeNode 12 85 12 [1,0,6,4,0,9,7,8,0,2,3] [11] [] t130222 = true := by
  decide +kernel
def t130221 : CertTree := (.branch false t166236 [(1,t166237),(4,t166238),(7,t166239)])
theorem t130221_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,7,0,9,2,3] [] [] t130221 = true := by
  dsimp only [t130221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166236_ok,t166237_ok,t166238_ok,t166239_ok]
  decide +kernel
def t130220 : CertTree := (.conflictDup 6 8 8 11)
theorem t130220_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,7,9,11,2,3] [] [] t130220 = true := by
  decide +kernel
def t130219 : CertTree := (.conflictDup 3 5 5 7)
theorem t130219_ok : checkTreeNode 12 85 12 [1,0,6,4,11,8,7,9,0,2,3] [] [] t130219 = true := by
  decide +kernel
def t130218 : CertTree := (.advance 0 2 t166235)
theorem t130218_ok : checkTreeNode 12 85 12 [1,11,6,4,0,8,7,9,0,2,3] [] [] t130218 = true := by
  dsimp only [t130218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166235_ok]
  decide +kernel
def t130217 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t130217_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,7,9,0,2,3] [11] [] t130217 = true := by
  decide +kernel
def t130216 : CertTree := (.conflictDup 5 7 8 11)
theorem t130216_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,9,8,11,2,3] [] [] t130216 = true := by
  decide +kernel
def t130215 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t130215_ok : checkTreeNode 12 85 12 [1,0,6,4,11,7,9,8,0,2,3] [] [] t130215 = true := by
  decide +kernel
def t130214 : CertTree := (.conflictDup 1 3 6 8)
theorem t130214_ok : checkTreeNode 12 85 12 [1,11,6,4,0,7,9,8,0,2,3] [] [] t130214 = true := by
  decide +kernel
def t130213 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t130213_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,9,8,0,2,3] [11] [] t130213 = true := by
  decide +kernel
def t130212 : CertTree := (.branch false t166231 [(1,t166232),(4,t166233),(7,t166234)])
theorem t130212_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,8,0,9,2,3] [] [] t130212 = true := by
  dsimp only [t130212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166231_ok,t166232_ok,t166233_ok,t166234_ok]
  decide +kernel
def t130211 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t130211_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,8,9,11,2,3] [] [] t130211 = true := by
  decide +kernel
def t130210 : CertTree := (.conflictDup 3 5 5 7)
theorem t130210_ok : checkTreeNode 12 85 12 [1,0,6,4,11,7,8,9,0,2,3] [] [] t130210 = true := by
  decide +kernel
def t130209 : CertTree := (.conflictDup 1 3 6 8)
theorem t130209_ok : checkTreeNode 12 85 12 [1,11,6,4,0,7,8,9,0,2,3] [] [] t130209 = true := by
  decide +kernel
def t130208 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t130208_ok : checkTreeNode 12 85 12 [1,0,6,4,0,7,8,9,0,2,3] [11] [] t130208 = true := by
  decide +kernel
def t92556 : CertTree := (.branch false t130230 [(1,t130231),(4,t130232),(8,t130233)])
theorem t92556_ok : checkTreeNode 12 85 11 [1,0,6,4,0,9,8,7,0,2,3] [] [] t92556 = true := by
  dsimp only [t92556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130230_ok,t130231_ok,t130232_ok,t130233_ok]
  decide +kernel
def t92555 : CertTree := (.branch false t130226 [(1,t130227),(4,t130228),(8,t130229)])
theorem t92555_ok : checkTreeNode 12 85 11 [1,0,6,4,0,8,9,7,0,2,3] [] [] t92555 = true := by
  dsimp only [t92555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130226_ok,t130227_ok,t130228_ok,t130229_ok]
  decide +kernel
def t92554 : CertTree := (.branch false t130222 [(1,t130223),(4,t130224),(8,t130225)])
theorem t92554_ok : checkTreeNode 12 85 11 [1,0,6,4,0,9,7,8,0,2,3] [] [] t92554 = true := by
  dsimp only [t92554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130222_ok,t130223_ok,t130224_ok,t130225_ok]
  decide +kernel
def t92553 : CertTree := (.advance 8 10 t130221)
theorem t92553_ok : checkTreeNode 12 85 11 [1,0,6,4,0,8,7,0,9,2,3] [] [] t92553 = true := by
  dsimp only [t92553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130221_ok]
  decide +kernel
def t92552 : CertTree := (.branch false t130217 [(1,t130218),(4,t130219),(8,t130220)])
theorem t92552_ok : checkTreeNode 12 85 11 [1,0,6,4,0,8,7,9,0,2,3] [] [] t92552 = true := by
  dsimp only [t92552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130217_ok,t130218_ok,t130219_ok,t130220_ok]
  decide +kernel
def t92551 : CertTree := (.branch false t130213 [(1,t130214),(4,t130215),(8,t130216)])
theorem t92551_ok : checkTreeNode 12 85 11 [1,0,6,4,0,7,9,8,0,2,3] [] [] t92551 = true := by
  dsimp only [t92551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130213_ok,t130214_ok,t130215_ok,t130216_ok]
  decide +kernel
def t92550 : CertTree := (.advance 8 10 t130212)
theorem t92550_ok : checkTreeNode 12 85 11 [1,0,6,4,0,7,8,0,9,2,3] [] [] t92550 = true := by
  dsimp only [t92550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130212_ok]
  decide +kernel
def t92549 : CertTree := (.branch false t130208 [(1,t130209),(4,t130210),(8,t130211)])
theorem t92549_ok : checkTreeNode 12 85 11 [1,0,6,4,0,7,8,9,0,2,3] [] [] t92549 = true := by
  dsimp only [t92549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130208_ok,t130209_ok,t130210_ok,t130211_ok]
  decide +kernel
def t56036 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56036_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,8,7,9,2,3] [] [] t56036 = true := by
  decide +kernel
def t56035 : CertTree := (.advance 2 4 t92556)
theorem t56035_ok : checkTreeNode 12 85 10 [1,0,6,4,0,9,8,7,0,2,3] [] [] t56035 = true := by
  dsimp only [t56035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92556_ok]
  decide +kernel
def t56034 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t56034_ok : checkTreeNode 12 85 10 [1,0,6,4,9,0,8,7,0,2,3] [] [] t56034 = true := by
  decide +kernel
def t56033 : CertTree := (.conflictDup 1 3 6 8)
theorem t56033_ok : checkTreeNode 12 85 10 [1,9,6,4,0,0,8,7,0,2,3] [] [] t56033 = true := by
  decide +kernel
def t56032 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56032_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,8,7,0,2,3] [9] [] t56032 = true := by
  decide +kernel
def t56031 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t56031_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,0,7,9,2,3] [] [] t56031 = true := by
  decide +kernel
def t56030 : CertTree := (.advance 2 4 t92555)
theorem t56030_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,9,7,0,2,3] [] [] t56030 = true := by
  dsimp only [t56030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92555_ok]
  decide +kernel
def t56029 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56029_ok : checkTreeNode 12 85 10 [1,0,6,4,9,8,0,7,0,2,3] [] [] t56029 = true := by
  decide +kernel
def t56028 : CertTree := (.conflictDup 0 2 2 4)
theorem t56028_ok : checkTreeNode 12 85 10 [1,9,6,4,0,8,0,7,0,2,3] [] [] t56028 = true := by
  decide +kernel
def t56027 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56027_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,0,7,0,2,3] [9] [] t56027 = true := by
  decide +kernel
def t56026 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56026_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,7,8,9,2,3] [] [] t56026 = true := by
  decide +kernel
def t56025 : CertTree := (.advance 2 4 t92554)
theorem t56025_ok : checkTreeNode 12 85 10 [1,0,6,4,0,9,7,8,0,2,3] [] [] t56025 = true := by
  dsimp only [t56025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92554_ok]
  decide +kernel
def t56024 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t56024_ok : checkTreeNode 12 85 10 [1,0,6,4,9,0,7,8,0,2,3] [] [] t56024 = true := by
  decide +kernel
def t56023 : CertTree := (.conflictDup 1 3 6 8)
theorem t56023_ok : checkTreeNode 12 85 10 [1,9,6,4,0,0,7,8,0,2,3] [] [] t56023 = true := by
  decide +kernel
def t56022 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56022_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,7,8,0,2,3] [9] [] t56022 = true := by
  decide +kernel
def t56021 : CertTree := (.advance 2 4 t92553)
theorem t56021_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,7,0,9,2,3] [] [] t56021 = true := by
  dsimp only [t56021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92553_ok]
  decide +kernel
def t56020 : CertTree := (.advance 2 4 t92552)
theorem t56020_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,7,9,0,2,3] [] [] t56020 = true := by
  dsimp only [t56020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92552_ok]
  decide +kernel
def t56019 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56019_ok : checkTreeNode 12 85 10 [1,0,6,4,9,8,7,0,0,2,3] [] [] t56019 = true := by
  decide +kernel
def t56018 : CertTree := (.conflictDup 1 3 5 7)
theorem t56018_ok : checkTreeNode 12 85 10 [1,9,6,4,0,8,7,0,0,2,3] [] [] t56018 = true := by
  decide +kernel
def t56017 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56017_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,7,0,0,2,3] [9] [] t56017 = true := by
  decide +kernel
def t56016 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t56016_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,0,8,9,2,3] [] [] t56016 = true := by
  decide +kernel
def t56015 : CertTree := (.advance 2 4 t92551)
theorem t56015_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,9,8,0,2,3] [] [] t56015 = true := by
  dsimp only [t56015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92551_ok]
  decide +kernel
def t56014 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56014_ok : checkTreeNode 12 85 10 [1,0,6,4,9,7,0,8,0,2,3] [] [] t56014 = true := by
  decide +kernel
def t56013 : CertTree := (.conflictDup 0 2 2 4)
theorem t56013_ok : checkTreeNode 12 85 10 [1,9,6,4,0,7,0,8,0,2,3] [] [] t56013 = true := by
  decide +kernel
def t56012 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56012_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,0,8,0,2,3] [9] [] t56012 = true := by
  decide +kernel
def t56011 : CertTree := (.advance 2 4 t92550)
theorem t56011_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,8,0,9,2,3] [] [] t56011 = true := by
  dsimp only [t56011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92550_ok]
  decide +kernel
def t56010 : CertTree := (.advance 2 4 t92549)
theorem t56010_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,8,9,0,2,3] [] [] t56010 = true := by
  dsimp only [t56010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92549_ok]
  decide +kernel
def t56009 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56009_ok : checkTreeNode 12 85 10 [1,0,6,4,9,7,8,0,0,2,3] [] [] t56009 = true := by
  decide +kernel
def t56008 : CertTree := (.conflictDup 1 3 5 7)
theorem t56008_ok : checkTreeNode 12 85 10 [1,9,6,4,0,7,8,0,0,2,3] [] [] t56008 = true := by
  decide +kernel
def t56007 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56007_ok : checkTreeNode 12 85 10 [1,0,6,4,0,7,8,0,0,2,3] [9] [] t56007 = true := by
  decide +kernel
def t29984 : CertTree := (.conflictDup 2 4 8 10)
theorem t29984_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,0,7,8,2,3] [] [] t29984 = true := by
  decide +kernel
def t29983 : CertTree := (.branch false t56032 [(1,t56033),(4,t56034),(5,t56035),(8,t56036)])
theorem t29983_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,8,7,0,2,3] [] [] t29983 = true := by
  dsimp only [t29983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56032_ok,t56033_ok,t56034_ok,t56035_ok,t56036_ok]
  decide +kernel
def t29982 : CertTree := (.branch false t56027 [(1,t56028),(4,t56029),(6,t56030),(8,t56031)])
theorem t29982_ok : checkTreeNode 12 85 9 [1,0,6,4,0,8,0,7,0,2,3] [] [] t29982 = true := by
  dsimp only [t29982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56027_ok,t56028_ok,t56029_ok,t56030_ok,t56031_ok]
  decide +kernel
def t29981 : CertTree := (.dual 10000 [(114,p 0xb9694174c8314398818c3162882),(454,p 0xb969417448314398818c3162882),(227,p 0xb969417447314318818c3162882),(455,p 0xb969411447314318818c3162882)] [])
theorem t29981_ok : checkTreeNode 12 85 9 [1,0,6,4,8,0,0,7,0,2,3] [] [] t29981 = true := by
  decide +kernel
def t29980 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t29980_ok : checkTreeNode 12 85 9 [1,8,6,4,0,0,0,7,0,2,3] [] [] t29980 = true := by
  decide +kernel
def t29979 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t29979_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,0,7,0,2,3] [8] [] t29979 = true := by
  decide +kernel
def t29978 : CertTree := (.conflictDup 2 4 8 10)
theorem t29978_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,7,0,8,2,3] [] [] t29978 = true := by
  decide +kernel
def t29977 : CertTree := (.branch false t56022 [(1,t56023),(4,t56024),(5,t56025),(8,t56026)])
theorem t29977_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,7,8,0,2,3] [] [] t29977 = true := by
  dsimp only [t29977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56022_ok,t56023_ok,t56024_ok,t56025_ok,t56026_ok]
  decide +kernel
def t29976 : CertTree := (.branch false t56017 [(1,t56018),(4,t56019),(7,t56020),(8,t56021)])
theorem t29976_ok : checkTreeNode 12 85 9 [1,0,6,4,0,8,7,0,0,2,3] [] [] t29976 = true := by
  dsimp only [t29976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56017_ok,t56018_ok,t56019_ok,t56020_ok,t56021_ok]
  decide +kernel
def t29975 : CertTree := (.dual 9999 [(1000,p 0xbae5a0e44731439881cc3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t29975_ok : checkTreeNode 12 85 9 [1,0,6,4,8,0,7,0,0,2,3] [] [] t29975 = true := by
  decide +kernel
def t29974 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t29974_ok : checkTreeNode 12 85 9 [1,8,6,4,0,0,7,0,0,2,3] [] [] t29974 = true := by
  decide +kernel
def t29973 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t29973_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,7,0,0,2,3] [8] [] t29973 = true := by
  decide +kernel
def t29972 : CertTree := (.conflictDup 2 4 8 10)
theorem t29972_ok : checkTreeNode 12 85 9 [1,0,6,4,0,7,0,0,8,2,3] [] [] t29972 = true := by
  decide +kernel
def t29971 : CertTree := (.branch false t56012 [(1,t56013),(4,t56014),(6,t56015),(8,t56016)])
theorem t29971_ok : checkTreeNode 12 85 9 [1,0,6,4,0,7,0,8,0,2,3] [] [] t29971 = true := by
  dsimp only [t29971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56012_ok,t56013_ok,t56014_ok,t56015_ok,t56016_ok]
  decide +kernel
def t29970 : CertTree := (.branch false t56007 [(1,t56008),(4,t56009),(7,t56010),(8,t56011)])
theorem t29970_ok : checkTreeNode 12 85 9 [1,0,6,4,0,7,8,0,0,2,3] [] [] t29970 = true := by
  dsimp only [t29970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56007_ok,t56008_ok,t56009_ok,t56010_ok,t56011_ok]
  decide +kernel
def t29969 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29969_ok : checkTreeNode 12 85 9 [1,0,6,4,8,7,0,0,0,2,3] [] [] t29969 = true := by
  decide +kernel
def t29968 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t29968_ok : checkTreeNode 12 85 9 [1,8,6,4,0,7,0,0,0,2,3] [] [] t29968 = true := by
  decide +kernel
def t29967 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t29967_ok : checkTreeNode 12 85 9 [1,0,6,4,0,7,0,0,0,2,3] [8] [] t29967 = true := by
  decide +kernel
def t15213 : CertTree := (.dual 8 [(1,p 0xba689e314814a3122082),(1,p 0x113cd14a50a1082),(1,p 0x79a294a)] [])
theorem t15213_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,0,0,7,2,3] [] [] t15213 = true := by
  decide +kernel
def t15212 : CertTree := (.branch false t29979 [(1,t29980),(4,t29981),(5,t29982),(6,t29983),(8,t29984)])
theorem t15212_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,0,7,0,2,3] [] [] t15212 = true := by
  dsimp only [t15212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29979_ok,t29980_ok,t29981_ok,t29982_ok,t29983_ok,t29984_ok]
  decide +kernel
def t15211 : CertTree := (.branch false t29973 [(1,t29974),(4,t29975),(5,t29976),(7,t29977),(8,t29978)])
theorem t15211_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,7,0,0,2,3] [] [] t15211 = true := by
  dsimp only [t15211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29973_ok,t29974_ok,t29975_ok,t29976_ok,t29977_ok,t29978_ok]
  decide +kernel
def t15210 : CertTree := (.branch false t29967 [(1,t29968),(4,t29969),(6,t29970),(7,t29971),(8,t29972)])
theorem t15210_ok : checkTreeNode 12 85 8 [1,0,6,4,0,7,0,0,0,2,3] [] [] t15210 = true := by
  dsimp only [t15210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29967_ok,t29968_ok,t29969_ok,t29970_ok,t29971_ok,t29972_ok]
  decide +kernel
def t15209 : CertTree := (.dual 10002 [(82,p 0x175d74c831441881cc31a3082),(246,p 0x175d74c8314398818c3162882),(82,p 0x175d5448314398818c3162882),(574,p 0x175d5447314318818c3162882),(491,p 0x5d144f18c50e1882)] [])
theorem t15209_ok : checkTreeNode 12 85 8 [1,0,6,4,7,0,0,0,0,2,3] [] [] t15209 = true := by
  decide +kernel
def t15208 : CertTree := (.dual 3 [(1,p 0x2e8a279a2948)] [])
theorem t15208_ok : checkTreeNode 12 85 8 [1,7,6,4,0,0,0,0,0,2,3] [] [] t15208 = true := by
  decide +kernel
def t15207 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394818a3162882),(1,p 0x2eba689e314814a3122082),(2,p 0x175d144f18a4122082),(3,p 0x174513cd14a40e1882),(1,p 0x113cd14a50a1082)] [])
theorem t15207_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,0,0,0,2,3] [7] [] t15207 = true := by
  decide +kernel
def t7155 : CertTree := (.branch false t15207 [(1,t15208),(4,t15209),(5,t15210),(6,t15211),(7,t15212),(8,t15213)])
theorem t7155_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,0,0,0,2,3] [] [] t7155 = true := by
  dsimp only [t7155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15207_ok,t15208_ok,t15209_ok,t15210_ok,t15211_ok,t15212_ok,t15213_ok]
  decide +kernel
end Pure12L85
