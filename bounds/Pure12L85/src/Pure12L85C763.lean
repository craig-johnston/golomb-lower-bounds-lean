import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203133 : CertTree := (.conflictDup 1 4 7 10)
theorem t203133_ok : checkTreeNode 12 85 15 [1,3,9,11,10,5,0,7,14,2,6] [] [] t203133 = true := by
  decide +kernel
def t203132 : CertTree := (.conflictDup 3 5 6 8)
theorem t203132_ok : checkTreeNode 12 85 15 [1,3,9,11,10,5,14,7,0,2,6] [] [] t203132 = true := by
  decide +kernel
def t203131 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t203131_ok : checkTreeNode 12 85 15 [1,3,9,11,10,5,0,7,0,2,6] [14] [] t203131 = true := by
  decide +kernel
def t190210 : CertTree := (.branch false t203131 [(6,t203132),(8,t203133)])
theorem t190210_ok : checkTreeNode 12 85 14 [1,3,9,11,10,5,0,7,0,2,6] [] [] t190210 = true := by
  dsimp only [t190210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203131_ok,t203132_ok,t203133_ok]
  decide +kernel
def t190209 : CertTree := (.conflictDup 4 7 8 11)
theorem t190209_ok : checkTreeNode 12 85 14 [1,3,0,11,9,5,7,10,13,2,6] [] [] t190209 = true := by
  decide +kernel
def t190208 : CertTree := (.conflictDup 0 3 6 8)
theorem t190208_ok : checkTreeNode 12 85 14 [1,3,13,11,9,5,7,10,0,2,6] [] [] t190208 = true := by
  decide +kernel
def t190207 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190207_ok : checkTreeNode 12 85 14 [1,3,0,11,9,5,7,10,0,2,6] [13] [] t190207 = true := by
  decide +kernel
def t190206 : CertTree := (.conflictDup 4 7 8 11)
theorem t190206_ok : checkTreeNode 12 85 14 [1,3,0,10,9,5,7,11,13,2,6] [] [] t190206 = true := by
  decide +kernel
def t190205 : CertTree := (.conflictDup 2 4 5 8)
theorem t190205_ok : checkTreeNode 12 85 14 [1,3,13,10,9,5,7,11,0,2,6] [] [] t190205 = true := by
  decide +kernel
def t190204 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190204_ok : checkTreeNode 12 85 14 [1,3,0,10,9,5,7,11,0,2,6] [13] [] t190204 = true := by
  decide +kernel
def t190203 : CertTree := (.conflictDup 3 6 7 10)
theorem t190203_ok : checkTreeNode 12 85 14 [1,3,0,9,11,5,7,10,13,2,6] [] [] t190203 = true := by
  decide +kernel
def t190202 : CertTree := (.conflictDup 0 3 6 8)
theorem t190202_ok : checkTreeNode 12 85 14 [1,3,13,9,11,5,7,10,0,2,6] [] [] t190202 = true := by
  decide +kernel
def t190201 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190201_ok : checkTreeNode 12 85 14 [1,3,0,9,11,5,7,10,0,2,6] [13] [] t190201 = true := by
  decide +kernel
def t190200 : CertTree := (.conflictDup 0 3 8 10)
theorem t190200_ok : checkTreeNode 12 85 14 [1,3,11,9,0,5,7,10,13,2,6] [] [] t190200 = true := by
  decide +kernel
def t190199 : CertTree := (.conflictDup 3 5 5 8)
theorem t190199_ok : checkTreeNode 12 85 14 [1,3,11,9,13,5,7,10,0,2,6] [] [] t190199 = true := by
  decide +kernel
def t190198 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190198_ok : checkTreeNode 12 85 14 [1,3,11,9,0,5,7,10,0,2,6] [13] [] t190198 = true := by
  decide +kernel
def t190197 : CertTree := (.conflictDup 4 6 8 10)
theorem t190197_ok : checkTreeNode 12 85 14 [1,3,0,9,10,5,7,11,13,2,6] [] [] t190197 = true := by
  decide +kernel
def t190196 : CertTree := (.conflictDup 2 4 4 7)
theorem t190196_ok : checkTreeNode 12 85 14 [1,3,13,9,10,5,7,11,0,2,6] [] [] t190196 = true := by
  decide +kernel
def t190195 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190195_ok : checkTreeNode 12 85 14 [1,3,0,9,10,5,7,11,0,2,6] [13] [] t190195 = true := by
  decide +kernel
def t190194 : CertTree := (.conflictDup 5 7 8 10)
theorem t190194_ok : checkTreeNode 12 85 14 [1,3,0,11,7,5,10,9,13,2,6] [] [] t190194 = true := by
  decide +kernel
def t190193 : CertTree := (.conflictDup 2 4 5 8)
theorem t190193_ok : checkTreeNode 12 85 14 [1,3,13,11,7,5,10,9,0,2,6] [] [] t190193 = true := by
  decide +kernel
def t190192 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190192_ok : checkTreeNode 12 85 14 [1,3,0,11,7,5,10,9,0,2,6] [13] [] t190192 = true := by
  decide +kernel
def t190191 : CertTree := (.conflictDup 3 6 7 9)
theorem t190191_ok : checkTreeNode 12 85 14 [1,3,0,10,7,5,11,9,13,2,6] [] [] t190191 = true := by
  decide +kernel
def t190190 : CertTree := (.conflictDup 1 3 5 7)
theorem t190190_ok : checkTreeNode 12 85 14 [1,3,13,10,7,5,11,9,0,2,6] [] [] t190190 = true := by
  decide +kernel
def t190189 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190189_ok : checkTreeNode 12 85 14 [1,3,0,10,7,5,11,9,0,2,6] [13] [] t190189 = true := by
  decide +kernel
def t190188 : CertTree := (.conflictDup 4 7 8 11)
theorem t190188_ok : checkTreeNode 12 85 14 [1,3,0,11,7,5,9,10,13,2,6] [] [] t190188 = true := by
  decide +kernel
def t190187 : CertTree := (.conflictDup 2 4 5 8)
theorem t190187_ok : checkTreeNode 12 85 14 [1,3,13,11,7,5,9,10,0,2,6] [] [] t190187 = true := by
  decide +kernel
def t190186 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190186_ok : checkTreeNode 12 85 14 [1,3,0,11,7,5,9,10,0,2,6] [13] [] t190186 = true := by
  decide +kernel
def t190185 : CertTree := (.conflictDup 4 7 8 11)
theorem t190185_ok : checkTreeNode 12 85 14 [1,3,0,10,7,5,9,11,13,2,6] [] [] t190185 = true := by
  decide +kernel
def t190184 : CertTree := (.conflictDup 0 3 3 5)
theorem t190184_ok : checkTreeNode 12 85 14 [1,3,13,10,7,5,9,11,0,2,6] [] [] t190184 = true := by
  decide +kernel
def t190183 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190183_ok : checkTreeNode 12 85 14 [1,3,0,10,7,5,9,11,0,2,6] [13] [] t190183 = true := by
  decide +kernel
def t164402 : CertTree := (.conflictDup 3 5 8 11)
theorem t164402_ok : checkTreeNode 12 85 13 [1,3,0,11,9,5,10,7,12,2,6] [] [] t164402 = true := by
  decide +kernel
def t164401 : CertTree := (.conflictDup 1 3 5 7)
theorem t164401_ok : checkTreeNode 12 85 13 [1,3,12,11,9,5,10,7,0,2,6] [] [] t164401 = true := by
  decide +kernel
def t164400 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164400_ok : checkTreeNode 12 85 13 [1,3,0,11,9,5,10,7,0,2,6] [12] [] t164400 = true := by
  decide +kernel
def t164399 : CertTree := (.conflictDup 4 6 8 10)
theorem t164399_ok : checkTreeNode 12 85 13 [1,3,0,10,9,5,11,7,12,2,6] [] [] t164399 = true := by
  decide +kernel
def t164398 : CertTree := (.conflictDup 0 3 5 7)
theorem t164398_ok : checkTreeNode 12 85 13 [1,3,12,10,9,5,11,7,0,2,6] [] [] t164398 = true := by
  decide +kernel
def t164397 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164397_ok : checkTreeNode 12 85 13 [1,3,0,10,9,5,11,7,0,2,6] [12] [] t164397 = true := by
  decide +kernel
def t164396 : CertTree := (.conflictDup 3 5 8 11)
theorem t164396_ok : checkTreeNode 12 85 13 [1,3,0,9,11,5,10,7,12,2,6] [] [] t164396 = true := by
  decide +kernel
def t164395 : CertTree := (.conflictDup 1 3 5 7)
theorem t164395_ok : checkTreeNode 12 85 13 [1,3,12,9,11,5,10,7,0,2,6] [] [] t164395 = true := by
  decide +kernel
def t164394 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164394_ok : checkTreeNode 12 85 13 [1,3,0,9,11,5,10,7,0,2,6] [12] [] t164394 = true := by
  decide +kernel
def t164393 : CertTree := (.conflictDup 3 5 7 9)
theorem t164393_ok : checkTreeNode 12 85 13 [1,3,0,9,10,5,11,7,12,2,6] [] [] t164393 = true := by
  decide +kernel
def t164392 : CertTree := (.conflictDup 0 3 5 7)
theorem t164392_ok : checkTreeNode 12 85 13 [1,3,12,9,10,5,11,7,0,2,6] [] [] t164392 = true := by
  decide +kernel
def t164391 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164391_ok : checkTreeNode 12 85 13 [1,3,0,9,10,5,11,7,0,2,6] [12] [] t164391 = true := by
  decide +kernel
def t164390 : CertTree := (.advance 0 3 t190210)
theorem t164390_ok : checkTreeNode 12 85 13 [1,3,9,11,10,5,0,7,0,2,6] [] [] t164390 = true := by
  dsimp only [t164390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190210_ok]
  decide +kernel
def t164389 : CertTree := (.branch false t190207 [(2,t190208),(8,t190209)])
theorem t164389_ok : checkTreeNode 12 85 13 [1,3,0,11,9,5,7,10,0,2,6] [] [] t164389 = true := by
  dsimp only [t164389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190207_ok,t190208_ok,t190209_ok]
  decide +kernel
def t164388 : CertTree := (.branch false t190204 [(2,t190205),(8,t190206)])
theorem t164388_ok : checkTreeNode 12 85 13 [1,3,0,10,9,5,7,11,0,2,6] [] [] t164388 = true := by
  dsimp only [t164388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190204_ok,t190205_ok,t190206_ok]
  decide +kernel
def t164387 : CertTree := (.branch false t190201 [(2,t190202),(8,t190203)])
theorem t164387_ok : checkTreeNode 12 85 13 [1,3,0,9,11,5,7,10,0,2,6] [] [] t164387 = true := by
  dsimp only [t164387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190201_ok,t190202_ok,t190203_ok]
  decide +kernel
def t164386 : CertTree := (.branch false t190198 [(4,t190199),(8,t190200)])
theorem t164386_ok : checkTreeNode 12 85 13 [1,3,11,9,0,5,7,10,0,2,6] [] [] t164386 = true := by
  dsimp only [t164386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190198_ok,t190199_ok,t190200_ok]
  decide +kernel
def t164385 : CertTree := (.branch false t190195 [(2,t190196),(8,t190197)])
theorem t164385_ok : checkTreeNode 12 85 13 [1,3,0,9,10,5,7,11,0,2,6] [] [] t164385 = true := by
  dsimp only [t164385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190195_ok,t190196_ok,t190197_ok]
  decide +kernel
def t164384 : CertTree := (.branch false t190192 [(2,t190193),(8,t190194)])
theorem t164384_ok : checkTreeNode 12 85 13 [1,3,0,11,7,5,10,9,0,2,6] [] [] t164384 = true := by
  dsimp only [t164384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190192_ok,t190193_ok,t190194_ok]
  decide +kernel
def t164383 : CertTree := (.branch false t190189 [(2,t190190),(8,t190191)])
theorem t164383_ok : checkTreeNode 12 85 13 [1,3,0,10,7,5,11,9,0,2,6] [] [] t164383 = true := by
  dsimp only [t164383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190189_ok,t190190_ok,t190191_ok]
  decide +kernel
def t164382 : CertTree := (.branch false t190186 [(2,t190187),(8,t190188)])
theorem t164382_ok : checkTreeNode 12 85 13 [1,3,0,11,7,5,9,10,0,2,6] [] [] t164382 = true := by
  dsimp only [t164382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190186_ok,t190187_ok,t190188_ok]
  decide +kernel
def t164381 : CertTree := (.branch false t190183 [(2,t190184),(8,t190185)])
theorem t164381_ok : checkTreeNode 12 85 13 [1,3,0,10,7,5,9,11,0,2,6] [] [] t164381 = true := by
  dsimp only [t164381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190183_ok,t190184_ok,t190185_ok]
  decide +kernel
def t127239 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t127239_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,9,7,11,2,6] [] [] t127239 = true := by
  decide +kernel
def t127238 : CertTree := (.conflictDup 3 5 5 8)
theorem t127238_ok : checkTreeNode 12 85 12 [1,3,0,11,10,5,9,7,0,2,6] [] [] t127238 = true := by
  decide +kernel
def t127237 : CertTree := (.conflictDup 1 3 5 7)
theorem t127237_ok : checkTreeNode 12 85 12 [1,3,11,0,10,5,9,7,0,2,6] [] [] t127237 = true := by
  decide +kernel
def t127236 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127236_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,9,7,0,2,6] [11] [] t127236 = true := by
  decide +kernel
def t127235 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t127235_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,9,7,11,2,6] [] [] t127235 = true := by
  decide +kernel
def t127234 : CertTree := (.conflictDup 4 6 6 8)
theorem t127234_ok : checkTreeNode 12 85 12 [1,3,0,10,11,5,9,7,0,2,6] [] [] t127234 = true := by
  decide +kernel
def t127233 : CertTree := (.conflictDup 2 4 5 8)
theorem t127233_ok : checkTreeNode 12 85 12 [1,3,11,10,0,5,9,7,0,2,6] [] [] t127233 = true := by
  decide +kernel
def t127232 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127232_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,9,7,0,2,6] [11] [] t127232 = true := by
  decide +kernel
def t127231 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t127231_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,10,7,11,2,6] [] [] t127231 = true := by
  decide +kernel
def t127230 : CertTree := (.branch false t164400 [(2,t164401),(8,t164402)])
theorem t127230_ok : checkTreeNode 12 85 12 [1,3,0,11,9,5,10,7,0,2,6] [] [] t127230 = true := by
  dsimp only [t127230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164400_ok,t164401_ok,t164402_ok]
  decide +kernel
def t127229 : CertTree := (.conflictDup 0 3 5 7)
theorem t127229_ok : checkTreeNode 12 85 12 [1,3,11,0,9,5,10,7,0,2,6] [] [] t127229 = true := by
  decide +kernel
def t127228 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127228_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,10,7,0,2,6] [11] [] t127228 = true := by
  decide +kernel
def t127227 : CertTree := (.conflictDup 3 5 8 11)
theorem t127227_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,0,7,11,2,6] [] [] t127227 = true := by
  decide +kernel
def t127226 : CertTree := (.branch false t164397 [(2,t164398),(8,t164399)])
theorem t127226_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,11,7,0,2,6] [] [] t127226 = true := by
  dsimp only [t127226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164397_ok,t164398_ok,t164399_ok]
  decide +kernel
def t127225 : CertTree := (.conflictDup 1 3 4 6)
theorem t127225_ok : checkTreeNode 12 85 12 [1,3,11,10,9,5,0,7,0,2,6] [] [] t127225 = true := by
  decide +kernel
def t127224 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127224_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,0,7,0,2,6] [11] [] t127224 = true := by
  decide +kernel
def t127223 : CertTree := (.conflictDup 6 8 8 11)
theorem t127223_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,11,7,10,2,6] [] [] t127223 = true := by
  decide +kernel
def t127222 : CertTree := (.conflictDup 3 6 7 11)
theorem t127222_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,0,7,10,2,6] [] [] t127222 = true := by
  decide +kernel
def t127221 : CertTree := (.dual 4 [(1,p 0xf1ce61a2948),(1,p 0x3c7398294a)] [])
theorem t127221_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,0,7,10,2,6] [] [] t127221 = true := by
  decide +kernel
def t127220 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t127220_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,0,7,10,2,6] [11] [] t127220 = true := by
  decide +kernel
def t127219 : CertTree := (.dual 10000 [(741,p 0x22394824418820c2),(740,p 0x1e314824418820c2),(371,p 0x394a1c318818c2)] [])
theorem t127219_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,10,7,11,2,6] [] [] t127219 = true := by
  decide +kernel
def t127218 : CertTree := (.branch false t164394 [(2,t164395),(8,t164396)])
theorem t127218_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,10,7,0,2,6] [] [] t127218 = true := by
  dsimp only [t127218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164394_ok,t164395_ok,t164396_ok]
  decide +kernel
def t127217 : CertTree := (.conflictDup 0 3 5 7)
theorem t127217_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,10,7,0,2,6] [] [] t127217 = true := by
  decide +kernel
def t127216 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127216_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,10,7,0,2,6] [11] [] t127216 = true := by
  decide +kernel
def t127215 : CertTree := (.conflictDup 3 5 8 11)
theorem t127215_ok : checkTreeNode 12 85 12 [1,3,0,9,10,5,0,7,11,2,6] [] [] t127215 = true := by
  decide +kernel
def t127214 : CertTree := (.branch false t164391 [(2,t164392),(8,t164393)])
theorem t127214_ok : checkTreeNode 12 85 12 [1,3,0,9,10,5,11,7,0,2,6] [] [] t127214 = true := by
  dsimp only [t127214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164391_ok,t164392_ok,t164393_ok]
  decide +kernel
def t127213 : CertTree := (.conflictDup 0 3 4 6)
theorem t127213_ok : checkTreeNode 12 85 12 [1,3,11,9,10,5,0,7,0,2,6] [] [] t127213 = true := by
  decide +kernel
def t127212 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127212_ok : checkTreeNode 12 85 12 [1,3,0,9,10,5,0,7,0,2,6] [11] [] t127212 = true := by
  decide +kernel
def t127211 : CertTree := (.conflictDup 0 3 8 10)
theorem t127211_ok : checkTreeNode 12 85 12 [1,3,9,0,10,5,0,7,11,2,6] [] [] t127211 = true := by
  decide +kernel
def t127210 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t127210_ok : checkTreeNode 12 85 12 [1,3,9,0,10,5,11,7,0,2,6] [] [] t127210 = true := by
  decide +kernel
def t127209 : CertTree := (.advance 1 3 t164390)
theorem t127209_ok : checkTreeNode 12 85 12 [1,3,9,11,10,5,0,7,0,2,6] [] [] t127209 = true := by
  dsimp only [t127209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164390_ok]
  decide +kernel
def t127208 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t127208_ok : checkTreeNode 12 85 12 [1,3,9,0,10,5,0,7,0,2,6] [11] [] t127208 = true := by
  decide +kernel
def t127207 : CertTree := (.conflictDup 4 7 7 10)
theorem t127207_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,7,9,11,2,6] [] [] t127207 = true := by
  decide +kernel
def t127206 : CertTree := (.conflictDup 3 5 5 8)
theorem t127206_ok : checkTreeNode 12 85 12 [1,3,0,11,10,5,7,9,0,2,6] [] [] t127206 = true := by
  decide +kernel
def t127205 : CertTree := (.conflictDup 0 3 4 6)
theorem t127205_ok : checkTreeNode 12 85 12 [1,3,11,0,10,5,7,9,0,2,6] [] [] t127205 = true := by
  decide +kernel
def t127204 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127204_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,7,9,0,2,6] [11] [] t127204 = true := by
  decide +kernel
def t127203 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x629418c6)] [])
theorem t127203_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,7,9,11,2,6] [] [] t127203 = true := by
  decide +kernel
def t127202 : CertTree := (.conflictDup 4 6 6 8)
theorem t127202_ok : checkTreeNode 12 85 12 [1,3,0,10,11,5,7,9,0,2,6] [] [] t127202 = true := by
  decide +kernel
def t127201 : CertTree := (.conflictDup 2 4 5 8)
theorem t127201_ok : checkTreeNode 12 85 12 [1,3,11,10,0,5,7,9,0,2,6] [] [] t127201 = true := by
  decide +kernel
def t127200 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127200_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,7,9,0,2,6] [11] [] t127200 = true := by
  decide +kernel
def t127199 : CertTree := (.conflictDup 4 7 7 9)
theorem t127199_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,7,10,11,2,6] [] [] t127199 = true := by
  decide +kernel
def t127198 : CertTree := (.advance 5 7 t164389)
theorem t127198_ok : checkTreeNode 12 85 12 [1,3,0,11,9,5,7,10,0,2,6] [] [] t127198 = true := by
  dsimp only [t127198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164389_ok]
  decide +kernel
def t127197 : CertTree := (.conflictDup 1 3 4 6)
theorem t127197_ok : checkTreeNode 12 85 12 [1,3,11,0,9,5,7,10,0,2,6] [] [] t127197 = true := by
  decide +kernel
def t127196 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127196_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,7,10,0,2,6] [11] [] t127196 = true := by
  decide +kernel
def t127195 : CertTree := (.conflictDup 3 5 8 11)
theorem t127195_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,7,0,11,2,6] [] [] t127195 = true := by
  decide +kernel
def t127194 : CertTree := (.advance 5 7 t164388)
theorem t127194_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,7,11,0,2,6] [] [] t127194 = true := by
  dsimp only [t127194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164388_ok]
  decide +kernel
def t127193 : CertTree := (.conflictDup 2 4 4 7)
theorem t127193_ok : checkTreeNode 12 85 12 [1,3,11,10,9,5,7,0,0,2,6] [] [] t127193 = true := by
  decide +kernel
def t127192 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127192_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,7,0,0,2,6] [11] [] t127192 = true := by
  decide +kernel
def t127191 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t127191_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,7,10,11,2,6] [] [] t127191 = true := by
  decide +kernel
def t127190 : CertTree := (.advance 5 7 t164387)
theorem t127190_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,7,10,0,2,6] [] [] t127190 = true := by
  dsimp only [t127190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164387_ok]
  decide +kernel
def t127189 : CertTree := (.advance 5 7 t164386)
theorem t127189_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,7,10,0,2,6] [] [] t127189 = true := by
  dsimp only [t127189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164386_ok]
  decide +kernel
def t127188 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127188_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,7,10,0,2,6] [11] [] t127188 = true := by
  decide +kernel
def t127187 : CertTree := (.conflictDup 3 5 8 11)
theorem t127187_ok : checkTreeNode 12 85 12 [1,3,0,9,10,5,7,0,11,2,6] [] [] t127187 = true := by
  decide +kernel
def t127186 : CertTree := (.advance 5 7 t164385)
theorem t127186_ok : checkTreeNode 12 85 12 [1,3,0,9,10,5,7,11,0,2,6] [] [] t127186 = true := by
  dsimp only [t127186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164385_ok]
  decide +kernel
def t127185 : CertTree := (.conflictDup 0 3 4 6)
theorem t127185_ok : checkTreeNode 12 85 12 [1,3,11,9,10,5,7,0,0,2,6] [] [] t127185 = true := by
  decide +kernel
def t127184 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127184_ok : checkTreeNode 12 85 12 [1,3,0,9,10,5,7,0,0,2,6] [11] [] t127184 = true := by
  decide +kernel
def t127183 : CertTree := (.conflictDup 6 8 8 11)
theorem t127183_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,10,9,11,2,6] [] [] t127183 = true := by
  decide +kernel
def t127182 : CertTree := (.advance 4 6 t164384)
theorem t127182_ok : checkTreeNode 12 85 12 [1,3,0,11,7,5,10,9,0,2,6] [] [] t127182 = true := by
  dsimp only [t127182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164384_ok]
  decide +kernel
def t127181 : CertTree := (.conflictDup 0 3 5 7)
theorem t127181_ok : checkTreeNode 12 85 12 [1,3,11,0,7,5,10,9,0,2,6] [] [] t127181 = true := by
  decide +kernel
def t127180 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127180_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,10,9,0,2,6] [11] [] t127180 = true := by
  decide +kernel
def t127179 : CertTree := (.conflictDup 3 6 7 10)
theorem t127179_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,0,9,11,2,6] [] [] t127179 = true := by
  decide +kernel
def t127178 : CertTree := (.advance 4 6 t164383)
theorem t127178_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,11,9,0,2,6] [] [] t127178 = true := by
  dsimp only [t127178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164383_ok]
  decide +kernel
def t127177 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t127177_ok : checkTreeNode 12 85 12 [1,3,11,10,7,5,0,9,0,2,6] [] [] t127177 = true := by
  decide +kernel
def t127176 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127176_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,0,9,0,2,6] [11] [] t127176 = true := by
  decide +kernel
def t127175 : CertTree := (.conflictDup 6 8 8 11)
theorem t127175_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,9,10,11,2,6] [] [] t127175 = true := by
  decide +kernel
def t127174 : CertTree := (.advance 4 6 t164382)
theorem t127174_ok : checkTreeNode 12 85 12 [1,3,0,11,7,5,9,10,0,2,6] [] [] t127174 = true := by
  dsimp only [t127174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164382_ok]
  decide +kernel
def t127173 : CertTree := (.conflictDup 1 3 5 7)
theorem t127173_ok : checkTreeNode 12 85 12 [1,3,11,0,7,5,9,10,0,2,6] [] [] t127173 = true := by
  decide +kernel
def t127172 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127172_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,9,10,0,2,6] [11] [] t127172 = true := by
  decide +kernel
def t127171 : CertTree := (.dual 10000 [(3333,p 0x42101c318818c2),(6667,p 0x4210)] [])
theorem t127171_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,9,0,11,2,6] [] [] t127171 = true := by
  decide +kernel
def t127170 : CertTree := (.advance 4 6 t164381)
theorem t127170_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,9,11,0,2,6] [] [] t127170 = true := by
  dsimp only [t127170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164381_ok]
  decide +kernel
def t127169 : CertTree := (.conflictDup 1 3 5 7)
theorem t127169_ok : checkTreeNode 12 85 12 [1,3,11,10,7,5,9,0,0,2,6] [] [] t127169 = true := by
  decide +kernel
def t127168 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127168_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,9,0,0,2,6] [11] [] t127168 = true := by
  decide +kernel
def t127167 : CertTree := (.conflictDup 3 6 7 9)
theorem t127167_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,0,10,11,2,6] [] [] t127167 = true := by
  decide +kernel
def t127166 : CertTree := (.conflictDup 3 6 6 8)
theorem t127166_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,11,10,0,2,6] [] [] t127166 = true := by
  decide +kernel
def t127165 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t127165_ok : checkTreeNode 12 85 12 [1,3,11,9,7,5,0,10,0,2,6] [] [] t127165 = true := by
  decide +kernel
def t127164 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127164_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,0,10,0,2,6] [11] [] t127164 = true := by
  decide +kernel
def t127163 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t127163_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,10,0,11,2,6] [] [] t127163 = true := by
  decide +kernel
def t127162 : CertTree := (.conflictDup 3 6 6 8)
theorem t127162_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,10,11,0,2,6] [] [] t127162 = true := by
  decide +kernel
def t127161 : CertTree := (.conflictDup 0 3 5 7)
theorem t127161_ok : checkTreeNode 12 85 12 [1,3,11,9,7,5,10,0,0,2,6] [] [] t127161 = true := by
  decide +kernel
def t127160 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127160_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,10,0,0,2,6] [11] [] t127160 = true := by
  decide +kernel
def t90258 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t90258_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,9,7,10,2,6] [] [] t90258 = true := by
  decide +kernel
def t90257 : CertTree := (.branch false t127236 [(2,t127237),(3,t127238),(8,t127239)])
theorem t90257_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,9,7,0,2,6] [] [] t90257 = true := by
  dsimp only [t90257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127236_ok,t127237_ok,t127238_ok,t127239_ok]
  decide +kernel
def t90256 : CertTree := (.branch false t127232 [(2,t127233),(4,t127234),(8,t127235)])
theorem t90256_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,9,7,0,2,6] [] [] t90256 = true := by
  dsimp only [t90256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127232_ok,t127233_ok,t127234_ok,t127235_ok]
  decide +kernel
def t90255 : CertTree := (.conflictDup 0 3 5 7)
theorem t90255_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,9,7,0,2,6] [] [] t90255 = true := by
  decide +kernel
def t90254 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90254_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,9,7,0,2,6] [10] [] t90254 = true := by
  decide +kernel
def t90253 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t90253_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,0,7,10,2,6] [] [] t90253 = true := by
  decide +kernel
def t90252 : CertTree := (.branch false t127228 [(2,t127229),(3,t127230),(8,t127231)])
theorem t90252_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,10,7,0,2,6] [] [] t90252 = true := by
  dsimp only [t90252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127228_ok,t127229_ok,t127230_ok,t127231_ok]
  decide +kernel
def t90251 : CertTree := (.branch false t127224 [(2,t127225),(6,t127226),(8,t127227)])
theorem t90251_ok : checkTreeNode 12 85 11 [1,3,0,10,9,5,0,7,0,2,6] [] [] t90251 = true := by
  dsimp only [t90251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127224_ok,t127225_ok,t127226_ok,t127227_ok]
  decide +kernel
def t90250 : CertTree := (.conflictDup 0 3 4 6)
theorem t90250_ok : checkTreeNode 12 85 11 [1,3,10,0,9,5,0,7,0,2,6] [] [] t90250 = true := by
  decide +kernel
def t90249 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90249_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,0,7,0,2,6] [10] [] t90249 = true := by
  decide +kernel
def t90248 : CertTree := (.branch false t127220 [(2,t127221),(4,t127222),(6,t127223)])
theorem t90248_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,0,7,10,2,6] [] [] t90248 = true := by
  dsimp only [t90248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127220_ok,t127221_ok,t127222_ok,t127223_ok]
  decide +kernel
def t90247 : CertTree := (.branch false t127216 [(2,t127217),(4,t127218),(8,t127219)])
theorem t90247_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,10,7,0,2,6] [] [] t90247 = true := by
  dsimp only [t90247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127216_ok,t127217_ok,t127218_ok,t127219_ok]
  decide +kernel
def t90246 : CertTree := (.branch false t127212 [(2,t127213),(6,t127214),(8,t127215)])
theorem t90246_ok : checkTreeNode 12 85 11 [1,3,0,9,10,5,0,7,0,2,6] [] [] t90246 = true := by
  dsimp only [t90246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127212_ok,t127213_ok,t127214_ok,t127215_ok]
  decide +kernel
def t90245 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t90245_ok : checkTreeNode 12 85 11 [1,3,10,9,0,5,0,7,0,2,6] [] [] t90245 = true := by
  decide +kernel
def t90244 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90244_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,0,7,0,2,6] [10] [] t90244 = true := by
  decide +kernel
def t90243 : CertTree := (.conflictDup 1 3 8 10)
theorem t90243_ok : checkTreeNode 12 85 11 [1,3,9,0,0,5,0,7,10,2,6] [] [] t90243 = true := by
  decide +kernel
def t90242 : CertTree := (.dual 10002 [(1429,p 0x1729281e58841842082102),(1428,p 0x29291a2108),(1429,p 0x162108)] [])
theorem t90242_ok : checkTreeNode 12 85 11 [1,3,9,0,0,5,10,7,0,2,6] [] [] t90242 = true := by
  decide +kernel
def t90241 : CertTree := (.branch false t127208 [(3,t127209),(6,t127210),(8,t127211)])
theorem t90241_ok : checkTreeNode 12 85 11 [1,3,9,0,10,5,0,7,0,2,6] [] [] t90241 = true := by
  dsimp only [t90241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127208_ok,t127209_ok,t127210_ok,t127211_ok]
  decide +kernel
def t90240 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t90240_ok : checkTreeNode 12 85 11 [1,3,9,10,0,5,0,7,0,2,6] [] [] t90240 = true := by
  decide +kernel
def t90239 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t90239_ok : checkTreeNode 12 85 11 [1,3,9,0,0,5,0,7,0,2,6] [10] [] t90239 = true := by
  decide +kernel
def t90238 : CertTree := (.conflictDup 5 7 8 10)
theorem t90238_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,7,9,10,2,6] [] [] t90238 = true := by
  decide +kernel
def t90237 : CertTree := (.branch false t127204 [(2,t127205),(3,t127206),(8,t127207)])
theorem t90237_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,7,9,0,2,6] [] [] t90237 = true := by
  dsimp only [t90237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127204_ok,t127205_ok,t127206_ok,t127207_ok]
  decide +kernel
def t90236 : CertTree := (.branch false t127200 [(2,t127201),(4,t127202),(8,t127203)])
theorem t90236_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,7,9,0,2,6] [] [] t90236 = true := by
  dsimp only [t90236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127200_ok,t127201_ok,t127202_ok,t127203_ok]
  decide +kernel
def t90235 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t90235_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,7,9,0,2,6] [] [] t90235 = true := by
  decide +kernel
def t90234 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90234_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,7,9,0,2,6] [10] [] t90234 = true := by
  decide +kernel
def t90233 : CertTree := (.conflictDup 5 7 8 10)
theorem t90233_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,7,0,10,2,6] [] [] t90233 = true := by
  decide +kernel
def t90232 : CertTree := (.branch false t127196 [(2,t127197),(3,t127198),(8,t127199)])
theorem t90232_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,7,10,0,2,6] [] [] t90232 = true := by
  dsimp only [t90232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127196_ok,t127197_ok,t127198_ok,t127199_ok]
  decide +kernel
def t90231 : CertTree := (.branch false t127192 [(2,t127193),(7,t127194),(8,t127195)])
theorem t90231_ok : checkTreeNode 12 85 11 [1,3,0,10,9,5,7,0,0,2,6] [] [] t90231 = true := by
  dsimp only [t90231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127192_ok,t127193_ok,t127194_ok,t127195_ok]
  decide +kernel
def t90230 : CertTree := (.conflictDup 0 3 4 6)
theorem t90230_ok : checkTreeNode 12 85 11 [1,3,10,0,9,5,7,0,0,2,6] [] [] t90230 = true := by
  decide +kernel
def t90229 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90229_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,7,0,0,2,6] [10] [] t90229 = true := by
  decide +kernel
def t90228 : CertTree := (.conflictDup 5 7 8 10)
theorem t90228_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,7,0,10,2,6] [] [] t90228 = true := by
  decide +kernel
def t90227 : CertTree := (.branch false t127188 [(2,t127189),(4,t127190),(8,t127191)])
theorem t90227_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,7,10,0,2,6] [] [] t90227 = true := by
  dsimp only [t90227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127188_ok,t127189_ok,t127190_ok,t127191_ok]
  decide +kernel
def t90226 : CertTree := (.branch false t127184 [(2,t127185),(7,t127186),(8,t127187)])
theorem t90226_ok : checkTreeNode 12 85 11 [1,3,0,9,10,5,7,0,0,2,6] [] [] t90226 = true := by
  dsimp only [t90226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127184_ok,t127185_ok,t127186_ok,t127187_ok]
  decide +kernel
def t90225 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t90225_ok : checkTreeNode 12 85 11 [1,3,10,9,0,5,7,0,0,2,6] [] [] t90225 = true := by
  decide +kernel
def t90224 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90224_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,7,0,0,2,6] [10] [] t90224 = true := by
  decide +kernel
def t90223 : CertTree := (.conflictDup 4 6 8 10)
theorem t90223_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,0,9,10,2,6] [] [] t90223 = true := by
  decide +kernel
def t90222 : CertTree := (.branch false t127180 [(2,t127181),(3,t127182),(8,t127183)])
theorem t90222_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,10,9,0,2,6] [] [] t90222 = true := by
  dsimp only [t90222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127180_ok,t127181_ok,t127182_ok,t127183_ok]
  decide +kernel
def t90221 : CertTree := (.branch false t127176 [(2,t127177),(6,t127178),(8,t127179)])
theorem t90221_ok : checkTreeNode 12 85 11 [1,3,0,10,7,5,0,9,0,2,6] [] [] t90221 = true := by
  dsimp only [t90221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127176_ok,t127177_ok,t127178_ok,t127179_ok]
  decide +kernel
def t90220 : CertTree := (.dual 2 [(1,p 0x14948739c2108),(1,p 0x739c2108)] [])
theorem t90220_ok : checkTreeNode 12 85 11 [1,3,10,0,7,5,0,9,0,2,6] [] [] t90220 = true := by
  decide +kernel
def t90219 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90219_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,0,9,0,2,6] [10] [] t90219 = true := by
  decide +kernel
def t90218 : CertTree := (.conflictDup 4 6 8 10)
theorem t90218_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,9,0,10,2,6] [] [] t90218 = true := by
  decide +kernel
def t90217 : CertTree := (.branch false t127172 [(2,t127173),(3,t127174),(8,t127175)])
theorem t90217_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,9,10,0,2,6] [] [] t90217 = true := by
  dsimp only [t90217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127172_ok,t127173_ok,t127174_ok,t127175_ok]
  decide +kernel
def t90216 : CertTree := (.branch false t127168 [(2,t127169),(7,t127170),(8,t127171)])
theorem t90216_ok : checkTreeNode 12 85 11 [1,3,0,10,7,5,9,0,0,2,6] [] [] t90216 = true := by
  dsimp only [t90216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127168_ok,t127169_ok,t127170_ok,t127171_ok]
  decide +kernel
def t90215 : CertTree := (.conflictDup 0 3 5 7)
theorem t90215_ok : checkTreeNode 12 85 11 [1,3,10,0,7,5,9,0,0,2,6] [] [] t90215 = true := by
  decide +kernel
def t90214 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90214_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,9,0,0,2,6] [10] [] t90214 = true := by
  decide +kernel
def t90213 : CertTree := (.conflictDup 4 6 8 10)
theorem t90213_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,0,0,10,2,6] [] [] t90213 = true := by
  decide +kernel
def t90212 : CertTree := (.branch false t127164 [(2,t127165),(6,t127166),(8,t127167)])
theorem t90212_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,0,10,0,2,6] [] [] t90212 = true := by
  dsimp only [t90212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127164_ok,t127165_ok,t127166_ok,t127167_ok]
  decide +kernel
def t90211 : CertTree := (.branch false t127160 [(2,t127161),(7,t127162),(8,t127163)])
theorem t90211_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,10,0,0,2,6] [] [] t90211 = true := by
  dsimp only [t90211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127160_ok,t127161_ok,t127162_ok,t127163_ok]
  decide +kernel
def t90210 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t90210_ok : checkTreeNode 12 85 11 [1,3,10,9,7,5,0,0,0,2,6] [] [] t90210 = true := by
  decide +kernel
def t90209 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t90209_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,0,0,0,2,6] [10] [] t90209 = true := by
  decide +kernel
def t54360 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t54360_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,0,7,9,2,6] [] [] t54360 = true := by
  decide +kernel
def t54359 : CertTree := (.branch false t90254 [(2,t90255),(3,t90256),(4,t90257),(8,t90258)])
theorem t54359_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,9,7,0,2,6] [] [] t54359 = true := by
  dsimp only [t54359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90254_ok,t90255_ok,t90256_ok,t90257_ok,t90258_ok]
  decide +kernel
def t54358 : CertTree := (.branch false t90249 [(2,t90250),(3,t90251),(6,t90252),(8,t90253)])
theorem t54358_ok : checkTreeNode 12 85 10 [1,3,0,0,9,5,0,7,0,2,6] [] [] t54358 = true := by
  dsimp only [t54358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90249_ok,t90250_ok,t90251_ok,t90252_ok,t90253_ok]
  decide +kernel
def t54357 : CertTree := (.branch false t90244 [(2,t90245),(4,t90246),(6,t90247),(8,t90248)])
theorem t54357_ok : checkTreeNode 12 85 10 [1,3,0,9,0,5,0,7,0,2,6] [] [] t54357 = true := by
  dsimp only [t54357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90244_ok,t90245_ok,t90246_ok,t90247_ok,t90248_ok]
  decide +kernel
def t54356 : CertTree := (.branch false t90239 [(3,t90240),(4,t90241),(6,t90242),(8,t90243)])
theorem t54356_ok : checkTreeNode 12 85 10 [1,3,9,0,0,5,0,7,0,2,6] [] [] t54356 = true := by
  dsimp only [t54356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90239_ok,t90240_ok,t90241_ok,t90242_ok,t90243_ok]
  decide +kernel
def t54355 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t54355_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,0,7,0,2,6] [9] [] t54355 = true := by
  decide +kernel
def t54354 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t54354_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,7,0,9,2,6] [] [] t54354 = true := by
  decide +kernel
def t54353 : CertTree := (.branch false t90234 [(2,t90235),(3,t90236),(4,t90237),(8,t90238)])
theorem t54353_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,7,9,0,2,6] [] [] t54353 = true := by
  dsimp only [t54353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90234_ok,t90235_ok,t90236_ok,t90237_ok,t90238_ok]
  decide +kernel
def t54352 : CertTree := (.branch false t90229 [(2,t90230),(3,t90231),(7,t90232),(8,t90233)])
theorem t54352_ok : checkTreeNode 12 85 10 [1,3,0,0,9,5,7,0,0,2,6] [] [] t54352 = true := by
  dsimp only [t54352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90229_ok,t90230_ok,t90231_ok,t90232_ok,t90233_ok]
  decide +kernel
def t54351 : CertTree := (.branch false t90224 [(2,t90225),(4,t90226),(7,t90227),(8,t90228)])
theorem t54351_ok : checkTreeNode 12 85 10 [1,3,0,9,0,5,7,0,0,2,6] [] [] t54351 = true := by
  dsimp only [t54351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90224_ok,t90225_ok,t90226_ok,t90227_ok,t90228_ok]
  decide +kernel
def t54350 : CertTree := (.conflictDup 1 3 5 7)
theorem t54350_ok : checkTreeNode 12 85 10 [1,3,9,0,0,5,7,0,0,2,6] [] [] t54350 = true := by
  decide +kernel
def t54349 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t54349_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,7,0,0,2,6] [9] [] t54349 = true := by
  decide +kernel
def t54348 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t54348_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,0,9,2,6] [] [] t54348 = true := by
  decide +kernel
def t54347 : CertTree := (.branch false t90219 [(2,t90220),(3,t90221),(6,t90222),(8,t90223)])
theorem t54347_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,9,0,2,6] [] [] t54347 = true := by
  dsimp only [t54347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90219_ok,t90220_ok,t90221_ok,t90222_ok,t90223_ok]
  decide +kernel
def t54346 : CertTree := (.branch false t90214 [(2,t90215),(3,t90216),(7,t90217),(8,t90218)])
theorem t54346_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,9,0,0,2,6] [] [] t54346 = true := by
  dsimp only [t54346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90214_ok,t90215_ok,t90216_ok,t90217_ok,t90218_ok]
  decide +kernel
def t54345 : CertTree := (.branch false t90209 [(2,t90210),(6,t90211),(7,t90212),(8,t90213)])
theorem t54345_ok : checkTreeNode 12 85 10 [1,3,0,9,7,5,0,0,0,2,6] [] [] t54345 = true := by
  dsimp only [t54345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90209_ok,t90210_ok,t90211_ok,t90212_ok,t90213_ok]
  decide +kernel
def t54344 : CertTree := (.conflictDup 1 3 4 6)
theorem t54344_ok : checkTreeNode 12 85 10 [1,3,9,0,7,5,0,0,0,2,6] [] [] t54344 = true := by
  decide +kernel
def t54343 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t54343_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,0,0,2,6] [9] [] t54343 = true := by
  decide +kernel
def t28996 : CertTree := (.branch false t54355 [(2,t54356),(3,t54357),(4,t54358),(6,t54359),(8,t54360)])
theorem t28996_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,7,0,2,6] [] [] t28996 = true := by
  dsimp only [t28996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54355_ok,t54356_ok,t54357_ok,t54358_ok,t54359_ok,t54360_ok]
  decide +kernel
def t28995 : CertTree := (.branch false t54349 [(2,t54350),(3,t54351),(4,t54352),(7,t54353),(8,t54354)])
theorem t28995_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,7,0,0,2,6] [] [] t28995 = true := by
  dsimp only [t28995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54349_ok,t54350_ok,t54351_ok,t54352_ok,t54353_ok,t54354_ok]
  decide +kernel
def t28994 : CertTree := (.branch false t54343 [(2,t54344),(3,t54345),(6,t54346),(7,t54347),(8,t54348)])
theorem t28994_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,0,0,0,2,6] [] [] t28994 = true := by
  dsimp only [t28994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54343_ok,t54344_ok,t54345_ok,t54346_ok,t54347_ok,t54348_ok]
  decide +kernel
def t14760 : CertTree := (.dual 9999 [(769,p 0x1754a41c89e78a41852082902),(2308,p 0x1544841c7962108)] [])
theorem t14760_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,5,0,0,2,6] [] [] t14760 = true := by
  decide +kernel
def t14759 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t14759_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,0,0,2,6] [7] [] t14759 = true := by
  decide +kernel
def t14737 : CertTree := (.dual 10000 [(3333,p 0x99e39cc3491c318818c2),(3334,p 0x111ce7162108),(3333,p 0x2108)] [])
theorem t14737_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,0,7,2,6] [] [] t14737 = true := by
  decide +kernel
def t14736 : CertTree := (.advance 9 11 t28996)
theorem t14736_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,7,0,2,6] [] [] t14736 = true := by
  dsimp only [t14736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28996_ok]
  decide +kernel
def t14735 : CertTree := (.advance 9 11 t28995)
theorem t14735_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,7,0,0,2,6] [] [] t14735 = true := by
  dsimp only [t14735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28995_ok]
  decide +kernel
def t14734 : CertTree := (.advance 9 11 t28994)
theorem t14734_ok : checkTreeNode 12 85 8 [1,3,0,0,7,5,0,0,0,2,6] [] [] t14734 = true := by
  dsimp only [t14734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28994_ok]
  decide +kernel
end Pure12L85
