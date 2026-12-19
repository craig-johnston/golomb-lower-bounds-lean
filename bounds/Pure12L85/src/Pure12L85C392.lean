import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199235 : CertTree := (.conflictDup 4 7 8 11)
theorem t199235_ok : checkTreeNode 12 85 14 [3,1,0,11,9,5,7,10,13,2,6] [] [] t199235 = true := by
  decide +kernel
def t199234 : CertTree := (.conflictDup 0 3 6 8)
theorem t199234_ok : checkTreeNode 12 85 14 [3,1,13,11,9,5,7,10,0,2,6] [] [] t199234 = true := by
  decide +kernel
def t199233 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199233_ok : checkTreeNode 12 85 14 [3,1,0,11,9,5,7,10,0,2,6] [13] [] t199233 = true := by
  decide +kernel
def t199232 : CertTree := (.conflictDup 4 7 8 11)
theorem t199232_ok : checkTreeNode 12 85 14 [3,1,0,10,9,5,7,11,13,2,6] [] [] t199232 = true := by
  decide +kernel
def t199231 : CertTree := (.conflictDup 2 4 5 8)
theorem t199231_ok : checkTreeNode 12 85 14 [3,1,13,10,9,5,7,11,0,2,6] [] [] t199231 = true := by
  decide +kernel
def t199230 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199230_ok : checkTreeNode 12 85 14 [3,1,0,10,9,5,7,11,0,2,6] [13] [] t199230 = true := by
  decide +kernel
def t199229 : CertTree := (.conflictDup 3 6 7 10)
theorem t199229_ok : checkTreeNode 12 85 14 [3,1,0,9,11,5,7,10,13,2,6] [] [] t199229 = true := by
  decide +kernel
def t199228 : CertTree := (.conflictDup 0 3 6 8)
theorem t199228_ok : checkTreeNode 12 85 14 [3,1,13,9,11,5,7,10,0,2,6] [] [] t199228 = true := by
  decide +kernel
def t199227 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199227_ok : checkTreeNode 12 85 14 [3,1,0,9,11,5,7,10,0,2,6] [13] [] t199227 = true := by
  decide +kernel
def t199226 : CertTree := (.conflictDup 4 6 8 10)
theorem t199226_ok : checkTreeNode 12 85 14 [3,1,0,9,10,5,7,11,13,2,6] [] [] t199226 = true := by
  decide +kernel
def t199225 : CertTree := (.conflictDup 1 4 5 8)
theorem t199225_ok : checkTreeNode 12 85 14 [3,1,13,9,10,5,7,11,0,2,6] [] [] t199225 = true := by
  decide +kernel
def t199224 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199224_ok : checkTreeNode 12 85 14 [3,1,0,9,10,5,7,11,0,2,6] [13] [] t199224 = true := by
  decide +kernel
def t199223 : CertTree := (.conflictDup 5 7 8 10)
theorem t199223_ok : checkTreeNode 12 85 14 [3,1,0,11,7,5,10,9,13,2,6] [] [] t199223 = true := by
  decide +kernel
def t199222 : CertTree := (.conflictDup 2 4 5 8)
theorem t199222_ok : checkTreeNode 12 85 14 [3,1,13,11,7,5,10,9,0,2,6] [] [] t199222 = true := by
  decide +kernel
def t199221 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199221_ok : checkTreeNode 12 85 14 [3,1,0,11,7,5,10,9,0,2,6] [13] [] t199221 = true := by
  decide +kernel
def t199220 : CertTree := (.conflictDup 3 6 7 9)
theorem t199220_ok : checkTreeNode 12 85 14 [3,1,0,10,7,5,11,9,13,2,6] [] [] t199220 = true := by
  decide +kernel
def t199219 : CertTree := (.conflictDup 2 4 4 7)
theorem t199219_ok : checkTreeNode 12 85 14 [3,1,13,10,7,5,11,9,0,2,6] [] [] t199219 = true := by
  decide +kernel
def t199218 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199218_ok : checkTreeNode 12 85 14 [3,1,0,10,7,5,11,9,0,2,6] [13] [] t199218 = true := by
  decide +kernel
def t199217 : CertTree := (.conflictDup 4 7 8 11)
theorem t199217_ok : checkTreeNode 12 85 14 [3,1,0,11,7,5,9,10,13,2,6] [] [] t199217 = true := by
  decide +kernel
def t199216 : CertTree := (.conflictDup 2 4 5 8)
theorem t199216_ok : checkTreeNode 12 85 14 [3,1,13,11,7,5,9,10,0,2,6] [] [] t199216 = true := by
  decide +kernel
def t199215 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199215_ok : checkTreeNode 12 85 14 [3,1,0,11,7,5,9,10,0,2,6] [13] [] t199215 = true := by
  decide +kernel
def t199214 : CertTree := (.conflictDup 4 7 8 11)
theorem t199214_ok : checkTreeNode 12 85 14 [3,1,0,10,7,5,9,11,13,2,6] [] [] t199214 = true := by
  decide +kernel
def t199213 : CertTree := (.conflictDup 1 3 5 7)
theorem t199213_ok : checkTreeNode 12 85 14 [3,1,13,10,7,5,9,11,0,2,6] [] [] t199213 = true := by
  decide +kernel
def t199212 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199212_ok : checkTreeNode 12 85 14 [3,1,0,10,7,5,9,11,0,2,6] [13] [] t199212 = true := by
  decide +kernel
def t181348 : CertTree := (.conflictDup 3 5 8 11)
theorem t181348_ok : checkTreeNode 12 85 13 [3,1,0,11,9,5,10,7,12,2,6] [] [] t181348 = true := by
  decide +kernel
def t181347 : CertTree := (.conflictDup 1 4 4 7)
theorem t181347_ok : checkTreeNode 12 85 13 [3,1,12,11,9,5,10,7,0,2,6] [] [] t181347 = true := by
  decide +kernel
def t181346 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181346_ok : checkTreeNode 12 85 13 [3,1,0,11,9,5,10,7,0,2,6] [12] [] t181346 = true := by
  decide +kernel
def t181345 : CertTree := (.conflictDup 4 6 8 10)
theorem t181345_ok : checkTreeNode 12 85 13 [3,1,0,10,9,5,11,7,12,2,6] [] [] t181345 = true := by
  decide +kernel
def t181344 : CertTree := (.conflictDup 1 4 5 8)
theorem t181344_ok : checkTreeNode 12 85 13 [3,1,12,10,9,5,11,7,0,2,6] [] [] t181344 = true := by
  decide +kernel
def t181343 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181343_ok : checkTreeNode 12 85 13 [3,1,0,10,9,5,11,7,0,2,6] [12] [] t181343 = true := by
  decide +kernel
def t181342 : CertTree := (.conflictDup 3 5 8 11)
theorem t181342_ok : checkTreeNode 12 85 13 [3,1,0,9,11,5,10,7,12,2,6] [] [] t181342 = true := by
  decide +kernel
def t181341 : CertTree := (.conflictDup 1 4 5 8)
theorem t181341_ok : checkTreeNode 12 85 13 [3,1,12,9,11,5,10,7,0,2,6] [] [] t181341 = true := by
  decide +kernel
def t181340 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181340_ok : checkTreeNode 12 85 13 [3,1,0,9,11,5,10,7,0,2,6] [12] [] t181340 = true := by
  decide +kernel
def t181339 : CertTree := (.conflictDup 3 5 7 9)
theorem t181339_ok : checkTreeNode 12 85 13 [3,1,0,9,10,5,11,7,12,2,6] [] [] t181339 = true := by
  decide +kernel
def t181338 : CertTree := (.conflictDup 0 3 5 7)
theorem t181338_ok : checkTreeNode 12 85 13 [3,1,12,9,10,5,11,7,0,2,6] [] [] t181338 = true := by
  decide +kernel
def t181337 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181337_ok : checkTreeNode 12 85 13 [3,1,0,9,10,5,11,7,0,2,6] [12] [] t181337 = true := by
  decide +kernel
def t181336 : CertTree := (.branch false t199233 [(2,t199234),(8,t199235)])
theorem t181336_ok : checkTreeNode 12 85 13 [3,1,0,11,9,5,7,10,0,2,6] [] [] t181336 = true := by
  dsimp only [t181336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199233_ok,t199234_ok,t199235_ok]
  decide +kernel
def t181335 : CertTree := (.branch false t199230 [(2,t199231),(8,t199232)])
theorem t181335_ok : checkTreeNode 12 85 13 [3,1,0,10,9,5,7,11,0,2,6] [] [] t181335 = true := by
  dsimp only [t181335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199230_ok,t199231_ok,t199232_ok]
  decide +kernel
def t181334 : CertTree := (.branch false t199227 [(2,t199228),(8,t199229)])
theorem t181334_ok : checkTreeNode 12 85 13 [3,1,0,9,11,5,7,10,0,2,6] [] [] t181334 = true := by
  dsimp only [t181334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199227_ok,t199228_ok,t199229_ok]
  decide +kernel
def t181333 : CertTree := (.branch false t199224 [(2,t199225),(8,t199226)])
theorem t181333_ok : checkTreeNode 12 85 13 [3,1,0,9,10,5,7,11,0,2,6] [] [] t181333 = true := by
  dsimp only [t181333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199224_ok,t199225_ok,t199226_ok]
  decide +kernel
def t181332 : CertTree := (.branch false t199221 [(2,t199222),(8,t199223)])
theorem t181332_ok : checkTreeNode 12 85 13 [3,1,0,11,7,5,10,9,0,2,6] [] [] t181332 = true := by
  dsimp only [t181332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199221_ok,t199222_ok,t199223_ok]
  decide +kernel
def t181331 : CertTree := (.branch false t199218 [(2,t199219),(8,t199220)])
theorem t181331_ok : checkTreeNode 12 85 13 [3,1,0,10,7,5,11,9,0,2,6] [] [] t181331 = true := by
  dsimp only [t181331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199218_ok,t199219_ok,t199220_ok]
  decide +kernel
def t181330 : CertTree := (.branch false t199215 [(2,t199216),(8,t199217)])
theorem t181330_ok : checkTreeNode 12 85 13 [3,1,0,11,7,5,9,10,0,2,6] [] [] t181330 = true := by
  dsimp only [t181330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199215_ok,t199216_ok,t199217_ok]
  decide +kernel
def t181329 : CertTree := (.branch false t199212 [(2,t199213),(8,t199214)])
theorem t181329_ok : checkTreeNode 12 85 13 [3,1,0,10,7,5,9,11,0,2,6] [] [] t181329 = true := by
  dsimp only [t181329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199212_ok,t199213_ok,t199214_ok]
  decide +kernel
def t181328 : CertTree := (.conflictDup 3 6 7 10)
theorem t181328_ok : checkTreeNode 12 85 13 [3,1,0,7,11,5,10,9,12,2,6] [] [] t181328 = true := by
  decide +kernel
def t181327 : CertTree := (.conflictDup 2 4 6 8)
theorem t181327_ok : checkTreeNode 12 85 13 [3,1,12,7,11,5,10,9,0,2,6] [] [] t181327 = true := by
  decide +kernel
def t181326 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181326_ok : checkTreeNode 12 85 13 [3,1,0,7,11,5,10,9,0,2,6] [12] [] t181326 = true := by
  decide +kernel
def t181325 : CertTree := (.conflictDup 6 8 8 11)
theorem t181325_ok : checkTreeNode 12 85 13 [3,1,0,7,10,5,11,9,12,2,6] [] [] t181325 = true := by
  decide +kernel
def t181324 : CertTree := (.conflictDup 1 4 6 8)
theorem t181324_ok : checkTreeNode 12 85 13 [3,1,12,7,10,5,11,9,0,2,6] [] [] t181324 = true := by
  decide +kernel
def t181323 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181323_ok : checkTreeNode 12 85 13 [3,1,0,7,10,5,11,9,0,2,6] [12] [] t181323 = true := by
  decide +kernel
def t181322 : CertTree := (.conflictDup 5 7 8 10)
theorem t181322_ok : checkTreeNode 12 85 13 [3,1,0,7,11,5,9,10,12,2,6] [] [] t181322 = true := by
  decide +kernel
def t181321 : CertTree := (.conflictDup 2 4 6 8)
theorem t181321_ok : checkTreeNode 12 85 13 [3,1,12,7,11,5,9,10,0,2,6] [] [] t181321 = true := by
  decide +kernel
def t181320 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181320_ok : checkTreeNode 12 85 13 [3,1,0,7,11,5,9,10,0,2,6] [12] [] t181320 = true := by
  decide +kernel
def t181319 : CertTree := (.conflictDup 3 7 7 11)
theorem t181319_ok : checkTreeNode 12 85 13 [3,1,0,7,10,5,9,12,11,2,6] [] [] t181319 = true := by
  decide +kernel
def t181318 : CertTree := (.conflictDup 2 4 8 11)
theorem t181318_ok : checkTreeNode 12 85 13 [3,1,12,7,10,5,9,0,11,2,6] [] [] t181318 = true := by
  decide +kernel
def t181317 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181317_ok : checkTreeNode 12 85 13 [3,1,0,7,10,5,9,0,11,2,6] [12] [] t181317 = true := by
  decide +kernel
def t181316 : CertTree := (.conflictDup 6 8 8 11)
theorem t181316_ok : checkTreeNode 12 85 13 [3,1,0,7,10,5,9,11,12,2,6] [] [] t181316 = true := by
  decide +kernel
def t181315 : CertTree := (.conflictDup 1 4 6 8)
theorem t181315_ok : checkTreeNode 12 85 13 [3,1,12,7,10,5,9,11,0,2,6] [] [] t181315 = true := by
  decide +kernel
def t181314 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181314_ok : checkTreeNode 12 85 13 [3,1,0,7,10,5,9,11,0,2,6] [12] [] t181314 = true := by
  decide +kernel
def t181313 : CertTree := (.conflictDup 3 7 7 11)
theorem t181313_ok : checkTreeNode 12 85 13 [3,1,0,7,9,5,10,12,11,2,6] [] [] t181313 = true := by
  decide +kernel
def t181312 : CertTree := (.conflictDup 2 4 8 11)
theorem t181312_ok : checkTreeNode 12 85 13 [3,1,12,7,9,5,10,0,11,2,6] [] [] t181312 = true := by
  decide +kernel
def t181311 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181311_ok : checkTreeNode 12 85 13 [3,1,0,7,9,5,10,0,11,2,6] [12] [] t181311 = true := by
  decide +kernel
def t150516 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t150516_ok : checkTreeNode 12 85 12 [3,1,0,0,10,5,9,7,11,2,6] [] [] t150516 = true := by
  decide +kernel
def t150515 : CertTree := (.conflictDup 3 5 5 8)
theorem t150515_ok : checkTreeNode 12 85 12 [3,1,0,11,10,5,9,7,0,2,6] [] [] t150515 = true := by
  decide +kernel
def t150514 : CertTree := (.conflictDup 0 3 4 6)
theorem t150514_ok : checkTreeNode 12 85 12 [3,1,11,0,10,5,9,7,0,2,6] [] [] t150514 = true := by
  decide +kernel
def t150513 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150513_ok : checkTreeNode 12 85 12 [3,1,0,0,10,5,9,7,0,2,6] [11] [] t150513 = true := by
  decide +kernel
def t150512 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150512_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,9,7,11,2,6] [] [] t150512 = true := by
  decide +kernel
def t150511 : CertTree := (.conflictDup 4 6 6 8)
theorem t150511_ok : checkTreeNode 12 85 12 [3,1,0,10,11,5,9,7,0,2,6] [] [] t150511 = true := by
  decide +kernel
def t150510 : CertTree := (.conflictDup 2 4 5 8)
theorem t150510_ok : checkTreeNode 12 85 12 [3,1,11,10,0,5,9,7,0,2,6] [] [] t150510 = true := by
  decide +kernel
def t150509 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150509_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,9,7,0,2,6] [11] [] t150509 = true := by
  decide +kernel
def t150508 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t150508_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,10,7,11,2,6] [] [] t150508 = true := by
  decide +kernel
def t150507 : CertTree := (.branch false t181346 [(2,t181347),(8,t181348)])
theorem t150507_ok : checkTreeNode 12 85 12 [3,1,0,11,9,5,10,7,0,2,6] [] [] t150507 = true := by
  dsimp only [t150507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181346_ok,t181347_ok,t181348_ok]
  decide +kernel
def t150506 : CertTree := (.conflictDup 0 3 5 7)
theorem t150506_ok : checkTreeNode 12 85 12 [3,1,11,0,9,5,10,7,0,2,6] [] [] t150506 = true := by
  decide +kernel
def t150505 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150505_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,10,7,0,2,6] [11] [] t150505 = true := by
  decide +kernel
def t150504 : CertTree := (.conflictDup 3 5 8 11)
theorem t150504_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,0,7,11,2,6] [] [] t150504 = true := by
  decide +kernel
def t150503 : CertTree := (.branch false t181343 [(2,t181344),(8,t181345)])
theorem t150503_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,11,7,0,2,6] [] [] t150503 = true := by
  dsimp only [t150503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181343_ok,t181344_ok,t181345_ok]
  decide +kernel
def t150502 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t150502_ok : checkTreeNode 12 85 12 [3,1,11,10,9,5,0,7,0,2,6] [] [] t150502 = true := by
  decide +kernel
def t150501 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150501_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,0,7,0,2,6] [11] [] t150501 = true := by
  decide +kernel
def t150500 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150500_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,10,7,11,2,6] [] [] t150500 = true := by
  decide +kernel
def t150499 : CertTree := (.branch false t181340 [(2,t181341),(8,t181342)])
theorem t150499_ok : checkTreeNode 12 85 12 [3,1,0,9,11,5,10,7,0,2,6] [] [] t150499 = true := by
  dsimp only [t150499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181340_ok,t181341_ok,t181342_ok]
  decide +kernel
def t150498 : CertTree := (.conflictDup 0 3 5 7)
theorem t150498_ok : checkTreeNode 12 85 12 [3,1,11,9,0,5,10,7,0,2,6] [] [] t150498 = true := by
  decide +kernel
def t150497 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150497_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,10,7,0,2,6] [11] [] t150497 = true := by
  decide +kernel
def t150496 : CertTree := (.conflictDup 3 5 8 11)
theorem t150496_ok : checkTreeNode 12 85 12 [3,1,0,9,10,5,0,7,11,2,6] [] [] t150496 = true := by
  decide +kernel
def t150495 : CertTree := (.branch false t181337 [(2,t181338),(8,t181339)])
theorem t150495_ok : checkTreeNode 12 85 12 [3,1,0,9,10,5,11,7,0,2,6] [] [] t150495 = true := by
  dsimp only [t150495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181337_ok,t181338_ok,t181339_ok]
  decide +kernel
def t150494 : CertTree := (.conflictDup 0 3 4 6)
theorem t150494_ok : checkTreeNode 12 85 12 [3,1,11,9,10,5,0,7,0,2,6] [] [] t150494 = true := by
  decide +kernel
def t150493 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150493_ok : checkTreeNode 12 85 12 [3,1,0,9,10,5,0,7,0,2,6] [11] [] t150493 = true := by
  decide +kernel
def t150492 : CertTree := (.conflictDup 4 7 7 10)
theorem t150492_ok : checkTreeNode 12 85 12 [3,1,0,0,10,5,7,9,11,2,6] [] [] t150492 = true := by
  decide +kernel
def t150491 : CertTree := (.conflictDup 3 5 5 8)
theorem t150491_ok : checkTreeNode 12 85 12 [3,1,0,11,10,5,7,9,0,2,6] [] [] t150491 = true := by
  decide +kernel
def t150490 : CertTree := (.conflictDup 1 3 5 7)
theorem t150490_ok : checkTreeNode 12 85 12 [3,1,11,0,10,5,7,9,0,2,6] [] [] t150490 = true := by
  decide +kernel
def t150489 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150489_ok : checkTreeNode 12 85 12 [3,1,0,0,10,5,7,9,0,2,6] [11] [] t150489 = true := by
  decide +kernel
def t150488 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150488_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,7,9,11,2,6] [] [] t150488 = true := by
  decide +kernel
def t150487 : CertTree := (.conflictDup 4 6 6 8)
theorem t150487_ok : checkTreeNode 12 85 12 [3,1,0,10,11,5,7,9,0,2,6] [] [] t150487 = true := by
  decide +kernel
def t150486 : CertTree := (.conflictDup 2 4 5 8)
theorem t150486_ok : checkTreeNode 12 85 12 [3,1,11,10,0,5,7,9,0,2,6] [] [] t150486 = true := by
  decide +kernel
def t150485 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150485_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,7,9,0,2,6] [11] [] t150485 = true := by
  decide +kernel
def t150484 : CertTree := (.conflictDup 4 7 7 9)
theorem t150484_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,7,10,11,2,6] [] [] t150484 = true := by
  decide +kernel
def t150483 : CertTree := (.advance 5 7 t181336)
theorem t150483_ok : checkTreeNode 12 85 12 [3,1,0,11,9,5,7,10,0,2,6] [] [] t150483 = true := by
  dsimp only [t150483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181336_ok]
  decide +kernel
def t150482 : CertTree := (.conflictDup 1 3 5 7)
theorem t150482_ok : checkTreeNode 12 85 12 [3,1,11,0,9,5,7,10,0,2,6] [] [] t150482 = true := by
  decide +kernel
def t150481 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150481_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,7,10,0,2,6] [11] [] t150481 = true := by
  decide +kernel
def t150480 : CertTree := (.conflictDup 3 5 8 11)
theorem t150480_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,7,0,11,2,6] [] [] t150480 = true := by
  decide +kernel
def t150479 : CertTree := (.advance 5 7 t181335)
theorem t150479_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,7,11,0,2,6] [] [] t150479 = true := by
  dsimp only [t150479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181335_ok]
  decide +kernel
def t150478 : CertTree := (.conflictDup 1 3 5 7)
theorem t150478_ok : checkTreeNode 12 85 12 [3,1,11,10,9,5,7,0,0,2,6] [] [] t150478 = true := by
  decide +kernel
def t150477 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150477_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,7,0,0,2,6] [11] [] t150477 = true := by
  decide +kernel
def t150476 : CertTree := (.dual 10 [(1,p 0x2239482c518820c2),(1,p 0x14a50e18c4)] [])
theorem t150476_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,7,10,11,2,6] [] [] t150476 = true := by
  decide +kernel
def t150475 : CertTree := (.advance 5 7 t181334)
theorem t150475_ok : checkTreeNode 12 85 12 [3,1,0,9,11,5,7,10,0,2,6] [] [] t150475 = true := by
  dsimp only [t150475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181334_ok]
  decide +kernel
def t150474 : CertTree := (.conflictDup 1 3 5 7)
theorem t150474_ok : checkTreeNode 12 85 12 [3,1,11,9,0,5,7,10,0,2,6] [] [] t150474 = true := by
  decide +kernel
def t150473 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150473_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,7,10,0,2,6] [11] [] t150473 = true := by
  decide +kernel
def t150472 : CertTree := (.conflictDup 3 5 8 11)
theorem t150472_ok : checkTreeNode 12 85 12 [3,1,0,9,10,5,7,0,11,2,6] [] [] t150472 = true := by
  decide +kernel
def t150471 : CertTree := (.advance 5 7 t181333)
theorem t150471_ok : checkTreeNode 12 85 12 [3,1,0,9,10,5,7,11,0,2,6] [] [] t150471 = true := by
  dsimp only [t150471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181333_ok]
  decide +kernel
def t150470 : CertTree := (.conflictDup 1 3 5 7)
theorem t150470_ok : checkTreeNode 12 85 12 [3,1,11,9,10,5,7,0,0,2,6] [] [] t150470 = true := by
  decide +kernel
def t150469 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150469_ok : checkTreeNode 12 85 12 [3,1,0,9,10,5,7,0,0,2,6] [11] [] t150469 = true := by
  decide +kernel
def t150468 : CertTree := (.conflictDup 6 8 8 11)
theorem t150468_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,10,9,11,2,6] [] [] t150468 = true := by
  decide +kernel
def t150467 : CertTree := (.advance 4 6 t181332)
theorem t150467_ok : checkTreeNode 12 85 12 [3,1,0,11,7,5,10,9,0,2,6] [] [] t150467 = true := by
  dsimp only [t150467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181332_ok]
  decide +kernel
def t150466 : CertTree := (.conflictDup 0 3 5 7)
theorem t150466_ok : checkTreeNode 12 85 12 [3,1,11,0,7,5,10,9,0,2,6] [] [] t150466 = true := by
  decide +kernel
def t150465 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150465_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,10,9,0,2,6] [11] [] t150465 = true := by
  decide +kernel
def t150464 : CertTree := (.conflictDup 3 6 7 10)
theorem t150464_ok : checkTreeNode 12 85 12 [3,1,0,10,7,5,0,9,11,2,6] [] [] t150464 = true := by
  decide +kernel
def t150463 : CertTree := (.advance 4 6 t181331)
theorem t150463_ok : checkTreeNode 12 85 12 [3,1,0,10,7,5,11,9,0,2,6] [] [] t150463 = true := by
  dsimp only [t150463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181331_ok]
  decide +kernel
def t150462 : CertTree := (.conflictDup 1 3 4 6)
theorem t150462_ok : checkTreeNode 12 85 12 [3,1,11,10,7,5,0,9,0,2,6] [] [] t150462 = true := by
  decide +kernel
def t150461 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150461_ok : checkTreeNode 12 85 12 [3,1,0,10,7,5,0,9,0,2,6] [11] [] t150461 = true := by
  decide +kernel
def t150460 : CertTree := (.conflictDup 6 8 8 11)
theorem t150460_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,9,10,11,2,6] [] [] t150460 = true := by
  decide +kernel
def t150459 : CertTree := (.advance 4 6 t181330)
theorem t150459_ok : checkTreeNode 12 85 12 [3,1,0,11,7,5,9,10,0,2,6] [] [] t150459 = true := by
  dsimp only [t150459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181330_ok]
  decide +kernel
def t150458 : CertTree := (.conflictDup 1 3 4 6)
theorem t150458_ok : checkTreeNode 12 85 12 [3,1,11,0,7,5,9,10,0,2,6] [] [] t150458 = true := by
  decide +kernel
def t150457 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150457_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,9,10,0,2,6] [11] [] t150457 = true := by
  decide +kernel
def t150456 : CertTree := (.dual 10000 [(3333,p 0x22420e1c318818c2),(3334,p 0x4210)] [])
theorem t150456_ok : checkTreeNode 12 85 12 [3,1,0,10,7,5,9,0,11,2,6] [] [] t150456 = true := by
  decide +kernel
def t150455 : CertTree := (.advance 4 6 t181329)
theorem t150455_ok : checkTreeNode 12 85 12 [3,1,0,10,7,5,9,11,0,2,6] [] [] t150455 = true := by
  dsimp only [t150455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181329_ok]
  decide +kernel
def t150454 : CertTree := (.conflictDup 2 4 4 7)
theorem t150454_ok : checkTreeNode 12 85 12 [3,1,11,10,7,5,9,0,0,2,6] [] [] t150454 = true := by
  decide +kernel
def t150453 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150453_ok : checkTreeNode 12 85 12 [3,1,0,10,7,5,9,0,0,2,6] [11] [] t150453 = true := by
  decide +kernel
def t150452 : CertTree := (.conflictDup 3 6 7 9)
theorem t150452_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,0,10,11,2,6] [] [] t150452 = true := by
  decide +kernel
def t150451 : CertTree := (.conflictDup 3 6 6 8)
theorem t150451_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,11,10,0,2,6] [] [] t150451 = true := by
  decide +kernel
def t150450 : CertTree := (.conflictDup 1 3 4 6)
theorem t150450_ok : checkTreeNode 12 85 12 [3,1,11,9,7,5,0,10,0,2,6] [] [] t150450 = true := by
  decide +kernel
def t150449 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150449_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,0,10,0,2,6] [11] [] t150449 = true := by
  decide +kernel
def t150448 : CertTree := (.dual 10000 [(3333,p 0x22420e1c318818c2),(3334,p 0x4210)] [])
theorem t150448_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,10,0,11,2,6] [] [] t150448 = true := by
  decide +kernel
def t150447 : CertTree := (.conflictDup 3 6 6 8)
theorem t150447_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,10,11,0,2,6] [] [] t150447 = true := by
  decide +kernel
def t150446 : CertTree := (.conflictDup 0 3 5 7)
theorem t150446_ok : checkTreeNode 12 85 12 [3,1,11,9,7,5,10,0,0,2,6] [] [] t150446 = true := by
  decide +kernel
def t150445 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150445_ok : checkTreeNode 12 85 12 [3,1,0,9,7,5,10,0,0,2,6] [11] [] t150445 = true := by
  decide +kernel
def t150444 : CertTree := (.conflictDup 6 8 8 11)
theorem t150444_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,10,9,11,2,6] [] [] t150444 = true := by
  decide +kernel
def t150443 : CertTree := (.branch false t181326 [(2,t181327),(8,t181328)])
theorem t150443_ok : checkTreeNode 12 85 12 [3,1,0,7,11,5,10,9,0,2,6] [] [] t150443 = true := by
  dsimp only [t150443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181326_ok,t181327_ok,t181328_ok]
  decide +kernel
def t150442 : CertTree := (.conflictDup 1 4 6 8)
theorem t150442_ok : checkTreeNode 12 85 12 [3,1,11,7,0,5,10,9,0,2,6] [] [] t150442 = true := by
  decide +kernel
def t150441 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150441_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,10,9,0,2,6] [11] [] t150441 = true := by
  decide +kernel
def t150440 : CertTree := (.conflictDup 3 6 7 10)
theorem t150440_ok : checkTreeNode 12 85 12 [3,1,0,7,10,5,0,9,11,2,6] [] [] t150440 = true := by
  decide +kernel
def t150439 : CertTree := (.branch false t181323 [(2,t181324),(8,t181325)])
theorem t150439_ok : checkTreeNode 12 85 12 [3,1,0,7,10,5,11,9,0,2,6] [] [] t150439 = true := by
  dsimp only [t150439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181323_ok,t181324_ok,t181325_ok]
  decide +kernel
def t150438 : CertTree := (.conflictDup 0 3 4 6)
theorem t150438_ok : checkTreeNode 12 85 12 [3,1,11,7,10,5,0,9,0,2,6] [] [] t150438 = true := by
  decide +kernel
def t150437 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150437_ok : checkTreeNode 12 85 12 [3,1,0,7,10,5,0,9,0,2,6] [11] [] t150437 = true := by
  decide +kernel
def t150436 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t150436_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,9,11,10,2,6] [] [] t150436 = true := by
  decide +kernel
def t150435 : CertTree := (.conflictDup 3 5 8 11)
theorem t150435_ok : checkTreeNode 12 85 12 [3,1,0,7,11,5,9,0,10,2,6] [] [] t150435 = true := by
  decide +kernel
def t150434 : CertTree := (.conflictDup 2 4 8 11)
theorem t150434_ok : checkTreeNode 12 85 12 [3,1,11,7,0,5,9,0,10,2,6] [] [] t150434 = true := by
  decide +kernel
def t150433 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150433_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,9,0,10,2,6] [11] [] t150433 = true := by
  decide +kernel
def t150432 : CertTree := (.conflictDup 6 8 8 11)
theorem t150432_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,9,10,11,2,6] [] [] t150432 = true := by
  decide +kernel
def t150431 : CertTree := (.branch false t181320 [(2,t181321),(8,t181322)])
theorem t150431_ok : checkTreeNode 12 85 12 [3,1,0,7,11,5,9,10,0,2,6] [] [] t150431 = true := by
  dsimp only [t150431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181320_ok,t181321_ok,t181322_ok]
  decide +kernel
def t150430 : CertTree := (.conflictDup 1 4 6 8)
theorem t150430_ok : checkTreeNode 12 85 12 [3,1,11,7,0,5,9,10,0,2,6] [] [] t150430 = true := by
  decide +kernel
def t150429 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150429_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,9,10,0,2,6] [11] [] t150429 = true := by
  decide +kernel
def t150428 : CertTree := (.branch false t181317 [(2,t181318),(7,t181319)])
theorem t150428_ok : checkTreeNode 12 85 12 [3,1,0,7,10,5,9,0,11,2,6] [] [] t150428 = true := by
  dsimp only [t150428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181317_ok,t181318_ok,t181319_ok]
  decide +kernel
def t150427 : CertTree := (.branch false t181314 [(2,t181315),(8,t181316)])
theorem t150427_ok : checkTreeNode 12 85 12 [3,1,0,7,10,5,9,11,0,2,6] [] [] t150427 = true := by
  dsimp only [t150427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181314_ok,t181315_ok,t181316_ok]
  decide +kernel
def t150426 : CertTree := (.conflictDup 0 3 4 6)
theorem t150426_ok : checkTreeNode 12 85 12 [3,1,11,7,10,5,9,0,0,2,6] [] [] t150426 = true := by
  decide +kernel
def t150425 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150425_ok : checkTreeNode 12 85 12 [3,1,0,7,10,5,9,0,0,2,6] [11] [] t150425 = true := by
  decide +kernel
def t150424 : CertTree := (.conflictDup 3 6 7 9)
theorem t150424_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,0,11,10,2,6] [] [] t150424 = true := by
  decide +kernel
def t150423 : CertTree := (.conflictDup 3 5 5 7)
theorem t150423_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,11,0,10,2,6] [] [] t150423 = true := by
  decide +kernel
def t150422 : CertTree := (.conflictDup 2 4 8 11)
theorem t150422_ok : checkTreeNode 12 85 12 [3,1,11,7,9,5,0,0,10,2,6] [] [] t150422 = true := by
  decide +kernel
def t150421 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t150421_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,0,0,10,2,6] [11] [] t150421 = true := by
  decide +kernel
def t150420 : CertTree := (.conflictDup 3 6 7 9)
theorem t150420_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,0,10,11,2,6] [] [] t150420 = true := by
  decide +kernel
def t150419 : CertTree := (.conflictDup 3 6 6 8)
theorem t150419_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,11,10,0,2,6] [] [] t150419 = true := by
  decide +kernel
def t150418 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t150418_ok : checkTreeNode 12 85 12 [3,1,11,7,9,5,0,10,0,2,6] [] [] t150418 = true := by
  decide +kernel
def t150417 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150417_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,0,10,0,2,6] [11] [] t150417 = true := by
  decide +kernel
def t150416 : CertTree := (.branch false t181311 [(2,t181312),(7,t181313)])
theorem t150416_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,10,0,11,2,6] [] [] t150416 = true := by
  dsimp only [t150416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181311_ok,t181312_ok,t181313_ok]
  decide +kernel
def t150415 : CertTree := (.conflictDup 3 6 6 8)
theorem t150415_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,10,11,0,2,6] [] [] t150415 = true := by
  decide +kernel
def t150414 : CertTree := (.conflictDup 0 3 5 7)
theorem t150414_ok : checkTreeNode 12 85 12 [3,1,11,7,9,5,10,0,0,2,6] [] [] t150414 = true := by
  decide +kernel
def t150413 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150413_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,10,0,0,2,6] [11] [] t150413 = true := by
  decide +kernel
def t111043 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t111043_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,9,7,10,2,6] [] [] t111043 = true := by
  decide +kernel
def t111042 : CertTree := (.branch false t150513 [(2,t150514),(3,t150515),(8,t150516)])
theorem t111042_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,9,7,0,2,6] [] [] t111042 = true := by
  dsimp only [t111042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150513_ok,t150514_ok,t150515_ok,t150516_ok]
  decide +kernel
def t111041 : CertTree := (.branch false t150509 [(2,t150510),(4,t150511),(8,t150512)])
theorem t111041_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,9,7,0,2,6] [] [] t111041 = true := by
  dsimp only [t111041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150509_ok,t150510_ok,t150511_ok,t150512_ok]
  decide +kernel
def t111040 : CertTree := (.conflictDup 0 3 5 7)
theorem t111040_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,9,7,0,2,6] [] [] t111040 = true := by
  decide +kernel
def t111039 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t111039_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,9,7,0,2,6] [10] [] t111039 = true := by
  decide +kernel
def t111038 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t111038_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,0,7,10,2,6] [] [] t111038 = true := by
  decide +kernel
def t111037 : CertTree := (.branch false t150505 [(2,t150506),(3,t150507),(8,t150508)])
theorem t111037_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,10,7,0,2,6] [] [] t111037 = true := by
  dsimp only [t111037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150505_ok,t150506_ok,t150507_ok,t150508_ok]
  decide +kernel
def t111036 : CertTree := (.branch false t150501 [(2,t150502),(6,t150503),(8,t150504)])
theorem t111036_ok : checkTreeNode 12 85 11 [3,1,0,10,9,5,0,7,0,2,6] [] [] t111036 = true := by
  dsimp only [t111036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150501_ok,t150502_ok,t150503_ok,t150504_ok]
  decide +kernel
def t111035 : CertTree := (.conflictDup 0 3 4 6)
theorem t111035_ok : checkTreeNode 12 85 11 [3,1,10,0,9,5,0,7,0,2,6] [] [] t111035 = true := by
  decide +kernel
def t111034 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111034_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,0,7,0,2,6] [10] [] t111034 = true := by
  decide +kernel
def t111033 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t111033_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,0,7,10,2,6] [] [] t111033 = true := by
  decide +kernel
def t111032 : CertTree := (.branch false t150497 [(2,t150498),(4,t150499),(8,t150500)])
theorem t111032_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,10,7,0,2,6] [] [] t111032 = true := by
  dsimp only [t111032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150497_ok,t150498_ok,t150499_ok,t150500_ok]
  decide +kernel
def t111031 : CertTree := (.branch false t150493 [(2,t150494),(6,t150495),(8,t150496)])
theorem t111031_ok : checkTreeNode 12 85 11 [3,1,0,9,10,5,0,7,0,2,6] [] [] t111031 = true := by
  dsimp only [t111031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150493_ok,t150494_ok,t150495_ok,t150496_ok]
  decide +kernel
def t111030 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a3148),(1,p 0x739c294a)] [])
theorem t111030_ok : checkTreeNode 12 85 11 [3,1,10,9,0,5,0,7,0,2,6] [] [] t111030 = true := by
  decide +kernel
def t111029 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111029_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,0,7,0,2,6] [10] [] t111029 = true := by
  decide +kernel
def t111028 : CertTree := (.conflictDup 5 7 8 10)
theorem t111028_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,7,9,10,2,6] [] [] t111028 = true := by
  decide +kernel
def t111027 : CertTree := (.branch false t150489 [(2,t150490),(3,t150491),(8,t150492)])
theorem t111027_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,7,9,0,2,6] [] [] t111027 = true := by
  dsimp only [t111027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150489_ok,t150490_ok,t150491_ok,t150492_ok]
  decide +kernel
def t111026 : CertTree := (.branch false t150485 [(2,t150486),(4,t150487),(8,t150488)])
theorem t111026_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,7,9,0,2,6] [] [] t111026 = true := by
  dsimp only [t111026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150485_ok,t150486_ok,t150487_ok,t150488_ok]
  decide +kernel
def t111025 : CertTree := (.dual 10000 [(909,p 0x2e5a5025271e58841842082102),(909,p 0x1725281a2108),(4546,p 0x162108)] [])
theorem t111025_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,7,9,0,2,6] [] [] t111025 = true := by
  decide +kernel
def t111024 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t111024_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,7,9,0,2,6] [10] [] t111024 = true := by
  decide +kernel
def t111023 : CertTree := (.conflictDup 5 7 8 10)
theorem t111023_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,7,0,10,2,6] [] [] t111023 = true := by
  decide +kernel
def t111022 : CertTree := (.branch false t150481 [(2,t150482),(3,t150483),(8,t150484)])
theorem t111022_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,7,10,0,2,6] [] [] t111022 = true := by
  dsimp only [t111022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150481_ok,t150482_ok,t150483_ok,t150484_ok]
  decide +kernel
def t111021 : CertTree := (.branch false t150477 [(2,t150478),(7,t150479),(8,t150480)])
theorem t111021_ok : checkTreeNode 12 85 11 [3,1,0,10,9,5,7,0,0,2,6] [] [] t111021 = true := by
  dsimp only [t111021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150477_ok,t150478_ok,t150479_ok,t150480_ok]
  decide +kernel
def t111020 : CertTree := (.conflictDup 0 3 4 6)
theorem t111020_ok : checkTreeNode 12 85 11 [3,1,10,0,9,5,7,0,0,2,6] [] [] t111020 = true := by
  decide +kernel
def t111019 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111019_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,7,0,0,2,6] [10] [] t111019 = true := by
  decide +kernel
def t111018 : CertTree := (.conflictDup 5 7 8 10)
theorem t111018_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,7,0,10,2,6] [] [] t111018 = true := by
  decide +kernel
def t111017 : CertTree := (.branch false t150473 [(2,t150474),(4,t150475),(8,t150476)])
theorem t111017_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,7,10,0,2,6] [] [] t111017 = true := by
  dsimp only [t111017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150473_ok,t150474_ok,t150475_ok,t150476_ok]
  decide +kernel
def t111016 : CertTree := (.branch false t150469 [(2,t150470),(7,t150471),(8,t150472)])
theorem t111016_ok : checkTreeNode 12 85 11 [3,1,0,9,10,5,7,0,0,2,6] [] [] t111016 = true := by
  dsimp only [t111016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150469_ok,t150470_ok,t150471_ok,t150472_ok]
  decide +kernel
def t111015 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t111015_ok : checkTreeNode 12 85 11 [3,1,10,9,0,5,7,0,0,2,6] [] [] t111015 = true := by
  decide +kernel
def t111014 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111014_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,7,0,0,2,6] [10] [] t111014 = true := by
  decide +kernel
def t111013 : CertTree := (.conflictDup 4 6 8 10)
theorem t111013_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,0,9,10,2,6] [] [] t111013 = true := by
  decide +kernel
def t111012 : CertTree := (.branch false t150465 [(2,t150466),(3,t150467),(8,t150468)])
theorem t111012_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,10,9,0,2,6] [] [] t111012 = true := by
  dsimp only [t111012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150465_ok,t150466_ok,t150467_ok,t150468_ok]
  decide +kernel
def t111011 : CertTree := (.branch false t150461 [(2,t150462),(6,t150463),(8,t150464)])
theorem t111011_ok : checkTreeNode 12 85 11 [3,1,0,10,7,5,0,9,0,2,6] [] [] t111011 = true := by
  dsimp only [t111011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150461_ok,t150462_ok,t150463_ok,t150464_ok]
  decide +kernel
def t111010 : CertTree := (.dual 10000 [(3333,p 0x52523c73982108),(3334,p 0x12948739c2108),(3333,p 0x2108)] [])
theorem t111010_ok : checkTreeNode 12 85 11 [3,1,10,0,7,5,0,9,0,2,6] [] [] t111010 = true := by
  decide +kernel
def t111009 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111009_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,0,9,0,2,6] [10] [] t111009 = true := by
  decide +kernel
def t111008 : CertTree := (.conflictDup 4 6 8 10)
theorem t111008_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,9,0,10,2,6] [] [] t111008 = true := by
  decide +kernel
def t111007 : CertTree := (.branch false t150457 [(2,t150458),(3,t150459),(8,t150460)])
theorem t111007_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,9,10,0,2,6] [] [] t111007 = true := by
  dsimp only [t111007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150457_ok,t150458_ok,t150459_ok,t150460_ok]
  decide +kernel
def t111006 : CertTree := (.branch false t150453 [(2,t150454),(7,t150455),(8,t150456)])
theorem t111006_ok : checkTreeNode 12 85 11 [3,1,0,10,7,5,9,0,0,2,6] [] [] t111006 = true := by
  dsimp only [t111006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150453_ok,t150454_ok,t150455_ok,t150456_ok]
  decide +kernel
def t111005 : CertTree := (.conflictDup 0 3 5 7)
theorem t111005_ok : checkTreeNode 12 85 11 [3,1,10,0,7,5,9,0,0,2,6] [] [] t111005 = true := by
  decide +kernel
def t111004 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111004_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,9,0,0,2,6] [10] [] t111004 = true := by
  decide +kernel
def t111003 : CertTree := (.conflictDup 4 6 8 10)
theorem t111003_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,0,0,10,2,6] [] [] t111003 = true := by
  decide +kernel
def t111002 : CertTree := (.branch false t150449 [(2,t150450),(6,t150451),(8,t150452)])
theorem t111002_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,0,10,0,2,6] [] [] t111002 = true := by
  dsimp only [t111002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150449_ok,t150450_ok,t150451_ok,t150452_ok]
  decide +kernel
def t111001 : CertTree := (.branch false t150445 [(2,t150446),(7,t150447),(8,t150448)])
theorem t111001_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,10,0,0,2,6] [] [] t111001 = true := by
  dsimp only [t111001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150445_ok,t150446_ok,t150447_ok,t150448_ok]
  decide +kernel
def t111000 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t111000_ok : checkTreeNode 12 85 11 [3,1,10,9,7,5,0,0,0,2,6] [] [] t111000 = true := by
  decide +kernel
def t110999 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110999_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,0,0,0,2,6] [10] [] t110999 = true := by
  decide +kernel
def t110998 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t110998_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,0,9,10,2,6] [] [] t110998 = true := by
  decide +kernel
def t110997 : CertTree := (.branch false t150441 [(2,t150442),(4,t150443),(8,t150444)])
theorem t110997_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,10,9,0,2,6] [] [] t110997 = true := by
  dsimp only [t110997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150441_ok,t150442_ok,t150443_ok,t150444_ok]
  decide +kernel
def t110996 : CertTree := (.branch false t150437 [(2,t150438),(6,t150439),(8,t150440)])
theorem t110996_ok : checkTreeNode 12 85 11 [3,1,0,7,10,5,0,9,0,2,6] [] [] t110996 = true := by
  dsimp only [t110996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150437_ok,t150438_ok,t150439_ok,t150440_ok]
  decide +kernel
def t110995 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t110995_ok : checkTreeNode 12 85 11 [3,1,10,7,0,5,0,9,0,2,6] [] [] t110995 = true := by
  decide +kernel
def t110994 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110994_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,0,9,0,2,6] [10] [] t110994 = true := by
  decide +kernel
def t110993 : CertTree := (.branch false t150433 [(2,t150434),(4,t150435),(7,t150436)])
theorem t110993_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,9,0,10,2,6] [] [] t110993 = true := by
  dsimp only [t110993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150433_ok,t150434_ok,t150435_ok,t150436_ok]
  decide +kernel
def t110992 : CertTree := (.branch false t150429 [(2,t150430),(4,t150431),(8,t150432)])
theorem t110992_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,9,10,0,2,6] [] [] t110992 = true := by
  dsimp only [t110992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150429_ok,t150430_ok,t150431_ok,t150432_ok]
  decide +kernel
def t110991 : CertTree := (.branch false t150425 [(2,t150426),(7,t150427),(8,t150428)])
theorem t110991_ok : checkTreeNode 12 85 11 [3,1,0,7,10,5,9,0,0,2,6] [] [] t110991 = true := by
  dsimp only [t110991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150425_ok,t150426_ok,t150427_ok,t150428_ok]
  decide +kernel
def t110990 : CertTree := (.conflictDup 0 3 5 7)
theorem t110990_ok : checkTreeNode 12 85 11 [3,1,10,7,0,5,9,0,0,2,6] [] [] t110990 = true := by
  decide +kernel
def t110989 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110989_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,9,0,0,2,6] [10] [] t110989 = true := by
  decide +kernel
def t110988 : CertTree := (.branch false t150421 [(2,t150422),(6,t150423),(7,t150424)])
theorem t110988_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,0,0,10,2,6] [] [] t110988 = true := by
  dsimp only [t110988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150421_ok,t150422_ok,t150423_ok,t150424_ok]
  decide +kernel
def t110987 : CertTree := (.branch false t150417 [(2,t150418),(6,t150419),(8,t150420)])
theorem t110987_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,0,10,0,2,6] [] [] t110987 = true := by
  dsimp only [t110987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150417_ok,t150418_ok,t150419_ok,t150420_ok]
  decide +kernel
def t110986 : CertTree := (.branch false t150413 [(2,t150414),(7,t150415),(8,t150416)])
theorem t110986_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,10,0,0,2,6] [] [] t110986 = true := by
  dsimp only [t110986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150413_ok,t150414_ok,t150415_ok,t150416_ok]
  decide +kernel
def t110985 : CertTree := (.conflictDup 0 3 4 6)
theorem t110985_ok : checkTreeNode 12 85 11 [3,1,10,7,9,5,0,0,0,2,6] [] [] t110985 = true := by
  decide +kernel
def t110984 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110984_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,0,0,0,2,6] [10] [] t110984 = true := by
  decide +kernel
def t72956 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t72956_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,0,7,9,2,6] [] [] t72956 = true := by
  decide +kernel
def t72955 : CertTree := (.branch false t111039 [(2,t111040),(3,t111041),(4,t111042),(8,t111043)])
theorem t72955_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,9,7,0,2,6] [] [] t72955 = true := by
  dsimp only [t72955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111039_ok,t111040_ok,t111041_ok,t111042_ok,t111043_ok]
  decide +kernel
def t72954 : CertTree := (.branch false t111034 [(2,t111035),(3,t111036),(6,t111037),(8,t111038)])
theorem t72954_ok : checkTreeNode 12 85 10 [3,1,0,0,9,5,0,7,0,2,6] [] [] t72954 = true := by
  dsimp only [t72954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111034_ok,t111035_ok,t111036_ok,t111037_ok,t111038_ok]
  decide +kernel
def t72953 : CertTree := (.branch false t111029 [(2,t111030),(4,t111031),(6,t111032),(8,t111033)])
theorem t72953_ok : checkTreeNode 12 85 10 [3,1,0,9,0,5,0,7,0,2,6] [] [] t72953 = true := by
  dsimp only [t72953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111029_ok,t111030_ok,t111031_ok,t111032_ok,t111033_ok]
  decide +kernel
def t72952 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e68841842082102),(714,p 0x1494911ce61a2108),(714,p 0x1ce7162108)] [])
theorem t72952_ok : checkTreeNode 12 85 10 [3,1,9,0,0,5,0,7,0,2,6] [] [] t72952 = true := by
  decide +kernel
def t72951 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t72951_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,0,7,0,2,6] [9] [] t72951 = true := by
  decide +kernel
def t72950 : CertTree := (.dual 10002 [(667,p 0x5ca41c420c3cd24418820c2),(2000,p 0x42103491c318818c2),(2666,p 0x2108162108)] [])
theorem t72950_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,7,0,9,2,6] [] [] t72950 = true := by
  decide +kernel
def t72949 : CertTree := (.branch false t111024 [(2,t111025),(3,t111026),(4,t111027),(8,t111028)])
theorem t72949_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,7,9,0,2,6] [] [] t72949 = true := by
  dsimp only [t72949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111024_ok,t111025_ok,t111026_ok,t111027_ok,t111028_ok]
  decide +kernel
def t72948 : CertTree := (.branch false t111019 [(2,t111020),(3,t111021),(7,t111022),(8,t111023)])
theorem t72948_ok : checkTreeNode 12 85 10 [3,1,0,0,9,5,7,0,0,2,6] [] [] t72948 = true := by
  dsimp only [t72948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111019_ok,t111020_ok,t111021_ok,t111022_ok,t111023_ok]
  decide +kernel
def t72947 : CertTree := (.branch false t111014 [(2,t111015),(4,t111016),(7,t111017),(8,t111018)])
theorem t72947_ok : checkTreeNode 12 85 10 [3,1,0,9,0,5,7,0,0,2,6] [] [] t72947 = true := by
  dsimp only [t72947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111014_ok,t111015_ok,t111016_ok,t111017_ok,t111018_ok]
  decide +kernel
def t72946 : CertTree := (.dual 9 [(1,p 0xbae420e21061e68841842082102),(1,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t72946_ok : checkTreeNode 12 85 10 [3,1,9,0,0,5,7,0,0,2,6] [] [] t72946 = true := by
  decide +kernel
def t72945 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t72945_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,7,0,0,2,6] [9] [] t72945 = true := by
  decide +kernel
def t72944 : CertTree := (.dual 10000 [(3333,p 0x2278e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t72944_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,0,9,2,6] [] [] t72944 = true := by
  decide +kernel
def t72943 : CertTree := (.branch false t111009 [(2,t111010),(3,t111011),(6,t111012),(8,t111013)])
theorem t72943_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,9,0,2,6] [] [] t72943 = true := by
  dsimp only [t72943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111009_ok,t111010_ok,t111011_ok,t111012_ok,t111013_ok]
  decide +kernel
def t72942 : CertTree := (.branch false t111004 [(2,t111005),(3,t111006),(7,t111007),(8,t111008)])
theorem t72942_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,9,0,0,2,6] [] [] t72942 = true := by
  dsimp only [t72942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111004_ok,t111005_ok,t111006_ok,t111007_ok,t111008_ok]
  decide +kernel
def t72941 : CertTree := (.branch false t110999 [(2,t111000),(6,t111001),(7,t111002),(8,t111003)])
theorem t72941_ok : checkTreeNode 12 85 10 [3,1,0,9,7,5,0,0,0,2,6] [] [] t72941 = true := by
  dsimp only [t72941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110999_ok,t111000_ok,t111001_ok,t111002_ok,t111003_ok]
  decide +kernel
def t72940 : CertTree := (.dual 9 [(1,p 0xbae890730739468841842082102),(1,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t72940_ok : checkTreeNode 12 85 10 [3,1,9,0,7,5,0,0,0,2,6] [] [] t72940 = true := by
  decide +kernel
def t72939 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t72939_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,0,0,2,6] [9] [] t72939 = true := by
  decide +kernel
def t72938 : CertTree := (.dual 10002 [(833,p 0x5d120e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t72938_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,0,9,2,6] [] [] t72938 = true := by
  decide +kernel
def t72937 : CertTree := (.branch false t110994 [(2,t110995),(4,t110996),(6,t110997),(8,t110998)])
theorem t72937_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,9,0,2,6] [] [] t72937 = true := by
  dsimp only [t72937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110994_ok,t110995_ok,t110996_ok,t110997_ok,t110998_ok]
  decide +kernel
def t72936 : CertTree := (.branch false t110989 [(2,t110990),(4,t110991),(7,t110992),(8,t110993)])
theorem t72936_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,9,0,0,2,6] [] [] t72936 = true := by
  dsimp only [t72936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110989_ok,t110990_ok,t110991_ok,t110992_ok,t110993_ok]
  decide +kernel
def t72935 : CertTree := (.branch false t110984 [(2,t110985),(6,t110986),(7,t110987),(8,t110988)])
theorem t72935_ok : checkTreeNode 12 85 10 [3,1,0,7,9,5,0,0,0,2,6] [] [] t72935 = true := by
  dsimp only [t72935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110984_ok,t110985_ok,t110986_ok,t110987_ok,t110988_ok]
  decide +kernel
def t72934 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t72934_ok : checkTreeNode 12 85 10 [3,1,9,7,0,5,0,0,0,2,6] [] [] t72934 = true := by
  decide +kernel
def t72933 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72933_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,0,0,2,6] [9] [] t72933 = true := by
  decide +kernel
def t39434 : CertTree := (.branch false t72951 [(2,t72952),(3,t72953),(4,t72954),(6,t72955),(8,t72956)])
theorem t39434_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,0,7,0,2,6] [] [] t39434 = true := by
  dsimp only [t39434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72951_ok,t72952_ok,t72953_ok,t72954_ok,t72955_ok,t72956_ok]
  decide +kernel
def t39433 : CertTree := (.branch false t72945 [(2,t72946),(3,t72947),(4,t72948),(7,t72949),(8,t72950)])
theorem t39433_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,7,0,0,2,6] [] [] t39433 = true := by
  dsimp only [t39433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72945_ok,t72946_ok,t72947_ok,t72948_ok,t72949_ok,t72950_ok]
  decide +kernel
def t39432 : CertTree := (.branch false t72939 [(2,t72940),(3,t72941),(6,t72942),(7,t72943),(8,t72944)])
theorem t39432_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,0,0,0,2,6] [] [] t39432 = true := by
  dsimp only [t39432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72939_ok,t72940_ok,t72941_ok,t72942_ok,t72943_ok,t72944_ok]
  decide +kernel
def t39431 : CertTree := (.branch false t72933 [(2,t72934),(4,t72935),(6,t72936),(7,t72937),(8,t72938)])
theorem t39431_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,0,0,0,2,6] [] [] t39431 = true := by
  dsimp only [t39431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72933_ok,t72934_ok,t72935_ok,t72936_ok,t72937_ok,t72938_ok]
  decide +kernel
def t19586 : CertTree := (.dual 5 [(1,p 0x99e39cc34b1c318818c2),(1,p 0x4cf1ce61648e18c4),(1,p 0x111ce7162108)] [])
theorem t19586_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,0,0,7,2,6] [] [] t19586 = true := by
  decide +kernel
def t19585 : CertTree := (.advance 9 11 t39434)
theorem t19585_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,0,7,0,2,6] [] [] t19585 = true := by
  dsimp only [t19585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39434_ok]
  decide +kernel
def t19584 : CertTree := (.advance 9 11 t39433)
theorem t19584_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,7,0,0,2,6] [] [] t19584 = true := by
  dsimp only [t19584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39433_ok]
  decide +kernel
def t19583 : CertTree := (.advance 9 11 t39432)
theorem t19583_ok : checkTreeNode 12 85 8 [3,1,0,0,7,5,0,0,0,2,6] [] [] t19583 = true := by
  dsimp only [t19583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39432_ok]
  decide +kernel
def t19582 : CertTree := (.advance 9 11 t39431)
theorem t19582_ok : checkTreeNode 12 85 8 [3,1,0,7,0,5,0,0,0,2,6] [] [] t19582 = true := by
  dsimp only [t19582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39431_ok]
  decide +kernel
def t19581 : CertTree := (.conflictDup 1 3 9 11)
theorem t19581_ok : checkTreeNode 12 85 8 [3,1,7,0,0,5,0,0,0,2,6] [] [] t19581 = true := by
  decide +kernel
def t19580 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t19580_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,0,0,0,2,6] [7] [] t19580 = true := by
  decide +kernel
def t9000 : CertTree := (.branch false t19580 [(2,t19581),(3,t19582),(4,t19583),(6,t19584),(7,t19585),(8,t19586)])
theorem t9000_ok : checkTreeNode 12 85 7 [3,1,0,0,0,5,0,0,0,2,6] [] [] t9000 = true := by
  dsimp only [t9000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19580_ok,t19581_ok,t19582_ok,t19583_ok,t19584_ok,t19585_ok,t19586_ok]
  decide +kernel
def t8999 : CertTree := (.dual 5 [(1,p 0xb96b50b5a4aa241cc3cd24418818c2),(2,p 0x5ad6)] [])
theorem t8999_ok : checkTreeNode 12 85 7 [3,1,0,0,0,5,0,0,6,2,0] [] [] t8999 = true := by
  decide +kernel
def t8998 : CertTree := (.dual 5 [(1,p 0xb96b51729282241cc3cd24418818c2),(2,p 0x5ad6)] [])
theorem t8998_ok : checkTreeNode 12 85 7 [3,1,0,0,0,5,0,6,0,2,0] [] [] t8998 = true := by
  decide +kernel
def t8997 : CertTree := (.dual 5 [(1,p 0xb96b51754841c420c3cd24418818c2),(2,p 0x5ad6)] [])
theorem t8997_ok : checkTreeNode 12 85 7 [3,1,0,0,0,5,6,0,0,2,0] [] [] t8997 = true := by
  decide +kernel
def t8996 : CertTree := (.dual 10003 [(667,p 0xb96b5175d728e610728f34618830c2),(222,p 0xb96b5175511ce60e728d1c318818c2),(222,p 0xb96b5175511ce60e728b1c318818c2),(222,p 0x172d6a2a88e73891c318818c2)] [])
theorem t8996_ok : checkTreeNode 12 85 7 [3,1,0,0,6,5,0,0,0,2,0] [] [] t8996 = true := by
  decide +kernel
def t8995 : CertTree := (.dual 10002 [(417,p 0xb96b5175d728e622394834618830c2),(416,p 0xb96b5175d320e61e394824418820c2),(417,p 0xb96b51755120e61e314824418820c2),(417,p 0xb5ac4a52)] [])
theorem t8995_ok : checkTreeNode 12 85 7 [3,1,0,6,0,5,0,0,0,2,0] [] [] t8995 = true := by
  decide +kernel
def t8994 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e62278c41852082902),(1,p 0xb96b5175d320e61e68a41842082102),(2,p 0xb96b5175d120e61e68841842082102),(3,p 0xb96b5174511ce61a2908),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t8994_ok : checkTreeNode 12 85 7 [3,1,6,0,0,5,0,0,0,2,0] [] [] t8994 = true := by
  decide +kernel
def t8993 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f34518828c2),(1,p 0x172d6a2eba641cc3cd2c418820c2),(2,p 0x172d6a2eba241cc3cd24418820c2),(3,p 0x172d6a2e8a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t8993_ok : checkTreeNode 12 85 7 [3,1,0,0,0,5,0,0,0,2,0] [6] [] t8993 = true := by
  decide +kernel
def t3394 : CertTree := (.branch false t8993 [(2,t8994),(3,t8995),(4,t8996),(6,t8997),(7,t8998),(8,t8999),(10,t9000)])
theorem t3394_ok : checkTreeNode 12 85 6 [3,1,0,0,0,5,0,0,0,2,0] [] [] t3394 = true := by
  dsimp only [t3394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8993_ok,t8994_ok,t8995_ok,t8996_ok,t8997_ok,t8998_ok,t8999_ok,t9000_ok]
  decide +kernel
end Pure12L85
