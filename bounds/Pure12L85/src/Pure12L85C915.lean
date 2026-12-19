import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210941 : CertTree := (.conflictDup 3 5 8 11)
theorem t210941_ok : checkTreeNode 12 85 18 [1,5,9,17,2,11,10,8,12,4,3] [] [] t210941 = true := by
  decide +kernel
def t210940 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210940_ok : checkTreeNode 12 85 18 [1,5,9,0,2,11,10,8,12,4,3] [17] [] t210940 = true := by
  decide +kernel
def t210274 : CertTree := (.conflictDup 0 3 7 10)
theorem t210274_ok : checkTreeNode 12 85 17 [1,5,16,13,2,9,12,8,10,4,3] [] [] t210274 = true := by
  decide +kernel
def t210273 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210273_ok : checkTreeNode 12 85 17 [1,5,0,13,2,9,12,8,10,4,3] [16] [] t210273 = true := by
  decide +kernel
def t210272 : CertTree := (.branch false t210940 [(3,t210941)])
theorem t210272_ok : checkTreeNode 12 85 17 [1,5,9,0,2,11,10,8,12,4,3] [] [] t210272 = true := by
  dsimp only [t210272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210940_ok,t210941_ok]
  decide +kernel
def t210271 : CertTree := (.conflictDup 0 3 7 9)
theorem t210271_ok : checkTreeNode 12 85 17 [1,5,16,9,2,13,8,12,10,4,3] [] [] t210271 = true := by
  decide +kernel
def t210270 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210270_ok : checkTreeNode 12 85 17 [1,5,0,9,2,13,8,12,10,4,3] [16] [] t210270 = true := by
  decide +kernel
def t208449 : CertTree := (.branch false t210273 [(2,t210274)])
theorem t208449_ok : checkTreeNode 12 85 16 [1,5,0,13,2,9,12,8,10,4,3] [] [] t208449 = true := by
  dsimp only [t208449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210273_ok,t210274_ok]
  decide +kernel
def t208448 : CertTree := (.conflictDup 1 3 8 11)
theorem t208448_ok : checkTreeNode 12 85 16 [1,5,15,9,2,12,10,8,13,4,3] [] [] t208448 = true := by
  decide +kernel
def t208447 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208447_ok : checkTreeNode 12 85 16 [1,5,0,9,2,12,10,8,13,4,3] [15] [] t208447 = true := by
  decide +kernel
def t208446 : CertTree := (.advance 8 10 t210272)
theorem t208446_ok : checkTreeNode 12 85 16 [1,5,9,0,2,11,10,8,12,4,3] [] [] t208446 = true := by
  dsimp only [t208446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210272_ok]
  decide +kernel
def t208445 : CertTree := (.branch false t210270 [(2,t210271)])
theorem t208445_ok : checkTreeNode 12 85 16 [1,5,0,9,2,13,8,12,10,4,3] [] [] t208445 = true := by
  dsimp only [t208445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210270_ok,t210271_ok]
  decide +kernel
def t202313 : CertTree := (.conflictDup 5 7 7 11)
theorem t202313_ok : checkTreeNode 12 85 15 [1,5,0,11,2,14,10,9,8,4,3] [] [] t202313 = true := by
  decide +kernel
def t202312 : CertTree := (.conflictDup 0 4 6 10)
theorem t202312_ok : checkTreeNode 12 85 15 [1,5,14,11,2,0,10,9,8,4,3] [] [] t202312 = true := by
  decide +kernel
def t202311 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202311_ok : checkTreeNode 12 85 15 [1,5,0,11,2,0,10,9,8,4,3] [14] [] t202311 = true := by
  decide +kernel
def t202310 : CertTree := (.conflictDup 4 7 7 11)
theorem t202310_ok : checkTreeNode 12 85 15 [1,5,0,11,2,14,9,10,8,4,3] [] [] t202310 = true := by
  decide +kernel
def t202309 : CertTree := (.conflictDup 2 4 7 11)
theorem t202309_ok : checkTreeNode 12 85 15 [1,5,14,11,2,0,9,10,8,4,3] [] [] t202309 = true := by
  decide +kernel
def t202308 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202308_ok : checkTreeNode 12 85 15 [1,5,0,11,2,0,9,10,8,4,3] [14] [] t202308 = true := by
  decide +kernel
def t202307 : CertTree := (.conflictDup 4 6 8 11)
theorem t202307_ok : checkTreeNode 12 85 15 [1,5,0,10,2,14,11,8,9,4,3] [] [] t202307 = true := by
  decide +kernel
def t202306 : CertTree := (.conflictDup 2 4 7 11)
theorem t202306_ok : checkTreeNode 12 85 15 [1,5,14,10,2,0,11,8,9,4,3] [] [] t202306 = true := by
  decide +kernel
def t202305 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202305_ok : checkTreeNode 12 85 15 [1,5,0,10,2,0,11,8,9,4,3] [14] [] t202305 = true := by
  decide +kernel
def t202304 : CertTree := (.conflictDup 4 7 8 11)
theorem t202304_ok : checkTreeNode 12 85 15 [1,5,0,11,2,10,9,8,14,4,3] [] [] t202304 = true := by
  decide +kernel
def t202303 : CertTree := (.conflictDup 2 5 5 8)
theorem t202303_ok : checkTreeNode 12 85 15 [1,5,14,11,2,10,9,8,0,4,3] [] [] t202303 = true := by
  decide +kernel
def t202302 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202302_ok : checkTreeNode 12 85 15 [1,5,0,11,2,10,9,8,0,4,3] [14] [] t202302 = true := by
  decide +kernel
def t202301 : CertTree := (.conflictDup 4 7 7 9)
theorem t202301_ok : checkTreeNode 12 85 15 [1,5,0,10,2,11,9,8,14,4,3] [] [] t202301 = true := by
  decide +kernel
def t202300 : CertTree := (.conflictDup 0 3 5 7)
theorem t202300_ok : checkTreeNode 12 85 15 [1,5,14,10,2,11,9,8,0,4,3] [] [] t202300 = true := by
  decide +kernel
def t202299 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202299_ok : checkTreeNode 12 85 15 [1,5,0,10,2,11,9,8,0,4,3] [14] [] t202299 = true := by
  decide +kernel
def t202298 : CertTree := (.advance 3 5 t208449)
theorem t202298_ok : checkTreeNode 12 85 15 [1,5,0,13,2,9,12,8,10,4,3] [] [] t202298 = true := by
  dsimp only [t202298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208449_ok]
  decide +kernel
def t202297 : CertTree := (.conflictDup 3 6 8 11)
theorem t202297_ok : checkTreeNode 12 85 15 [1,5,13,10,2,9,0,8,14,4,3] [] [] t202297 = true := by
  decide +kernel
def t202296 : CertTree := (.conflictDup 0 5 5 8)
theorem t202296_ok : checkTreeNode 12 85 15 [1,5,13,10,2,9,14,8,0,4,3] [] [] t202296 = true := by
  decide +kernel
def t202295 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t202295_ok : checkTreeNode 12 85 15 [1,5,13,10,2,9,0,8,0,4,3] [14] [] t202295 = true := by
  decide +kernel
def t202294 : CertTree := (.branch false t208447 [(2,t208448)])
theorem t202294_ok : checkTreeNode 12 85 15 [1,5,0,9,2,12,10,8,13,4,3] [] [] t202294 = true := by
  dsimp only [t202294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208447_ok,t208448_ok]
  decide +kernel
def t202293 : CertTree := (.conflictDup 3 6 8 11)
theorem t202293_ok : checkTreeNode 12 85 15 [1,5,13,9,2,10,0,8,14,4,3] [] [] t202293 = true := by
  decide +kernel
def t202292 : CertTree := (.conflictDup 2 4 6 8)
theorem t202292_ok : checkTreeNode 12 85 15 [1,5,13,9,2,10,14,8,0,4,3] [] [] t202292 = true := by
  decide +kernel
def t202291 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t202291_ok : checkTreeNode 12 85 15 [1,5,13,9,2,10,0,8,0,4,3] [14] [] t202291 = true := by
  decide +kernel
def t202290 : CertTree := (.advance 0 3 t208446)
theorem t202290_ok : checkTreeNode 12 85 15 [1,5,9,0,2,11,10,8,12,4,3] [] [] t202290 = true := by
  dsimp only [t202290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208446_ok]
  decide +kernel
def t202289 : CertTree := (.conflictDup 4 6 8 11)
theorem t202289_ok : checkTreeNode 12 85 15 [1,5,0,10,2,14,8,11,9,4,3] [] [] t202289 = true := by
  decide +kernel
def t202288 : CertTree := (.conflictDup 2 4 7 10)
theorem t202288_ok : checkTreeNode 12 85 15 [1,5,14,10,2,0,8,11,9,4,3] [] [] t202288 = true := by
  decide +kernel
def t202287 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202287_ok : checkTreeNode 12 85 15 [1,5,0,10,2,0,8,11,9,4,3] [14] [] t202287 = true := by
  decide +kernel
def t202286 : CertTree := (.conflictDup 5 7 8 10)
theorem t202286_ok : checkTreeNode 12 85 15 [1,5,0,11,2,10,8,9,14,4,3] [] [] t202286 = true := by
  decide +kernel
def t202285 : CertTree := (.conflictDup 2 5 5 8)
theorem t202285_ok : checkTreeNode 12 85 15 [1,5,14,11,2,10,8,9,0,4,3] [] [] t202285 = true := by
  decide +kernel
def t202284 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202284_ok : checkTreeNode 12 85 15 [1,5,0,11,2,10,8,9,0,4,3] [14] [] t202284 = true := by
  decide +kernel
def t202283 : CertTree := (.conflictDup 4 7 8 11)
theorem t202283_ok : checkTreeNode 12 85 15 [1,5,0,10,2,11,8,9,14,4,3] [] [] t202283 = true := by
  decide +kernel
def t202282 : CertTree := (.conflictDup 1 3 5 7)
theorem t202282_ok : checkTreeNode 12 85 15 [1,5,14,10,2,11,8,9,0,4,3] [] [] t202282 = true := by
  decide +kernel
def t202281 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202281_ok : checkTreeNode 12 85 15 [1,5,0,10,2,11,8,9,0,4,3] [14] [] t202281 = true := by
  decide +kernel
def t202280 : CertTree := (.advance 4 6 t208445)
theorem t202280_ok : checkTreeNode 12 85 15 [1,5,0,9,2,13,8,12,10,4,3] [] [] t202280 = true := by
  dsimp only [t202280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208445_ok]
  decide +kernel
def t202279 : CertTree := (.conflictDup 1 3 8 11)
theorem t202279_ok : checkTreeNode 12 85 15 [1,5,14,9,2,13,8,10,12,4,3] [] [] t202279 = true := by
  decide +kernel
def t202278 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t202278_ok : checkTreeNode 12 85 15 [1,5,0,9,2,13,8,10,12,4,3] [14] [] t202278 = true := by
  decide +kernel
def t188381 : CertTree := (.branch false t202311 [(2,t202312),(5,t202313)])
theorem t188381_ok : checkTreeNode 12 85 14 [1,5,0,11,2,0,10,9,8,4,3] [] [] t188381 = true := by
  dsimp only [t188381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202311_ok,t202312_ok,t202313_ok]
  decide +kernel
def t188380 : CertTree := (.branch false t202308 [(2,t202309),(5,t202310)])
theorem t188380_ok : checkTreeNode 12 85 14 [1,5,0,11,2,0,9,10,8,4,3] [] [] t188380 = true := by
  dsimp only [t188380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202308_ok,t202309_ok,t202310_ok]
  decide +kernel
def t188379 : CertTree := (.branch false t202305 [(2,t202306),(5,t202307)])
theorem t188379_ok : checkTreeNode 12 85 14 [1,5,0,10,2,0,11,8,9,4,3] [] [] t188379 = true := by
  dsimp only [t188379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202305_ok,t202306_ok,t202307_ok]
  decide +kernel
def t188378 : CertTree := (.branch false t202302 [(2,t202303),(8,t202304)])
theorem t188378_ok : checkTreeNode 12 85 14 [1,5,0,11,2,10,9,8,0,4,3] [] [] t188378 = true := by
  dsimp only [t188378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202302_ok,t202303_ok,t202304_ok]
  decide +kernel
def t188377 : CertTree := (.conflictDup 4 6 8 10)
theorem t188377_ok : checkTreeNode 12 85 14 [1,5,0,10,2,13,9,8,11,4,3] [] [] t188377 = true := by
  decide +kernel
def t188376 : CertTree := (.conflictDup 1 3 8 11)
theorem t188376_ok : checkTreeNode 12 85 14 [1,5,13,10,2,0,9,8,11,4,3] [] [] t188376 = true := by
  decide +kernel
def t188375 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188375_ok : checkTreeNode 12 85 14 [1,5,0,10,2,0,9,8,11,4,3] [13] [] t188375 = true := by
  decide +kernel
def t188374 : CertTree := (.branch false t202299 [(2,t202300),(8,t202301)])
theorem t188374_ok : checkTreeNode 12 85 14 [1,5,0,10,2,11,9,8,0,4,3] [] [] t188374 = true := by
  dsimp only [t188374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202299_ok,t202300_ok,t202301_ok]
  decide +kernel
def t188373 : CertTree := (.advance 8 10 t202298)
theorem t188373_ok : checkTreeNode 12 85 14 [1,5,0,13,2,9,12,8,10,4,3] [] [] t188373 = true := by
  dsimp only [t188373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202298_ok]
  decide +kernel
def t188372 : CertTree := (.conflictDup 1 3 7 9)
theorem t188372_ok : checkTreeNode 12 85 14 [1,5,13,0,2,9,12,8,10,4,3] [] [] t188372 = true := by
  decide +kernel
def t188371 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t188371_ok : checkTreeNode 12 85 14 [1,5,0,0,2,9,12,8,10,4,3] [13] [] t188371 = true := by
  decide +kernel
def t188370 : CertTree := (.conflictDup 4 7 7 9)
theorem t188370_ok : checkTreeNode 12 85 14 [1,5,0,12,2,9,10,8,13,4,3] [] [] t188370 = true := by
  decide +kernel
def t188369 : CertTree := (.conflictDup 1 3 6 8)
theorem t188369_ok : checkTreeNode 12 85 14 [1,5,13,12,2,9,10,8,0,4,3] [] [] t188369 = true := by
  decide +kernel
def t188368 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188368_ok : checkTreeNode 12 85 14 [1,5,0,12,2,9,10,8,0,4,3] [13] [] t188368 = true := by
  decide +kernel
def t188367 : CertTree := (.conflictDup 3 6 7 9)
theorem t188367_ok : checkTreeNode 12 85 14 [1,5,0,10,2,9,0,8,13,4,3] [] [] t188367 = true := by
  decide +kernel
def t188366 : CertTree := (.conflictDup 3 6 6 8)
theorem t188366_ok : checkTreeNode 12 85 14 [1,5,0,10,2,9,13,8,0,4,3] [] [] t188366 = true := by
  decide +kernel
def t188365 : CertTree := (.branch false t202295 [(6,t202296),(8,t202297)])
theorem t188365_ok : checkTreeNode 12 85 14 [1,5,13,10,2,9,0,8,0,4,3] [] [] t188365 = true := by
  dsimp only [t188365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202295_ok,t202296_ok,t202297_ok]
  decide +kernel
def t188364 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188364_ok : checkTreeNode 12 85 14 [1,5,0,10,2,9,0,8,0,4,3] [13] [] t188364 = true := by
  decide +kernel
def t188363 : CertTree := (.conflictDup 6 8 8 11)
theorem t188363_ok : checkTreeNode 12 85 14 [1,5,10,0,2,9,12,8,13,4,3] [] [] t188363 = true := by
  decide +kernel
def t188362 : CertTree := (.conflictDup 0 4 5 8)
theorem t188362_ok : checkTreeNode 12 85 14 [1,5,10,13,2,9,12,8,0,4,3] [] [] t188362 = true := by
  decide +kernel
def t188361 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188361_ok : checkTreeNode 12 85 14 [1,5,10,0,2,9,12,8,0,4,3] [13] [] t188361 = true := by
  decide +kernel
def t188360 : CertTree := (.conflictDup 5 7 7 11)
theorem t188360_ok : checkTreeNode 12 85 14 [1,5,0,9,2,13,12,8,10,4,3] [] [] t188360 = true := by
  decide +kernel
def t188359 : CertTree := (.conflictDup 2 4 7 10)
theorem t188359_ok : checkTreeNode 12 85 14 [1,5,13,9,2,0,12,8,10,4,3] [] [] t188359 = true := by
  decide +kernel
def t188358 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188358_ok : checkTreeNode 12 85 14 [1,5,0,9,2,0,12,8,10,4,3] [13] [] t188358 = true := by
  decide +kernel
def t188357 : CertTree := (.conflictDup 3 6 7 10)
theorem t188357_ok : checkTreeNode 12 85 14 [1,5,0,9,2,13,10,8,12,4,3] [] [] t188357 = true := by
  decide +kernel
def t188356 : CertTree := (.conflictDup 0 3 8 11)
theorem t188356_ok : checkTreeNode 12 85 14 [1,5,13,9,2,0,10,8,12,4,3] [] [] t188356 = true := by
  decide +kernel
def t188355 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188355_ok : checkTreeNode 12 85 14 [1,5,0,9,2,0,10,8,12,4,3] [13] [] t188355 = true := by
  decide +kernel
def t188354 : CertTree := (.advance 4 6 t202294)
theorem t188354_ok : checkTreeNode 12 85 14 [1,5,0,9,2,12,10,8,13,4,3] [] [] t188354 = true := by
  dsimp only [t188354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202294_ok]
  decide +kernel
def t188353 : CertTree := (.conflictDup 1 3 6 8)
theorem t188353_ok : checkTreeNode 12 85 14 [1,5,13,9,2,12,10,8,0,4,3] [] [] t188353 = true := by
  decide +kernel
def t188352 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188352_ok : checkTreeNode 12 85 14 [1,5,0,9,2,12,10,8,0,4,3] [13] [] t188352 = true := by
  decide +kernel
def t188351 : CertTree := (.conflictDup 3 6 7 9)
theorem t188351_ok : checkTreeNode 12 85 14 [1,5,0,9,2,10,0,8,13,4,3] [] [] t188351 = true := by
  decide +kernel
def t188350 : CertTree := (.conflictDup 3 6 6 8)
theorem t188350_ok : checkTreeNode 12 85 14 [1,5,0,9,2,10,13,8,0,4,3] [] [] t188350 = true := by
  decide +kernel
def t188349 : CertTree := (.branch false t202291 [(6,t202292),(8,t202293)])
theorem t188349_ok : checkTreeNode 12 85 14 [1,5,13,9,2,10,0,8,0,4,3] [] [] t188349 = true := by
  dsimp only [t188349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202291_ok,t202292_ok,t202293_ok]
  decide +kernel
def t188348 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188348_ok : checkTreeNode 12 85 14 [1,5,0,9,2,10,0,8,0,4,3] [13] [] t188348 = true := by
  decide +kernel
def t188347 : CertTree := (.advance 1 3 t202290)
theorem t188347_ok : checkTreeNode 12 85 14 [1,5,9,0,2,11,10,8,12,4,3] [] [] t188347 = true := by
  dsimp only [t188347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202290_ok]
  decide +kernel
def t188346 : CertTree := (.conflictDup 5 7 7 9)
theorem t188346_ok : checkTreeNode 12 85 14 [1,5,9,0,2,10,11,8,13,4,3] [] [] t188346 = true := by
  decide +kernel
def t188345 : CertTree := (.conflictDup 1 5 5 8)
theorem t188345_ok : checkTreeNode 12 85 14 [1,5,9,13,2,10,11,8,0,4,3] [] [] t188345 = true := by
  decide +kernel
def t188344 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188344_ok : checkTreeNode 12 85 14 [1,5,9,0,2,10,11,8,0,4,3] [13] [] t188344 = true := by
  decide +kernel
def t188343 : CertTree := (.branch false t202287 [(2,t202288),(5,t202289)])
theorem t188343_ok : checkTreeNode 12 85 14 [1,5,0,10,2,0,8,11,9,4,3] [] [] t188343 = true := by
  dsimp only [t188343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202287_ok,t202288_ok,t202289_ok]
  decide +kernel
def t188342 : CertTree := (.branch false t202284 [(2,t202285),(8,t202286)])
theorem t188342_ok : checkTreeNode 12 85 14 [1,5,0,11,2,10,8,9,0,4,3] [] [] t188342 = true := by
  dsimp only [t188342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202284_ok,t202285_ok,t202286_ok]
  decide +kernel
def t188341 : CertTree := (.conflictDup 4 6 8 10)
theorem t188341_ok : checkTreeNode 12 85 14 [1,5,0,10,2,13,8,9,11,4,3] [] [] t188341 = true := by
  decide +kernel
def t188340 : CertTree := (.conflictDup 1 3 8 11)
theorem t188340_ok : checkTreeNode 12 85 14 [1,5,13,10,2,0,8,9,11,4,3] [] [] t188340 = true := by
  decide +kernel
def t188339 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188339_ok : checkTreeNode 12 85 14 [1,5,0,10,2,0,8,9,11,4,3] [13] [] t188339 = true := by
  decide +kernel
def t188338 : CertTree := (.branch false t202281 [(2,t202282),(8,t202283)])
theorem t188338_ok : checkTreeNode 12 85 14 [1,5,0,10,2,11,8,9,0,4,3] [] [] t188338 = true := by
  dsimp only [t188338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202281_ok,t202282_ok,t202283_ok]
  decide +kernel
def t188337 : CertTree := (.conflictDup 5 7 8 10)
theorem t188337_ok : checkTreeNode 12 85 14 [1,5,0,12,2,9,8,10,13,4,3] [] [] t188337 = true := by
  decide +kernel
def t188336 : CertTree := (.conflictDup 1 3 6 8)
theorem t188336_ok : checkTreeNode 12 85 14 [1,5,13,12,2,9,8,10,0,4,3] [] [] t188336 = true := by
  decide +kernel
def t188335 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188335_ok : checkTreeNode 12 85 14 [1,5,0,12,2,9,8,10,0,4,3] [13] [] t188335 = true := by
  decide +kernel
def t188334 : CertTree := (.conflictDup 5 7 8 10)
theorem t188334_ok : checkTreeNode 12 85 14 [1,5,0,10,2,9,8,0,13,4,3] [] [] t188334 = true := by
  decide +kernel
def t188333 : CertTree := (.conflictDup 3 6 6 8)
theorem t188333_ok : checkTreeNode 12 85 14 [1,5,0,10,2,9,8,13,0,4,3] [] [] t188333 = true := by
  decide +kernel
def t188332 : CertTree := (.conflictDup 0 3 4 7)
theorem t188332_ok : checkTreeNode 12 85 14 [1,5,13,10,2,9,8,0,0,4,3] [] [] t188332 = true := by
  decide +kernel
def t188331 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t188331_ok : checkTreeNode 12 85 14 [1,5,0,10,2,9,8,0,0,4,3] [13] [] t188331 = true := by
  decide +kernel
def t188330 : CertTree := (.conflictDup 6 8 8 11)
theorem t188330_ok : checkTreeNode 12 85 14 [1,5,10,0,2,9,8,12,13,4,3] [] [] t188330 = true := by
  decide +kernel
def t188329 : CertTree := (.conflictDup 0 4 5 8)
theorem t188329_ok : checkTreeNode 12 85 14 [1,5,10,13,2,9,8,12,0,4,3] [] [] t188329 = true := by
  decide +kernel
def t188328 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188328_ok : checkTreeNode 12 85 14 [1,5,10,0,2,9,8,12,0,4,3] [13] [] t188328 = true := by
  decide +kernel
def t188327 : CertTree := (.advance 8 10 t202280)
theorem t188327_ok : checkTreeNode 12 85 14 [1,5,0,9,2,13,8,12,10,4,3] [] [] t188327 = true := by
  dsimp only [t188327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202280_ok]
  decide +kernel
def t188326 : CertTree := (.conflictDup 1 5 7 11)
theorem t188326_ok : checkTreeNode 12 85 14 [1,5,13,9,2,0,8,12,10,4,3] [] [] t188326 = true := by
  decide +kernel
def t188325 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188325_ok : checkTreeNode 12 85 14 [1,5,0,9,2,0,8,12,10,4,3] [13] [] t188325 = true := by
  decide +kernel
def t188324 : CertTree := (.branch false t202278 [(2,t202279)])
theorem t188324_ok : checkTreeNode 12 85 14 [1,5,0,9,2,13,8,10,12,4,3] [] [] t188324 = true := by
  dsimp only [t188324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202278_ok,t202279_ok]
  decide +kernel
def t188323 : CertTree := (.conflictDup 0 3 8 11)
theorem t188323_ok : checkTreeNode 12 85 14 [1,5,13,9,2,0,8,10,12,4,3] [] [] t188323 = true := by
  decide +kernel
def t188322 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188322_ok : checkTreeNode 12 85 14 [1,5,0,9,2,0,8,10,12,4,3] [13] [] t188322 = true := by
  decide +kernel
def t188321 : CertTree := (.conflictDup 5 7 8 11)
theorem t188321_ok : checkTreeNode 12 85 14 [1,5,0,9,2,12,8,10,13,4,3] [] [] t188321 = true := by
  decide +kernel
def t188320 : CertTree := (.conflictDup 1 3 6 8)
theorem t188320_ok : checkTreeNode 12 85 14 [1,5,13,9,2,12,8,10,0,4,3] [] [] t188320 = true := by
  decide +kernel
def t188319 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188319_ok : checkTreeNode 12 85 14 [1,5,0,9,2,12,8,10,0,4,3] [13] [] t188319 = true := by
  decide +kernel
def t188318 : CertTree := (.conflictDup 4 7 8 11)
theorem t188318_ok : checkTreeNode 12 85 14 [1,5,0,9,2,10,8,0,13,4,3] [] [] t188318 = true := by
  decide +kernel
def t188317 : CertTree := (.conflictDup 3 6 6 8)
theorem t188317_ok : checkTreeNode 12 85 14 [1,5,0,9,2,10,8,13,0,4,3] [] [] t188317 = true := by
  decide +kernel
def t188316 : CertTree := (.conflictDup 1 3 5 7)
theorem t188316_ok : checkTreeNode 12 85 14 [1,5,13,9,2,10,8,0,0,4,3] [] [] t188316 = true := by
  decide +kernel
def t188315 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t188315_ok : checkTreeNode 12 85 14 [1,5,0,9,2,10,8,0,0,4,3] [13] [] t188315 = true := by
  decide +kernel
def t188314 : CertTree := (.conflictDup 4 7 8 11)
theorem t188314_ok : checkTreeNode 12 85 14 [1,5,9,0,2,10,8,11,13,4,3] [] [] t188314 = true := by
  decide +kernel
def t188313 : CertTree := (.conflictDup 1 5 5 8)
theorem t188313_ok : checkTreeNode 12 85 14 [1,5,9,13,2,10,8,11,0,4,3] [] [] t188313 = true := by
  decide +kernel
def t188312 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188312_ok : checkTreeNode 12 85 14 [1,5,9,0,2,10,8,11,0,4,3] [13] [] t188312 = true := by
  decide +kernel
def t161283 : CertTree := (.advance 3 5 t188381)
theorem t161283_ok : checkTreeNode 12 85 13 [1,5,0,11,2,0,10,9,8,4,3] [] [] t161283 = true := by
  dsimp only [t161283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188381_ok]
  decide +kernel
def t161282 : CertTree := (.advance 3 5 t188380)
theorem t161282_ok : checkTreeNode 12 85 13 [1,5,0,11,2,0,9,10,8,4,3] [] [] t161282 = true := by
  dsimp only [t161282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188380_ok]
  decide +kernel
def t161281 : CertTree := (.advance 8 10 t188379)
theorem t161281_ok : checkTreeNode 12 85 13 [1,5,0,10,2,0,11,8,9,4,3] [] [] t161281 = true := by
  dsimp only [t161281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188379_ok]
  decide +kernel
def t161280 : CertTree := (.advance 3 5 t188378)
theorem t161280_ok : checkTreeNode 12 85 13 [1,5,0,11,2,10,9,8,0,4,3] [] [] t161280 = true := by
  dsimp only [t161280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188378_ok]
  decide +kernel
def t161279 : CertTree := (.branch false t188375 [(2,t188376),(5,t188377)])
theorem t161279_ok : checkTreeNode 12 85 13 [1,5,0,10,2,0,9,8,11,4,3] [] [] t161279 = true := by
  dsimp only [t161279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188375_ok,t188376_ok,t188377_ok]
  decide +kernel
def t161278 : CertTree := (.advance 4 6 t188374)
theorem t161278_ok : checkTreeNode 12 85 13 [1,5,0,10,2,11,9,8,0,4,3] [] [] t161278 = true := by
  dsimp only [t161278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188374_ok]
  decide +kernel
def t161277 : CertTree := (.conflictDup 0 3 8 10)
theorem t161277_ok : checkTreeNode 12 85 13 [1,5,10,0,2,11,9,8,12,4,3] [] [] t161277 = true := by
  decide +kernel
def t161276 : CertTree := (.conflictDup 0 4 5 8)
theorem t161276_ok : checkTreeNode 12 85 13 [1,5,10,12,2,11,9,8,0,4,3] [] [] t161276 = true := by
  decide +kernel
def t161275 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t161275_ok : checkTreeNode 12 85 13 [1,5,10,0,2,11,9,8,0,4,3] [12] [] t161275 = true := by
  decide +kernel
def t161274 : CertTree := (.conflictDup 0 3 8 10)
theorem t161274_ok : checkTreeNode 12 85 13 [1,5,10,11,2,0,9,8,12,4,3] [] [] t161274 = true := by
  decide +kernel
def t161273 : CertTree := (.conflictDup 0 5 5 8)
theorem t161273_ok : checkTreeNode 12 85 13 [1,5,10,11,2,12,9,8,0,4,3] [] [] t161273 = true := by
  decide +kernel
def t161272 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t161272_ok : checkTreeNode 12 85 13 [1,5,10,11,2,0,9,8,0,4,3] [12] [] t161272 = true := by
  decide +kernel
def t161271 : CertTree := (.branch false t188371 [(2,t188372),(3,t188373)])
theorem t161271_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,12,8,10,4,3] [] [] t161271 = true := by
  dsimp only [t161271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188371_ok,t188372_ok,t188373_ok]
  decide +kernel
def t161270 : CertTree := (.conflictDup 3 5 8 10)
theorem t161270_ok : checkTreeNode 12 85 13 [1,5,0,12,2,9,0,8,10,4,3] [] [] t161270 = true := by
  decide +kernel
def t161269 : CertTree := (.conflictDup 1 3 8 11)
theorem t161269_ok : checkTreeNode 12 85 13 [1,5,12,0,2,9,0,8,10,4,3] [] [] t161269 = true := by
  decide +kernel
def t161268 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161268_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,0,8,10,4,3] [12] [] t161268 = true := by
  decide +kernel
def t161267 : CertTree := (.conflictDup 5 7 8 11)
theorem t161267_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,10,8,12,4,3] [] [] t161267 = true := by
  decide +kernel
def t161266 : CertTree := (.branch false t188368 [(2,t188369),(8,t188370)])
theorem t161266_ok : checkTreeNode 12 85 13 [1,5,0,12,2,9,10,8,0,4,3] [] [] t161266 = true := by
  dsimp only [t161266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188368_ok,t188369_ok,t188370_ok]
  decide +kernel
def t161265 : CertTree := (.conflictDup 0 3 6 8)
theorem t161265_ok : checkTreeNode 12 85 13 [1,5,12,0,2,9,10,8,0,4,3] [] [] t161265 = true := by
  decide +kernel
def t161264 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t161264_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,10,8,0,4,3] [12] [] t161264 = true := by
  decide +kernel
def t161263 : CertTree := (.branch false t188364 [(2,t188365),(6,t188366),(8,t188367)])
theorem t161263_ok : checkTreeNode 12 85 13 [1,5,0,10,2,9,0,8,0,4,3] [] [] t161263 = true := by
  dsimp only [t161263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188364_ok,t188365_ok,t188366_ok,t188367_ok]
  decide +kernel
def t161262 : CertTree := (.conflictDup 0 3 8 10)
theorem t161262_ok : checkTreeNode 12 85 13 [1,5,10,0,2,9,0,8,12,4,3] [] [] t161262 = true := by
  decide +kernel
def t161261 : CertTree := (.branch false t188361 [(3,t188362),(8,t188363)])
theorem t161261_ok : checkTreeNode 12 85 13 [1,5,10,0,2,9,12,8,0,4,3] [] [] t161261 = true := by
  dsimp only [t161261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188361_ok,t188362_ok,t188363_ok]
  decide +kernel
def t161260 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t161260_ok : checkTreeNode 12 85 13 [1,5,10,12,2,9,0,8,0,4,3] [] [] t161260 = true := by
  decide +kernel
def t161259 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161259_ok : checkTreeNode 12 85 13 [1,5,10,0,2,9,0,8,0,4,3] [12] [] t161259 = true := by
  decide +kernel
def t161258 : CertTree := (.branch false t188358 [(2,t188359),(5,t188360)])
theorem t161258_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,12,8,10,4,3] [] [] t161258 = true := by
  dsimp only [t161258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188358_ok,t188359_ok,t188360_ok]
  decide +kernel
def t161257 : CertTree := (.conflictDup 4 6 8 10)
theorem t161257_ok : checkTreeNode 12 85 13 [1,5,0,9,2,12,0,8,10,4,3] [] [] t161257 = true := by
  decide +kernel
def t161256 : CertTree := (.conflictDup 1 3 8 11)
theorem t161256_ok : checkTreeNode 12 85 13 [1,5,12,9,2,0,0,8,10,4,3] [] [] t161256 = true := by
  decide +kernel
def t161255 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t161255_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,0,8,10,4,3] [12] [] t161255 = true := by
  decide +kernel
def t161254 : CertTree := (.branch false t188355 [(2,t188356),(5,t188357)])
theorem t161254_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,10,8,12,4,3] [] [] t161254 = true := by
  dsimp only [t161254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188355_ok,t188356_ok,t188357_ok]
  decide +kernel
def t161253 : CertTree := (.branch false t188352 [(2,t188353),(8,t188354)])
theorem t161253_ok : checkTreeNode 12 85 13 [1,5,0,9,2,12,10,8,0,4,3] [] [] t161253 = true := by
  dsimp only [t161253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188352_ok,t188353_ok,t188354_ok]
  decide +kernel
def t161252 : CertTree := (.conflictDup 0 3 6 8)
theorem t161252_ok : checkTreeNode 12 85 13 [1,5,12,9,2,0,10,8,0,4,3] [] [] t161252 = true := by
  decide +kernel
def t161251 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t161251_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,10,8,0,4,3] [12] [] t161251 = true := by
  decide +kernel
def t161250 : CertTree := (.branch false t188348 [(2,t188349),(6,t188350),(8,t188351)])
theorem t161250_ok : checkTreeNode 12 85 13 [1,5,0,9,2,10,0,8,0,4,3] [] [] t161250 = true := by
  dsimp only [t161250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188348_ok,t188349_ok,t188350_ok,t188351_ok]
  decide +kernel
def t161249 : CertTree := (.advance 4 6 t188347)
theorem t161249_ok : checkTreeNode 12 85 13 [1,5,9,0,2,11,10,8,12,4,3] [] [] t161249 = true := by
  dsimp only [t161249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188347_ok]
  decide +kernel
def t161248 : CertTree := (.conflictDup 0 5 5 8)
theorem t161248_ok : checkTreeNode 12 85 13 [1,5,9,12,2,11,10,8,0,4,3] [] [] t161248 = true := by
  decide +kernel
def t161247 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t161247_ok : checkTreeNode 12 85 13 [1,5,9,0,2,11,10,8,0,4,3] [12] [] t161247 = true := by
  decide +kernel
def t161246 : CertTree := (.conflictDup 1 5 7 11)
theorem t161246_ok : checkTreeNode 12 85 13 [1,5,9,11,2,0,10,8,12,4,3] [] [] t161246 = true := by
  decide +kernel
def t161245 : CertTree := (.conflictDup 2 5 5 7)
theorem t161245_ok : checkTreeNode 12 85 13 [1,5,9,11,2,12,10,8,0,4,3] [] [] t161245 = true := by
  decide +kernel
def t161244 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t161244_ok : checkTreeNode 12 85 13 [1,5,9,11,2,0,10,8,0,4,3] [12] [] t161244 = true := by
  decide +kernel
def t161243 : CertTree := (.branch false t188344 [(3,t188345),(8,t188346)])
theorem t161243_ok : checkTreeNode 12 85 13 [1,5,9,0,2,10,11,8,0,4,3] [] [] t161243 = true := by
  dsimp only [t161243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188344_ok,t188345_ok,t188346_ok]
  decide +kernel
def t161242 : CertTree := (.advance 8 10 t188343)
theorem t161242_ok : checkTreeNode 12 85 13 [1,5,0,10,2,0,8,11,9,4,3] [] [] t161242 = true := by
  dsimp only [t161242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188343_ok]
  decide +kernel
def t161241 : CertTree := (.advance 3 5 t188342)
theorem t161241_ok : checkTreeNode 12 85 13 [1,5,0,11,2,10,8,9,0,4,3] [] [] t161241 = true := by
  dsimp only [t161241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188342_ok]
  decide +kernel
def t161240 : CertTree := (.branch false t188339 [(2,t188340),(5,t188341)])
theorem t161240_ok : checkTreeNode 12 85 13 [1,5,0,10,2,0,8,9,11,4,3] [] [] t161240 = true := by
  dsimp only [t161240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188339_ok,t188340_ok,t188341_ok]
  decide +kernel
def t161239 : CertTree := (.advance 4 6 t188338)
theorem t161239_ok : checkTreeNode 12 85 13 [1,5,0,10,2,11,8,9,0,4,3] [] [] t161239 = true := by
  dsimp only [t161239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188338_ok]
  decide +kernel
def t161238 : CertTree := (.conflictDup 5 7 8 11)
theorem t161238_ok : checkTreeNode 12 85 13 [1,5,10,0,2,11,8,9,12,4,3] [] [] t161238 = true := by
  decide +kernel
def t161237 : CertTree := (.conflictDup 0 4 5 8)
theorem t161237_ok : checkTreeNode 12 85 13 [1,5,10,12,2,11,8,9,0,4,3] [] [] t161237 = true := by
  decide +kernel
def t161236 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t161236_ok : checkTreeNode 12 85 13 [1,5,10,0,2,11,8,9,0,4,3] [12] [] t161236 = true := by
  decide +kernel
def t161235 : CertTree := (.conflictDup 0 3 8 10)
theorem t161235_ok : checkTreeNode 12 85 13 [1,5,10,11,2,0,8,9,12,4,3] [] [] t161235 = true := by
  decide +kernel
def t161234 : CertTree := (.conflictDup 0 5 5 8)
theorem t161234_ok : checkTreeNode 12 85 13 [1,5,10,11,2,12,8,9,0,4,3] [] [] t161234 = true := by
  decide +kernel
def t161233 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t161233_ok : checkTreeNode 12 85 13 [1,5,10,11,2,0,8,9,0,4,3] [12] [] t161233 = true := by
  decide +kernel
def t161232 : CertTree := (.conflictDup 4 7 8 11)
theorem t161232_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,8,10,12,4,3] [] [] t161232 = true := by
  decide +kernel
def t161231 : CertTree := (.branch false t188335 [(2,t188336),(8,t188337)])
theorem t161231_ok : checkTreeNode 12 85 13 [1,5,0,12,2,9,8,10,0,4,3] [] [] t161231 = true := by
  dsimp only [t161231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188335_ok,t188336_ok,t188337_ok]
  decide +kernel
def t161230 : CertTree := (.conflictDup 0 3 6 8)
theorem t161230_ok : checkTreeNode 12 85 13 [1,5,12,0,2,9,8,10,0,4,3] [] [] t161230 = true := by
  decide +kernel
def t161229 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t161229_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,8,10,0,4,3] [12] [] t161229 = true := by
  decide +kernel
def t161228 : CertTree := (.branch false t188331 [(2,t188332),(7,t188333),(8,t188334)])
theorem t161228_ok : checkTreeNode 12 85 13 [1,5,0,10,2,9,8,0,0,4,3] [] [] t161228 = true := by
  dsimp only [t161228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188331_ok,t188332_ok,t188333_ok,t188334_ok]
  decide +kernel
def t161227 : CertTree := (.conflictDup 4 7 8 11)
theorem t161227_ok : checkTreeNode 12 85 13 [1,5,10,0,2,9,8,0,12,4,3] [] [] t161227 = true := by
  decide +kernel
def t161226 : CertTree := (.branch false t188328 [(3,t188329),(8,t188330)])
theorem t161226_ok : checkTreeNode 12 85 13 [1,5,10,0,2,9,8,12,0,4,3] [] [] t161226 = true := by
  dsimp only [t161226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188328_ok,t188329_ok,t188330_ok]
  decide +kernel
def t161225 : CertTree := (.dual 9999 [(3333,p 0xba2420e)] [])
theorem t161225_ok : checkTreeNode 12 85 13 [1,5,10,12,2,9,8,0,0,4,3] [] [] t161225 = true := by
  decide +kernel
def t161224 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t161224_ok : checkTreeNode 12 85 13 [1,5,10,0,2,9,8,0,0,4,3] [12] [] t161224 = true := by
  decide +kernel
def t161223 : CertTree := (.branch false t188325 [(2,t188326),(5,t188327)])
theorem t161223_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,8,12,10,4,3] [] [] t161223 = true := by
  dsimp only [t161223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188325_ok,t188326_ok,t188327_ok]
  decide +kernel
def t161222 : CertTree := (.conflictDup 4 6 8 10)
theorem t161222_ok : checkTreeNode 12 85 13 [1,5,0,9,2,12,8,0,10,4,3] [] [] t161222 = true := by
  decide +kernel
def t161221 : CertTree := (.conflictDup 1 3 8 11)
theorem t161221_ok : checkTreeNode 12 85 13 [1,5,12,9,2,0,8,0,10,4,3] [] [] t161221 = true := by
  decide +kernel
def t161220 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t161220_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,8,0,10,4,3] [12] [] t161220 = true := by
  decide +kernel
def t161219 : CertTree := (.branch false t188322 [(2,t188323),(5,t188324)])
theorem t161219_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,8,10,12,4,3] [] [] t161219 = true := by
  dsimp only [t161219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188322_ok,t188323_ok,t188324_ok]
  decide +kernel
def t161218 : CertTree := (.branch false t188319 [(2,t188320),(8,t188321)])
theorem t161218_ok : checkTreeNode 12 85 13 [1,5,0,9,2,12,8,10,0,4,3] [] [] t161218 = true := by
  dsimp only [t161218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188319_ok,t188320_ok,t188321_ok]
  decide +kernel
def t161217 : CertTree := (.conflictDup 0 3 6 8)
theorem t161217_ok : checkTreeNode 12 85 13 [1,5,12,9,2,0,8,10,0,4,3] [] [] t161217 = true := by
  decide +kernel
def t161216 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t161216_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,8,10,0,4,3] [12] [] t161216 = true := by
  decide +kernel
def t161215 : CertTree := (.branch false t188315 [(2,t188316),(7,t188317),(8,t188318)])
theorem t161215_ok : checkTreeNode 12 85 13 [1,5,0,9,2,10,8,0,0,4,3] [] [] t161215 = true := by
  dsimp only [t161215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188315_ok,t188316_ok,t188317_ok,t188318_ok]
  decide +kernel
def t161214 : CertTree := (.conflictDup 5 7 8 11)
theorem t161214_ok : checkTreeNode 12 85 13 [1,5,9,0,2,11,8,10,12,4,3] [] [] t161214 = true := by
  decide +kernel
def t161213 : CertTree := (.conflictDup 0 5 5 8)
theorem t161213_ok : checkTreeNode 12 85 13 [1,5,9,12,2,11,8,10,0,4,3] [] [] t161213 = true := by
  decide +kernel
def t161212 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t161212_ok : checkTreeNode 12 85 13 [1,5,9,0,2,11,8,10,0,4,3] [12] [] t161212 = true := by
  decide +kernel
def t161211 : CertTree := (.conflictDup 0 4 7 10)
theorem t161211_ok : checkTreeNode 12 85 13 [1,5,9,11,2,0,8,10,12,4,3] [] [] t161211 = true := by
  decide +kernel
def t161210 : CertTree := (.conflictDup 2 4 5 7)
theorem t161210_ok : checkTreeNode 12 85 13 [1,5,9,11,2,12,8,10,0,4,3] [] [] t161210 = true := by
  decide +kernel
def t161209 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t161209_ok : checkTreeNode 12 85 13 [1,5,9,11,2,0,8,10,0,4,3] [12] [] t161209 = true := by
  decide +kernel
def t161208 : CertTree := (.branch false t188312 [(3,t188313),(8,t188314)])
theorem t161208_ok : checkTreeNode 12 85 13 [1,5,9,0,2,10,8,11,0,4,3] [] [] t161208 = true := by
  dsimp only [t161208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188312_ok,t188313_ok,t188314_ok]
  decide +kernel
def t123030 : CertTree := (.conflictDup 5 7 7 10)
theorem t123030_ok : checkTreeNode 12 85 12 [1,5,0,0,2,11,10,9,8,4,3] [] [] t123030 = true := by
  decide +kernel
def t123029 : CertTree := (.advance 8 10 t161283)
theorem t123029_ok : checkTreeNode 12 85 12 [1,5,0,11,2,0,10,9,8,4,3] [] [] t123029 = true := by
  dsimp only [t123029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161283_ok]
  decide +kernel
def t123028 : CertTree := (.conflictDup 0 3 7 9)
theorem t123028_ok : checkTreeNode 12 85 12 [1,5,11,0,2,0,10,9,8,4,3] [] [] t123028 = true := by
  decide +kernel
def t123027 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t123027_ok : checkTreeNode 12 85 12 [1,5,0,0,2,0,10,9,8,4,3] [11] [] t123027 = true := by
  decide +kernel
def t123026 : CertTree := (.conflictDup 4 7 7 10)
theorem t123026_ok : checkTreeNode 12 85 12 [1,5,0,0,2,11,9,10,8,4,3] [] [] t123026 = true := by
  decide +kernel
def t123025 : CertTree := (.advance 8 10 t161282)
theorem t123025_ok : checkTreeNode 12 85 12 [1,5,0,11,2,0,9,10,8,4,3] [] [] t123025 = true := by
  dsimp only [t123025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161282_ok]
  decide +kernel
def t123024 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t123024_ok : checkTreeNode 12 85 12 [1,5,11,0,2,0,9,10,8,4,3] [] [] t123024 = true := by
  decide +kernel
def t123023 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t123023_ok : checkTreeNode 12 85 12 [1,5,0,0,2,0,9,10,8,4,3] [11] [] t123023 = true := by
  decide +kernel
def t123022 : CertTree := (.conflictDup 4 6 8 10)
theorem t123022_ok : checkTreeNode 12 85 12 [1,5,0,0,2,11,10,8,9,4,3] [] [] t123022 = true := by
  decide +kernel
def t123021 : CertTree := (.conflictDup 3 5 8 10)
theorem t123021_ok : checkTreeNode 12 85 12 [1,5,0,11,2,0,10,8,9,4,3] [] [] t123021 = true := by
  decide +kernel
def t123020 : CertTree := (.conflictDup 1 3 8 11)
theorem t123020_ok : checkTreeNode 12 85 12 [1,5,11,0,2,0,10,8,9,4,3] [] [] t123020 = true := by
  decide +kernel
def t123019 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t123019_ok : checkTreeNode 12 85 12 [1,5,0,0,2,0,10,8,9,4,3] [11] [] t123019 = true := by
  decide +kernel
def t123018 : CertTree := (.conflictDup 5 7 7 10)
theorem t123018_ok : checkTreeNode 12 85 12 [1,5,0,0,2,10,11,8,9,4,3] [] [] t123018 = true := by
  decide +kernel
def t123017 : CertTree := (.conflictDup 3 5 8 10)
theorem t123017_ok : checkTreeNode 12 85 12 [1,5,0,11,2,10,0,8,9,4,3] [] [] t123017 = true := by
  decide +kernel
def t123016 : CertTree := (.conflictDup 1 3 8 11)
theorem t123016_ok : checkTreeNode 12 85 12 [1,5,11,0,2,10,0,8,9,4,3] [] [] t123016 = true := by
  decide +kernel
def t123015 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123015_ok : checkTreeNode 12 85 12 [1,5,0,0,2,10,0,8,9,4,3] [11] [] t123015 = true := by
  decide +kernel
def t123014 : CertTree := (.advance 3 5 t161281)
theorem t123014_ok : checkTreeNode 12 85 12 [1,5,0,10,2,0,11,8,9,4,3] [] [] t123014 = true := by
  dsimp only [t123014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161281_ok]
  decide +kernel
def t123013 : CertTree := (.conflictDup 4 6 8 10)
theorem t123013_ok : checkTreeNode 12 85 12 [1,5,0,10,2,11,0,8,9,4,3] [] [] t123013 = true := by
  decide +kernel
def t123012 : CertTree := (.conflictDup 1 3 8 11)
theorem t123012_ok : checkTreeNode 12 85 12 [1,5,11,10,2,0,0,8,9,4,3] [] [] t123012 = true := by
  decide +kernel
def t123011 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t123011_ok : checkTreeNode 12 85 12 [1,5,0,10,2,0,0,8,9,4,3] [11] [] t123011 = true := by
  decide +kernel
def t123010 : CertTree := (.conflictDup 5 7 7 9)
theorem t123010_ok : checkTreeNode 12 85 12 [1,5,0,0,2,10,9,8,11,4,3] [] [] t123010 = true := by
  decide +kernel
def t123009 : CertTree := (.advance 4 6 t161280)
theorem t123009_ok : checkTreeNode 12 85 12 [1,5,0,11,2,10,9,8,0,4,3] [] [] t123009 = true := by
  dsimp only [t123009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161280_ok]
  decide +kernel
def t123008 : CertTree := (.conflictDup 0 3 6 8)
theorem t123008_ok : checkTreeNode 12 85 12 [1,5,11,0,2,10,9,8,0,4,3] [] [] t123008 = true := by
  decide +kernel
def t123007 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t123007_ok : checkTreeNode 12 85 12 [1,5,0,0,2,10,9,8,0,4,3] [11] [] t123007 = true := by
  decide +kernel
def t123006 : CertTree := (.advance 3 5 t161279)
theorem t123006_ok : checkTreeNode 12 85 12 [1,5,0,10,2,0,9,8,11,4,3] [] [] t123006 = true := by
  dsimp only [t123006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161279_ok]
  decide +kernel
def t123005 : CertTree := (.advance 3 5 t161278)
theorem t123005_ok : checkTreeNode 12 85 12 [1,5,0,10,2,11,9,8,0,4,3] [] [] t123005 = true := by
  dsimp only [t123005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161278_ok]
  decide +kernel
def t123004 : CertTree := (.conflictDup 0 3 6 8)
theorem t123004_ok : checkTreeNode 12 85 12 [1,5,11,10,2,0,9,8,0,4,3] [] [] t123004 = true := by
  decide +kernel
def t123003 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t123003_ok : checkTreeNode 12 85 12 [1,5,0,10,2,0,9,8,0,4,3] [11] [] t123003 = true := by
  decide +kernel
def t123002 : CertTree := (.conflictDup 1 3 8 10)
theorem t123002_ok : checkTreeNode 12 85 12 [1,5,10,0,2,0,9,8,11,4,3] [] [] t123002 = true := by
  decide +kernel
def t123001 : CertTree := (.branch false t161275 [(3,t161276),(8,t161277)])
theorem t123001_ok : checkTreeNode 12 85 12 [1,5,10,0,2,11,9,8,0,4,3] [] [] t123001 = true := by
  dsimp only [t123001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161275_ok,t161276_ok,t161277_ok]
  decide +kernel
def t123000 : CertTree := (.branch false t161272 [(5,t161273),(8,t161274)])
theorem t123000_ok : checkTreeNode 12 85 12 [1,5,10,11,2,0,9,8,0,4,3] [] [] t123000 = true := by
  dsimp only [t123000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161272_ok,t161273_ok,t161274_ok]
  decide +kernel
def t122999 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122999_ok : checkTreeNode 12 85 12 [1,5,10,0,2,0,9,8,0,4,3] [11] [] t122999 = true := by
  decide +kernel
def t122998 : CertTree := (.branch false t161268 [(2,t161269),(3,t161270),(6,t161271)])
theorem t122998_ok : checkTreeNode 12 85 12 [1,5,0,0,2,9,0,8,10,4,3] [] [] t122998 = true := by
  dsimp only [t122998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161268_ok,t161269_ok,t161270_ok,t161271_ok]
  decide +kernel
def t122997 : CertTree := (.branch false t161264 [(2,t161265),(3,t161266),(8,t161267)])
theorem t122997_ok : checkTreeNode 12 85 12 [1,5,0,0,2,9,10,8,0,4,3] [] [] t122997 = true := by
  dsimp only [t122997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161264_ok,t161265_ok,t161266_ok,t161267_ok]
  decide +kernel
def t122996 : CertTree := (.advance 3 5 t161263)
theorem t122996_ok : checkTreeNode 12 85 12 [1,5,0,10,2,9,0,8,0,4,3] [] [] t122996 = true := by
  dsimp only [t122996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161263_ok]
  decide +kernel
def t122995 : CertTree := (.branch false t161259 [(3,t161260),(6,t161261),(8,t161262)])
theorem t122995_ok : checkTreeNode 12 85 12 [1,5,10,0,2,9,0,8,0,4,3] [] [] t122995 = true := by
  dsimp only [t122995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161259_ok,t161260_ok,t161261_ok,t161262_ok]
  decide +kernel
def t122994 : CertTree := (.branch false t161255 [(2,t161256),(5,t161257),(6,t161258)])
theorem t122994_ok : checkTreeNode 12 85 12 [1,5,0,9,2,0,0,8,10,4,3] [] [] t122994 = true := by
  dsimp only [t122994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161255_ok,t161256_ok,t161257_ok,t161258_ok]
  decide +kernel
def t122993 : CertTree := (.branch false t161251 [(2,t161252),(5,t161253),(8,t161254)])
theorem t122993_ok : checkTreeNode 12 85 12 [1,5,0,9,2,0,10,8,0,4,3] [] [] t122993 = true := by
  dsimp only [t122993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161251_ok,t161252_ok,t161253_ok,t161254_ok]
  decide +kernel
def t122992 : CertTree := (.advance 4 6 t161250)
theorem t122992_ok : checkTreeNode 12 85 12 [1,5,0,9,2,10,0,8,0,4,3] [] [] t122992 = true := by
  dsimp only [t122992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161250_ok]
  decide +kernel
def t122991 : CertTree := (.conflictDup 6 8 8 11)
theorem t122991_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,10,8,11,4,3] [] [] t122991 = true := by
  decide +kernel
def t122990 : CertTree := (.branch false t161247 [(3,t161248),(8,t161249)])
theorem t122990_ok : checkTreeNode 12 85 12 [1,5,9,0,2,11,10,8,0,4,3] [] [] t122990 = true := by
  dsimp only [t122990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161247_ok,t161248_ok,t161249_ok]
  decide +kernel
def t122989 : CertTree := (.branch false t161244 [(5,t161245),(8,t161246)])
theorem t122989_ok : checkTreeNode 12 85 12 [1,5,9,11,2,0,10,8,0,4,3] [] [] t122989 = true := by
  dsimp only [t122989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161244_ok,t161245_ok,t161246_ok]
  decide +kernel
def t122988 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122988_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,10,8,0,4,3] [11] [] t122988 = true := by
  decide +kernel
def t122987 : CertTree := (.conflictDup 0 3 8 10)
theorem t122987_ok : checkTreeNode 12 85 12 [1,5,9,0,2,10,0,8,11,4,3] [] [] t122987 = true := by
  decide +kernel
def t122986 : CertTree := (.advance 4 6 t161243)
theorem t122986_ok : checkTreeNode 12 85 12 [1,5,9,0,2,10,11,8,0,4,3] [] [] t122986 = true := by
  dsimp only [t122986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161243_ok]
  decide +kernel
def t122985 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t122985_ok : checkTreeNode 12 85 12 [1,5,9,11,2,10,0,8,0,4,3] [] [] t122985 = true := by
  decide +kernel
def t122984 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122984_ok : checkTreeNode 12 85 12 [1,5,9,0,2,10,0,8,0,4,3] [11] [] t122984 = true := by
  decide +kernel
def t122983 : CertTree := (.conflictDup 4 6 8 10)
theorem t122983_ok : checkTreeNode 12 85 12 [1,5,0,0,2,11,8,10,9,4,3] [] [] t122983 = true := by
  decide +kernel
def t122982 : CertTree := (.conflictDup 3 5 8 10)
theorem t122982_ok : checkTreeNode 12 85 12 [1,5,0,11,2,0,8,10,9,4,3] [] [] t122982 = true := by
  decide +kernel
def t122981 : CertTree := (.conflictDup 1 3 8 11)
theorem t122981_ok : checkTreeNode 12 85 12 [1,5,11,0,2,0,8,10,9,4,3] [] [] t122981 = true := by
  decide +kernel
def t122980 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122980_ok : checkTreeNode 12 85 12 [1,5,0,0,2,0,8,10,9,4,3] [11] [] t122980 = true := by
  decide +kernel
def t122979 : CertTree := (.conflictDup 4 7 7 9)
theorem t122979_ok : checkTreeNode 12 85 12 [1,5,0,0,2,10,8,11,9,4,3] [] [] t122979 = true := by
  decide +kernel
def t122978 : CertTree := (.conflictDup 3 5 8 10)
theorem t122978_ok : checkTreeNode 12 85 12 [1,5,0,11,2,10,8,0,9,4,3] [] [] t122978 = true := by
  decide +kernel
def t122977 : CertTree := (.conflictDup 1 3 8 11)
theorem t122977_ok : checkTreeNode 12 85 12 [1,5,11,0,2,10,8,0,9,4,3] [] [] t122977 = true := by
  decide +kernel
def t122976 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t122976_ok : checkTreeNode 12 85 12 [1,5,0,0,2,10,8,0,9,4,3] [11] [] t122976 = true := by
  decide +kernel
def t122975 : CertTree := (.advance 3 5 t161242)
theorem t122975_ok : checkTreeNode 12 85 12 [1,5,0,10,2,0,8,11,9,4,3] [] [] t122975 = true := by
  dsimp only [t122975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161242_ok]
  decide +kernel
def t122974 : CertTree := (.conflictDup 4 6 8 10)
theorem t122974_ok : checkTreeNode 12 85 12 [1,5,0,10,2,11,8,0,9,4,3] [] [] t122974 = true := by
  decide +kernel
def t122973 : CertTree := (.conflictDup 1 3 8 11)
theorem t122973_ok : checkTreeNode 12 85 12 [1,5,11,10,2,0,8,0,9,4,3] [] [] t122973 = true := by
  decide +kernel
def t122972 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122972_ok : checkTreeNode 12 85 12 [1,5,0,10,2,0,8,0,9,4,3] [11] [] t122972 = true := by
  decide +kernel
def t122971 : CertTree := (.conflictDup 5 7 8 11)
theorem t122971_ok : checkTreeNode 12 85 12 [1,5,0,0,2,10,8,9,11,4,3] [] [] t122971 = true := by
  decide +kernel
def t122970 : CertTree := (.advance 4 6 t161241)
theorem t122970_ok : checkTreeNode 12 85 12 [1,5,0,11,2,10,8,9,0,4,3] [] [] t122970 = true := by
  dsimp only [t122970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161241_ok]
  decide +kernel
def t122969 : CertTree := (.conflictDup 0 3 6 8)
theorem t122969_ok : checkTreeNode 12 85 12 [1,5,11,0,2,10,8,9,0,4,3] [] [] t122969 = true := by
  decide +kernel
def t122968 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t122968_ok : checkTreeNode 12 85 12 [1,5,0,0,2,10,8,9,0,4,3] [11] [] t122968 = true := by
  decide +kernel
def t122967 : CertTree := (.advance 3 5 t161240)
theorem t122967_ok : checkTreeNode 12 85 12 [1,5,0,10,2,0,8,9,11,4,3] [] [] t122967 = true := by
  dsimp only [t122967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161240_ok]
  decide +kernel
def t122966 : CertTree := (.advance 3 5 t161239)
theorem t122966_ok : checkTreeNode 12 85 12 [1,5,0,10,2,11,8,9,0,4,3] [] [] t122966 = true := by
  dsimp only [t122966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161239_ok]
  decide +kernel
def t122965 : CertTree := (.conflictDup 0 3 6 8)
theorem t122965_ok : checkTreeNode 12 85 12 [1,5,11,10,2,0,8,9,0,4,3] [] [] t122965 = true := by
  decide +kernel
def t122964 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t122964_ok : checkTreeNode 12 85 12 [1,5,0,10,2,0,8,9,0,4,3] [11] [] t122964 = true := by
  decide +kernel
def t122963 : CertTree := (.conflictDup 1 3 8 10)
theorem t122963_ok : checkTreeNode 12 85 12 [1,5,10,0,2,0,8,9,11,4,3] [] [] t122963 = true := by
  decide +kernel
def t122962 : CertTree := (.branch false t161236 [(3,t161237),(8,t161238)])
theorem t122962_ok : checkTreeNode 12 85 12 [1,5,10,0,2,11,8,9,0,4,3] [] [] t122962 = true := by
  dsimp only [t122962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161236_ok,t161237_ok,t161238_ok]
  decide +kernel
def t122961 : CertTree := (.branch false t161233 [(5,t161234),(8,t161235)])
theorem t122961_ok : checkTreeNode 12 85 12 [1,5,10,11,2,0,8,9,0,4,3] [] [] t122961 = true := by
  dsimp only [t122961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161233_ok,t161234_ok,t161235_ok]
  decide +kernel
def t122960 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122960_ok : checkTreeNode 12 85 12 [1,5,10,0,2,0,8,9,0,4,3] [11] [] t122960 = true := by
  decide +kernel
def t122959 : CertTree := (.branch false t161229 [(2,t161230),(3,t161231),(8,t161232)])
theorem t122959_ok : checkTreeNode 12 85 12 [1,5,0,0,2,9,8,10,0,4,3] [] [] t122959 = true := by
  dsimp only [t122959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161229_ok,t161230_ok,t161231_ok,t161232_ok]
  decide +kernel
def t122958 : CertTree := (.advance 3 5 t161228)
theorem t122958_ok : checkTreeNode 12 85 12 [1,5,0,10,2,9,8,0,0,4,3] [] [] t122958 = true := by
  dsimp only [t122958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161228_ok]
  decide +kernel
def t122957 : CertTree := (.branch false t161224 [(3,t161225),(7,t161226),(8,t161227)])
theorem t122957_ok : checkTreeNode 12 85 12 [1,5,10,0,2,9,8,0,0,4,3] [] [] t122957 = true := by
  dsimp only [t122957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161224_ok,t161225_ok,t161226_ok,t161227_ok]
  decide +kernel
def t122956 : CertTree := (.branch false t161220 [(2,t161221),(5,t161222),(7,t161223)])
theorem t122956_ok : checkTreeNode 12 85 12 [1,5,0,9,2,0,8,0,10,4,3] [] [] t122956 = true := by
  dsimp only [t122956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161220_ok,t161221_ok,t161222_ok,t161223_ok]
  decide +kernel
def t122955 : CertTree := (.branch false t161216 [(2,t161217),(5,t161218),(8,t161219)])
theorem t122955_ok : checkTreeNode 12 85 12 [1,5,0,9,2,0,8,10,0,4,3] [] [] t122955 = true := by
  dsimp only [t122955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161216_ok,t161217_ok,t161218_ok,t161219_ok]
  decide +kernel
def t122954 : CertTree := (.advance 4 6 t161215)
theorem t122954_ok : checkTreeNode 12 85 12 [1,5,0,9,2,10,8,0,0,4,3] [] [] t122954 = true := by
  dsimp only [t122954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161215_ok]
  decide +kernel
def t122953 : CertTree := (.conflictDup 6 8 8 11)
theorem t122953_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,8,10,11,4,3] [] [] t122953 = true := by
  decide +kernel
def t122952 : CertTree := (.branch false t161212 [(3,t161213),(8,t161214)])
theorem t122952_ok : checkTreeNode 12 85 12 [1,5,9,0,2,11,8,10,0,4,3] [] [] t122952 = true := by
  dsimp only [t122952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161212_ok,t161213_ok,t161214_ok]
  decide +kernel
def t122951 : CertTree := (.branch false t161209 [(5,t161210),(8,t161211)])
theorem t122951_ok : checkTreeNode 12 85 12 [1,5,9,11,2,0,8,10,0,4,3] [] [] t122951 = true := by
  dsimp only [t122951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161209_ok,t161210_ok,t161211_ok]
  decide +kernel
def t122950 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122950_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,8,10,0,4,3] [11] [] t122950 = true := by
  decide +kernel
def t122949 : CertTree := (.conflictDup 5 7 8 11)
theorem t122949_ok : checkTreeNode 12 85 12 [1,5,9,0,2,10,8,0,11,4,3] [] [] t122949 = true := by
  decide +kernel
def t122948 : CertTree := (.advance 4 6 t161208)
theorem t122948_ok : checkTreeNode 12 85 12 [1,5,9,0,2,10,8,11,0,4,3] [] [] t122948 = true := by
  dsimp only [t122948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161208_ok]
  decide +kernel
def t122947 : CertTree := (.conflictDup 2 4 4 7)
theorem t122947_ok : checkTreeNode 12 85 12 [1,5,9,11,2,10,8,0,0,4,3] [] [] t122947 = true := by
  decide +kernel
def t122946 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t122946_ok : checkTreeNode 12 85 12 [1,5,9,0,2,10,8,0,0,4,3] [11] [] t122946 = true := by
  decide +kernel
def t85954 : CertTree := (.branch false t123027 [(2,t123028),(3,t123029),(5,t123030)])
theorem t85954_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,10,9,8,4,3] [] [] t85954 = true := by
  dsimp only [t85954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123027_ok,t123028_ok,t123029_ok,t123030_ok]
  decide +kernel
def t85953 : CertTree := (.conflictDup 4 6 8 10)
theorem t85953_ok : checkTreeNode 12 85 11 [1,5,0,0,2,10,0,9,8,4,3] [] [] t85953 = true := by
  decide +kernel
def t85952 : CertTree := (.conflictDup 3 5 8 10)
theorem t85952_ok : checkTreeNode 12 85 11 [1,5,0,10,2,0,0,9,8,4,3] [] [] t85952 = true := by
  decide +kernel
def t85951 : CertTree := (.conflictDup 1 3 8 11)
theorem t85951_ok : checkTreeNode 12 85 11 [1,5,10,0,2,0,0,9,8,4,3] [] [] t85951 = true := by
  decide +kernel
def t85950 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t85950_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,0,9,8,4,3] [10] [] t85950 = true := by
  decide +kernel
def t85949 : CertTree := (.branch false t123023 [(2,t123024),(3,t123025),(5,t123026)])
theorem t85949_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,9,10,8,4,3] [] [] t85949 = true := by
  dsimp only [t85949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123023_ok,t123024_ok,t123025_ok,t123026_ok]
  decide +kernel
def t85948 : CertTree := (.conflictDup 4 6 8 10)
theorem t85948_ok : checkTreeNode 12 85 11 [1,5,0,0,2,10,9,0,8,4,3] [] [] t85948 = true := by
  decide +kernel
def t85947 : CertTree := (.conflictDup 3 5 8 10)
theorem t85947_ok : checkTreeNode 12 85 11 [1,5,0,10,2,0,9,0,8,4,3] [] [] t85947 = true := by
  decide +kernel
def t85946 : CertTree := (.conflictDup 1 3 8 11)
theorem t85946_ok : checkTreeNode 12 85 11 [1,5,10,0,2,0,9,0,8,4,3] [] [] t85946 = true := by
  decide +kernel
def t85945 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85945_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,9,0,8,4,3] [10] [] t85945 = true := by
  decide +kernel
def t85944 : CertTree := (.branch false t123019 [(2,t123020),(3,t123021),(5,t123022)])
theorem t85944_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,10,8,9,4,3] [] [] t85944 = true := by
  dsimp only [t85944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123019_ok,t123020_ok,t123021_ok,t123022_ok]
  decide +kernel
def t85943 : CertTree := (.branch false t123015 [(2,t123016),(3,t123017),(6,t123018)])
theorem t85943_ok : checkTreeNode 12 85 11 [1,5,0,0,2,10,0,8,9,4,3] [] [] t85943 = true := by
  dsimp only [t85943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123015_ok,t123016_ok,t123017_ok,t123018_ok]
  decide +kernel
def t85942 : CertTree := (.branch false t123011 [(2,t123012),(5,t123013),(6,t123014)])
theorem t85942_ok : checkTreeNode 12 85 11 [1,5,0,10,2,0,0,8,9,4,3] [] [] t85942 = true := by
  dsimp only [t85942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123011_ok,t123012_ok,t123013_ok,t123014_ok]
  decide +kernel
def t85941 : CertTree := (.conflictDup 0 3 8 11)
theorem t85941_ok : checkTreeNode 12 85 11 [1,5,10,0,2,0,0,8,9,4,3] [] [] t85941 = true := by
  decide +kernel
def t85940 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t85940_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,0,8,9,4,3] [10] [] t85940 = true := by
  decide +kernel
def t85939 : CertTree := (.conflictDup 6 8 8 11)
theorem t85939_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,9,8,10,4,3] [] [] t85939 = true := by
  decide +kernel
def t85938 : CertTree := (.branch false t123007 [(2,t123008),(3,t123009),(8,t123010)])
theorem t85938_ok : checkTreeNode 12 85 11 [1,5,0,0,2,10,9,8,0,4,3] [] [] t85938 = true := by
  dsimp only [t85938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123007_ok,t123008_ok,t123009_ok,t123010_ok]
  decide +kernel
def t85937 : CertTree := (.branch false t123003 [(2,t123004),(5,t123005),(8,t123006)])
theorem t85937_ok : checkTreeNode 12 85 11 [1,5,0,10,2,0,9,8,0,4,3] [] [] t85937 = true := by
  dsimp only [t85937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123003_ok,t123004_ok,t123005_ok,t123006_ok]
  decide +kernel
def t85936 : CertTree := (.branch false t122999 [(3,t123000),(5,t123001),(8,t123002)])
theorem t85936_ok : checkTreeNode 12 85 11 [1,5,10,0,2,0,9,8,0,4,3] [] [] t85936 = true := by
  dsimp only [t85936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122999_ok,t123000_ok,t123001_ok,t123002_ok]
  decide +kernel
def t85935 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85935_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,9,8,0,4,3] [10] [] t85935 = true := by
  decide +kernel
def t85934 : CertTree := (.advance 4 6 t122998)
theorem t85934_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,0,8,10,4,3] [] [] t85934 = true := by
  dsimp only [t85934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122998_ok]
  decide +kernel
def t85933 : CertTree := (.advance 4 6 t122997)
theorem t85933_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,10,8,0,4,3] [] [] t85933 = true := by
  dsimp only [t85933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122997_ok]
  decide +kernel
def t85932 : CertTree := (.advance 4 6 t122996)
theorem t85932_ok : checkTreeNode 12 85 11 [1,5,0,10,2,9,0,8,0,4,3] [] [] t85932 = true := by
  dsimp only [t85932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122996_ok]
  decide +kernel
def t85931 : CertTree := (.advance 4 6 t122995)
theorem t85931_ok : checkTreeNode 12 85 11 [1,5,10,0,2,9,0,8,0,4,3] [] [] t85931 = true := by
  dsimp only [t85931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122995_ok]
  decide +kernel
def t85930 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85930_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,0,8,0,4,3] [10] [] t85930 = true := by
  decide +kernel
def t85929 : CertTree := (.advance 3 5 t122994)
theorem t85929_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,0,8,10,4,3] [] [] t85929 = true := by
  dsimp only [t85929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122994_ok]
  decide +kernel
def t85928 : CertTree := (.advance 3 5 t122993)
theorem t85928_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,10,8,0,4,3] [] [] t85928 = true := by
  dsimp only [t85928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122993_ok]
  decide +kernel
def t85927 : CertTree := (.advance 3 5 t122992)
theorem t85927_ok : checkTreeNode 12 85 11 [1,5,0,9,2,10,0,8,0,4,3] [] [] t85927 = true := by
  dsimp only [t85927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122992_ok]
  decide +kernel
def t85926 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t85926_ok : checkTreeNode 12 85 11 [1,5,10,9,2,0,0,8,0,4,3] [] [] t85926 = true := by
  decide +kernel
def t85925 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t85925_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,0,8,0,4,3] [10] [] t85925 = true := by
  decide +kernel
def t85924 : CertTree := (.conflictDup 1 3 8 10)
theorem t85924_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,0,8,10,4,3] [] [] t85924 = true := by
  decide +kernel
def t85923 : CertTree := (.branch false t122988 [(3,t122989),(5,t122990),(8,t122991)])
theorem t85923_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,10,8,0,4,3] [] [] t85923 = true := by
  dsimp only [t85923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122988_ok,t122989_ok,t122990_ok,t122991_ok]
  decide +kernel
def t85922 : CertTree := (.branch false t122984 [(3,t122985),(6,t122986),(8,t122987)])
theorem t85922_ok : checkTreeNode 12 85 11 [1,5,9,0,2,10,0,8,0,4,3] [] [] t85922 = true := by
  dsimp only [t85922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122984_ok,t122985_ok,t122986_ok,t122987_ok]
  decide +kernel
def t85921 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t85921_ok : checkTreeNode 12 85 11 [1,5,9,10,2,0,0,8,0,4,3] [] [] t85921 = true := by
  decide +kernel
def t85920 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85920_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,0,8,0,4,3] [10] [] t85920 = true := by
  decide +kernel
def t85919 : CertTree := (.branch false t122980 [(2,t122981),(3,t122982),(5,t122983)])
theorem t85919_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,8,10,9,4,3] [] [] t85919 = true := by
  dsimp only [t85919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122980_ok,t122981_ok,t122982_ok,t122983_ok]
  decide +kernel
def t85918 : CertTree := (.branch false t122976 [(2,t122977),(3,t122978),(7,t122979)])
theorem t85918_ok : checkTreeNode 12 85 11 [1,5,0,0,2,10,8,0,9,4,3] [] [] t85918 = true := by
  dsimp only [t85918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122976_ok,t122977_ok,t122978_ok,t122979_ok]
  decide +kernel
def t85917 : CertTree := (.branch false t122972 [(2,t122973),(5,t122974),(7,t122975)])
theorem t85917_ok : checkTreeNode 12 85 11 [1,5,0,10,2,0,8,0,9,4,3] [] [] t85917 = true := by
  dsimp only [t85917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122972_ok,t122973_ok,t122974_ok,t122975_ok]
  decide +kernel
def t85916 : CertTree := (.conflictDup 0 3 8 11)
theorem t85916_ok : checkTreeNode 12 85 11 [1,5,10,0,2,0,8,0,9,4,3] [] [] t85916 = true := by
  decide +kernel
def t85915 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85915_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,8,0,9,4,3] [10] [] t85915 = true := by
  decide +kernel
def t85914 : CertTree := (.conflictDup 6 8 8 11)
theorem t85914_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,8,9,10,4,3] [] [] t85914 = true := by
  decide +kernel
def t85913 : CertTree := (.branch false t122968 [(2,t122969),(3,t122970),(8,t122971)])
theorem t85913_ok : checkTreeNode 12 85 11 [1,5,0,0,2,10,8,9,0,4,3] [] [] t85913 = true := by
  dsimp only [t85913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122968_ok,t122969_ok,t122970_ok,t122971_ok]
  decide +kernel
def t85912 : CertTree := (.branch false t122964 [(2,t122965),(5,t122966),(8,t122967)])
theorem t85912_ok : checkTreeNode 12 85 11 [1,5,0,10,2,0,8,9,0,4,3] [] [] t85912 = true := by
  dsimp only [t85912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122964_ok,t122965_ok,t122966_ok,t122967_ok]
  decide +kernel
def t85911 : CertTree := (.branch false t122960 [(3,t122961),(5,t122962),(8,t122963)])
theorem t85911_ok : checkTreeNode 12 85 11 [1,5,10,0,2,0,8,9,0,4,3] [] [] t85911 = true := by
  dsimp only [t85911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122960_ok,t122961_ok,t122962_ok,t122963_ok]
  decide +kernel
def t85910 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85910_ok : checkTreeNode 12 85 11 [1,5,0,0,2,0,8,9,0,4,3] [10] [] t85910 = true := by
  decide +kernel
def t85909 : CertTree := (.conflictDup 5 7 8 11)
theorem t85909_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,8,0,10,4,3] [] [] t85909 = true := by
  decide +kernel
def t85908 : CertTree := (.advance 4 6 t122959)
theorem t85908_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,8,10,0,4,3] [] [] t85908 = true := by
  dsimp only [t85908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122959_ok]
  decide +kernel
def t85907 : CertTree := (.advance 4 6 t122958)
theorem t85907_ok : checkTreeNode 12 85 11 [1,5,0,10,2,9,8,0,0,4,3] [] [] t85907 = true := by
  dsimp only [t85907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122958_ok]
  decide +kernel
def t85906 : CertTree := (.advance 4 6 t122957)
theorem t85906_ok : checkTreeNode 12 85 11 [1,5,10,0,2,9,8,0,0,4,3] [] [] t85906 = true := by
  dsimp only [t85906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122957_ok]
  decide +kernel
def t85905 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t85905_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,8,0,0,4,3] [10] [] t85905 = true := by
  decide +kernel
def t85904 : CertTree := (.advance 3 5 t122956)
theorem t85904_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,8,0,10,4,3] [] [] t85904 = true := by
  dsimp only [t85904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122956_ok]
  decide +kernel
def t85903 : CertTree := (.advance 3 5 t122955)
theorem t85903_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,8,10,0,4,3] [] [] t85903 = true := by
  dsimp only [t85903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122955_ok]
  decide +kernel
def t85902 : CertTree := (.advance 3 5 t122954)
theorem t85902_ok : checkTreeNode 12 85 11 [1,5,0,9,2,10,8,0,0,4,3] [] [] t85902 = true := by
  dsimp only [t85902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122954_ok]
  decide +kernel
def t85901 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t85901_ok : checkTreeNode 12 85 11 [1,5,10,9,2,0,8,0,0,4,3] [] [] t85901 = true := by
  decide +kernel
def t85900 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t85900_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,8,0,0,4,3] [10] [] t85900 = true := by
  decide +kernel
def t85899 : CertTree := (.conflictDup 1 3 8 10)
theorem t85899_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,8,0,10,4,3] [] [] t85899 = true := by
  decide +kernel
def t85898 : CertTree := (.branch false t122950 [(3,t122951),(5,t122952),(8,t122953)])
theorem t85898_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,8,10,0,4,3] [] [] t85898 = true := by
  dsimp only [t85898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122950_ok,t122951_ok,t122952_ok,t122953_ok]
  decide +kernel
def t85897 : CertTree := (.branch false t122946 [(3,t122947),(7,t122948),(8,t122949)])
theorem t85897_ok : checkTreeNode 12 85 11 [1,5,9,0,2,10,8,0,0,4,3] [] [] t85897 = true := by
  dsimp only [t85897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122946_ok,t122947_ok,t122948_ok,t122949_ok]
  decide +kernel
def t85896 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t85896_ok : checkTreeNode 12 85 11 [1,5,9,10,2,0,8,0,0,4,3] [] [] t85896 = true := by
  decide +kernel
def t85895 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85895_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,8,0,0,4,3] [10] [] t85895 = true := by
  decide +kernel
def t50098 : CertTree := (.branch false t85950 [(2,t85951),(3,t85952),(5,t85953),(6,t85954)])
theorem t50098_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,0,9,8,4,3] [] [] t50098 = true := by
  dsimp only [t50098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85950_ok,t85951_ok,t85952_ok,t85953_ok,t85954_ok]
  decide +kernel
def t50097 : CertTree := (.branch false t85945 [(2,t85946),(3,t85947),(5,t85948),(7,t85949)])
theorem t50097_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,9,0,8,4,3] [] [] t50097 = true := by
  dsimp only [t50097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85945_ok,t85946_ok,t85947_ok,t85948_ok,t85949_ok]
  decide +kernel
def t50096 : CertTree := (.dual 2 [(1,p 0x111ce71618c6),(1,p 0x44739c18c6)] [])
theorem t50096_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,0,0,8,4,3] [] [] t50096 = true := by
  decide +kernel
def t50095 : CertTree := (.dual 9999 [(769,p 0x5d33c731431882c518828c2),(3077,p 0x44f34631418c6),(2308,p 0x2239ce),(769,p 0x39ce)] [])
theorem t50095_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,0,0,8,4,3] [] [] t50095 = true := by
  decide +kernel
def t50094 : CertTree := (.conflictDup 0 3 8 11)
theorem t50094_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,0,0,8,4,3] [] [] t50094 = true := by
  decide +kernel
def t50093 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t50093_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,0,0,8,4,3] [9] [] t50093 = true := by
  decide +kernel
def t50092 : CertTree := (.branch false t85940 [(2,t85941),(3,t85942),(5,t85943),(6,t85944)])
theorem t50092_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,0,8,9,4,3] [] [] t50092 = true := by
  dsimp only [t50092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85940_ok,t85941_ok,t85942_ok,t85943_ok,t85944_ok]
  decide +kernel
def t50091 : CertTree := (.branch false t85935 [(2,t85936),(3,t85937),(5,t85938),(8,t85939)])
theorem t50091_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,9,8,0,4,3] [] [] t50091 = true := by
  dsimp only [t50091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85935_ok,t85936_ok,t85937_ok,t85938_ok,t85939_ok]
  decide +kernel
def t50090 : CertTree := (.branch false t85930 [(2,t85931),(3,t85932),(6,t85933),(8,t85934)])
theorem t50090_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,0,8,0,4,3] [] [] t50090 = true := by
  dsimp only [t50090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85930_ok,t85931_ok,t85932_ok,t85933_ok,t85934_ok]
  decide +kernel
def t50089 : CertTree := (.branch false t85925 [(2,t85926),(5,t85927),(6,t85928),(8,t85929)])
theorem t50089_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,0,8,0,4,3] [] [] t50089 = true := by
  dsimp only [t50089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85925_ok,t85926_ok,t85927_ok,t85928_ok,t85929_ok]
  decide +kernel
def t50088 : CertTree := (.branch false t85920 [(3,t85921),(5,t85922),(6,t85923),(8,t85924)])
theorem t50088_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,0,8,0,4,3] [] [] t50088 = true := by
  dsimp only [t50088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85920_ok,t85921_ok,t85922_ok,t85923_ok,t85924_ok]
  decide +kernel
def t50087 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t50087_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,0,8,0,4,3] [9] [] t50087 = true := by
  decide +kernel
def t50086 : CertTree := (.branch false t85915 [(2,t85916),(3,t85917),(5,t85918),(7,t85919)])
theorem t50086_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,8,0,9,4,3] [] [] t50086 = true := by
  dsimp only [t50086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85915_ok,t85916_ok,t85917_ok,t85918_ok,t85919_ok]
  decide +kernel
def t50085 : CertTree := (.branch false t85910 [(2,t85911),(3,t85912),(5,t85913),(8,t85914)])
theorem t50085_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,8,9,0,4,3] [] [] t50085 = true := by
  dsimp only [t50085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85910_ok,t85911_ok,t85912_ok,t85913_ok,t85914_ok]
  decide +kernel
def t50084 : CertTree := (.branch false t85905 [(2,t85906),(3,t85907),(7,t85908),(8,t85909)])
theorem t50084_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,8,0,0,4,3] [] [] t50084 = true := by
  dsimp only [t50084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85905_ok,t85906_ok,t85907_ok,t85908_ok,t85909_ok]
  decide +kernel
def t50083 : CertTree := (.branch false t85900 [(2,t85901),(5,t85902),(7,t85903),(8,t85904)])
theorem t50083_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,8,0,0,4,3] [] [] t50083 = true := by
  dsimp only [t50083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85900_ok,t85901_ok,t85902_ok,t85903_ok,t85904_ok]
  decide +kernel
def t50082 : CertTree := (.branch false t85895 [(3,t85896),(5,t85897),(7,t85898),(8,t85899)])
theorem t50082_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,8,0,0,4,3] [] [] t50082 = true := by
  dsimp only [t50082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85895_ok,t85896_ok,t85897_ok,t85898_ok,t85899_ok]
  decide +kernel
def t50081 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t50081_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,8,0,0,4,3] [9] [] t50081 = true := by
  decide +kernel
def t26352 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26352_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,0,0,3,4] [8] [] t26352 = true := by
  decide +kernel
def t26002 : CertTree := (.branch false t50093 [(2,t50094),(3,t50095),(5,t50096),(6,t50097),(7,t50098)])
theorem t26002_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,0,8,4,3] [] [] t26002 = true := by
  dsimp only [t26002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50093_ok,t50094_ok,t50095_ok,t50096_ok,t50097_ok,t50098_ok]
  decide +kernel
def t26001 : CertTree := (.branch false t50087 [(2,t50088),(3,t50089),(5,t50090),(6,t50091),(8,t50092)])
theorem t26001_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,8,0,4,3] [] [] t26001 = true := by
  dsimp only [t26001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50087_ok,t50088_ok,t50089_ok,t50090_ok,t50091_ok,t50092_ok]
  decide +kernel
def t26000 : CertTree := (.branch false t50081 [(2,t50082),(3,t50083),(5,t50084),(7,t50085),(8,t50086)])
theorem t26000_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,8,0,0,4,3] [] [] t26000 = true := by
  dsimp only [t26000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50081_ok,t50082_ok,t50083_ok,t50084_ok,t50085_ok,t50086_ok]
  decide +kernel
end Pure12L85
