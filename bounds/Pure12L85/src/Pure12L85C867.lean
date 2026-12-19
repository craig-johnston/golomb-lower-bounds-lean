import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207002 : CertTree := (.conflictDup 5 7 8 11)
theorem t207002_ok : checkTreeNode 12 85 15 [1,9,0,6,7,11,8,4,14,3,2] [] [] t207002 = true := by
  decide +kernel
def t207001 : CertTree := (.conflictDup 1 3 5 8)
theorem t207001_ok : checkTreeNode 12 85 15 [1,9,14,6,7,11,8,4,0,3,2] [] [] t207001 = true := by
  decide +kernel
def t207000 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207000_ok : checkTreeNode 12 85 15 [1,9,0,6,7,11,8,4,0,3,2] [14] [] t207000 = true := by
  decide +kernel
def t206999 : CertTree := (.conflictDup 2 4 8 10)
theorem t206999_ok : checkTreeNode 12 85 15 [1,9,11,6,7,0,8,4,14,3,2] [] [] t206999 = true := by
  decide +kernel
def t206998 : CertTree := (.conflictDup 1 4 5 8)
theorem t206998_ok : checkTreeNode 12 85 15 [1,9,11,6,7,14,8,4,0,3,2] [] [] t206998 = true := by
  decide +kernel
def t206997 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206997_ok : checkTreeNode 12 85 15 [1,9,11,6,7,0,8,4,0,3,2] [14] [] t206997 = true := by
  decide +kernel
def t206996 : CertTree := (.conflictDup 1 3 8 10)
theorem t206996_ok : checkTreeNode 12 85 15 [1,10,7,6,9,0,8,4,14,3,2] [] [] t206996 = true := by
  decide +kernel
def t206995 : CertTree := (.conflictDup 2 5 5 7)
theorem t206995_ok : checkTreeNode 12 85 15 [1,10,7,6,9,14,8,4,0,3,2] [] [] t206995 = true := by
  decide +kernel
def t206994 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206994_ok : checkTreeNode 12 85 15 [1,10,7,6,9,0,8,4,0,3,2] [14] [] t206994 = true := by
  decide +kernel
def t198445 : CertTree := (.conflictDup 3 5 8 11)
theorem t198445_ok : checkTreeNode 12 85 14 [1,9,0,6,12,8,7,4,13,3,2] [] [] t198445 = true := by
  decide +kernel
def t198444 : CertTree := (.conflictDup 2 4 5 8)
theorem t198444_ok : checkTreeNode 12 85 14 [1,9,13,6,12,8,7,4,0,3,2] [] [] t198444 = true := by
  decide +kernel
def t198443 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198443_ok : checkTreeNode 12 85 14 [1,9,0,6,12,8,7,4,0,3,2] [13] [] t198443 = true := by
  decide +kernel
def t198442 : CertTree := (.conflictDup 2 4 8 11)
theorem t198442_ok : checkTreeNode 12 85 14 [1,9,12,6,0,8,7,4,13,3,2] [] [] t198442 = true := by
  decide +kernel
def t198441 : CertTree := (.conflictDup 3 5 5 8)
theorem t198441_ok : checkTreeNode 12 85 14 [1,9,12,6,13,8,7,4,0,3,2] [] [] t198441 = true := by
  decide +kernel
def t198440 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198440_ok : checkTreeNode 12 85 14 [1,9,12,6,0,8,7,4,0,3,2] [13] [] t198440 = true := by
  decide +kernel
def t198439 : CertTree := (.conflictDup 4 6 7 10)
theorem t198439_ok : checkTreeNode 12 85 14 [1,9,0,6,8,12,7,4,13,3,2] [] [] t198439 = true := by
  decide +kernel
def t198438 : CertTree := (.conflictDup 0 3 5 8)
theorem t198438_ok : checkTreeNode 12 85 14 [1,9,13,6,8,12,7,4,0,3,2] [] [] t198438 = true := by
  decide +kernel
def t198437 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198437_ok : checkTreeNode 12 85 14 [1,9,0,6,8,12,7,4,0,3,2] [13] [] t198437 = true := by
  decide +kernel
def t198436 : CertTree := (.conflictDup 2 4 8 11)
theorem t198436_ok : checkTreeNode 12 85 14 [1,9,12,6,8,0,7,4,13,3,2] [] [] t198436 = true := by
  decide +kernel
def t198435 : CertTree := (.conflictDup 0 4 4 7)
theorem t198435_ok : checkTreeNode 12 85 14 [1,9,12,6,8,13,7,4,0,3,2] [] [] t198435 = true := by
  decide +kernel
def t198434 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198434_ok : checkTreeNode 12 85 14 [1,9,12,6,8,0,7,4,0,3,2] [13] [] t198434 = true := by
  decide +kernel
def t198433 : CertTree := (.conflictDup 3 5 8 11)
theorem t198433_ok : checkTreeNode 12 85 14 [1,8,0,6,12,10,7,4,13,3,2] [] [] t198433 = true := by
  decide +kernel
def t198432 : CertTree := (.conflictDup 1 3 5 8)
theorem t198432_ok : checkTreeNode 12 85 14 [1,8,13,6,12,10,7,4,0,3,2] [] [] t198432 = true := by
  decide +kernel
def t198431 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198431_ok : checkTreeNode 12 85 14 [1,8,0,6,12,10,7,4,0,3,2] [13] [] t198431 = true := by
  decide +kernel
def t198430 : CertTree := (.conflictDup 3 5 8 10)
theorem t198430_ok : checkTreeNode 12 85 14 [1,8,0,6,10,12,7,4,13,3,2] [] [] t198430 = true := by
  decide +kernel
def t198429 : CertTree := (.conflictDup 2 4 5 7)
theorem t198429_ok : checkTreeNode 12 85 14 [1,8,13,6,10,12,7,4,0,3,2] [] [] t198429 = true := by
  decide +kernel
def t198428 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198428_ok : checkTreeNode 12 85 14 [1,8,0,6,10,12,7,4,0,3,2] [13] [] t198428 = true := by
  decide +kernel
def t198427 : CertTree := (.conflictDup 2 4 8 11)
theorem t198427_ok : checkTreeNode 12 85 14 [1,8,12,6,10,0,7,4,13,3,2] [] [] t198427 = true := by
  decide +kernel
def t198426 : CertTree := (.conflictDup 1 3 5 7)
theorem t198426_ok : checkTreeNode 12 85 14 [1,8,12,6,10,13,7,4,0,3,2] [] [] t198426 = true := by
  decide +kernel
def t198425 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198425_ok : checkTreeNode 12 85 14 [1,8,12,6,10,0,7,4,0,3,2] [13] [] t198425 = true := by
  decide +kernel
def t198424 : CertTree := (.conflictDup 4 6 8 11)
theorem t198424_ok : checkTreeNode 12 85 14 [1,9,0,6,11,7,8,4,13,3,2] [] [] t198424 = true := by
  decide +kernel
def t198423 : CertTree := (.conflictDup 2 4 5 8)
theorem t198423_ok : checkTreeNode 12 85 14 [1,9,13,6,11,7,8,4,0,3,2] [] [] t198423 = true := by
  decide +kernel
def t198422 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198422_ok : checkTreeNode 12 85 14 [1,9,0,6,11,7,8,4,0,3,2] [13] [] t198422 = true := by
  decide +kernel
def t198421 : CertTree := (.conflictDup 1 3 7 10)
theorem t198421_ok : checkTreeNode 12 85 14 [1,9,11,6,0,7,8,4,13,3,2] [] [] t198421 = true := by
  decide +kernel
def t198420 : CertTree := (.conflictDup 3 5 5 8)
theorem t198420_ok : checkTreeNode 12 85 14 [1,9,11,6,13,7,8,4,0,3,2] [] [] t198420 = true := by
  decide +kernel
def t198419 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198419_ok : checkTreeNode 12 85 14 [1,9,11,6,0,7,8,4,0,3,2] [13] [] t198419 = true := by
  decide +kernel
def t198418 : CertTree := (.branch false t207000 [(2,t207001),(8,t207002)])
theorem t198418_ok : checkTreeNode 12 85 14 [1,9,0,6,7,11,8,4,0,3,2] [] [] t198418 = true := by
  dsimp only [t198418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207000_ok,t207001_ok,t207002_ok]
  decide +kernel
def t198417 : CertTree := (.branch false t206997 [(5,t206998),(8,t206999)])
theorem t198417_ok : checkTreeNode 12 85 14 [1,9,11,6,7,0,8,4,0,3,2] [] [] t198417 = true := by
  dsimp only [t198417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206997_ok,t206998_ok,t206999_ok]
  decide +kernel
def t198416 : CertTree := (.branch false t206994 [(5,t206995),(8,t206996)])
theorem t198416_ok : checkTreeNode 12 85 14 [1,10,7,6,9,0,8,4,0,3,2] [] [] t198416 = true := by
  dsimp only [t198416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206994_ok,t206995_ok,t206996_ok]
  decide +kernel
def t179337 : CertTree := (.conflictDup 5 7 8 10)
theorem t179337_ok : checkTreeNode 12 85 13 [1,9,0,6,0,8,7,4,12,3,2] [] [] t179337 = true := by
  decide +kernel
def t179336 : CertTree := (.branch false t198443 [(2,t198444),(8,t198445)])
theorem t179336_ok : checkTreeNode 12 85 13 [1,9,0,6,12,8,7,4,0,3,2] [] [] t179336 = true := by
  dsimp only [t179336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198443_ok,t198444_ok,t198445_ok]
  decide +kernel
def t179335 : CertTree := (.branch false t198440 [(4,t198441),(8,t198442)])
theorem t179335_ok : checkTreeNode 12 85 13 [1,9,12,6,0,8,7,4,0,3,2] [] [] t179335 = true := by
  dsimp only [t179335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198440_ok,t198441_ok,t198442_ok]
  decide +kernel
def t179334 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t179334_ok : checkTreeNode 12 85 13 [1,9,0,6,0,8,7,4,0,3,2] [12] [] t179334 = true := by
  decide +kernel
def t179333 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t179333_ok : checkTreeNode 12 85 13 [1,9,0,6,8,0,7,4,12,3,2] [] [] t179333 = true := by
  decide +kernel
def t179332 : CertTree := (.branch false t198437 [(2,t198438),(8,t198439)])
theorem t179332_ok : checkTreeNode 12 85 13 [1,9,0,6,8,12,7,4,0,3,2] [] [] t179332 = true := by
  dsimp only [t179332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198437_ok,t198438_ok,t198439_ok]
  decide +kernel
def t179331 : CertTree := (.branch false t198434 [(5,t198435),(8,t198436)])
theorem t179331_ok : checkTreeNode 12 85 13 [1,9,12,6,8,0,7,4,0,3,2] [] [] t179331 = true := by
  dsimp only [t179331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198434_ok,t198435_ok,t198436_ok]
  decide +kernel
def t179330 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t179330_ok : checkTreeNode 12 85 13 [1,9,0,6,8,0,7,4,0,3,2] [12] [] t179330 = true := by
  decide +kernel
def t179329 : CertTree := (.conflictDup 1 3 8 11)
theorem t179329_ok : checkTreeNode 12 85 13 [1,9,8,6,0,0,7,4,12,3,2] [] [] t179329 = true := by
  decide +kernel
def t179328 : CertTree := (.conflictDup 1 4 5 8)
theorem t179328_ok : checkTreeNode 12 85 13 [1,9,8,6,0,12,7,4,0,3,2] [] [] t179328 = true := by
  decide +kernel
def t179327 : CertTree := (.conflictDup 0 3 3 5)
theorem t179327_ok : checkTreeNode 12 85 13 [1,9,8,6,12,0,7,4,0,3,2] [] [] t179327 = true := by
  decide +kernel
def t179326 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t179326_ok : checkTreeNode 12 85 13 [1,9,8,6,0,0,7,4,0,3,2] [12] [] t179326 = true := by
  decide +kernel
def t179325 : CertTree := (.conflictDup 5 7 8 11)
theorem t179325_ok : checkTreeNode 12 85 13 [1,8,0,6,0,10,7,4,12,3,2] [] [] t179325 = true := by
  decide +kernel
def t179324 : CertTree := (.branch false t198431 [(2,t198432),(8,t198433)])
theorem t179324_ok : checkTreeNode 12 85 13 [1,8,0,6,12,10,7,4,0,3,2] [] [] t179324 = true := by
  dsimp only [t179324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198431_ok,t198432_ok,t198433_ok]
  decide +kernel
def t179323 : CertTree := (.conflictDup 0 3 5 8)
theorem t179323_ok : checkTreeNode 12 85 13 [1,8,12,6,0,10,7,4,0,3,2] [] [] t179323 = true := by
  decide +kernel
def t179322 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t179322_ok : checkTreeNode 12 85 13 [1,8,0,6,0,10,7,4,0,3,2] [12] [] t179322 = true := by
  decide +kernel
def t179321 : CertTree := (.conflictDup 3 5 7 9)
theorem t179321_ok : checkTreeNode 12 85 13 [1,8,0,6,10,0,7,4,12,3,2] [] [] t179321 = true := by
  decide +kernel
def t179320 : CertTree := (.branch false t198428 [(2,t198429),(8,t198430)])
theorem t179320_ok : checkTreeNode 12 85 13 [1,8,0,6,10,12,7,4,0,3,2] [] [] t179320 = true := by
  dsimp only [t179320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198428_ok,t198429_ok,t198430_ok]
  decide +kernel
def t179319 : CertTree := (.branch false t198425 [(5,t198426),(8,t198427)])
theorem t179319_ok : checkTreeNode 12 85 13 [1,8,12,6,10,0,7,4,0,3,2] [] [] t179319 = true := by
  dsimp only [t179319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198425_ok,t198426_ok,t198427_ok]
  decide +kernel
def t179318 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t179318_ok : checkTreeNode 12 85 13 [1,8,0,6,10,0,7,4,0,3,2] [12] [] t179318 = true := by
  decide +kernel
def t179317 : CertTree := (.conflictDup 0 3 7 10)
theorem t179317_ok : checkTreeNode 12 85 13 [1,8,10,6,0,0,7,4,12,3,2] [] [] t179317 = true := by
  decide +kernel
def t179316 : CertTree := (.conflictDup 0 3 5 7)
theorem t179316_ok : checkTreeNode 12 85 13 [1,8,10,6,0,12,7,4,0,3,2] [] [] t179316 = true := by
  decide +kernel
def t179315 : CertTree := (.conflictDup 1 3 3 5)
theorem t179315_ok : checkTreeNode 12 85 13 [1,8,10,6,12,0,7,4,0,3,2] [] [] t179315 = true := by
  decide +kernel
def t179314 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t179314_ok : checkTreeNode 12 85 13 [1,8,10,6,0,0,7,4,0,3,2] [12] [] t179314 = true := by
  decide +kernel
def t179313 : CertTree := (.branch false t198422 [(2,t198423),(8,t198424)])
theorem t179313_ok : checkTreeNode 12 85 13 [1,9,0,6,11,7,8,4,0,3,2] [] [] t179313 = true := by
  dsimp only [t179313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198422_ok,t198423_ok,t198424_ok]
  decide +kernel
def t179312 : CertTree := (.branch false t198419 [(4,t198420),(8,t198421)])
theorem t179312_ok : checkTreeNode 12 85 13 [1,9,11,6,0,7,8,4,0,3,2] [] [] t179312 = true := by
  dsimp only [t179312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198419_ok,t198420_ok,t198421_ok]
  decide +kernel
def t179311 : CertTree := (.conflictDup 0 3 7 10)
theorem t179311_ok : checkTreeNode 12 85 13 [1,10,8,6,0,7,9,4,12,3,2] [] [] t179311 = true := by
  decide +kernel
def t179310 : CertTree := (.conflictDup 0 3 4 6)
theorem t179310_ok : checkTreeNode 12 85 13 [1,10,8,6,12,7,9,4,0,3,2] [] [] t179310 = true := by
  decide +kernel
def t179309 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t179309_ok : checkTreeNode 12 85 13 [1,10,8,6,0,7,9,4,0,3,2] [12] [] t179309 = true := by
  decide +kernel
def t179308 : CertTree := (.conflictDup 4 6 8 11)
theorem t179308_ok : checkTreeNode 12 85 13 [1,8,0,6,10,7,11,4,12,3,2] [] [] t179308 = true := by
  decide +kernel
def t179307 : CertTree := (.conflictDup 2 4 5 7)
theorem t179307_ok : checkTreeNode 12 85 13 [1,8,12,6,10,7,11,4,0,3,2] [] [] t179307 = true := by
  decide +kernel
def t179306 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179306_ok : checkTreeNode 12 85 13 [1,8,0,6,10,7,11,4,0,3,2] [12] [] t179306 = true := by
  decide +kernel
def t179305 : CertTree := (.advance 3 5 t198418)
theorem t179305_ok : checkTreeNode 12 85 13 [1,9,0,6,7,11,8,4,0,3,2] [] [] t179305 = true := by
  dsimp only [t179305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198418_ok]
  decide +kernel
def t179304 : CertTree := (.advance 3 5 t198417)
theorem t179304_ok : checkTreeNode 12 85 13 [1,9,11,6,7,0,8,4,0,3,2] [] [] t179304 = true := by
  dsimp only [t179304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198417_ok]
  decide +kernel
def t179303 : CertTree := (.conflictDup 1 3 8 11)
theorem t179303_ok : checkTreeNode 12 85 13 [1,9,8,6,7,0,11,4,12,3,2] [] [] t179303 = true := by
  decide +kernel
def t179302 : CertTree := (.conflictDup 1 4 5 7)
theorem t179302_ok : checkTreeNode 12 85 13 [1,9,8,6,7,12,11,4,0,3,2] [] [] t179302 = true := by
  decide +kernel
def t179301 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179301_ok : checkTreeNode 12 85 13 [1,9,8,6,7,0,11,4,0,3,2] [12] [] t179301 = true := by
  decide +kernel
def t179300 : CertTree := (.conflictDup 5 7 7 11)
theorem t179300_ok : checkTreeNode 12 85 13 [1,8,0,6,7,11,10,4,12,3,2] [] [] t179300 = true := by
  decide +kernel
def t179299 : CertTree := (.conflictDup 2 5 5 8)
theorem t179299_ok : checkTreeNode 12 85 13 [1,8,12,6,7,11,10,4,0,3,2] [] [] t179299 = true := by
  decide +kernel
def t179298 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179298_ok : checkTreeNode 12 85 13 [1,8,0,6,7,11,10,4,0,3,2] [12] [] t179298 = true := by
  decide +kernel
def t179297 : CertTree := (.conflictDup 2 4 8 11)
theorem t179297_ok : checkTreeNode 12 85 13 [1,8,11,6,7,0,10,4,12,3,2] [] [] t179297 = true := by
  decide +kernel
def t179296 : CertTree := (.conflictDup 0 4 5 8)
theorem t179296_ok : checkTreeNode 12 85 13 [1,8,11,6,7,12,10,4,0,3,2] [] [] t179296 = true := by
  decide +kernel
def t179295 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179295_ok : checkTreeNode 12 85 13 [1,8,11,6,7,0,10,4,0,3,2] [12] [] t179295 = true := by
  decide +kernel
def t179294 : CertTree := (.conflictDup 6 8 8 11)
theorem t179294_ok : checkTreeNode 12 85 13 [1,8,0,6,7,10,12,4,11,3,2] [] [] t179294 = true := by
  decide +kernel
def t179293 : CertTree := (.conflictDup 1 3 7 11)
theorem t179293_ok : checkTreeNode 12 85 13 [1,8,12,6,7,10,0,4,11,3,2] [] [] t179293 = true := by
  decide +kernel
def t179292 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179292_ok : checkTreeNode 12 85 13 [1,8,0,6,7,10,0,4,11,3,2] [12] [] t179292 = true := by
  decide +kernel
def t179291 : CertTree := (.conflictDup 4 6 8 11)
theorem t179291_ok : checkTreeNode 12 85 13 [1,8,0,6,7,10,11,4,12,3,2] [] [] t179291 = true := by
  decide +kernel
def t179290 : CertTree := (.conflictDup 2 5 5 8)
theorem t179290_ok : checkTreeNode 12 85 13 [1,8,12,6,7,10,11,4,0,3,2] [] [] t179290 = true := by
  decide +kernel
def t179289 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179289_ok : checkTreeNode 12 85 13 [1,8,0,6,7,10,11,4,0,3,2] [12] [] t179289 = true := by
  decide +kernel
def t179288 : CertTree := (.conflictDup 6 8 8 10)
theorem t179288_ok : checkTreeNode 12 85 13 [1,8,10,6,7,0,11,4,12,3,2] [] [] t179288 = true := by
  decide +kernel
def t179287 : CertTree := (.conflictDup 2 5 5 7)
theorem t179287_ok : checkTreeNode 12 85 13 [1,8,10,6,7,12,11,4,0,3,2] [] [] t179287 = true := by
  decide +kernel
def t179286 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179286_ok : checkTreeNode 12 85 13 [1,8,10,6,7,0,11,4,0,3,2] [12] [] t179286 = true := by
  decide +kernel
def t179285 : CertTree := (.advance 2 4 t198416)
theorem t179285_ok : checkTreeNode 12 85 13 [1,10,7,6,9,0,8,4,0,3,2] [] [] t179285 = true := by
  dsimp only [t179285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198416_ok]
  decide +kernel
def t179284 : CertTree := (.conflictDup 0 3 8 11)
theorem t179284_ok : checkTreeNode 12 85 13 [1,9,7,6,8,0,11,4,12,3,2] [] [] t179284 = true := by
  decide +kernel
def t179283 : CertTree := (.conflictDup 0 4 5 7)
theorem t179283_ok : checkTreeNode 12 85 13 [1,9,7,6,8,12,11,4,0,3,2] [] [] t179283 = true := by
  decide +kernel
def t179282 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179282_ok : checkTreeNode 12 85 13 [1,9,7,6,8,0,11,4,0,3,2] [12] [] t179282 = true := by
  decide +kernel
def t179281 : CertTree := (.conflictDup 3 5 8 11)
theorem t179281_ok : checkTreeNode 12 85 13 [1,8,7,6,11,0,10,4,12,3,2] [] [] t179281 = true := by
  decide +kernel
def t179280 : CertTree := (.conflictDup 0 4 5 7)
theorem t179280_ok : checkTreeNode 12 85 13 [1,8,7,6,11,12,10,4,0,3,2] [] [] t179280 = true := by
  decide +kernel
def t179279 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179279_ok : checkTreeNode 12 85 13 [1,8,7,6,11,0,10,4,0,3,2] [12] [] t179279 = true := by
  decide +kernel
def t146862 : CertTree := (.branch false t179334 [(2,t179335),(4,t179336),(8,t179337)])
theorem t146862_ok : checkTreeNode 12 85 12 [1,9,0,6,0,8,7,4,0,3,2] [] [] t146862 = true := by
  dsimp only [t146862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179334_ok,t179335_ok,t179336_ok,t179337_ok]
  decide +kernel
def t146861 : CertTree := (.branch false t179330 [(2,t179331),(5,t179332),(8,t179333)])
theorem t146861_ok : checkTreeNode 12 85 12 [1,9,0,6,8,0,7,4,0,3,2] [] [] t146861 = true := by
  dsimp only [t146861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179330_ok,t179331_ok,t179332_ok,t179333_ok]
  decide +kernel
def t146860 : CertTree := (.branch false t179326 [(4,t179327),(5,t179328),(8,t179329)])
theorem t146860_ok : checkTreeNode 12 85 12 [1,9,8,6,0,0,7,4,0,3,2] [] [] t146860 = true := by
  dsimp only [t146860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179326_ok,t179327_ok,t179328_ok,t179329_ok]
  decide +kernel
def t146859 : CertTree := (.branch false t179322 [(2,t179323),(4,t179324),(8,t179325)])
theorem t146859_ok : checkTreeNode 12 85 12 [1,8,0,6,0,10,7,4,0,3,2] [] [] t146859 = true := by
  dsimp only [t146859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179322_ok,t179323_ok,t179324_ok,t179325_ok]
  decide +kernel
def t146858 : CertTree := (.branch false t179318 [(2,t179319),(5,t179320),(8,t179321)])
theorem t146858_ok : checkTreeNode 12 85 12 [1,8,0,6,10,0,7,4,0,3,2] [] [] t146858 = true := by
  dsimp only [t146858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179318_ok,t179319_ok,t179320_ok,t179321_ok]
  decide +kernel
def t146857 : CertTree := (.branch false t179314 [(4,t179315),(5,t179316),(8,t179317)])
theorem t146857_ok : checkTreeNode 12 85 12 [1,8,10,6,0,0,7,4,0,3,2] [] [] t146857 = true := by
  dsimp only [t146857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179314_ok,t179315_ok,t179316_ok,t179317_ok]
  decide +kernel
def t146856 : CertTree := (.conflictDup 5 7 7 9)
theorem t146856_ok : checkTreeNode 12 85 12 [1,9,0,6,0,7,8,4,11,3,2] [] [] t146856 = true := by
  decide +kernel
def t146855 : CertTree := (.advance 6 8 t179313)
theorem t146855_ok : checkTreeNode 12 85 12 [1,9,0,6,11,7,8,4,0,3,2] [] [] t146855 = true := by
  dsimp only [t146855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179313_ok]
  decide +kernel
def t146854 : CertTree := (.advance 6 8 t179312)
theorem t146854_ok : checkTreeNode 12 85 12 [1,9,11,6,0,7,8,4,0,3,2] [] [] t146854 = true := by
  dsimp only [t146854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179312_ok]
  decide +kernel
def t146853 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146853_ok : checkTreeNode 12 85 12 [1,9,0,6,0,7,8,4,0,3,2] [11] [] t146853 = true := by
  decide +kernel
def t146852 : CertTree := (.conflictDup 3 5 8 10)
theorem t146852_ok : checkTreeNode 12 85 12 [1,9,0,6,8,7,0,4,11,3,2] [] [] t146852 = true := by
  decide +kernel
def t146851 : CertTree := (.conflictDup 4 6 6 8)
theorem t146851_ok : checkTreeNode 12 85 12 [1,9,0,6,8,7,11,4,0,3,2] [] [] t146851 = true := by
  decide +kernel
def t146850 : CertTree := (.conflictDup 0 3 3 6)
theorem t146850_ok : checkTreeNode 12 85 12 [1,9,11,6,8,7,0,4,0,3,2] [] [] t146850 = true := by
  decide +kernel
def t146849 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146849_ok : checkTreeNode 12 85 12 [1,9,0,6,8,7,0,4,0,3,2] [11] [] t146849 = true := by
  decide +kernel
def t146848 : CertTree := (.branch false t179309 [(4,t179310),(8,t179311)])
theorem t146848_ok : checkTreeNode 12 85 12 [1,10,8,6,0,7,9,4,0,3,2] [] [] t146848 = true := by
  dsimp only [t146848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179309_ok,t179310_ok,t179311_ok]
  decide +kernel
def t146847 : CertTree := (.conflictDup 2 4 8 10)
theorem t146847_ok : checkTreeNode 12 85 12 [1,9,8,6,0,7,0,4,11,3,2] [] [] t146847 = true := by
  decide +kernel
def t146846 : CertTree := (.conflictDup 0 3 5 7)
theorem t146846_ok : checkTreeNode 12 85 12 [1,9,8,6,0,7,11,4,0,3,2] [] [] t146846 = true := by
  decide +kernel
def t146845 : CertTree := (.conflictDup 0 3 4 6)
theorem t146845_ok : checkTreeNode 12 85 12 [1,9,8,6,11,7,0,4,0,3,2] [] [] t146845 = true := by
  decide +kernel
def t146844 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146844_ok : checkTreeNode 12 85 12 [1,9,8,6,0,7,0,4,0,3,2] [11] [] t146844 = true := by
  decide +kernel
def t146843 : CertTree := (.conflictDup 6 8 8 10)
theorem t146843_ok : checkTreeNode 12 85 12 [1,8,0,6,0,7,10,4,11,3,2] [] [] t146843 = true := by
  decide +kernel
def t146842 : CertTree := (.conflictDup 3 5 5 7)
theorem t146842_ok : checkTreeNode 12 85 12 [1,8,0,6,11,7,10,4,0,3,2] [] [] t146842 = true := by
  decide +kernel
def t146841 : CertTree := (.conflictDup 2 4 5 7)
theorem t146841_ok : checkTreeNode 12 85 12 [1,8,11,6,0,7,10,4,0,3,2] [] [] t146841 = true := by
  decide +kernel
def t146840 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146840_ok : checkTreeNode 12 85 12 [1,8,0,6,0,7,10,4,0,3,2] [11] [] t146840 = true := by
  decide +kernel
def t146839 : CertTree := (.conflictDup 3 5 8 11)
theorem t146839_ok : checkTreeNode 12 85 12 [1,8,0,6,10,7,0,4,11,3,2] [] [] t146839 = true := by
  decide +kernel
def t146838 : CertTree := (.branch false t179306 [(2,t179307),(8,t179308)])
theorem t146838_ok : checkTreeNode 12 85 12 [1,8,0,6,10,7,11,4,0,3,2] [] [] t146838 = true := by
  dsimp only [t146838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179306_ok,t179307_ok,t179308_ok]
  decide +kernel
def t146837 : CertTree := (.conflictDup 2 4 4 6)
theorem t146837_ok : checkTreeNode 12 85 12 [1,8,11,6,10,7,0,4,0,3,2] [] [] t146837 = true := by
  decide +kernel
def t146836 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146836_ok : checkTreeNode 12 85 12 [1,8,0,6,10,7,0,4,0,3,2] [11] [] t146836 = true := by
  decide +kernel
def t146835 : CertTree := (.conflictDup 2 4 8 11)
theorem t146835_ok : checkTreeNode 12 85 12 [1,8,10,6,0,7,0,4,11,3,2] [] [] t146835 = true := by
  decide +kernel
def t146834 : CertTree := (.conflictDup 1 3 5 7)
theorem t146834_ok : checkTreeNode 12 85 12 [1,8,10,6,0,7,11,4,0,3,2] [] [] t146834 = true := by
  decide +kernel
def t146833 : CertTree := (.conflictDup 1 3 4 6)
theorem t146833_ok : checkTreeNode 12 85 12 [1,8,10,6,11,7,0,4,0,3,2] [] [] t146833 = true := by
  decide +kernel
def t146832 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146832_ok : checkTreeNode 12 85 12 [1,8,10,6,0,7,0,4,0,3,2] [11] [] t146832 = true := by
  decide +kernel
def t146831 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t146831_ok : checkTreeNode 12 85 12 [1,9,0,6,7,0,8,4,11,3,2] [] [] t146831 = true := by
  decide +kernel
def t146830 : CertTree := (.advance 6 8 t179305)
theorem t146830_ok : checkTreeNode 12 85 12 [1,9,0,6,7,11,8,4,0,3,2] [] [] t146830 = true := by
  dsimp only [t146830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179305_ok]
  decide +kernel
def t146829 : CertTree := (.advance 6 8 t179304)
theorem t146829_ok : checkTreeNode 12 85 12 [1,9,11,6,7,0,8,4,0,3,2] [] [] t146829 = true := by
  dsimp only [t146829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179304_ok]
  decide +kernel
def t146828 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146828_ok : checkTreeNode 12 85 12 [1,9,0,6,7,0,8,4,0,3,2] [11] [] t146828 = true := by
  decide +kernel
def t146827 : CertTree := (.conflictDup 4 6 7 9)
theorem t146827_ok : checkTreeNode 12 85 12 [1,9,0,6,7,8,0,4,11,3,2] [] [] t146827 = true := by
  decide +kernel
def t146826 : CertTree := (.conflictDup 4 6 6 8)
theorem t146826_ok : checkTreeNode 12 85 12 [1,9,0,6,7,8,11,4,0,3,2] [] [] t146826 = true := by
  decide +kernel
def t146825 : CertTree := (.conflictDup 0 3 3 6)
theorem t146825_ok : checkTreeNode 12 85 12 [1,9,11,6,7,8,0,4,0,3,2] [] [] t146825 = true := by
  decide +kernel
def t146824 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146824_ok : checkTreeNode 12 85 12 [1,9,0,6,7,8,0,4,0,3,2] [11] [] t146824 = true := by
  decide +kernel
def t146823 : CertTree := (.conflictDup 2 4 8 10)
theorem t146823_ok : checkTreeNode 12 85 12 [1,9,8,6,7,0,0,4,11,3,2] [] [] t146823 = true := by
  decide +kernel
def t146822 : CertTree := (.branch false t179301 [(5,t179302),(8,t179303)])
theorem t146822_ok : checkTreeNode 12 85 12 [1,9,8,6,7,0,11,4,0,3,2] [] [] t146822 = true := by
  dsimp only [t146822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179301_ok,t179302_ok,t179303_ok]
  decide +kernel
def t146821 : CertTree := (.conflictDup 0 3 4 6)
theorem t146821_ok : checkTreeNode 12 85 12 [1,9,8,6,7,11,0,4,0,3,2] [] [] t146821 = true := by
  decide +kernel
def t146820 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146820_ok : checkTreeNode 12 85 12 [1,9,8,6,7,0,0,4,0,3,2] [11] [] t146820 = true := by
  decide +kernel
def t146819 : CertTree := (.conflictDup 6 8 8 10)
theorem t146819_ok : checkTreeNode 12 85 12 [1,8,0,6,7,0,10,4,11,3,2] [] [] t146819 = true := by
  decide +kernel
def t146818 : CertTree := (.branch false t179298 [(2,t179299),(8,t179300)])
theorem t146818_ok : checkTreeNode 12 85 12 [1,8,0,6,7,11,10,4,0,3,2] [] [] t146818 = true := by
  dsimp only [t146818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179298_ok,t179299_ok,t179300_ok]
  decide +kernel
def t146817 : CertTree := (.branch false t179295 [(5,t179296),(8,t179297)])
theorem t146817_ok : checkTreeNode 12 85 12 [1,8,11,6,7,0,10,4,0,3,2] [] [] t146817 = true := by
  dsimp only [t146817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179295_ok,t179296_ok,t179297_ok]
  decide +kernel
def t146816 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146816_ok : checkTreeNode 12 85 12 [1,8,0,6,7,0,10,4,0,3,2] [11] [] t146816 = true := by
  decide +kernel
def t146815 : CertTree := (.branch false t179292 [(2,t179293),(6,t179294)])
theorem t146815_ok : checkTreeNode 12 85 12 [1,8,0,6,7,10,0,4,11,3,2] [] [] t146815 = true := by
  dsimp only [t146815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179292_ok,t179293_ok,t179294_ok]
  decide +kernel
def t146814 : CertTree := (.branch false t179289 [(2,t179290),(8,t179291)])
theorem t146814_ok : checkTreeNode 12 85 12 [1,8,0,6,7,10,11,4,0,3,2] [] [] t146814 = true := by
  dsimp only [t146814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179289_ok,t179290_ok,t179291_ok]
  decide +kernel
def t146813 : CertTree := (.conflictDup 2 4 4 6)
theorem t146813_ok : checkTreeNode 12 85 12 [1,8,11,6,7,10,0,4,0,3,2] [] [] t146813 = true := by
  decide +kernel
def t146812 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146812_ok : checkTreeNode 12 85 12 [1,8,0,6,7,10,0,4,0,3,2] [11] [] t146812 = true := by
  decide +kernel
def t146811 : CertTree := (.conflictDup 2 4 8 11)
theorem t146811_ok : checkTreeNode 12 85 12 [1,8,10,6,7,0,0,4,11,3,2] [] [] t146811 = true := by
  decide +kernel
def t146810 : CertTree := (.branch false t179286 [(5,t179287),(8,t179288)])
theorem t146810_ok : checkTreeNode 12 85 12 [1,8,10,6,7,0,11,4,0,3,2] [] [] t146810 = true := by
  dsimp only [t146810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179286_ok,t179287_ok,t179288_ok]
  decide +kernel
def t146809 : CertTree := (.conflictDup 1 3 4 6)
theorem t146809_ok : checkTreeNode 12 85 12 [1,8,10,6,7,11,0,4,0,3,2] [] [] t146809 = true := by
  decide +kernel
def t146808 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146808_ok : checkTreeNode 12 85 12 [1,8,10,6,7,0,0,4,0,3,2] [11] [] t146808 = true := by
  decide +kernel
def t146807 : CertTree := (.advance 6 8 t179285)
theorem t146807_ok : checkTreeNode 12 85 12 [1,10,7,6,9,0,8,4,0,3,2] [] [] t146807 = true := by
  dsimp only [t146807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179285_ok]
  decide +kernel
def t146806 : CertTree := (.conflictDup 1 3 8 11)
theorem t146806_ok : checkTreeNode 12 85 12 [1,9,7,6,0,0,8,4,11,3,2] [] [] t146806 = true := by
  decide +kernel
def t146805 : CertTree := (.conflictDup 0 4 5 8)
theorem t146805_ok : checkTreeNode 12 85 12 [1,9,7,6,0,11,8,4,0,3,2] [] [] t146805 = true := by
  decide +kernel
def t146804 : CertTree := (.conflictDup 0 3 3 5)
theorem t146804_ok : checkTreeNode 12 85 12 [1,9,7,6,11,0,8,4,0,3,2] [] [] t146804 = true := by
  decide +kernel
def t146803 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146803_ok : checkTreeNode 12 85 12 [1,9,7,6,0,0,8,4,0,3,2] [11] [] t146803 = true := by
  decide +kernel
def t146802 : CertTree := (.conflictDup 1 3 8 11)
theorem t146802_ok : checkTreeNode 12 85 12 [1,9,7,6,0,8,0,4,11,3,2] [] [] t146802 = true := by
  decide +kernel
def t146801 : CertTree := (.conflictDup 0 4 5 8)
theorem t146801_ok : checkTreeNode 12 85 12 [1,9,7,6,0,8,11,4,0,3,2] [] [] t146801 = true := by
  decide +kernel
def t146800 : CertTree := (.conflictDup 0 3 3 5)
theorem t146800_ok : checkTreeNode 12 85 12 [1,9,7,6,11,8,0,4,0,3,2] [] [] t146800 = true := by
  decide +kernel
def t146799 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146799_ok : checkTreeNode 12 85 12 [1,9,7,6,0,8,0,4,0,3,2] [11] [] t146799 = true := by
  decide +kernel
def t146798 : CertTree := (.conflictDup 1 3 8 11)
theorem t146798_ok : checkTreeNode 12 85 12 [1,9,7,6,8,0,0,4,11,3,2] [] [] t146798 = true := by
  decide +kernel
def t146797 : CertTree := (.branch false t179282 [(5,t179283),(8,t179284)])
theorem t146797_ok : checkTreeNode 12 85 12 [1,9,7,6,8,0,11,4,0,3,2] [] [] t146797 = true := by
  dsimp only [t146797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179282_ok,t179283_ok,t179284_ok]
  decide +kernel
def t146796 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t146796_ok : checkTreeNode 12 85 12 [1,9,7,6,8,11,0,4,0,3,2] [] [] t146796 = true := by
  decide +kernel
def t146795 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146795_ok : checkTreeNode 12 85 12 [1,9,7,6,8,0,0,4,0,3,2] [11] [] t146795 = true := by
  decide +kernel
def t146794 : CertTree := (.conflictDup 0 3 8 11)
theorem t146794_ok : checkTreeNode 12 85 12 [1,8,7,6,0,0,10,4,11,3,2] [] [] t146794 = true := by
  decide +kernel
def t146793 : CertTree := (.conflictDup 1 4 5 7)
theorem t146793_ok : checkTreeNode 12 85 12 [1,8,7,6,0,11,10,4,0,3,2] [] [] t146793 = true := by
  decide +kernel
def t146792 : CertTree := (.branch false t179279 [(5,t179280),(8,t179281)])
theorem t146792_ok : checkTreeNode 12 85 12 [1,8,7,6,11,0,10,4,0,3,2] [] [] t146792 = true := by
  dsimp only [t146792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179279_ok,t179280_ok,t179281_ok]
  decide +kernel
def t146791 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146791_ok : checkTreeNode 12 85 12 [1,8,7,6,0,0,10,4,0,3,2] [11] [] t146791 = true := by
  decide +kernel
def t146790 : CertTree := (.conflictDup 0 3 8 11)
theorem t146790_ok : checkTreeNode 12 85 12 [1,8,7,6,0,10,0,4,11,3,2] [] [] t146790 = true := by
  decide +kernel
def t146789 : CertTree := (.conflictDup 1 3 6 8)
theorem t146789_ok : checkTreeNode 12 85 12 [1,8,7,6,0,10,11,4,0,3,2] [] [] t146789 = true := by
  decide +kernel
def t146788 : CertTree := (.conflictDup 1 4 4 6)
theorem t146788_ok : checkTreeNode 12 85 12 [1,8,7,6,11,10,0,4,0,3,2] [] [] t146788 = true := by
  decide +kernel
def t146787 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146787_ok : checkTreeNode 12 85 12 [1,8,7,6,0,10,0,4,0,3,2] [11] [] t146787 = true := by
  decide +kernel
def t106997 : CertTree := (.advance 6 8 t146862)
theorem t106997_ok : checkTreeNode 12 85 11 [1,9,0,6,0,8,7,4,0,3,2] [] [] t106997 = true := by
  dsimp only [t106997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146862_ok]
  decide +kernel
def t106996 : CertTree := (.advance 6 8 t146861)
theorem t106996_ok : checkTreeNode 12 85 11 [1,9,0,6,8,0,7,4,0,3,2] [] [] t106996 = true := by
  dsimp only [t106996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146861_ok]
  decide +kernel
def t106995 : CertTree := (.conflictDup 2 4 7 9)
theorem t106995_ok : checkTreeNode 12 85 11 [1,0,8,6,0,9,7,4,10,3,2] [] [] t106995 = true := by
  decide +kernel
def t106994 : CertTree := (.conflictDup 3 5 5 7)
theorem t106994_ok : checkTreeNode 12 85 11 [1,0,8,6,10,9,7,4,0,3,2] [] [] t106994 = true := by
  decide +kernel
def t106993 : CertTree := (.conflictDup 0 2 6 8)
theorem t106993_ok : checkTreeNode 12 85 11 [1,10,8,6,0,9,7,4,0,3,2] [] [] t106993 = true := by
  decide +kernel
def t106992 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106992_ok : checkTreeNode 12 85 11 [1,0,8,6,0,9,7,4,0,3,2] [10] [] t106992 = true := by
  decide +kernel
def t106991 : CertTree := (.advance 6 8 t146860)
theorem t106991_ok : checkTreeNode 12 85 11 [1,9,8,6,0,0,7,4,0,3,2] [] [] t106991 = true := by
  dsimp only [t106991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146860_ok]
  decide +kernel
def t106990 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106990_ok : checkTreeNode 12 85 11 [1,8,0,6,0,0,7,4,10,3,2] [] [] t106990 = true := by
  decide +kernel
def t106989 : CertTree := (.advance 6 8 t146859)
theorem t106989_ok : checkTreeNode 12 85 11 [1,8,0,6,0,10,7,4,0,3,2] [] [] t106989 = true := by
  dsimp only [t106989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146859_ok]
  decide +kernel
def t106988 : CertTree := (.advance 6 8 t146858)
theorem t106988_ok : checkTreeNode 12 85 11 [1,8,0,6,10,0,7,4,0,3,2] [] [] t106988 = true := by
  dsimp only [t106988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146858_ok]
  decide +kernel
def t106987 : CertTree := (.advance 6 8 t146857)
theorem t106987_ok : checkTreeNode 12 85 11 [1,8,10,6,0,0,7,4,0,3,2] [] [] t106987 = true := by
  dsimp only [t106987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146857_ok]
  decide +kernel
def t106986 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106986_ok : checkTreeNode 12 85 11 [1,8,0,6,0,0,7,4,0,3,2] [10] [] t106986 = true := by
  decide +kernel
def t106985 : CertTree := (.branch false t146853 [(2,t146854),(4,t146855),(8,t146856)])
theorem t106985_ok : checkTreeNode 12 85 11 [1,9,0,6,0,7,8,4,0,3,2] [] [] t106985 = true := by
  dsimp only [t106985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146853_ok,t146854_ok,t146855_ok,t146856_ok]
  decide +kernel
def t106984 : CertTree := (.branch false t146849 [(2,t146850),(6,t146851),(8,t146852)])
theorem t106984_ok : checkTreeNode 12 85 11 [1,9,0,6,8,7,0,4,0,3,2] [] [] t106984 = true := by
  dsimp only [t106984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146849_ok,t146850_ok,t146851_ok,t146852_ok]
  decide +kernel
def t106983 : CertTree := (.conflictDup 6 8 8 10)
theorem t106983_ok : checkTreeNode 12 85 11 [1,0,8,6,0,7,9,4,10,3,2] [] [] t106983 = true := by
  decide +kernel
def t106982 : CertTree := (.conflictDup 3 5 5 7)
theorem t106982_ok : checkTreeNode 12 85 11 [1,0,8,6,10,7,9,4,0,3,2] [] [] t106982 = true := by
  decide +kernel
def t106981 : CertTree := (.advance 0 2 t146848)
theorem t106981_ok : checkTreeNode 12 85 11 [1,10,8,6,0,7,9,4,0,3,2] [] [] t106981 = true := by
  dsimp only [t106981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146848_ok]
  decide +kernel
def t106980 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106980_ok : checkTreeNode 12 85 11 [1,0,8,6,0,7,9,4,0,3,2] [10] [] t106980 = true := by
  decide +kernel
def t106979 : CertTree := (.conflictDup 3 5 8 11)
theorem t106979_ok : checkTreeNode 12 85 11 [1,0,8,6,9,7,0,4,10,3,2] [] [] t106979 = true := by
  decide +kernel
def t106978 : CertTree := (.conflictDup 2 4 6 8)
theorem t106978_ok : checkTreeNode 12 85 11 [1,0,8,6,9,7,10,4,0,3,2] [] [] t106978 = true := by
  decide +kernel
def t106977 : CertTree := (.dual 10002 [(556,p 0x5cb4a0890730839439c8),(555,p 0x2e5a5044839841ca),(556,p 0x2e5a5044839839ca)] [])
theorem t106977_ok : checkTreeNode 12 85 11 [1,10,8,6,9,7,0,4,0,3,2] [] [] t106977 = true := by
  decide +kernel
def t106976 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t106976_ok : checkTreeNode 12 85 11 [1,0,8,6,9,7,0,4,0,3,2] [10] [] t106976 = true := by
  decide +kernel
def t106975 : CertTree := (.branch false t146844 [(4,t146845),(6,t146846),(8,t146847)])
theorem t106975_ok : checkTreeNode 12 85 11 [1,9,8,6,0,7,0,4,0,3,2] [] [] t106975 = true := by
  dsimp only [t106975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146844_ok,t146845_ok,t146846_ok,t146847_ok]
  decide +kernel
def t106974 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t106974_ok : checkTreeNode 12 85 11 [1,8,0,6,0,7,0,4,10,3,2] [] [] t106974 = true := by
  decide +kernel
def t106973 : CertTree := (.branch false t146840 [(2,t146841),(4,t146842),(8,t146843)])
theorem t106973_ok : checkTreeNode 12 85 11 [1,8,0,6,0,7,10,4,0,3,2] [] [] t106973 = true := by
  dsimp only [t106973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146840_ok,t146841_ok,t146842_ok,t146843_ok]
  decide +kernel
def t106972 : CertTree := (.branch false t146836 [(2,t146837),(6,t146838),(8,t146839)])
theorem t106972_ok : checkTreeNode 12 85 11 [1,8,0,6,10,7,0,4,0,3,2] [] [] t106972 = true := by
  dsimp only [t106972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146836_ok,t146837_ok,t146838_ok,t146839_ok]
  decide +kernel
def t106971 : CertTree := (.branch false t146832 [(4,t146833),(6,t146834),(8,t146835)])
theorem t106971_ok : checkTreeNode 12 85 11 [1,8,10,6,0,7,0,4,0,3,2] [] [] t106971 = true := by
  dsimp only [t106971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146832_ok,t146833_ok,t146834_ok,t146835_ok]
  decide +kernel
def t106970 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106970_ok : checkTreeNode 12 85 11 [1,8,0,6,0,7,0,4,0,3,2] [10] [] t106970 = true := by
  decide +kernel
def t106969 : CertTree := (.branch false t146828 [(2,t146829),(5,t146830),(8,t146831)])
theorem t106969_ok : checkTreeNode 12 85 11 [1,9,0,6,7,0,8,4,0,3,2] [] [] t106969 = true := by
  dsimp only [t106969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146828_ok,t146829_ok,t146830_ok,t146831_ok]
  decide +kernel
def t106968 : CertTree := (.branch false t146824 [(2,t146825),(6,t146826),(8,t146827)])
theorem t106968_ok : checkTreeNode 12 85 11 [1,9,0,6,7,8,0,4,0,3,2] [] [] t106968 = true := by
  dsimp only [t106968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146824_ok,t146825_ok,t146826_ok,t146827_ok]
  decide +kernel
def t106967 : CertTree := (.branch false t146820 [(5,t146821),(6,t146822),(8,t146823)])
theorem t106967_ok : checkTreeNode 12 85 11 [1,9,8,6,7,0,0,4,0,3,2] [] [] t106967 = true := by
  dsimp only [t106967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146820_ok,t146821_ok,t146822_ok,t146823_ok]
  decide +kernel
def t106966 : CertTree := (.conflictDup 3 5 8 10)
theorem t106966_ok : checkTreeNode 12 85 11 [1,8,0,6,7,0,0,4,10,3,2] [] [] t106966 = true := by
  decide +kernel
def t106965 : CertTree := (.branch false t146816 [(2,t146817),(5,t146818),(8,t146819)])
theorem t106965_ok : checkTreeNode 12 85 11 [1,8,0,6,7,0,10,4,0,3,2] [] [] t106965 = true := by
  dsimp only [t106965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146816_ok,t146817_ok,t146818_ok,t146819_ok]
  decide +kernel
def t106964 : CertTree := (.branch false t146812 [(2,t146813),(6,t146814),(8,t146815)])
theorem t106964_ok : checkTreeNode 12 85 11 [1,8,0,6,7,10,0,4,0,3,2] [] [] t106964 = true := by
  dsimp only [t106964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146812_ok,t146813_ok,t146814_ok,t146815_ok]
  decide +kernel
def t106963 : CertTree := (.branch false t146808 [(5,t146809),(6,t146810),(8,t146811)])
theorem t106963_ok : checkTreeNode 12 85 11 [1,8,10,6,7,0,0,4,0,3,2] [] [] t106963 = true := by
  dsimp only [t106963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146808_ok,t146809_ok,t146810_ok,t146811_ok]
  decide +kernel
def t106962 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t106962_ok : checkTreeNode 12 85 11 [1,8,0,6,7,0,0,4,0,3,2] [10] [] t106962 = true := by
  decide +kernel
def t106961 : CertTree := (.conflictDup 2 4 8 10)
theorem t106961_ok : checkTreeNode 12 85 11 [1,0,7,6,0,9,8,4,10,3,2] [] [] t106961 = true := by
  decide +kernel
def t106960 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882),(1,p 0xa1082)] [])
theorem t106960_ok : checkTreeNode 12 85 11 [1,0,7,6,10,9,8,4,0,3,2] [] [] t106960 = true := by
  decide +kernel
def t106959 : CertTree := (.conflictDup 1 3 5 7)
theorem t106959_ok : checkTreeNode 12 85 11 [1,10,7,6,0,9,8,4,0,3,2] [] [] t106959 = true := by
  decide +kernel
def t106958 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106958_ok : checkTreeNode 12 85 11 [1,0,7,6,0,9,8,4,0,3,2] [10] [] t106958 = true := by
  decide +kernel
def t106957 : CertTree := (.conflictDup 3 5 8 11)
theorem t106957_ok : checkTreeNode 12 85 11 [1,0,7,6,9,0,8,4,10,3,2] [] [] t106957 = true := by
  decide +kernel
def t106956 : CertTree := (.conflictDup 2 5 5 8)
theorem t106956_ok : checkTreeNode 12 85 11 [1,0,7,6,9,10,8,4,0,3,2] [] [] t106956 = true := by
  decide +kernel
def t106955 : CertTree := (.advance 0 2 t146807)
theorem t106955_ok : checkTreeNode 12 85 11 [1,10,7,6,9,0,8,4,0,3,2] [] [] t106955 = true := by
  dsimp only [t106955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146807_ok]
  decide +kernel
def t106954 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106954_ok : checkTreeNode 12 85 11 [1,0,7,6,9,0,8,4,0,3,2] [10] [] t106954 = true := by
  decide +kernel
def t106953 : CertTree := (.branch false t146803 [(4,t146804),(5,t146805),(8,t146806)])
theorem t106953_ok : checkTreeNode 12 85 11 [1,9,7,6,0,0,8,4,0,3,2] [] [] t106953 = true := by
  dsimp only [t106953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146803_ok,t146804_ok,t146805_ok,t146806_ok]
  decide +kernel
def t106952 : CertTree := (.conflictDup 3 5 8 11)
theorem t106952_ok : checkTreeNode 12 85 11 [1,0,7,6,9,8,0,4,10,3,2] [] [] t106952 = true := by
  decide +kernel
def t106951 : CertTree := (.conflictDup 2 5 5 8)
theorem t106951_ok : checkTreeNode 12 85 11 [1,0,7,6,9,8,10,4,0,3,2] [] [] t106951 = true := by
  decide +kernel
def t106950 : CertTree := (.conflictDup 1 3 4 6)
theorem t106950_ok : checkTreeNode 12 85 11 [1,10,7,6,9,8,0,4,0,3,2] [] [] t106950 = true := by
  decide +kernel
def t106949 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t106949_ok : checkTreeNode 12 85 11 [1,0,7,6,9,8,0,4,0,3,2] [10] [] t106949 = true := by
  decide +kernel
def t106948 : CertTree := (.branch false t146799 [(4,t146800),(6,t146801),(8,t146802)])
theorem t106948_ok : checkTreeNode 12 85 11 [1,9,7,6,0,8,0,4,0,3,2] [] [] t106948 = true := by
  dsimp only [t106948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146799_ok,t146800_ok,t146801_ok,t146802_ok]
  decide +kernel
def t106947 : CertTree := (.branch false t146795 [(5,t146796),(6,t146797),(8,t146798)])
theorem t106947_ok : checkTreeNode 12 85 11 [1,9,7,6,8,0,0,4,0,3,2] [] [] t106947 = true := by
  dsimp only [t106947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146795_ok,t146796_ok,t146797_ok,t146798_ok]
  decide +kernel
def t106946 : CertTree := (.conflictDup 1 3 8 11)
theorem t106946_ok : checkTreeNode 12 85 11 [1,8,7,6,0,0,0,4,10,3,2] [] [] t106946 = true := by
  decide +kernel
def t106945 : CertTree := (.branch false t146791 [(4,t146792),(5,t146793),(8,t146794)])
theorem t106945_ok : checkTreeNode 12 85 11 [1,8,7,6,0,0,10,4,0,3,2] [] [] t106945 = true := by
  dsimp only [t106945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146791_ok,t146792_ok,t146793_ok,t146794_ok]
  decide +kernel
def t106944 : CertTree := (.branch false t146787 [(4,t146788),(6,t146789),(8,t146790)])
theorem t106944_ok : checkTreeNode 12 85 11 [1,8,7,6,0,10,0,4,0,3,2] [] [] t106944 = true := by
  dsimp only [t106944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146787_ok,t146788_ok,t146789_ok,t146790_ok]
  decide +kernel
def t106943 : CertTree := (.conflictDup 0 3 3 5)
theorem t106943_ok : checkTreeNode 12 85 11 [1,8,7,6,10,0,0,4,0,3,2] [] [] t106943 = true := by
  decide +kernel
def t106942 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t106942_ok : checkTreeNode 12 85 11 [1,8,7,6,0,0,0,4,0,3,2] [10] [] t106942 = true := by
  decide +kernel
def t68896 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t68896_ok : checkTreeNode 12 85 10 [1,0,0,6,0,8,7,4,9,3,2] [] [] t68896 = true := by
  decide +kernel
def t68895 : CertTree := (.conflictDup 3 5 5 7)
theorem t68895_ok : checkTreeNode 12 85 10 [1,0,0,6,9,8,7,4,0,3,2] [] [] t68895 = true := by
  decide +kernel
def t68894 : CertTree := (.conflictDup 2 4 5 7)
theorem t68894_ok : checkTreeNode 12 85 10 [1,0,9,6,0,8,7,4,0,3,2] [] [] t68894 = true := by
  decide +kernel
def t68893 : CertTree := (.advance 0 2 t106997)
theorem t68893_ok : checkTreeNode 12 85 10 [1,9,0,6,0,8,7,4,0,3,2] [] [] t68893 = true := by
  dsimp only [t68893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106997_ok]
  decide +kernel
def t68892 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t68892_ok : checkTreeNode 12 85 10 [1,0,0,6,0,8,7,4,0,3,2] [9] [] t68892 = true := by
  decide +kernel
def t68891 : CertTree := (.conflictDup 3 5 8 11)
theorem t68891_ok : checkTreeNode 12 85 10 [1,0,0,6,8,0,7,4,9,3,2] [] [] t68891 = true := by
  decide +kernel
def t68890 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t68890_ok : checkTreeNode 12 85 10 [1,0,0,6,8,9,7,4,0,3,2] [] [] t68890 = true := by
  decide +kernel
def t68889 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t68889_ok : checkTreeNode 12 85 10 [1,0,9,6,8,0,7,4,0,3,2] [] [] t68889 = true := by
  decide +kernel
def t68888 : CertTree := (.advance 0 2 t106996)
theorem t68888_ok : checkTreeNode 12 85 10 [1,9,0,6,8,0,7,4,0,3,2] [] [] t68888 = true := by
  dsimp only [t68888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106996_ok]
  decide +kernel
def t68887 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68887_ok : checkTreeNode 12 85 10 [1,0,0,6,8,0,7,4,0,3,2] [9] [] t68887 = true := by
  decide +kernel
def t68886 : CertTree := (.conflictDup 2 4 8 11)
theorem t68886_ok : checkTreeNode 12 85 10 [1,0,8,6,0,0,7,4,9,3,2] [] [] t68886 = true := by
  decide +kernel
def t68885 : CertTree := (.branch false t106992 [(1,t106993),(4,t106994),(8,t106995)])
theorem t68885_ok : checkTreeNode 12 85 10 [1,0,8,6,0,9,7,4,0,3,2] [] [] t68885 = true := by
  dsimp only [t68885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106992_ok,t106993_ok,t106994_ok,t106995_ok]
  decide +kernel
def t68884 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t68884_ok : checkTreeNode 12 85 10 [1,0,8,6,9,0,7,4,0,3,2] [] [] t68884 = true := by
  decide +kernel
def t68883 : CertTree := (.advance 0 2 t106991)
theorem t68883_ok : checkTreeNode 12 85 10 [1,9,8,6,0,0,7,4,0,3,2] [] [] t68883 = true := by
  dsimp only [t68883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106991_ok]
  decide +kernel
def t68882 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68882_ok : checkTreeNode 12 85 10 [1,0,8,6,0,0,7,4,0,3,2] [9] [] t68882 = true := by
  decide +kernel
def t68881 : CertTree := (.branch false t106986 [(2,t106987),(4,t106988),(5,t106989),(8,t106990)])
theorem t68881_ok : checkTreeNode 12 85 10 [1,8,0,6,0,0,7,4,0,3,2] [] [] t68881 = true := by
  dsimp only [t68881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106986_ok,t106987_ok,t106988_ok,t106989_ok,t106990_ok]
  decide +kernel
def t68880 : CertTree := (.conflictDup 6 8 8 10)
theorem t68880_ok : checkTreeNode 12 85 10 [1,0,0,6,0,7,8,4,9,3,2] [] [] t68880 = true := by
  decide +kernel
def t68879 : CertTree := (.conflictDup 3 5 5 7)
theorem t68879_ok : checkTreeNode 12 85 10 [1,0,0,6,9,7,8,4,0,3,2] [] [] t68879 = true := by
  decide +kernel
def t68878 : CertTree := (.conflictDup 2 4 5 7)
theorem t68878_ok : checkTreeNode 12 85 10 [1,0,9,6,0,7,8,4,0,3,2] [] [] t68878 = true := by
  decide +kernel
def t68877 : CertTree := (.advance 0 2 t106985)
theorem t68877_ok : checkTreeNode 12 85 10 [1,9,0,6,0,7,8,4,0,3,2] [] [] t68877 = true := by
  dsimp only [t68877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106985_ok]
  decide +kernel
def t68876 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t68876_ok : checkTreeNode 12 85 10 [1,0,0,6,0,7,8,4,0,3,2] [9] [] t68876 = true := by
  decide +kernel
def t68875 : CertTree := (.conflictDup 3 5 8 11)
theorem t68875_ok : checkTreeNode 12 85 10 [1,0,0,6,8,7,0,4,9,3,2] [] [] t68875 = true := by
  decide +kernel
def t68874 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t68874_ok : checkTreeNode 12 85 10 [1,0,0,6,8,7,9,4,0,3,2] [] [] t68874 = true := by
  decide +kernel
def t68873 : CertTree := (.conflictDup 2 4 4 6)
theorem t68873_ok : checkTreeNode 12 85 10 [1,0,9,6,8,7,0,4,0,3,2] [] [] t68873 = true := by
  decide +kernel
def t68872 : CertTree := (.advance 0 2 t106984)
theorem t68872_ok : checkTreeNode 12 85 10 [1,9,0,6,8,7,0,4,0,3,2] [] [] t68872 = true := by
  dsimp only [t68872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106984_ok]
  decide +kernel
def t68871 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t68871_ok : checkTreeNode 12 85 10 [1,0,0,6,8,7,0,4,0,3,2] [9] [] t68871 = true := by
  decide +kernel
def t68870 : CertTree := (.conflictDup 2 4 8 11)
theorem t68870_ok : checkTreeNode 12 85 10 [1,0,8,6,0,7,0,4,9,3,2] [] [] t68870 = true := by
  decide +kernel
def t68869 : CertTree := (.branch false t106980 [(1,t106981),(4,t106982),(8,t106983)])
theorem t68869_ok : checkTreeNode 12 85 10 [1,0,8,6,0,7,9,4,0,3,2] [] [] t68869 = true := by
  dsimp only [t68869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106980_ok,t106981_ok,t106982_ok,t106983_ok]
  decide +kernel
def t68868 : CertTree := (.branch false t106976 [(1,t106977),(6,t106978),(8,t106979)])
theorem t68868_ok : checkTreeNode 12 85 10 [1,0,8,6,9,7,0,4,0,3,2] [] [] t68868 = true := by
  dsimp only [t68868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106976_ok,t106977_ok,t106978_ok,t106979_ok]
  decide +kernel
def t68867 : CertTree := (.advance 0 2 t106975)
theorem t68867_ok : checkTreeNode 12 85 10 [1,9,8,6,0,7,0,4,0,3,2] [] [] t68867 = true := by
  dsimp only [t68867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106975_ok]
  decide +kernel
def t68866 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68866_ok : checkTreeNode 12 85 10 [1,0,8,6,0,7,0,4,0,3,2] [9] [] t68866 = true := by
  decide +kernel
def t68865 : CertTree := (.branch false t106970 [(2,t106971),(4,t106972),(6,t106973),(8,t106974)])
theorem t68865_ok : checkTreeNode 12 85 10 [1,8,0,6,0,7,0,4,0,3,2] [] [] t68865 = true := by
  dsimp only [t68865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106970_ok,t106971_ok,t106972_ok,t106973_ok,t106974_ok]
  decide +kernel
def t68864 : CertTree := (.conflictDup 6 8 8 10)
theorem t68864_ok : checkTreeNode 12 85 10 [1,0,0,6,7,0,8,4,9,3,2] [] [] t68864 = true := by
  decide +kernel
def t68863 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t68863_ok : checkTreeNode 12 85 10 [1,0,0,6,7,9,8,4,0,3,2] [] [] t68863 = true := by
  decide +kernel
def t68862 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t68862_ok : checkTreeNode 12 85 10 [1,0,9,6,7,0,8,4,0,3,2] [] [] t68862 = true := by
  decide +kernel
def t68861 : CertTree := (.advance 0 2 t106969)
theorem t68861_ok : checkTreeNode 12 85 10 [1,9,0,6,7,0,8,4,0,3,2] [] [] t68861 = true := by
  dsimp only [t68861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106969_ok]
  decide +kernel
def t68860 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68860_ok : checkTreeNode 12 85 10 [1,0,0,6,7,0,8,4,0,3,2] [9] [] t68860 = true := by
  decide +kernel
def t68859 : CertTree := (.conflictDup 3 5 7 9)
theorem t68859_ok : checkTreeNode 12 85 10 [1,0,0,6,7,8,0,4,9,3,2] [] [] t68859 = true := by
  decide +kernel
def t68858 : CertTree := (.conflictDup 3 5 6 8)
theorem t68858_ok : checkTreeNode 12 85 10 [1,0,0,6,7,8,9,4,0,3,2] [] [] t68858 = true := by
  decide +kernel
def t68857 : CertTree := (.conflictDup 2 4 4 6)
theorem t68857_ok : checkTreeNode 12 85 10 [1,0,9,6,7,8,0,4,0,3,2] [] [] t68857 = true := by
  decide +kernel
def t68856 : CertTree := (.advance 0 2 t106968)
theorem t68856_ok : checkTreeNode 12 85 10 [1,9,0,6,7,8,0,4,0,3,2] [] [] t68856 = true := by
  dsimp only [t68856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106968_ok]
  decide +kernel
def t68855 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t68855_ok : checkTreeNode 12 85 10 [1,0,0,6,7,8,0,4,0,3,2] [9] [] t68855 = true := by
  decide +kernel
def t68854 : CertTree := (.conflictDup 2 4 8 11)
theorem t68854_ok : checkTreeNode 12 85 10 [1,0,8,6,7,0,0,4,9,3,2] [] [] t68854 = true := by
  decide +kernel
def t68853 : CertTree := (.conflictDup 3 5 6 8)
theorem t68853_ok : checkTreeNode 12 85 10 [1,0,8,6,7,0,9,4,0,3,2] [] [] t68853 = true := by
  decide +kernel
def t68852 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t68852_ok : checkTreeNode 12 85 10 [1,0,8,6,7,9,0,4,0,3,2] [] [] t68852 = true := by
  decide +kernel
def t68851 : CertTree := (.advance 0 2 t106967)
theorem t68851_ok : checkTreeNode 12 85 10 [1,9,8,6,7,0,0,4,0,3,2] [] [] t68851 = true := by
  dsimp only [t68851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106967_ok]
  decide +kernel
def t68850 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t68850_ok : checkTreeNode 12 85 10 [1,0,8,6,7,0,0,4,0,3,2] [9] [] t68850 = true := by
  decide +kernel
def t68849 : CertTree := (.branch false t106962 [(2,t106963),(5,t106964),(6,t106965),(8,t106966)])
theorem t68849_ok : checkTreeNode 12 85 10 [1,8,0,6,7,0,0,4,0,3,2] [] [] t68849 = true := by
  dsimp only [t68849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106962_ok,t106963_ok,t106964_ok,t106965_ok,t106966_ok]
  decide +kernel
def t68848 : CertTree := (.conflictDup 6 8 8 10)
theorem t68848_ok : checkTreeNode 12 85 10 [1,0,7,6,0,0,8,4,9,3,2] [] [] t68848 = true := by
  decide +kernel
def t68847 : CertTree := (.branch false t106958 [(1,t106959),(4,t106960),(8,t106961)])
theorem t68847_ok : checkTreeNode 12 85 10 [1,0,7,6,0,9,8,4,0,3,2] [] [] t68847 = true := by
  dsimp only [t68847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106958_ok,t106959_ok,t106960_ok,t106961_ok]
  decide +kernel
def t68846 : CertTree := (.branch false t106954 [(1,t106955),(5,t106956),(8,t106957)])
theorem t68846_ok : checkTreeNode 12 85 10 [1,0,7,6,9,0,8,4,0,3,2] [] [] t68846 = true := by
  dsimp only [t68846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106954_ok,t106955_ok,t106956_ok,t106957_ok]
  decide +kernel
def t68845 : CertTree := (.advance 0 2 t106953)
theorem t68845_ok : checkTreeNode 12 85 10 [1,9,7,6,0,0,8,4,0,3,2] [] [] t68845 = true := by
  dsimp only [t68845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106953_ok]
  decide +kernel
def t68844 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68844_ok : checkTreeNode 12 85 10 [1,0,7,6,0,0,8,4,0,3,2] [9] [] t68844 = true := by
  decide +kernel
def t68843 : CertTree := (.conflictDup 2 4 7 9)
theorem t68843_ok : checkTreeNode 12 85 10 [1,0,7,6,0,8,0,4,9,3,2] [] [] t68843 = true := by
  decide +kernel
def t68842 : CertTree := (.conflictDup 2 4 6 8)
theorem t68842_ok : checkTreeNode 12 85 10 [1,0,7,6,0,8,9,4,0,3,2] [] [] t68842 = true := by
  decide +kernel
def t68841 : CertTree := (.branch false t106949 [(1,t106950),(6,t106951),(8,t106952)])
theorem t68841_ok : checkTreeNode 12 85 10 [1,0,7,6,9,8,0,4,0,3,2] [] [] t68841 = true := by
  dsimp only [t68841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106949_ok,t106950_ok,t106951_ok,t106952_ok]
  decide +kernel
def t68840 : CertTree := (.advance 0 2 t106948)
theorem t68840_ok : checkTreeNode 12 85 10 [1,9,7,6,0,8,0,4,0,3,2] [] [] t68840 = true := by
  dsimp only [t68840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106948_ok]
  decide +kernel
def t68839 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68839_ok : checkTreeNode 12 85 10 [1,0,7,6,0,8,0,4,0,3,2] [9] [] t68839 = true := by
  decide +kernel
def t68838 : CertTree := (.conflictDup 3 5 8 11)
theorem t68838_ok : checkTreeNode 12 85 10 [1,0,7,6,8,0,0,4,9,3,2] [] [] t68838 = true := by
  decide +kernel
def t68837 : CertTree := (.conflictDup 2 4 6 8)
theorem t68837_ok : checkTreeNode 12 85 10 [1,0,7,6,8,0,9,4,0,3,2] [] [] t68837 = true := by
  decide +kernel
def t68836 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t68836_ok : checkTreeNode 12 85 10 [1,0,7,6,8,9,0,4,0,3,2] [] [] t68836 = true := by
  decide +kernel
def t68835 : CertTree := (.advance 0 2 t106947)
theorem t68835_ok : checkTreeNode 12 85 10 [1,9,7,6,8,0,0,4,0,3,2] [] [] t68835 = true := by
  dsimp only [t68835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106947_ok]
  decide +kernel
def t68834 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t68834_ok : checkTreeNode 12 85 10 [1,0,7,6,8,0,0,4,0,3,2] [9] [] t68834 = true := by
  decide +kernel
def t68833 : CertTree := (.branch false t106942 [(4,t106943),(5,t106944),(6,t106945),(8,t106946)])
theorem t68833_ok : checkTreeNode 12 85 10 [1,8,7,6,0,0,0,4,0,3,2] [] [] t68833 = true := by
  dsimp only [t68833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106942_ok,t106943_ok,t106944_ok,t106945_ok,t106946_ok]
  decide +kernel
def t36906 : CertTree := (.conflictDup 6 8 8 10)
theorem t36906_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,7,4,8,3,2] [] [] t36906 = true := by
  decide +kernel
def t36905 : CertTree := (.branch false t68892 [(1,t68893),(2,t68894),(4,t68895),(8,t68896)])
theorem t36905_ok : checkTreeNode 12 85 9 [1,0,0,6,0,8,7,4,0,3,2] [] [] t36905 = true := by
  dsimp only [t36905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68892_ok,t68893_ok,t68894_ok,t68895_ok,t68896_ok]
  decide +kernel
def t36904 : CertTree := (.branch false t68887 [(1,t68888),(2,t68889),(5,t68890),(8,t68891)])
theorem t36904_ok : checkTreeNode 12 85 9 [1,0,0,6,8,0,7,4,0,3,2] [] [] t36904 = true := by
  dsimp only [t36904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68887_ok,t68888_ok,t68889_ok,t68890_ok,t68891_ok]
  decide +kernel
def t36903 : CertTree := (.branch false t68882 [(1,t68883),(4,t68884),(5,t68885),(8,t68886)])
theorem t36903_ok : checkTreeNode 12 85 9 [1,0,8,6,0,0,7,4,0,3,2] [] [] t36903 = true := by
  dsimp only [t36903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68882_ok,t68883_ok,t68884_ok,t68885_ok,t68886_ok]
  decide +kernel
def t36902 : CertTree := (.advance 0 2 t68881)
theorem t36902_ok : checkTreeNode 12 85 9 [1,8,0,6,0,0,7,4,0,3,2] [] [] t36902 = true := by
  dsimp only [t36902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68881_ok]
  decide +kernel
def t36901 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36901_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,7,4,0,3,2] [8] [] t36901 = true := by
  decide +kernel
def t36900 : CertTree := (.dual 8 [(1,p 0x2641cc34629048e1882),(1,p 0x2239cc34629048e1882)] [])
theorem t36900_ok : checkTreeNode 12 85 9 [1,0,0,6,0,7,0,4,8,3,2] [] [] t36900 = true := by
  decide +kernel
def t36899 : CertTree := (.branch false t68876 [(1,t68877),(2,t68878),(4,t68879),(8,t68880)])
theorem t36899_ok : checkTreeNode 12 85 9 [1,0,0,6,0,7,8,4,0,3,2] [] [] t36899 = true := by
  dsimp only [t36899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68876_ok,t68877_ok,t68878_ok,t68879_ok,t68880_ok]
  decide +kernel
def t36898 : CertTree := (.branch false t68871 [(1,t68872),(2,t68873),(6,t68874),(8,t68875)])
theorem t36898_ok : checkTreeNode 12 85 9 [1,0,0,6,8,7,0,4,0,3,2] [] [] t36898 = true := by
  dsimp only [t36898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68871_ok,t68872_ok,t68873_ok,t68874_ok,t68875_ok]
  decide +kernel
def t36897 : CertTree := (.branch false t68866 [(1,t68867),(4,t68868),(6,t68869),(8,t68870)])
theorem t36897_ok : checkTreeNode 12 85 9 [1,0,8,6,0,7,0,4,0,3,2] [] [] t36897 = true := by
  dsimp only [t36897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68866_ok,t68867_ok,t68868_ok,t68869_ok,t68870_ok]
  decide +kernel
def t36896 : CertTree := (.advance 0 2 t68865)
theorem t36896_ok : checkTreeNode 12 85 9 [1,8,0,6,0,7,0,4,0,3,2] [] [] t36896 = true := by
  dsimp only [t36896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68865_ok]
  decide +kernel
def t36895 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36895_ok : checkTreeNode 12 85 9 [1,0,0,6,0,7,0,4,0,3,2] [8] [] t36895 = true := by
  decide +kernel
def t36894 : CertTree := (.conflictDup 3 5 8 11)
theorem t36894_ok : checkTreeNode 12 85 9 [1,0,0,6,7,0,0,4,8,3,2] [] [] t36894 = true := by
  decide +kernel
def t36893 : CertTree := (.branch false t68860 [(1,t68861),(2,t68862),(5,t68863),(8,t68864)])
theorem t36893_ok : checkTreeNode 12 85 9 [1,0,0,6,7,0,8,4,0,3,2] [] [] t36893 = true := by
  dsimp only [t36893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68860_ok,t68861_ok,t68862_ok,t68863_ok,t68864_ok]
  decide +kernel
def t36892 : CertTree := (.branch false t68855 [(1,t68856),(2,t68857),(6,t68858),(8,t68859)])
theorem t36892_ok : checkTreeNode 12 85 9 [1,0,0,6,7,8,0,4,0,3,2] [] [] t36892 = true := by
  dsimp only [t36892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68855_ok,t68856_ok,t68857_ok,t68858_ok,t68859_ok]
  decide +kernel
def t36891 : CertTree := (.branch false t68850 [(1,t68851),(5,t68852),(6,t68853),(8,t68854)])
theorem t36891_ok : checkTreeNode 12 85 9 [1,0,8,6,7,0,0,4,0,3,2] [] [] t36891 = true := by
  dsimp only [t36891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68850_ok,t68851_ok,t68852_ok,t68853_ok,t68854_ok]
  decide +kernel
def t36890 : CertTree := (.advance 0 2 t68849)
theorem t36890_ok : checkTreeNode 12 85 9 [1,8,0,6,7,0,0,4,0,3,2] [] [] t36890 = true := by
  dsimp only [t36890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68849_ok]
  decide +kernel
def t36889 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t36889_ok : checkTreeNode 12 85 9 [1,0,0,6,7,0,0,4,0,3,2] [8] [] t36889 = true := by
  decide +kernel
def t36888 : CertTree := (.conflictDup 2 4 8 11)
theorem t36888_ok : checkTreeNode 12 85 9 [1,0,7,6,0,0,0,4,8,3,2] [] [] t36888 = true := by
  decide +kernel
def t36887 : CertTree := (.branch false t68844 [(1,t68845),(4,t68846),(5,t68847),(8,t68848)])
theorem t36887_ok : checkTreeNode 12 85 9 [1,0,7,6,0,0,8,4,0,3,2] [] [] t36887 = true := by
  dsimp only [t36887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68844_ok,t68845_ok,t68846_ok,t68847_ok,t68848_ok]
  decide +kernel
def t36886 : CertTree := (.branch false t68839 [(1,t68840),(4,t68841),(6,t68842),(8,t68843)])
theorem t36886_ok : checkTreeNode 12 85 9 [1,0,7,6,0,8,0,4,0,3,2] [] [] t36886 = true := by
  dsimp only [t36886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68839_ok,t68840_ok,t68841_ok,t68842_ok,t68843_ok]
  decide +kernel
def t36885 : CertTree := (.branch false t68834 [(1,t68835),(5,t68836),(6,t68837),(8,t68838)])
theorem t36885_ok : checkTreeNode 12 85 9 [1,0,7,6,8,0,0,4,0,3,2] [] [] t36885 = true := by
  dsimp only [t36885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68834_ok,t68835_ok,t68836_ok,t68837_ok,t68838_ok]
  decide +kernel
def t36884 : CertTree := (.advance 0 2 t68833)
theorem t36884_ok : checkTreeNode 12 85 9 [1,8,7,6,0,0,0,4,0,3,2] [] [] t36884 = true := by
  dsimp only [t36884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68833_ok]
  decide +kernel
def t36883 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t36883_ok : checkTreeNode 12 85 9 [1,0,7,6,0,0,0,4,0,3,2] [8] [] t36883 = true := by
  decide +kernel
def t18595 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t18595_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,0,4,0,3,2] [7] [] t18595 = true := by
  decide +kernel
def t18594 : CertTree := (.dual 25 [(1,p 0x5d13c62905922082),(1,p 0x4d13c62905922082),(1,p 0x4d13462905922082),(2,p 0x44f34629048a1082)] [])
theorem t18594_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,0,4,7,3,2] [] [] t18594 = true := by
  decide +kernel
def t18593 : CertTree := (.branch false t36901 [(1,t36902),(2,t36903),(4,t36904),(5,t36905),(8,t36906)])
theorem t18593_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,7,4,0,3,2] [] [] t18593 = true := by
  dsimp only [t18593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36901_ok,t36902_ok,t36903_ok,t36904_ok,t36905_ok,t36906_ok]
  decide +kernel
def t18592 : CertTree := (.branch false t36895 [(1,t36896),(2,t36897),(4,t36898),(6,t36899),(8,t36900)])
theorem t18592_ok : checkTreeNode 12 85 8 [1,0,0,6,0,7,0,4,0,3,2] [] [] t18592 = true := by
  dsimp only [t18592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36895_ok,t36896_ok,t36897_ok,t36898_ok,t36899_ok,t36900_ok]
  decide +kernel
def t18591 : CertTree := (.branch false t36889 [(1,t36890),(2,t36891),(5,t36892),(6,t36893),(8,t36894)])
theorem t18591_ok : checkTreeNode 12 85 8 [1,0,0,6,7,0,0,4,0,3,2] [] [] t18591 = true := by
  dsimp only [t18591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36889_ok,t36890_ok,t36891_ok,t36892_ok,t36893_ok,t36894_ok]
  decide +kernel
def t18590 : CertTree := (.branch false t36883 [(1,t36884),(4,t36885),(5,t36886),(6,t36887),(8,t36888)])
theorem t18590_ok : checkTreeNode 12 85 8 [1,0,7,6,0,0,0,4,0,3,2] [] [] t18590 = true := by
  dsimp only [t18590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36883_ok,t36884_ok,t36885_ok,t36886_ok,t36887_ok,t36888_ok]
  decide +kernel
end Pure12L85
