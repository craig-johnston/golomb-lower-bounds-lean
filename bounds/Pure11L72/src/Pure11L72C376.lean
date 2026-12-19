import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207596 : CertTree := (.conflictDup 0 5 7 10)
theorem t207596_ok : checkTreeNode 11 72 14 [1,2,13,4,5,7,10,11,8,6] [] [] t207596 = true := by
  decide +kernel
def t207595 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207595_ok : checkTreeNode 11 72 14 [1,2,0,4,5,7,10,11,8,6] [13] [] t207595 = true := by
  decide +kernel
def t183222 : CertTree := (.conflictDup 1 5 7 10)
theorem t183222_ok : checkTreeNode 11 72 13 [1,2,12,4,5,11,8,10,7,6] [] [] t183222 = true := by
  decide +kernel
def t183221 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183221_ok : checkTreeNode 11 72 13 [1,2,0,4,5,11,8,10,7,6] [12] [] t183221 = true := by
  decide +kernel
def t183220 : CertTree := (.conflictDup 2 4 8 10)
theorem t183220_ok : checkTreeNode 11 72 13 [1,2,12,4,5,8,7,11,10,6] [] [] t183220 = true := by
  decide +kernel
def t183219 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183219_ok : checkTreeNode 11 72 13 [1,2,0,4,5,8,7,11,10,6] [12] [] t183219 = true := by
  decide +kernel
def t183218 : CertTree := (.branch false t207595 [(2,t207596)])
theorem t183218_ok : checkTreeNode 11 72 13 [1,2,0,4,5,7,10,11,8,6] [] [] t183218 = true := by
  dsimp only [t183218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207595_ok,t207596_ok]
  decide +kernel
def t150379 : CertTree := (.conflictDup 5 7 7 10)
theorem t150379_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,10,8,7,6] [] [] t150379 = true := by
  decide +kernel
def t150378 : CertTree := (.conflictDup 1 3 8 10)
theorem t150378_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,10,8,7,6] [] [] t150378 = true := by
  decide +kernel
def t150377 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150377_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,10,8,7,6] [11] [] t150377 = true := by
  decide +kernel
def t150376 : CertTree := (.branch false t183221 [(2,t183222)])
theorem t150376_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,8,10,7,6] [] [] t150376 = true := by
  dsimp only [t150376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183221_ok,t183222_ok]
  decide +kernel
def t150375 : CertTree := (.conflictDup 1 3 8 10)
theorem t150375_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,8,10,7,6] [] [] t150375 = true := by
  decide +kernel
def t150374 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150374_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,8,10,7,6] [11] [] t150374 = true := by
  decide +kernel
def t150373 : CertTree := (.conflictDup 5 7 7 9)
theorem t150373_ok : checkTreeNode 11 72 12 [1,2,0,4,5,10,8,11,7,6] [] [] t150373 = true := by
  decide +kernel
def t150372 : CertTree := (.conflictDup 1 3 8 10)
theorem t150372_ok : checkTreeNode 11 72 12 [1,2,11,4,5,10,8,0,7,6] [] [] t150372 = true := by
  decide +kernel
def t150371 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150371_ok : checkTreeNode 11 72 12 [1,2,0,4,5,10,8,0,7,6] [11] [] t150371 = true := by
  decide +kernel
def t150370 : CertTree := (.conflictDup 5 7 7 10)
theorem t150370_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,10,7,8,6] [] [] t150370 = true := by
  decide +kernel
def t150369 : CertTree := (.conflictDup 0 3 8 10)
theorem t150369_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,10,7,8,6] [] [] t150369 = true := by
  decide +kernel
def t150368 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150368_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,10,7,8,6] [11] [] t150368 = true := by
  decide +kernel
def t150367 : CertTree := (.conflictDup 4 6 8 10)
theorem t150367_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,8,7,10,6] [] [] t150367 = true := by
  decide +kernel
def t150366 : CertTree := (.conflictDup 0 5 7 10)
theorem t150366_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,8,7,10,6] [] [] t150366 = true := by
  decide +kernel
def t150365 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150365_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,8,7,10,6] [11] [] t150365 = true := by
  decide +kernel
def t150364 : CertTree := (.conflictDup 5 7 7 9)
theorem t150364_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,7,10,8,6] [] [] t150364 = true := by
  decide +kernel
def t150363 : CertTree := (.conflictDup 0 3 8 10)
theorem t150363_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,7,10,8,6] [] [] t150363 = true := by
  decide +kernel
def t150362 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150362_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,7,10,8,6] [11] [] t150362 = true := by
  decide +kernel
def t150361 : CertTree := (.conflictDup 3 6 7 9)
theorem t150361_ok : checkTreeNode 11 72 12 [1,2,0,4,5,10,7,11,8,6] [] [] t150361 = true := by
  decide +kernel
def t150360 : CertTree := (.conflictDup 0 3 8 10)
theorem t150360_ok : checkTreeNode 11 72 12 [1,2,11,4,5,10,7,0,8,6] [] [] t150360 = true := by
  decide +kernel
def t150359 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150359_ok : checkTreeNode 11 72 12 [1,2,0,4,5,10,7,0,8,6] [11] [] t150359 = true := by
  decide +kernel
def t150358 : CertTree := (.conflictDup 4 6 8 10)
theorem t150358_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,7,8,10,6] [] [] t150358 = true := by
  decide +kernel
def t150357 : CertTree := (.conflictDup 0 4 7 9)
theorem t150357_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,7,8,10,6] [] [] t150357 = true := by
  decide +kernel
def t150356 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150356_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,7,8,10,6] [11] [] t150356 = true := by
  decide +kernel
def t150355 : CertTree := (.branch false t183219 [(2,t183220)])
theorem t150355_ok : checkTreeNode 11 72 12 [1,2,0,4,5,8,7,11,10,6] [] [] t150355 = true := by
  dsimp only [t150355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183219_ok,t183220_ok]
  decide +kernel
def t150354 : CertTree := (.conflictDup 2 4 5 7)
theorem t150354_ok : checkTreeNode 11 72 12 [1,2,11,4,5,8,7,0,10,6] [] [] t150354 = true := by
  decide +kernel
def t150353 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150353_ok : checkTreeNode 11 72 12 [1,2,0,4,5,8,7,0,10,6] [11] [] t150353 = true := by
  decide +kernel
def t150352 : CertTree := (.conflictDup 5 7 7 9)
theorem t150352_ok : checkTreeNode 11 72 12 [1,2,0,4,5,7,11,10,8,6] [] [] t150352 = true := by
  decide +kernel
def t150351 : CertTree := (.conflictDup 0 3 8 10)
theorem t150351_ok : checkTreeNode 11 72 12 [1,2,11,4,5,7,0,10,8,6] [] [] t150351 = true := by
  decide +kernel
def t150350 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150350_ok : checkTreeNode 11 72 12 [1,2,0,4,5,7,0,10,8,6] [11] [] t150350 = true := by
  decide +kernel
def t150349 : CertTree := (.advance 4 6 t183218)
theorem t150349_ok : checkTreeNode 11 72 12 [1,2,0,4,5,7,10,11,8,6] [] [] t150349 = true := by
  dsimp only [t150349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183218_ok]
  decide +kernel
def t150348 : CertTree := (.conflictDup 0 3 8 10)
theorem t150348_ok : checkTreeNode 11 72 12 [1,2,11,4,5,7,10,0,8,6] [] [] t150348 = true := by
  decide +kernel
def t150347 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150347_ok : checkTreeNode 11 72 12 [1,2,0,4,5,7,10,0,8,6] [11] [] t150347 = true := by
  decide +kernel
def t150346 : CertTree := (.conflictDup 5 7 7 10)
theorem t150346_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,10,8,6,7] [] [] t150346 = true := by
  decide +kernel
def t150345 : CertTree := (.conflictDup 1 3 8 10)
theorem t150345_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,10,8,6,7] [] [] t150345 = true := by
  decide +kernel
def t150344 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150344_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,10,8,6,7] [11] [] t150344 = true := by
  decide +kernel
def t150343 : CertTree := (.conflictDup 5 7 7 10)
theorem t150343_ok : checkTreeNode 11 72 12 [1,2,0,4,5,10,11,8,6,7] [] [] t150343 = true := by
  decide +kernel
def t150342 : CertTree := (.conflictDup 1 3 8 10)
theorem t150342_ok : checkTreeNode 11 72 12 [1,2,11,4,5,10,0,8,6,7] [] [] t150342 = true := by
  decide +kernel
def t150341 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150341_ok : checkTreeNode 11 72 12 [1,2,0,4,5,10,0,8,6,7] [11] [] t150341 = true := by
  decide +kernel
def t150340 : CertTree := (.conflictDup 4 6 7 9)
theorem t150340_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,8,10,6,7] [] [] t150340 = true := by
  decide +kernel
def t150339 : CertTree := (.conflictDup 1 3 8 10)
theorem t150339_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,8,10,6,7] [] [] t150339 = true := by
  decide +kernel
def t150338 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150338_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,8,10,6,7] [11] [] t150338 = true := by
  decide +kernel
def t150337 : CertTree := (.conflictDup 3 6 6 8)
theorem t150337_ok : checkTreeNode 11 72 12 [1,2,0,4,5,10,8,11,6,7] [] [] t150337 = true := by
  decide +kernel
def t150336 : CertTree := (.conflictDup 1 3 8 10)
theorem t150336_ok : checkTreeNode 11 72 12 [1,2,11,4,5,10,8,0,6,7] [] [] t150336 = true := by
  decide +kernel
def t150335 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150335_ok : checkTreeNode 11 72 12 [1,2,0,4,5,10,8,0,6,7] [11] [] t150335 = true := by
  decide +kernel
def t150334 : CertTree := (.conflictDup 5 7 7 10)
theorem t150334_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,10,7,6,8] [] [] t150334 = true := by
  decide +kernel
def t150333 : CertTree := (.conflictDup 0 3 8 10)
theorem t150333_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,10,7,6,8] [] [] t150333 = true := by
  decide +kernel
def t150332 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150332_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,10,7,6,8] [11] [] t150332 = true := by
  decide +kernel
def t150331 : CertTree := (.conflictDup 5 7 7 10)
theorem t150331_ok : checkTreeNode 11 72 12 [1,2,0,4,5,10,11,7,6,8] [] [] t150331 = true := by
  decide +kernel
def t150330 : CertTree := (.conflictDup 0 3 8 10)
theorem t150330_ok : checkTreeNode 11 72 12 [1,2,11,4,5,10,0,7,6,8] [] [] t150330 = true := by
  decide +kernel
def t150329 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150329_ok : checkTreeNode 11 72 12 [1,2,0,4,5,10,0,7,6,8] [11] [] t150329 = true := by
  decide +kernel
def t150328 : CertTree := (.conflictDup 4 6 7 9)
theorem t150328_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,7,10,6,8] [] [] t150328 = true := by
  decide +kernel
def t150327 : CertTree := (.conflictDup 0 3 8 10)
theorem t150327_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,7,10,6,8] [] [] t150327 = true := by
  decide +kernel
def t150326 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150326_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,7,10,6,8] [11] [] t150326 = true := by
  decide +kernel
def t150325 : CertTree := (.conflictDup 5 7 7 9)
theorem t150325_ok : checkTreeNode 11 72 12 [1,2,0,4,5,10,7,11,6,8] [] [] t150325 = true := by
  decide +kernel
def t150324 : CertTree := (.conflictDup 0 3 8 10)
theorem t150324_ok : checkTreeNode 11 72 12 [1,2,11,4,5,10,7,0,6,8] [] [] t150324 = true := by
  decide +kernel
def t150323 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150323_ok : checkTreeNode 11 72 12 [1,2,0,4,5,10,7,0,6,8] [11] [] t150323 = true := by
  decide +kernel
def t150322 : CertTree := (.conflictDup 5 7 7 9)
theorem t150322_ok : checkTreeNode 11 72 12 [1,2,0,4,5,7,10,11,6,8] [] [] t150322 = true := by
  decide +kernel
def t150321 : CertTree := (.conflictDup 0 3 8 10)
theorem t150321_ok : checkTreeNode 11 72 12 [1,2,11,4,5,7,10,0,6,8] [] [] t150321 = true := by
  decide +kernel
def t150320 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150320_ok : checkTreeNode 11 72 12 [1,2,0,4,5,7,10,0,6,8] [11] [] t150320 = true := by
  decide +kernel
def t150319 : CertTree := (.conflictDup 5 7 7 10)
theorem t150319_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,10,6,8,7] [] [] t150319 = true := by
  decide +kernel
def t150318 : CertTree := (.conflictDup 2 4 8 10)
theorem t150318_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,10,6,8,7] [] [] t150318 = true := by
  decide +kernel
def t150317 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150317_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,10,6,8,7] [11] [] t150317 = true := by
  decide +kernel
def t150316 : CertTree := (.conflictDup 5 7 7 10)
theorem t150316_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,10,6,7,8] [] [] t150316 = true := by
  decide +kernel
def t150315 : CertTree := (.conflictDup 2 4 8 10)
theorem t150315_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,10,6,7,8] [] [] t150315 = true := by
  decide +kernel
def t150314 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150314_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,10,6,7,8] [11] [] t150314 = true := by
  decide +kernel
def t150313 : CertTree := (.conflictDup 4 6 6 8)
theorem t150313_ok : checkTreeNode 11 72 12 [1,2,0,4,5,11,6,10,8,7] [] [] t150313 = true := by
  decide +kernel
def t150312 : CertTree := (.conflictDup 2 4 8 10)
theorem t150312_ok : checkTreeNode 11 72 12 [1,2,11,4,5,0,6,10,8,7] [] [] t150312 = true := by
  decide +kernel
def t150311 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150311_ok : checkTreeNode 11 72 12 [1,2,0,4,5,0,6,10,8,7] [11] [] t150311 = true := by
  decide +kernel
def t111213 : CertTree := (.branch false t150377 [(2,t150378),(5,t150379)])
theorem t111213_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,10,8,7,6] [] [] t111213 = true := by
  dsimp only [t111213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150377_ok,t150378_ok,t150379_ok]
  decide +kernel
def t111212 : CertTree := (.conflictDup 4 6 7 9)
theorem t111212_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,0,8,7,6] [] [] t111212 = true := by
  decide +kernel
def t111211 : CertTree := (.conflictDup 0 3 8 10)
theorem t111211_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,0,8,7,6] [] [] t111211 = true := by
  decide +kernel
def t111210 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111210_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,0,8,7,6] [10] [] t111210 = true := by
  decide +kernel
def t111209 : CertTree := (.branch false t150374 [(2,t150375),(5,t150376)])
theorem t111209_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,8,10,7,6] [] [] t111209 = true := by
  dsimp only [t111209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150374_ok,t150375_ok,t150376_ok]
  decide +kernel
def t111208 : CertTree := (.branch false t150371 [(2,t150372),(7,t150373)])
theorem t111208_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,8,0,7,6] [] [] t111208 = true := by
  dsimp only [t111208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150371_ok,t150372_ok,t150373_ok]
  decide +kernel
def t111207 : CertTree := (.conflictDup 0 3 8 10)
theorem t111207_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,8,0,7,6] [] [] t111207 = true := by
  decide +kernel
def t111206 : CertTree := (.dual 9999 [(139,p 0x2a520e54a31451883c618828c2),(833,p 0x2a520e448314398834518828c2)] [])
theorem t111206_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,8,0,7,6] [10] [] t111206 = true := by
  decide +kernel
def t111205 : CertTree := (.branch false t150368 [(2,t150369),(5,t150370)])
theorem t111205_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,10,7,8,6] [] [] t111205 = true := by
  dsimp only [t111205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150368_ok,t150369_ok,t150370_ok]
  decide +kernel
def t111204 : CertTree := (.conflictDup 4 6 7 9)
theorem t111204_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,0,7,8,6] [] [] t111204 = true := by
  decide +kernel
def t111203 : CertTree := (.conflictDup 2 4 8 10)
theorem t111203_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,0,7,8,6] [] [] t111203 = true := by
  decide +kernel
def t111202 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111202_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,0,7,8,6] [10] [] t111202 = true := by
  decide +kernel
def t111201 : CertTree := (.branch false t150365 [(2,t150366),(5,t150367)])
theorem t111201_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,8,7,10,6] [] [] t111201 = true := by
  dsimp only [t111201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150365_ok,t150366_ok,t150367_ok]
  decide +kernel
def t111200 : CertTree := (.conflictDup 4 6 6 8)
theorem t111200_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,8,7,0,6] [] [] t111200 = true := by
  decide +kernel
def t111199 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t111199_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,8,7,0,6] [] [] t111199 = true := by
  decide +kernel
def t111198 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t111198_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,8,7,0,6] [10] [] t111198 = true := by
  decide +kernel
def t111197 : CertTree := (.conflictDup 3 6 7 9)
theorem t111197_ok : checkTreeNode 11 72 11 [1,2,0,4,5,8,0,7,10,6] [] [] t111197 = true := by
  decide +kernel
def t111196 : CertTree := (.conflictDup 3 6 6 8)
theorem t111196_ok : checkTreeNode 11 72 11 [1,2,0,4,5,8,10,7,0,6] [] [] t111196 = true := by
  decide +kernel
def t111195 : CertTree := (.conflictDup 0 3 4 6)
theorem t111195_ok : checkTreeNode 11 72 11 [1,2,10,4,5,8,0,7,0,6] [] [] t111195 = true := by
  decide +kernel
def t111194 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t111194_ok : checkTreeNode 11 72 11 [1,2,0,4,5,8,0,7,0,6] [10] [] t111194 = true := by
  decide +kernel
def t111193 : CertTree := (.branch false t150362 [(2,t150363),(5,t150364)])
theorem t111193_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,7,10,8,6] [] [] t111193 = true := by
  dsimp only [t111193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150362_ok,t150363_ok,t150364_ok]
  decide +kernel
def t111192 : CertTree := (.branch false t150359 [(2,t150360),(7,t150361)])
theorem t111192_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,7,0,8,6] [] [] t111192 = true := by
  dsimp only [t111192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150359_ok,t150360_ok,t150361_ok]
  decide +kernel
def t111191 : CertTree := (.conflictDup 2 4 8 10)
theorem t111191_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,7,0,8,6] [] [] t111191 = true := by
  decide +kernel
def t111190 : CertTree := (.dual 9999 [(139,p 0x2a520e54a31451883c618828c2),(833,p 0x2a520e448314398834518828c2)] [])
theorem t111190_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,7,0,8,6] [10] [] t111190 = true := by
  decide +kernel
def t111189 : CertTree := (.branch false t150356 [(2,t150357),(5,t150358)])
theorem t111189_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,7,8,10,6] [] [] t111189 = true := by
  dsimp only [t111189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150356_ok,t150357_ok,t150358_ok]
  decide +kernel
def t111188 : CertTree := (.conflictDup 4 6 6 8)
theorem t111188_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,7,8,0,6] [] [] t111188 = true := by
  decide +kernel
def t111187 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t111187_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,7,8,0,6] [] [] t111187 = true := by
  decide +kernel
def t111186 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t111186_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,7,8,0,6] [10] [] t111186 = true := by
  decide +kernel
def t111185 : CertTree := (.branch false t150353 [(2,t150354),(7,t150355)])
theorem t111185_ok : checkTreeNode 11 72 11 [1,2,0,4,5,8,7,0,10,6] [] [] t111185 = true := by
  dsimp only [t111185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150353_ok,t150354_ok,t150355_ok]
  decide +kernel
def t111184 : CertTree := (.conflictDup 3 6 6 8)
theorem t111184_ok : checkTreeNode 11 72 11 [1,2,0,4,5,8,7,10,0,6] [] [] t111184 = true := by
  decide +kernel
def t111183 : CertTree := (.conflictDup 0 3 4 6)
theorem t111183_ok : checkTreeNode 11 72 11 [1,2,10,4,5,8,7,0,0,6] [] [] t111183 = true := by
  decide +kernel
def t111182 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t111182_ok : checkTreeNode 11 72 11 [1,2,0,4,5,8,7,0,0,6] [10] [] t111182 = true := by
  decide +kernel
def t111181 : CertTree := (.branch false t150350 [(2,t150351),(6,t150352)])
theorem t111181_ok : checkTreeNode 11 72 11 [1,2,0,4,5,7,0,10,8,6] [] [] t111181 = true := by
  dsimp only [t111181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150350_ok,t150351_ok,t150352_ok]
  decide +kernel
def t111180 : CertTree := (.branch false t150347 [(2,t150348),(7,t150349)])
theorem t111180_ok : checkTreeNode 11 72 11 [1,2,0,4,5,7,10,0,8,6] [] [] t111180 = true := by
  dsimp only [t111180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150347_ok,t150348_ok,t150349_ok]
  decide +kernel
def t111179 : CertTree := (.conflictDup 2 4 8 10)
theorem t111179_ok : checkTreeNode 11 72 11 [1,2,10,4,5,7,0,0,8,6] [] [] t111179 = true := by
  decide +kernel
def t111178 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111178_ok : checkTreeNode 11 72 11 [1,2,0,4,5,7,0,0,8,6] [10] [] t111178 = true := by
  decide +kernel
def t111177 : CertTree := (.conflictDup 3 6 8 10)
theorem t111177_ok : checkTreeNode 11 72 11 [1,2,0,4,5,7,0,8,10,6] [] [] t111177 = true := by
  decide +kernel
def t111176 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e34618830c2),(5000,p 0x4a52)] [])
theorem t111176_ok : checkTreeNode 11 72 11 [1,2,0,4,5,7,10,8,0,6] [] [] t111176 = true := by
  decide +kernel
def t111175 : CertTree := (.conflictDup 1 3 4 6)
theorem t111175_ok : checkTreeNode 11 72 11 [1,2,10,4,5,7,0,8,0,6] [] [] t111175 = true := by
  decide +kernel
def t111174 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t111174_ok : checkTreeNode 11 72 11 [1,2,0,4,5,7,0,8,0,6] [10] [] t111174 = true := by
  decide +kernel
def t111173 : CertTree := (.branch false t150344 [(2,t150345),(5,t150346)])
theorem t111173_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,10,8,6,7] [] [] t111173 = true := by
  dsimp only [t111173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150344_ok,t150345_ok,t150346_ok]
  decide +kernel
def t111172 : CertTree := (.branch false t150341 [(2,t150342),(6,t150343)])
theorem t111172_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,0,8,6,7] [] [] t111172 = true := by
  dsimp only [t111172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150341_ok,t150342_ok,t150343_ok]
  decide +kernel
def t111171 : CertTree := (.conflictDup 0 3 8 10)
theorem t111171_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,0,8,6,7] [] [] t111171 = true := by
  decide +kernel
def t111170 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111170_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,0,8,6,7] [10] [] t111170 = true := by
  decide +kernel
def t111169 : CertTree := (.branch false t150338 [(2,t150339),(5,t150340)])
theorem t111169_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,8,10,6,7] [] [] t111169 = true := by
  dsimp only [t111169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150338_ok,t150339_ok,t150340_ok]
  decide +kernel
def t111168 : CertTree := (.branch false t150335 [(2,t150336),(7,t150337)])
theorem t111168_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,8,0,6,7] [] [] t111168 = true := by
  dsimp only [t111168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150335_ok,t150336_ok,t150337_ok]
  decide +kernel
def t111167 : CertTree := (.conflictDup 0 3 8 10)
theorem t111167_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,8,0,6,7] [] [] t111167 = true := by
  decide +kernel
def t111166 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t111166_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,8,0,6,7] [10] [] t111166 = true := by
  decide +kernel
def t111165 : CertTree := (.branch false t150332 [(2,t150333),(5,t150334)])
theorem t111165_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,10,7,6,8] [] [] t111165 = true := by
  dsimp only [t111165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150332_ok,t150333_ok,t150334_ok]
  decide +kernel
def t111164 : CertTree := (.branch false t150329 [(2,t150330),(6,t150331)])
theorem t111164_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,0,7,6,8] [] [] t111164 = true := by
  dsimp only [t111164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150329_ok,t150330_ok,t150331_ok]
  decide +kernel
def t111163 : CertTree := (.conflictDup 2 4 8 10)
theorem t111163_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,0,7,6,8] [] [] t111163 = true := by
  decide +kernel
def t111162 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111162_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,0,7,6,8] [10] [] t111162 = true := by
  decide +kernel
def t111161 : CertTree := (.branch false t150326 [(2,t150327),(5,t150328)])
theorem t111161_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,7,10,6,8] [] [] t111161 = true := by
  dsimp only [t111161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150326_ok,t150327_ok,t150328_ok]
  decide +kernel
def t111160 : CertTree := (.branch false t150323 [(2,t150324),(7,t150325)])
theorem t111160_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,7,0,6,8] [] [] t111160 = true := by
  dsimp only [t111160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150323_ok,t150324_ok,t150325_ok]
  decide +kernel
def t111159 : CertTree := (.conflictDup 2 4 8 10)
theorem t111159_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,7,0,6,8] [] [] t111159 = true := by
  decide +kernel
def t111158 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t111158_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,7,0,6,8] [10] [] t111158 = true := by
  decide +kernel
def t111157 : CertTree := (.conflictDup 3 6 7 9)
theorem t111157_ok : checkTreeNode 11 72 11 [1,2,0,4,5,7,0,10,6,8] [] [] t111157 = true := by
  decide +kernel
def t111156 : CertTree := (.branch false t150320 [(2,t150321),(7,t150322)])
theorem t111156_ok : checkTreeNode 11 72 11 [1,2,0,4,5,7,10,0,6,8] [] [] t111156 = true := by
  dsimp only [t111156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150320_ok,t150321_ok,t150322_ok]
  decide +kernel
def t111155 : CertTree := (.conflictDup 2 4 8 10)
theorem t111155_ok : checkTreeNode 11 72 11 [1,2,10,4,5,7,0,0,6,8] [] [] t111155 = true := by
  decide +kernel
def t111154 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111154_ok : checkTreeNode 11 72 11 [1,2,0,4,5,7,0,0,6,8] [10] [] t111154 = true := by
  decide +kernel
def t111153 : CertTree := (.branch false t150317 [(2,t150318),(5,t150319)])
theorem t111153_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,10,6,8,7] [] [] t111153 = true := by
  dsimp only [t111153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150317_ok,t150318_ok,t150319_ok]
  decide +kernel
def t111152 : CertTree := (.conflictDup 4 6 8 10)
theorem t111152_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,0,6,8,7] [] [] t111152 = true := by
  decide +kernel
def t111151 : CertTree := (.conflictDup 1 5 7 10)
theorem t111151_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,0,6,8,7] [] [] t111151 = true := by
  decide +kernel
def t111150 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111150_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,0,6,8,7] [10] [] t111150 = true := by
  decide +kernel
def t111149 : CertTree := (.branch false t150314 [(2,t150315),(5,t150316)])
theorem t111149_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,10,6,7,8] [] [] t111149 = true := by
  dsimp only [t111149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150314_ok,t150315_ok,t150316_ok]
  decide +kernel
def t111148 : CertTree := (.conflictDup 4 6 8 10)
theorem t111148_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,0,6,7,8] [] [] t111148 = true := by
  decide +kernel
def t111147 : CertTree := (.conflictDup 1 5 7 10)
theorem t111147_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,0,6,7,8] [] [] t111147 = true := by
  decide +kernel
def t111146 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111146_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,0,6,7,8] [10] [] t111146 = true := by
  decide +kernel
def t111145 : CertTree := (.branch false t150311 [(2,t150312),(5,t150313)])
theorem t111145_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,6,10,8,7] [] [] t111145 = true := by
  dsimp only [t111145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150311_ok,t150312_ok,t150313_ok]
  decide +kernel
def t111144 : CertTree := (.conflictDup 4 6 8 10)
theorem t111144_ok : checkTreeNode 11 72 11 [1,2,0,4,5,10,6,0,8,7] [] [] t111144 = true := by
  decide +kernel
def t111143 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t111143_ok : checkTreeNode 11 72 11 [1,2,10,4,5,0,6,0,8,7] [] [] t111143 = true := by
  decide +kernel
def t111142 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t111142_ok : checkTreeNode 11 72 11 [1,2,0,4,5,0,6,0,8,7] [10] [] t111142 = true := by
  decide +kernel
def t71417 : CertTree := (.branch false t111210 [(2,t111211),(5,t111212),(6,t111213)])
theorem t71417_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,0,8,7,6] [] [] t71417 = true := by
  dsimp only [t71417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111210_ok,t111211_ok,t111212_ok,t111213_ok]
  decide +kernel
def t71416 : CertTree := (.branch false t111206 [(2,t111207),(5,t111208),(7,t111209)])
theorem t71416_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,8,0,7,6] [] [] t71416 = true := by
  dsimp only [t71416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111206_ok,t111207_ok,t111208_ok,t111209_ok]
  decide +kernel
def t71415 : CertTree := (.branch false t111202 [(2,t111203),(5,t111204),(6,t111205)])
theorem t71415_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,0,7,8,6] [] [] t71415 = true := by
  dsimp only [t71415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111202_ok,t111203_ok,t111204_ok,t111205_ok]
  decide +kernel
def t71414 : CertTree := (.branch false t111198 [(2,t111199),(5,t111200),(8,t111201)])
theorem t71414_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,8,7,0,6] [] [] t71414 = true := by
  dsimp only [t71414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111198_ok,t111199_ok,t111200_ok,t111201_ok]
  decide +kernel
def t71413 : CertTree := (.branch false t111194 [(2,t111195),(6,t111196),(8,t111197)])
theorem t71413_ok : checkTreeNode 11 72 10 [1,2,0,4,5,8,0,7,0,6] [] [] t71413 = true := by
  dsimp only [t71413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111194_ok,t111195_ok,t111196_ok,t111197_ok]
  decide +kernel
def t71412 : CertTree := (.branch false t111190 [(2,t111191),(5,t111192),(7,t111193)])
theorem t71412_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,7,0,8,6] [] [] t71412 = true := by
  dsimp only [t71412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111190_ok,t111191_ok,t111192_ok,t111193_ok]
  decide +kernel
def t71411 : CertTree := (.branch false t111186 [(2,t111187),(5,t111188),(8,t111189)])
theorem t71411_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,7,8,0,6] [] [] t71411 = true := by
  dsimp only [t71411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111186_ok,t111187_ok,t111188_ok,t111189_ok]
  decide +kernel
def t71410 : CertTree := (.branch false t111182 [(2,t111183),(7,t111184),(8,t111185)])
theorem t71410_ok : checkTreeNode 11 72 10 [1,2,0,4,5,8,7,0,0,6] [] [] t71410 = true := by
  dsimp only [t71410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111182_ok,t111183_ok,t111184_ok,t111185_ok]
  decide +kernel
def t71409 : CertTree := (.branch false t111178 [(2,t111179),(6,t111180),(7,t111181)])
theorem t71409_ok : checkTreeNode 11 72 10 [1,2,0,4,5,7,0,0,8,6] [] [] t71409 = true := by
  dsimp only [t71409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111178_ok,t111179_ok,t111180_ok,t111181_ok]
  decide +kernel
def t71408 : CertTree := (.branch false t111174 [(2,t111175),(6,t111176),(8,t111177)])
theorem t71408_ok : checkTreeNode 11 72 10 [1,2,0,4,5,7,0,8,0,6] [] [] t71408 = true := by
  dsimp only [t71408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111174_ok,t111175_ok,t111176_ok,t111177_ok]
  decide +kernel
def t71407 : CertTree := (.branch false t111170 [(2,t111171),(5,t111172),(6,t111173)])
theorem t71407_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,0,8,6,7] [] [] t71407 = true := by
  dsimp only [t71407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111170_ok,t111171_ok,t111172_ok,t111173_ok]
  decide +kernel
def t71406 : CertTree := (.branch false t111166 [(2,t111167),(5,t111168),(7,t111169)])
theorem t71406_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,8,0,6,7] [] [] t71406 = true := by
  dsimp only [t71406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111166_ok,t111167_ok,t111168_ok,t111169_ok]
  decide +kernel
def t71405 : CertTree := (.branch false t111162 [(2,t111163),(5,t111164),(6,t111165)])
theorem t71405_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,0,7,6,8] [] [] t71405 = true := by
  dsimp only [t71405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111162_ok,t111163_ok,t111164_ok,t111165_ok]
  decide +kernel
def t71404 : CertTree := (.branch false t111158 [(2,t111159),(5,t111160),(7,t111161)])
theorem t71404_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,7,0,6,8] [] [] t71404 = true := by
  dsimp only [t71404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111158_ok,t111159_ok,t111160_ok,t111161_ok]
  decide +kernel
def t71403 : CertTree := (.branch false t111154 [(2,t111155),(6,t111156),(7,t111157)])
theorem t71403_ok : checkTreeNode 11 72 10 [1,2,0,4,5,7,0,0,6,8] [] [] t71403 = true := by
  dsimp only [t71403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111154_ok,t111155_ok,t111156_ok,t111157_ok]
  decide +kernel
def t71402 : CertTree := (.branch false t111150 [(2,t111151),(5,t111152),(6,t111153)])
theorem t71402_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,0,6,8,7] [] [] t71402 = true := by
  dsimp only [t71402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111150_ok,t111151_ok,t111152_ok,t111153_ok]
  decide +kernel
def t71401 : CertTree := (.branch false t111146 [(2,t111147),(5,t111148),(6,t111149)])
theorem t71401_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,0,6,7,8] [] [] t71401 = true := by
  dsimp only [t71401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111146_ok,t111147_ok,t111148_ok,t111149_ok]
  decide +kernel
def t71400 : CertTree := (.branch false t111142 [(2,t111143),(5,t111144),(7,t111145)])
theorem t71400_ok : checkTreeNode 11 72 10 [1,2,0,4,5,0,6,0,8,7] [] [] t71400 = true := by
  dsimp only [t71400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111142_ok,t111143_ok,t111144_ok,t111145_ok]
  decide +kernel
def t39408 : CertTree := (.advance 3 5 t71417)
theorem t39408_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,0,8,7,6] [] [] t39408 = true := by
  dsimp only [t39408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71417_ok]
  decide +kernel
def t39407 : CertTree := (.advance 3 5 t71416)
theorem t39407_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,8,0,7,6] [] [] t39407 = true := by
  dsimp only [t39407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71416_ok]
  decide +kernel
def t39406 : CertTree := (.conflictDup 4 6 8 10)
theorem t39406_ok : checkTreeNode 11 72 9 [1,2,0,4,5,8,0,0,7,6] [] [] t39406 = true := by
  decide +kernel
def t39405 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t39405_ok : checkTreeNode 11 72 9 [1,2,8,4,5,0,0,0,7,6] [] [] t39405 = true := by
  decide +kernel
def t39404 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t39404_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,0,0,7,6] [8] [] t39404 = true := by
  decide +kernel
def t39403 : CertTree := (.advance 3 5 t71415)
theorem t39403_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,0,7,8,6] [] [] t39403 = true := by
  dsimp only [t39403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71415_ok]
  decide +kernel
def t39402 : CertTree := (.advance 3 5 t71414)
theorem t39402_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,8,7,0,6] [] [] t39402 = true := by
  dsimp only [t39402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71414_ok]
  decide +kernel
def t39401 : CertTree := (.advance 3 5 t71413)
theorem t39401_ok : checkTreeNode 11 72 9 [1,2,0,4,5,8,0,7,0,6] [] [] t39401 = true := by
  dsimp only [t39401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71413_ok]
  decide +kernel
def t39400 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t39400_ok : checkTreeNode 11 72 9 [1,2,8,4,5,0,0,7,0,6] [] [] t39400 = true := by
  decide +kernel
def t39399 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t39399_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,0,7,0,6] [8] [] t39399 = true := by
  decide +kernel
def t39398 : CertTree := (.advance 3 5 t71412)
theorem t39398_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,7,0,8,6] [] [] t39398 = true := by
  dsimp only [t39398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71412_ok]
  decide +kernel
def t39397 : CertTree := (.advance 3 5 t71411)
theorem t39397_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,7,8,0,6] [] [] t39397 = true := by
  dsimp only [t39397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71411_ok]
  decide +kernel
def t39396 : CertTree := (.advance 3 5 t71410)
theorem t39396_ok : checkTreeNode 11 72 9 [1,2,0,4,5,8,7,0,0,6] [] [] t39396 = true := by
  dsimp only [t39396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71410_ok]
  decide +kernel
def t39395 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t39395_ok : checkTreeNode 11 72 9 [1,2,8,4,5,0,7,0,0,6] [] [] t39395 = true := by
  decide +kernel
def t39394 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t39394_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,7,0,0,6] [8] [] t39394 = true := by
  decide +kernel
def t39393 : CertTree := (.advance 3 5 t71409)
theorem t39393_ok : checkTreeNode 11 72 9 [1,2,0,4,5,7,0,0,8,6] [] [] t39393 = true := by
  dsimp only [t39393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71409_ok]
  decide +kernel
def t39392 : CertTree := (.advance 3 5 t71408)
theorem t39392_ok : checkTreeNode 11 72 9 [1,2,0,4,5,7,0,8,0,6] [] [] t39392 = true := by
  dsimp only [t39392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71408_ok]
  decide +kernel
def t39391 : CertTree := (.dual 9998 [(833,p 0x5552907128308414420834618830c2),(1667,p 0x264210),(2500,p 0x4a52)] [])
theorem t39391_ok : checkTreeNode 11 72 9 [1,2,0,4,5,7,8,0,0,6] [] [] t39391 = true := by
  decide +kernel
def t39390 : CertTree := (.conflictDup 2 4 4 6)
theorem t39390_ok : checkTreeNode 11 72 9 [1,2,8,4,5,7,0,0,0,6] [] [] t39390 = true := by
  decide +kernel
def t39389 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t39389_ok : checkTreeNode 11 72 9 [1,2,0,4,5,7,0,0,0,6] [8] [] t39389 = true := by
  decide +kernel
def t39388 : CertTree := (.advance 3 5 t71407)
theorem t39388_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,0,8,6,7] [] [] t39388 = true := by
  dsimp only [t39388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71407_ok]
  decide +kernel
def t39387 : CertTree := (.advance 3 5 t71406)
theorem t39387_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,8,0,6,7] [] [] t39387 = true := by
  dsimp only [t39387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71406_ok]
  decide +kernel
def t39386 : CertTree := (.conflictDup 4 6 8 10)
theorem t39386_ok : checkTreeNode 11 72 9 [1,2,0,4,5,8,0,0,6,7] [] [] t39386 = true := by
  decide +kernel
def t39385 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t39385_ok : checkTreeNode 11 72 9 [1,2,8,4,5,0,0,0,6,7] [] [] t39385 = true := by
  decide +kernel
def t39384 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t39384_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,0,0,6,7] [8] [] t39384 = true := by
  decide +kernel
def t39383 : CertTree := (.advance 3 5 t71405)
theorem t39383_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,0,7,6,8] [] [] t39383 = true := by
  dsimp only [t39383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71405_ok]
  decide +kernel
def t39382 : CertTree := (.dual 3333 [(272,p 0xa94a48a520528e4c9314398834518828c2),(68,p 0x54a52452903c731431882c518828c2),(2041,p 0x5294)] [])
theorem t39382_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,8,7,6,0] [] [] t39382 = true := by
  decide +kernel
def t39381 : CertTree := (.conflictDup 4 6 7 9)
theorem t39381_ok : checkTreeNode 11 72 9 [1,2,0,4,5,8,0,7,6,0] [] [] t39381 = true := by
  decide +kernel
def t39380 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t39380_ok : checkTreeNode 11 72 9 [1,2,8,4,5,0,0,7,6,0] [] [] t39380 = true := by
  decide +kernel
def t39379 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t39379_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,0,7,6,0] [8] [] t39379 = true := by
  decide +kernel
def t39378 : CertTree := (.advance 3 5 t71404)
theorem t39378_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,7,0,6,8] [] [] t39378 = true := by
  dsimp only [t39378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71404_ok]
  decide +kernel
def t39377 : CertTree := (.dual 3333 [(272,p 0xa94a48a520528e4c9314398834518828c2),(68,p 0x54a52452903c731431882c518828c2),(2041,p 0x5294)] [])
theorem t39377_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,7,8,6,0] [] [] t39377 = true := by
  decide +kernel
def t39376 : CertTree := (.dual 10000 [(889,p 0x54a524a9483894184a0a2c518828c2),(222,p 0x1529492a4a0e2c518828c2),(5778,p 0x5294)] [])
theorem t39376_ok : checkTreeNode 11 72 9 [1,2,0,4,5,8,7,0,6,0] [] [] t39376 = true := by
  decide +kernel
def t39375 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t39375_ok : checkTreeNode 11 72 9 [1,2,8,4,5,0,7,0,6,0] [] [] t39375 = true := by
  decide +kernel
def t39374 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t39374_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,7,0,6,0] [8] [] t39374 = true := by
  decide +kernel
def t39373 : CertTree := (.advance 3 5 t71403)
theorem t39373_ok : checkTreeNode 11 72 9 [1,2,0,4,5,7,0,0,6,8] [] [] t39373 = true := by
  dsimp only [t39373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71403_ok]
  decide +kernel
def t39372 : CertTree := (.dual 3333 [(272,p 0xa94a48a520a92730939439c834518828c2),(68,p 0x54a52452904c739839ca2c518828c2),(2041,p 0x5294)] [])
theorem t39372_ok : checkTreeNode 11 72 9 [1,2,0,4,5,7,0,8,6,0] [] [] t39372 = true := by
  decide +kernel
def t39371 : CertTree := (.dual 10000 [(889,p 0x54a524a9483894184a0a2c518828c2),(222,p 0x1529492a4a0e2c518828c2),(5778,p 0x5294)] [])
theorem t39371_ok : checkTreeNode 11 72 9 [1,2,0,4,5,7,8,0,6,0] [] [] t39371 = true := by
  decide +kernel
def t39370 : CertTree := (.conflictDup 2 4 4 6)
theorem t39370_ok : checkTreeNode 11 72 9 [1,2,8,4,5,7,0,0,6,0] [] [] t39370 = true := by
  decide +kernel
def t39369 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t39369_ok : checkTreeNode 11 72 9 [1,2,0,4,5,7,0,0,6,0] [8] [] t39369 = true := by
  decide +kernel
def t39368 : CertTree := (.advance 3 5 t71402)
theorem t39368_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,0,6,8,7] [] [] t39368 = true := by
  dsimp only [t39368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71402_ok]
  decide +kernel
def t39367 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c),(2,p 0x4a52)] [])
theorem t39367_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,8,6,0,7] [] [] t39367 = true := by
  decide +kernel
def t39366 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce),(3333,p 0x4a52)] [])
theorem t39366_ok : checkTreeNode 11 72 9 [1,2,0,4,5,8,0,6,0,7] [] [] t39366 = true := by
  decide +kernel
def t39365 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t39365_ok : checkTreeNode 11 72 9 [1,2,8,4,5,0,0,6,0,7] [] [] t39365 = true := by
  decide +kernel
def t39364 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t39364_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,0,6,0,7] [8] [] t39364 = true := by
  decide +kernel
def t39363 : CertTree := (.advance 3 5 t71401)
theorem t39363_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,0,6,7,8] [] [] t39363 = true := by
  dsimp only [t39363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71401_ok]
  decide +kernel
def t39362 : CertTree := (.dual 3333 [(272,p 0xa94a48a520528e4c9314398834518828c2),(68,p 0x54a52452903c731431882c518828c2),(2041,p 0x5294)] [])
theorem t39362_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,8,6,7,0] [] [] t39362 = true := by
  decide +kernel
def t39361 : CertTree := (.conflictDup 4 6 7 9)
theorem t39361_ok : checkTreeNode 11 72 9 [1,2,0,4,5,8,0,6,7,0] [] [] t39361 = true := by
  decide +kernel
def t39360 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t39360_ok : checkTreeNode 11 72 9 [1,2,8,4,5,0,0,6,7,0] [] [] t39360 = true := by
  decide +kernel
def t39359 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t39359_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,0,6,7,0] [8] [] t39359 = true := by
  decide +kernel
def t39358 : CertTree := (.advance 3 5 t71400)
theorem t39358_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,6,0,8,7] [] [] t39358 = true := by
  dsimp only [t39358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71400_ok]
  decide +kernel
def t39357 : CertTree := (.dual 9999 [(370,p 0x54a4a0524e4c931441882c518828c2),(741,p 0x54a4a0524e44831439882c518828c2),(2593,p 0x4a52)] [])
theorem t39357_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,6,8,0,7] [] [] t39357 = true := by
  decide +kernel
def t39356 : CertTree := (.dual 9999 [(370,p 0x555290712830941442082c518828c2),(741,p 0x2aa948388418420a2c518828c2),(2593,p 0x4a52)] [])
theorem t39356_ok : checkTreeNode 11 72 9 [1,2,0,4,5,8,6,0,0,7] [] [] t39356 = true := by
  decide +kernel
def t39355 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t39355_ok : checkTreeNode 11 72 9 [1,2,8,4,5,0,6,0,0,7] [] [] t39355 = true := by
  decide +kernel
def t39354 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t39354_ok : checkTreeNode 11 72 9 [1,2,0,4,5,0,6,0,0,7] [8] [] t39354 = true := by
  decide +kernel
def t19013 : CertTree := (.branch false t39404 [(2,t39405),(5,t39406),(6,t39407),(7,t39408)])
theorem t19013_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,0,0,7,6] [] [] t19013 = true := by
  dsimp only [t19013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39404_ok,t39405_ok,t39406_ok,t39407_ok,t39408_ok]
  decide +kernel
def t19012 : CertTree := (.branch false t39399 [(2,t39400),(5,t39401),(6,t39402),(8,t39403)])
theorem t19012_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,0,7,0,6] [] [] t19012 = true := by
  dsimp only [t19012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39399_ok,t39400_ok,t39401_ok,t39402_ok,t39403_ok]
  decide +kernel
def t19011 : CertTree := (.branch false t39394 [(2,t39395),(5,t39396),(7,t39397),(8,t39398)])
theorem t19011_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,7,0,0,6] [] [] t19011 = true := by
  dsimp only [t19011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39394_ok,t39395_ok,t39396_ok,t39397_ok,t39398_ok]
  decide +kernel
def t19010 : CertTree := (.branch false t39389 [(2,t39390),(6,t39391),(7,t39392),(8,t39393)])
theorem t19010_ok : checkTreeNode 11 72 8 [1,2,0,4,5,7,0,0,0,6] [] [] t19010 = true := by
  dsimp only [t19010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39389_ok,t39390_ok,t39391_ok,t39392_ok,t39393_ok]
  decide +kernel
def t19009 : CertTree := (.conflictDup 1 3 3 5)
theorem t19009_ok : checkTreeNode 11 72 8 [1,2,7,4,5,0,0,0,0,6] [] [] t19009 = true := by
  decide +kernel
def t19008 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t19008_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,0,0,0,6] [7] [] t19008 = true := by
  decide +kernel
def t19007 : CertTree := (.branch false t39384 [(2,t39385),(5,t39386),(6,t39387),(7,t39388)])
theorem t19007_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,0,0,6,7] [] [] t19007 = true := by
  dsimp only [t19007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39384_ok,t39385_ok,t39386_ok,t39387_ok,t39388_ok]
  decide +kernel
def t19006 : CertTree := (.branch false t39379 [(2,t39380),(5,t39381),(6,t39382),(9,t39383)])
theorem t19006_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,0,7,6,0] [] [] t19006 = true := by
  dsimp only [t19006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39379_ok,t39380_ok,t39381_ok,t39382_ok,t39383_ok]
  decide +kernel
def t19005 : CertTree := (.branch false t39374 [(2,t39375),(5,t39376),(7,t39377),(9,t39378)])
theorem t19005_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,7,0,6,0] [] [] t19005 = true := by
  dsimp only [t19005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39374_ok,t39375_ok,t39376_ok,t39377_ok,t39378_ok]
  decide +kernel
def t19004 : CertTree := (.branch false t39369 [(2,t39370),(6,t39371),(7,t39372),(9,t39373)])
theorem t19004_ok : checkTreeNode 11 72 8 [1,2,0,4,5,7,0,0,6,0] [] [] t19004 = true := by
  dsimp only [t19004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39369_ok,t39370_ok,t39371_ok,t39372_ok,t39373_ok]
  decide +kernel
def t19003 : CertTree := (.conflictDup 1 3 3 5)
theorem t19003_ok : checkTreeNode 11 72 8 [1,2,7,4,5,0,0,0,6,0] [] [] t19003 = true := by
  decide +kernel
def t19002 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t19002_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,0,0,6,0] [7] [] t19002 = true := by
  decide +kernel
def t19001 : CertTree := (.branch false t39364 [(2,t39365),(5,t39366),(6,t39367),(8,t39368)])
theorem t19001_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,0,6,0,7] [] [] t19001 = true := by
  dsimp only [t19001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39364_ok,t39365_ok,t39366_ok,t39367_ok,t39368_ok]
  decide +kernel
def t19000 : CertTree := (.branch false t39359 [(2,t39360),(5,t39361),(6,t39362),(9,t39363)])
theorem t19000_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,0,6,7,0] [] [] t19000 = true := by
  dsimp only [t19000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39359_ok,t39360_ok,t39361_ok,t39362_ok,t39363_ok]
  decide +kernel
def t18999 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e44831439882c518828c2),(3,p 0x2a4a52)] [])
theorem t18999_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,7,6,0,0] [] [] t18999 = true := by
  decide +kernel
def t18998 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839441c834618830c2),(4167,p 0x2a4a52)] [])
theorem t18998_ok : checkTreeNode 11 72 8 [1,2,0,4,5,7,0,6,0,0] [] [] t18998 = true := by
  decide +kernel
def t18997 : CertTree := (.conflictDup 1 3 3 5)
theorem t18997_ok : checkTreeNode 11 72 8 [1,2,7,4,5,0,0,6,0,0] [] [] t18997 = true := by
  decide +kernel
def t18996 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t18996_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,0,6,0,0] [7] [] t18996 = true := by
  decide +kernel
def t18995 : CertTree := (.branch false t39354 [(2,t39355),(5,t39356),(7,t39357),(8,t39358)])
theorem t18995_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,6,0,0,7] [] [] t18995 = true := by
  dsimp only [t18995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39354_ok,t39355_ok,t39356_ok,t39357_ok,t39358_ok]
  decide +kernel
def t18994 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t18994_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,6,0,7,0] [] [] t18994 = true := by
  decide +kernel
def t18993 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e44831439882c518828c2),(3,p 0x2a4a52)] [])
theorem t18993_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,6,7,0,0] [] [] t18993 = true := by
  decide +kernel
def t18992 : CertTree := (.dual 10002 [(370,p 0x155552907128308414420834618830c2),(618,p 0x55554a41c420c2c518828c2),(308,p 0xaaa4a10),(741,p 0xaaa4210),(617,p 0xaa64210),(679,p 0x2a4a52)] [])
theorem t18992_ok : checkTreeNode 11 72 8 [1,2,0,4,5,7,6,0,0,0] [] [] t18992 = true := by
  decide +kernel
def t18991 : CertTree := (.conflictDup 1 3 3 5)
theorem t18991_ok : checkTreeNode 11 72 8 [1,2,7,4,5,0,6,0,0,0] [] [] t18991 = true := by
  decide +kernel
def t18990 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398834518828c2),(2,p 0x2aaaa520e44731431882c418820c2),(2,p 0x55529081e318a1c318818c2),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t18990_ok : checkTreeNode 11 72 8 [1,2,0,4,5,0,6,0,0,0] [7] [] t18990 = true := by
  decide +kernel
def t6925 : CertTree := (.branch false t19008 [(2,t19009),(5,t19010),(6,t19011),(7,t19012),(8,t19013)])
theorem t6925_ok : checkTreeNode 11 72 7 [1,2,0,4,5,0,0,0,0,6] [] [] t6925 = true := by
  dsimp only [t6925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19008_ok,t19009_ok,t19010_ok,t19011_ok,t19012_ok,t19013_ok]
  decide +kernel
def t6924 : CertTree := (.branch false t19002 [(2,t19003),(5,t19004),(6,t19005),(7,t19006),(9,t19007)])
theorem t6924_ok : checkTreeNode 11 72 7 [1,2,0,4,5,0,0,0,6,0] [] [] t6924 = true := by
  dsimp only [t6924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19002_ok,t19003_ok,t19004_ok,t19005_ok,t19006_ok,t19007_ok]
  decide +kernel
def t6923 : CertTree := (.branch false t18996 [(2,t18997),(5,t18998),(6,t18999),(8,t19000),(9,t19001)])
theorem t6923_ok : checkTreeNode 11 72 7 [1,2,0,4,5,0,0,6,0,0] [] [] t6923 = true := by
  dsimp only [t6923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18996_ok,t18997_ok,t18998_ok,t18999_ok,t19000_ok,t19001_ok]
  decide +kernel
def t6922 : CertTree := (.branch false t18990 [(2,t18991),(5,t18992),(7,t18993),(8,t18994),(9,t18995)])
theorem t6922_ok : checkTreeNode 11 72 7 [1,2,0,4,5,0,6,0,0,0] [] [] t6922 = true := by
  dsimp only [t6922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18990_ok,t18991_ok,t18992_ok,t18993_ok,t18994_ok,t18995_ok]
  decide +kernel
def t6921 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t6921_ok : checkTreeNode 11 72 7 [1,2,0,4,5,6,0,0,0,0] [] [] t6921 = true := by
  decide +kernel
def t6920 : CertTree := (.conflictDup 0 3 3 5)
theorem t6920_ok : checkTreeNode 11 72 7 [1,2,6,4,5,0,0,0,0,0] [] [] t6920 = true := by
  decide +kernel
def t6919 : CertTree := (.dual 30 [(1,p 0x555555548314398834518828c2),(2,p 0x55555544731431882c418820c2),(2,p 0x2aaaa79e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t6919_ok : checkTreeNode 11 72 7 [1,2,0,4,5,0,0,0,0,0] [6] [] t6919 = true := by
  decide +kernel
def t1977 : CertTree := (.branch false t6919 [(2,t6920),(5,t6921),(6,t6922),(7,t6923),(8,t6924),(9,t6925)])
theorem t1977_ok : checkTreeNode 11 72 6 [1,2,0,4,5,0,0,0,0,0] [] [] t1977 = true := by
  dsimp only [t1977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6919_ok,t6920_ok,t6921_ok,t6922_ok,t6923_ok,t6924_ok,t6925_ok]
  decide +kernel
end Pure11L72
