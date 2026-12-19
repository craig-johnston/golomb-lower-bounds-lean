import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207602 : CertTree := (.conflictDup 0 4 7 10)
theorem t207602_ok : checkTreeNode 11 72 14 [1,2,13,4,8,7,10,6,5,9] [] [] t207602 = true := by
  decide +kernel
def t207601 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207601_ok : checkTreeNode 11 72 14 [1,2,0,4,8,7,10,6,5,9] [13] [] t207601 = true := by
  decide +kernel
def t183238 : CertTree := (.conflictDup 0 4 7 10)
theorem t183238_ok : checkTreeNode 11 72 13 [1,2,12,4,10,7,9,6,5,8] [] [] t183238 = true := by
  decide +kernel
def t183237 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183237_ok : checkTreeNode 11 72 13 [1,2,0,4,10,7,9,6,5,8] [12] [] t183237 = true := by
  decide +kernel
def t183236 : CertTree := (.branch false t207601 [(2,t207602)])
theorem t183236_ok : checkTreeNode 11 72 13 [1,2,0,4,8,7,10,6,5,9] [] [] t183236 = true := by
  dsimp only [t183236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207601_ok,t207602_ok]
  decide +kernel
def t183235 : CertTree := (.conflictDup 1 3 7 9)
theorem t183235_ok : checkTreeNode 11 72 13 [1,2,12,4,7,10,6,9,5,8] [] [] t183235 = true := by
  decide +kernel
def t183234 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183234_ok : checkTreeNode 11 72 13 [1,2,0,4,7,10,6,9,5,8] [12] [] t183234 = true := by
  decide +kernel
def t183233 : CertTree := (.conflictDup 1 3 8 10)
theorem t183233_ok : checkTreeNode 11 72 13 [1,2,12,4,6,11,7,8,5,9] [] [] t183233 = true := by
  decide +kernel
def t183232 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183232_ok : checkTreeNode 11 72 13 [1,2,0,4,6,11,7,8,5,9] [12] [] t183232 = true := by
  decide +kernel
def t150438 : CertTree := (.branch false t183237 [(2,t183238)])
theorem t150438_ok : checkTreeNode 11 72 12 [1,2,0,4,10,7,9,6,5,8] [] [] t150438 = true := by
  dsimp only [t150438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183237_ok,t183238_ok]
  decide +kernel
def t150437 : CertTree := (.advance 3 5 t183236)
theorem t150437_ok : checkTreeNode 11 72 12 [1,2,0,4,8,7,10,6,5,9] [] [] t150437 = true := by
  dsimp only [t150437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183236_ok]
  decide +kernel
def t150436 : CertTree := (.branch false t183234 [(2,t183235)])
theorem t150436_ok : checkTreeNode 11 72 12 [1,2,0,4,7,10,6,9,5,8] [] [] t150436 = true := by
  dsimp only [t150436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183234_ok,t183235_ok]
  decide +kernel
def t150435 : CertTree := (.conflictDup 5 7 7 10)
theorem t150435_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,9,8,5,7] [] [] t150435 = true := by
  decide +kernel
def t150434 : CertTree := (.conflictDup 1 3 7 9)
theorem t150434_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,9,8,5,7] [] [] t150434 = true := by
  decide +kernel
def t150433 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150433_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,9,8,5,7] [11] [] t150433 = true := by
  decide +kernel
def t150432 : CertTree := (.conflictDup 5 7 7 10)
theorem t150432_ok : checkTreeNode 11 72 12 [1,2,0,4,6,9,11,8,5,7] [] [] t150432 = true := by
  decide +kernel
def t150431 : CertTree := (.conflictDup 1 3 7 9)
theorem t150431_ok : checkTreeNode 11 72 12 [1,2,11,4,6,9,0,8,5,7] [] [] t150431 = true := by
  decide +kernel
def t150430 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150430_ok : checkTreeNode 11 72 12 [1,2,0,4,6,9,0,8,5,7] [11] [] t150430 = true := by
  decide +kernel
def t150429 : CertTree := (.conflictDup 3 6 7 10)
theorem t150429_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,8,9,5,7] [] [] t150429 = true := by
  decide +kernel
def t150428 : CertTree := (.conflictDup 2 5 7 10)
theorem t150428_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,8,9,5,7] [] [] t150428 = true := by
  decide +kernel
def t150427 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150427_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,8,9,5,7] [11] [] t150427 = true := by
  decide +kernel
def t150426 : CertTree := (.conflictDup 4 7 7 10)
theorem t150426_ok : checkTreeNode 11 72 12 [1,2,0,4,6,9,8,11,5,7] [] [] t150426 = true := by
  decide +kernel
def t150425 : CertTree := (.conflictDup 1 4 5 7)
theorem t150425_ok : checkTreeNode 11 72 12 [1,2,11,4,6,9,8,0,5,7] [] [] t150425 = true := by
  decide +kernel
def t150424 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150424_ok : checkTreeNode 11 72 12 [1,2,0,4,6,9,8,0,5,7] [11] [] t150424 = true := by
  decide +kernel
def t150423 : CertTree := (.conflictDup 4 7 7 10)
theorem t150423_ok : checkTreeNode 11 72 12 [1,2,0,4,6,8,9,11,5,7] [] [] t150423 = true := by
  decide +kernel
def t150422 : CertTree := (.conflictDup 1 4 5 7)
theorem t150422_ok : checkTreeNode 11 72 12 [1,2,11,4,6,8,9,0,5,7] [] [] t150422 = true := by
  decide +kernel
def t150421 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150421_ok : checkTreeNode 11 72 12 [1,2,0,4,6,8,9,0,5,7] [11] [] t150421 = true := by
  decide +kernel
def t150420 : CertTree := (.conflictDup 5 7 7 10)
theorem t150420_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,9,7,5,8] [] [] t150420 = true := by
  decide +kernel
def t150419 : CertTree := (.conflictDup 1 3 8 10)
theorem t150419_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,9,7,5,8] [] [] t150419 = true := by
  decide +kernel
def t150418 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150418_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,9,7,5,8] [11] [] t150418 = true := by
  decide +kernel
def t150417 : CertTree := (.conflictDup 5 7 7 10)
theorem t150417_ok : checkTreeNode 11 72 12 [1,2,0,4,6,9,11,7,5,8] [] [] t150417 = true := by
  decide +kernel
def t150416 : CertTree := (.conflictDup 1 3 8 10)
theorem t150416_ok : checkTreeNode 11 72 12 [1,2,11,4,6,9,0,7,5,8] [] [] t150416 = true := by
  decide +kernel
def t150415 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150415_ok : checkTreeNode 11 72 12 [1,2,0,4,6,9,0,7,5,8] [11] [] t150415 = true := by
  decide +kernel
def t150414 : CertTree := (.conflictDup 3 6 7 10)
theorem t150414_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,8,7,5,9] [] [] t150414 = true := by
  decide +kernel
def t150413 : CertTree := (.conflictDup 0 3 8 10)
theorem t150413_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,8,7,5,9] [] [] t150413 = true := by
  decide +kernel
def t150412 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150412_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,8,7,5,9] [11] [] t150412 = true := by
  decide +kernel
def t150411 : CertTree := (.conflictDup 3 6 6 9)
theorem t150411_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,7,9,5,8] [] [] t150411 = true := by
  decide +kernel
def t150410 : CertTree := (.conflictDup 1 3 8 10)
theorem t150410_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,7,9,5,8] [] [] t150410 = true := by
  decide +kernel
def t150409 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150409_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,7,9,5,8] [11] [] t150409 = true := by
  decide +kernel
def t150408 : CertTree := (.conflictDup 5 7 7 9)
theorem t150408_ok : checkTreeNode 11 72 12 [1,2,0,4,6,9,7,11,5,8] [] [] t150408 = true := by
  decide +kernel
def t150407 : CertTree := (.conflictDup 1 3 8 10)
theorem t150407_ok : checkTreeNode 11 72 12 [1,2,11,4,6,9,7,0,5,8] [] [] t150407 = true := by
  decide +kernel
def t150406 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150406_ok : checkTreeNode 11 72 12 [1,2,0,4,6,9,7,0,5,8] [11] [] t150406 = true := by
  decide +kernel
def t150405 : CertTree := (.branch false t183232 [(2,t183233)])
theorem t150405_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,7,8,5,9] [] [] t150405 = true := by
  dsimp only [t150405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183232_ok,t183233_ok]
  decide +kernel
def t150404 : CertTree := (.conflictDup 0 3 8 10)
theorem t150404_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,7,8,5,9] [] [] t150404 = true := by
  decide +kernel
def t150403 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150403_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,7,8,5,9] [11] [] t150403 = true := by
  decide +kernel
def t111427 : CertTree := (.conflictDup 4 6 6 9)
theorem t111427_ok : checkTreeNode 11 72 11 [1,2,0,4,10,9,8,6,5,7] [] [] t111427 = true := by
  decide +kernel
def t111426 : CertTree := (.conflictDup 1 3 8 10)
theorem t111426_ok : checkTreeNode 11 72 11 [1,2,10,4,0,9,8,6,5,7] [] [] t111426 = true := by
  decide +kernel
def t111425 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111425_ok : checkTreeNode 11 72 11 [1,2,0,4,0,9,8,6,5,7] [10] [] t111425 = true := by
  decide +kernel
def t111424 : CertTree := (.conflictDup 5 7 7 10)
theorem t111424_ok : checkTreeNode 11 72 11 [1,2,0,4,9,10,8,6,5,7] [] [] t111424 = true := by
  decide +kernel
def t111423 : CertTree := (.conflictDup 1 3 8 10)
theorem t111423_ok : checkTreeNode 11 72 11 [1,2,10,4,9,0,8,6,5,7] [] [] t111423 = true := by
  decide +kernel
def t111422 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111422_ok : checkTreeNode 11 72 11 [1,2,0,4,9,0,8,6,5,7] [10] [] t111422 = true := by
  decide +kernel
def t111421 : CertTree := (.conflictDup 4 6 7 10)
theorem t111421_ok : checkTreeNode 11 72 11 [1,2,0,4,10,8,9,6,5,7] [] [] t111421 = true := by
  decide +kernel
def t111420 : CertTree := (.conflictDup 1 3 8 10)
theorem t111420_ok : checkTreeNode 11 72 11 [1,2,10,4,0,8,9,6,5,7] [] [] t111420 = true := by
  decide +kernel
def t111419 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111419_ok : checkTreeNode 11 72 11 [1,2,0,4,0,8,9,6,5,7] [10] [] t111419 = true := by
  decide +kernel
def t111418 : CertTree := (.conflictDup 5 7 7 10)
theorem t111418_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,10,6,5,7] [] [] t111418 = true := by
  decide +kernel
def t111417 : CertTree := (.conflictDup 1 3 8 10)
theorem t111417_ok : checkTreeNode 11 72 11 [1,2,10,4,9,8,0,6,5,7] [] [] t111417 = true := by
  decide +kernel
def t111416 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111416_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,0,6,5,7] [10] [] t111416 = true := by
  decide +kernel
def t111415 : CertTree := (.conflictDup 4 6 6 9)
theorem t111415_ok : checkTreeNode 11 72 11 [1,2,0,4,8,10,7,6,5,9] [] [] t111415 = true := by
  decide +kernel
def t111414 : CertTree := (.conflictDup 2 4 8 10)
theorem t111414_ok : checkTreeNode 11 72 11 [1,2,10,4,8,0,7,6,5,9] [] [] t111414 = true := by
  decide +kernel
def t111413 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111413_ok : checkTreeNode 11 72 11 [1,2,0,4,8,0,7,6,5,9] [10] [] t111413 = true := by
  decide +kernel
def t111412 : CertTree := (.advance 7 9 t150438)
theorem t111412_ok : checkTreeNode 11 72 11 [1,2,0,4,10,7,9,6,5,8] [] [] t111412 = true := by
  dsimp only [t111412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150438_ok]
  decide +kernel
def t111411 : CertTree := (.conflictDup 0 3 8 10)
theorem t111411_ok : checkTreeNode 11 72 11 [1,2,10,4,0,7,9,6,5,8] [] [] t111411 = true := by
  decide +kernel
def t111410 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111410_ok : checkTreeNode 11 72 11 [1,2,0,4,0,7,9,6,5,8] [10] [] t111410 = true := by
  decide +kernel
def t111409 : CertTree := (.advance 7 9 t150437)
theorem t111409_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,10,6,5,9] [] [] t111409 = true := by
  dsimp only [t111409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150437_ok]
  decide +kernel
def t111408 : CertTree := (.conflictDup 2 4 8 10)
theorem t111408_ok : checkTreeNode 11 72 11 [1,2,10,4,8,7,0,6,5,9] [] [] t111408 = true := by
  decide +kernel
def t111407 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111407_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,0,6,5,9] [10] [] t111407 = true := by
  decide +kernel
def t111406 : CertTree := (.conflictDup 4 6 6 9)
theorem t111406_ok : checkTreeNode 11 72 11 [1,2,0,4,10,9,6,8,5,7] [] [] t111406 = true := by
  decide +kernel
def t111405 : CertTree := (.conflictDup 1 3 8 10)
theorem t111405_ok : checkTreeNode 11 72 11 [1,2,10,4,0,9,6,8,5,7] [] [] t111405 = true := by
  decide +kernel
def t111404 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111404_ok : checkTreeNode 11 72 11 [1,2,0,4,0,9,6,8,5,7] [10] [] t111404 = true := by
  decide +kernel
def t111403 : CertTree := (.conflictDup 3 6 6 9)
theorem t111403_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,6,10,5,7] [] [] t111403 = true := by
  decide +kernel
def t111402 : CertTree := (.conflictDup 1 3 8 10)
theorem t111402_ok : checkTreeNode 11 72 11 [1,2,10,4,9,8,6,0,5,7] [] [] t111402 = true := by
  decide +kernel
def t111401 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111401_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,6,0,5,7] [10] [] t111401 = true := by
  decide +kernel
def t111400 : CertTree := (.conflictDup 4 6 7 9)
theorem t111400_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,6,10,5,9] [] [] t111400 = true := by
  decide +kernel
def t111399 : CertTree := (.conflictDup 2 4 8 10)
theorem t111399_ok : checkTreeNode 11 72 11 [1,2,10,4,8,7,6,0,5,9] [] [] t111399 = true := by
  decide +kernel
def t111398 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111398_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,6,0,5,9] [10] [] t111398 = true := by
  decide +kernel
def t111397 : CertTree := (.advance 3 5 t150436)
theorem t111397_ok : checkTreeNode 11 72 11 [1,2,0,4,7,10,6,9,5,8] [] [] t111397 = true := by
  dsimp only [t111397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150436_ok]
  decide +kernel
def t111396 : CertTree := (.conflictDup 0 3 8 10)
theorem t111396_ok : checkTreeNode 11 72 11 [1,2,10,4,7,0,6,9,5,8] [] [] t111396 = true := by
  decide +kernel
def t111395 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111395_ok : checkTreeNode 11 72 11 [1,2,0,4,7,0,6,9,5,8] [10] [] t111395 = true := by
  decide +kernel
def t111394 : CertTree := (.conflictDup 5 7 7 9)
theorem t111394_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,6,10,5,8] [] [] t111394 = true := by
  decide +kernel
def t111393 : CertTree := (.conflictDup 0 3 8 10)
theorem t111393_ok : checkTreeNode 11 72 11 [1,2,10,4,7,9,6,0,5,8] [] [] t111393 = true := by
  decide +kernel
def t111392 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111392_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,6,0,5,8] [10] [] t111392 = true := by
  decide +kernel
def t111391 : CertTree := (.conflictDup 3 6 7 10)
theorem t111391_ok : checkTreeNode 11 72 11 [1,2,0,4,10,6,9,8,5,7] [] [] t111391 = true := by
  decide +kernel
def t111390 : CertTree := (.conflictDup 1 3 8 10)
theorem t111390_ok : checkTreeNode 11 72 11 [1,2,10,4,0,6,9,8,5,7] [] [] t111390 = true := by
  decide +kernel
def t111389 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111389_ok : checkTreeNode 11 72 11 [1,2,0,4,0,6,9,8,5,7] [10] [] t111389 = true := by
  decide +kernel
def t111388 : CertTree := (.conflictDup 4 6 7 9)
theorem t111388_ok : checkTreeNode 11 72 11 [1,2,0,4,9,6,8,10,5,7] [] [] t111388 = true := by
  decide +kernel
def t111387 : CertTree := (.conflictDup 1 3 8 10)
theorem t111387_ok : checkTreeNode 11 72 11 [1,2,10,4,9,6,8,0,5,7] [] [] t111387 = true := by
  decide +kernel
def t111386 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111386_ok : checkTreeNode 11 72 11 [1,2,0,4,9,6,8,0,5,7] [10] [] t111386 = true := by
  decide +kernel
def t111385 : CertTree := (.conflictDup 3 6 7 10)
theorem t111385_ok : checkTreeNode 11 72 11 [1,2,0,4,10,6,9,7,5,8] [] [] t111385 = true := by
  decide +kernel
def t111384 : CertTree := (.conflictDup 0 3 8 10)
theorem t111384_ok : checkTreeNode 11 72 11 [1,2,10,4,0,6,9,7,5,8] [] [] t111384 = true := by
  decide +kernel
def t111383 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111383_ok : checkTreeNode 11 72 11 [1,2,0,4,0,6,9,7,5,8] [10] [] t111383 = true := by
  decide +kernel
def t111382 : CertTree := (.branch false t150433 [(2,t150434),(5,t150435)])
theorem t111382_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,9,8,5,7] [] [] t111382 = true := by
  dsimp only [t111382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150433_ok,t150434_ok,t150435_ok]
  decide +kernel
def t111381 : CertTree := (.branch false t150430 [(2,t150431),(6,t150432)])
theorem t111381_ok : checkTreeNode 11 72 11 [1,2,0,4,6,9,0,8,5,7] [] [] t111381 = true := by
  dsimp only [t111381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150430_ok,t150431_ok,t150432_ok]
  decide +kernel
def t111380 : CertTree := (.branch false t150427 [(2,t150428),(5,t150429)])
theorem t111380_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,8,9,5,7] [] [] t111380 = true := by
  dsimp only [t111380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150427_ok,t150428_ok,t150429_ok]
  decide +kernel
def t111379 : CertTree := (.branch false t150424 [(2,t150425),(7,t150426)])
theorem t111379_ok : checkTreeNode 11 72 11 [1,2,0,4,6,9,8,0,5,7] [] [] t111379 = true := by
  dsimp only [t111379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150424_ok,t150425_ok,t150426_ok]
  decide +kernel
def t111378 : CertTree := (.branch false t150421 [(2,t150422),(7,t150423)])
theorem t111378_ok : checkTreeNode 11 72 11 [1,2,0,4,6,8,9,0,5,7] [] [] t111378 = true := by
  dsimp only [t111378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150421_ok,t150422_ok,t150423_ok]
  decide +kernel
def t111377 : CertTree := (.branch false t150418 [(2,t150419),(5,t150420)])
theorem t111377_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,9,7,5,8] [] [] t111377 = true := by
  dsimp only [t111377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150418_ok,t150419_ok,t150420_ok]
  decide +kernel
def t111376 : CertTree := (.branch false t150415 [(2,t150416),(6,t150417)])
theorem t111376_ok : checkTreeNode 11 72 11 [1,2,0,4,6,9,0,7,5,8] [] [] t111376 = true := by
  dsimp only [t111376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150415_ok,t150416_ok,t150417_ok]
  decide +kernel
def t111375 : CertTree := (.branch false t150412 [(2,t150413),(5,t150414)])
theorem t111375_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,8,7,5,9] [] [] t111375 = true := by
  dsimp only [t111375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150412_ok,t150413_ok,t150414_ok]
  decide +kernel
def t111374 : CertTree := (.branch false t150409 [(2,t150410),(5,t150411)])
theorem t111374_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,7,9,5,8] [] [] t111374 = true := by
  dsimp only [t111374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150409_ok,t150410_ok,t150411_ok]
  decide +kernel
def t111373 : CertTree := (.branch false t150406 [(2,t150407),(7,t150408)])
theorem t111373_ok : checkTreeNode 11 72 11 [1,2,0,4,6,9,7,0,5,8] [] [] t111373 = true := by
  dsimp only [t111373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150406_ok,t150407_ok,t150408_ok]
  decide +kernel
def t111372 : CertTree := (.branch false t150403 [(2,t150404),(5,t150405)])
theorem t111372_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,7,8,5,9] [] [] t111372 = true := by
  dsimp only [t111372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150403_ok,t150404_ok,t150405_ok]
  decide +kernel
def t71793 : CertTree := (.branch false t111425 [(2,t111426),(4,t111427)])
theorem t71793_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,8,6,5,7] [] [] t71793 = true := by
  dsimp only [t71793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111425_ok,t111426_ok,t111427_ok]
  decide +kernel
def t71792 : CertTree := (.branch false t111422 [(2,t111423),(5,t111424)])
theorem t71792_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,8,6,5,7] [] [] t71792 = true := by
  dsimp only [t71792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111422_ok,t111423_ok,t111424_ok]
  decide +kernel
def t71791 : CertTree := (.conflictDup 0 3 8 10)
theorem t71791_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,8,6,5,7] [] [] t71791 = true := by
  decide +kernel
def t71790 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71790_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,8,6,5,7] [9] [] t71790 = true := by
  decide +kernel
def t71789 : CertTree := (.branch false t111419 [(2,t111420),(4,t111421)])
theorem t71789_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,9,6,5,7] [] [] t71789 = true := by
  dsimp only [t71789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111419_ok,t111420_ok,t111421_ok]
  decide +kernel
def t71788 : CertTree := (.branch false t111416 [(2,t111417),(6,t111418)])
theorem t71788_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,0,6,5,7] [] [] t71788 = true := by
  dsimp only [t71788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111416_ok,t111417_ok,t111418_ok]
  decide +kernel
def t71787 : CertTree := (.conflictDup 0 3 8 10)
theorem t71787_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,0,6,5,7] [] [] t71787 = true := by
  decide +kernel
def t71786 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71786_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,0,6,5,7] [9] [] t71786 = true := by
  decide +kernel
def t71785 : CertTree := (.branch false t111413 [(2,t111414),(5,t111415)])
theorem t71785_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,7,6,5,9] [] [] t71785 = true := by
  dsimp only [t71785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111413_ok,t111414_ok,t111415_ok]
  decide +kernel
def t71784 : CertTree := (.dual 4998 [(345,p 0xa94a48a520528e34518828c2),(172,p 0x54a52452902c518828c2),(345,p 0x5294)] [])
theorem t71784_ok : checkTreeNode 11 72 10 [1,2,0,4,8,9,7,6,5,0] [] [] t71784 = true := by
  decide +kernel
def t71783 : CertTree := (.conflictDup 1 3 7 9)
theorem t71783_ok : checkTreeNode 11 72 10 [1,2,9,4,8,0,7,6,5,0] [] [] t71783 = true := by
  decide +kernel
def t71782 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t71782_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,7,6,5,0] [9] [] t71782 = true := by
  decide +kernel
def t71781 : CertTree := (.branch false t111410 [(2,t111411),(4,t111412)])
theorem t71781_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,9,6,5,8] [] [] t71781 = true := by
  dsimp only [t71781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111410_ok,t111411_ok,t111412_ok]
  decide +kernel
def t71780 : CertTree := (.conflictDup 3 5 8 10)
theorem t71780_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,0,6,5,8] [] [] t71780 = true := by
  decide +kernel
def t71779 : CertTree := (.conflictDup 2 4 8 10)
theorem t71779_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,0,6,5,8] [] [] t71779 = true := by
  decide +kernel
def t71778 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71778_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,0,6,5,8] [9] [] t71778 = true := by
  decide +kernel
def t71777 : CertTree := (.conflictDup 6 8 8 10)
theorem t71777_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,8,6,5,9] [] [] t71777 = true := by
  decide +kernel
def t71776 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e2c518820c2),(666,p 0xa94a48a520528e2c418820c2),(4667,p 0x5294)] [])
theorem t71776_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,8,6,5,0] [] [] t71776 = true := by
  decide +kernel
def t71775 : CertTree := (.conflictDup 1 3 7 9)
theorem t71775_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,8,6,5,0] [] [] t71775 = true := by
  decide +kernel
def t71774 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t71774_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,8,6,5,0] [9] [] t71774 = true := by
  decide +kernel
def t71773 : CertTree := (.branch false t111407 [(2,t111408),(6,t111409)])
theorem t71773_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,0,6,5,9] [] [] t71773 = true := by
  dsimp only [t71773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111407_ok,t111408_ok,t111409_ok]
  decide +kernel
def t71772 : CertTree := (.conflictDup 4 6 6 8)
theorem t71772_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,9,6,5,0] [] [] t71772 = true := by
  decide +kernel
def t71771 : CertTree := (.conflictDup 1 3 7 9)
theorem t71771_ok : checkTreeNode 11 72 10 [1,2,9,4,8,7,0,6,5,0] [] [] t71771 = true := by
  decide +kernel
def t71770 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t71770_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,0,6,5,0] [9] [] t71770 = true := by
  decide +kernel
def t71769 : CertTree := (.branch false t111404 [(2,t111405),(4,t111406)])
theorem t71769_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,6,8,5,7] [] [] t71769 = true := by
  dsimp only [t71769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111404_ok,t111405_ok,t111406_ok]
  decide +kernel
def t71768 : CertTree := (.conflictDup 3 5 7 9)
theorem t71768_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,6,8,5,7] [] [] t71768 = true := by
  decide +kernel
def t71767 : CertTree := (.conflictDup 0 3 8 10)
theorem t71767_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,6,8,5,7] [] [] t71767 = true := by
  decide +kernel
def t71766 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71766_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,6,8,5,7] [9] [] t71766 = true := by
  decide +kernel
def t71765 : CertTree := (.conflictDup 5 7 7 9)
theorem t71765_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,6,9,5,7] [] [] t71765 = true := by
  decide +kernel
def t71764 : CertTree := (.branch false t111401 [(2,t111402),(7,t111403)])
theorem t71764_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,6,0,5,7] [] [] t71764 = true := by
  dsimp only [t71764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111401_ok,t111402_ok,t111403_ok]
  decide +kernel
def t71763 : CertTree := (.conflictDup 0 3 8 10)
theorem t71763_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,6,0,5,7] [] [] t71763 = true := by
  decide +kernel
def t71762 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t71762_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,6,0,5,7] [9] [] t71762 = true := by
  decide +kernel
def t71761 : CertTree := (.branch false t111398 [(2,t111399),(7,t111400)])
theorem t71761_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,6,0,5,9] [] [] t71761 = true := by
  dsimp only [t71761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111398_ok,t111399_ok,t111400_ok]
  decide +kernel
def t71760 : CertTree := (.conflictDup 4 6 6 8)
theorem t71760_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,6,9,5,0] [] [] t71760 = true := by
  decide +kernel
def t71759 : CertTree := (.conflictDup 2 4 5 7)
theorem t71759_ok : checkTreeNode 11 72 10 [1,2,9,4,8,7,6,0,5,0] [] [] t71759 = true := by
  decide +kernel
def t71758 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t71758_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,6,0,5,0] [9] [] t71758 = true := by
  decide +kernel
def t71757 : CertTree := (.branch false t111395 [(2,t111396),(5,t111397)])
theorem t71757_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,6,9,5,8] [] [] t71757 = true := by
  dsimp only [t71757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111395_ok,t111396_ok,t111397_ok]
  decide +kernel
def t71756 : CertTree := (.branch false t111392 [(2,t111393),(7,t111394)])
theorem t71756_ok : checkTreeNode 11 72 10 [1,2,0,4,7,9,6,0,5,8] [] [] t71756 = true := by
  dsimp only [t71756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111392_ok,t111393_ok,t111394_ok]
  decide +kernel
def t71755 : CertTree := (.conflictDup 2 4 8 10)
theorem t71755_ok : checkTreeNode 11 72 10 [1,2,9,4,7,0,6,0,5,8] [] [] t71755 = true := by
  decide +kernel
def t71754 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t71754_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,6,0,5,8] [9] [] t71754 = true := by
  decide +kernel
def t71753 : CertTree := (.conflictDup 6 8 8 10)
theorem t71753_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,6,8,5,9] [] [] t71753 = true := by
  decide +kernel
def t71752 : CertTree := (.dual 10002 [(645,p 0xa94a48a520528e34618828c2),(323,p 0x54a52452902c518828c2),(645,p 0x5294)] [])
theorem t71752_ok : checkTreeNode 11 72 10 [1,2,0,4,7,9,6,8,5,0] [] [] t71752 = true := by
  decide +kernel
def t71751 : CertTree := (.conflictDup 2 4 7 9)
theorem t71751_ok : checkTreeNode 11 72 10 [1,2,9,4,7,0,6,8,5,0] [] [] t71751 = true := by
  decide +kernel
def t71750 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t71750_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,6,8,5,0] [9] [] t71750 = true := by
  decide +kernel
def t71749 : CertTree := (.conflictDup 5 7 8 10)
theorem t71749_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,6,0,5,9] [] [] t71749 = true := by
  decide +kernel
def t71748 : CertTree := (.conflictDup 5 7 7 9)
theorem t71748_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,6,9,5,0] [] [] t71748 = true := by
  decide +kernel
def t71747 : CertTree := (.conflictDup 1 4 4 6)
theorem t71747_ok : checkTreeNode 11 72 10 [1,2,9,4,7,8,6,0,5,0] [] [] t71747 = true := by
  decide +kernel
def t71746 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t71746_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,6,0,5,0] [9] [] t71746 = true := by
  decide +kernel
def t71745 : CertTree := (.branch false t111389 [(2,t111390),(4,t111391)])
theorem t71745_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,9,8,5,7] [] [] t71745 = true := by
  dsimp only [t71745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111389_ok,t111390_ok,t111391_ok]
  decide +kernel
def t71744 : CertTree := (.conflictDup 3 5 7 9)
theorem t71744_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,0,8,5,7] [] [] t71744 = true := by
  decide +kernel
def t71743 : CertTree := (.conflictDup 0 3 8 10)
theorem t71743_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,0,8,5,7] [] [] t71743 = true := by
  decide +kernel
def t71742 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71742_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,0,8,5,7] [9] [] t71742 = true := by
  decide +kernel
def t71741 : CertTree := (.conflictDup 5 7 7 9)
theorem t71741_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,8,9,5,7] [] [] t71741 = true := by
  decide +kernel
def t71740 : CertTree := (.branch false t111386 [(2,t111387),(7,t111388)])
theorem t71740_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,8,0,5,7] [] [] t71740 = true := by
  dsimp only [t71740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111386_ok,t111387_ok,t111388_ok]
  decide +kernel
def t71739 : CertTree := (.conflictDup 0 3 8 10)
theorem t71739_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,8,0,5,7] [] [] t71739 = true := by
  decide +kernel
def t71738 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t71738_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,8,0,5,7] [9] [] t71738 = true := by
  decide +kernel
def t71737 : CertTree := (.branch false t111383 [(2,t111384),(4,t111385)])
theorem t71737_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,9,7,5,8] [] [] t71737 = true := by
  dsimp only [t71737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111383_ok,t111384_ok,t111385_ok]
  decide +kernel
def t71736 : CertTree := (.conflictDup 3 5 8 10)
theorem t71736_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,0,7,5,8] [] [] t71736 = true := by
  decide +kernel
def t71735 : CertTree := (.conflictDup 2 4 8 10)
theorem t71735_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,0,7,5,8] [] [] t71735 = true := by
  decide +kernel
def t71734 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71734_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,0,7,5,8] [9] [] t71734 = true := by
  decide +kernel
def t71733 : CertTree := (.conflictDup 5 7 8 10)
theorem t71733_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,8,7,5,9] [] [] t71733 = true := by
  decide +kernel
def t71732 : CertTree := (.conflictDup 4 6 6 8)
theorem t71732_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,8,7,5,0] [] [] t71732 = true := by
  decide +kernel
def t71731 : CertTree := (.conflictDup 0 3 7 9)
theorem t71731_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,8,7,5,0] [] [] t71731 = true := by
  decide +kernel
def t71730 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t71730_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,8,7,5,0] [9] [] t71730 = true := by
  decide +kernel
def t71729 : CertTree := (.conflictDup 4 6 8 10)
theorem t71729_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,7,0,5,9] [] [] t71729 = true := by
  decide +kernel
def t71728 : CertTree := (.conflictDup 4 6 7 9)
theorem t71728_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,7,9,5,0] [] [] t71728 = true := by
  decide +kernel
def t71727 : CertTree := (.conflictDup 2 4 5 7)
theorem t71727_ok : checkTreeNode 11 72 10 [1,2,9,4,8,6,7,0,5,0] [] [] t71727 = true := by
  decide +kernel
def t71726 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t71726_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,7,0,5,0] [9] [] t71726 = true := by
  decide +kernel
def t71725 : CertTree := (.advance 3 5 t111382)
theorem t71725_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,9,8,5,7] [] [] t71725 = true := by
  dsimp only [t71725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111382_ok]
  decide +kernel
def t71724 : CertTree := (.advance 3 5 t111381)
theorem t71724_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,0,8,5,7] [] [] t71724 = true := by
  dsimp only [t71724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111381_ok]
  decide +kernel
def t71723 : CertTree := (.conflictDup 0 3 8 10)
theorem t71723_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,0,8,5,7] [] [] t71723 = true := by
  decide +kernel
def t71722 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71722_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,0,8,5,7] [9] [] t71722 = true := by
  decide +kernel
def t71721 : CertTree := (.advance 3 5 t111380)
theorem t71721_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,8,9,5,7] [] [] t71721 = true := by
  dsimp only [t71721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111380_ok]
  decide +kernel
def t71720 : CertTree := (.advance 3 5 t111379)
theorem t71720_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,8,0,5,7] [] [] t71720 = true := by
  dsimp only [t71720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111379_ok]
  decide +kernel
def t71719 : CertTree := (.conflictDup 0 3 8 10)
theorem t71719_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,8,0,5,7] [] [] t71719 = true := by
  decide +kernel
def t71718 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t71718_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,8,0,5,7] [9] [] t71718 = true := by
  decide +kernel
def t71717 : CertTree := (.conflictDup 4 6 7 9)
theorem t71717_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,0,9,5,7] [] [] t71717 = true := by
  decide +kernel
def t71716 : CertTree := (.advance 3 5 t111378)
theorem t71716_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,9,0,5,7] [] [] t71716 = true := by
  dsimp only [t71716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111378_ok]
  decide +kernel
def t71715 : CertTree := (.conflictDup 0 3 8 10)
theorem t71715_ok : checkTreeNode 11 72 10 [1,2,9,4,6,8,0,0,5,7] [] [] t71715 = true := by
  decide +kernel
def t71714 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t71714_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,0,0,5,7] [9] [] t71714 = true := by
  decide +kernel
def t71713 : CertTree := (.advance 3 5 t111377)
theorem t71713_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,9,7,5,8] [] [] t71713 = true := by
  dsimp only [t71713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111377_ok]
  decide +kernel
def t71712 : CertTree := (.advance 3 5 t111376)
theorem t71712_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,0,7,5,8] [] [] t71712 = true := by
  dsimp only [t71712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111376_ok]
  decide +kernel
def t71711 : CertTree := (.conflictDup 2 4 8 10)
theorem t71711_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,0,7,5,8] [] [] t71711 = true := by
  decide +kernel
def t71710 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71710_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,0,7,5,8] [9] [] t71710 = true := by
  decide +kernel
def t71709 : CertTree := (.advance 3 5 t111375)
theorem t71709_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,8,7,5,9] [] [] t71709 = true := by
  dsimp only [t71709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111375_ok]
  decide +kernel
def t71708 : CertTree := (.conflictDup 4 6 6 8)
theorem t71708_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,8,7,5,0] [] [] t71708 = true := by
  decide +kernel
def t71707 : CertTree := (.conflictDup 0 3 7 9)
theorem t71707_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,8,7,5,0] [] [] t71707 = true := by
  decide +kernel
def t71706 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t71706_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,8,7,5,0] [9] [] t71706 = true := by
  decide +kernel
def t71705 : CertTree := (.conflictDup 4 6 8 10)
theorem t71705_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,0,7,5,9] [] [] t71705 = true := by
  decide +kernel
def t71704 : CertTree := (.dual 10 [(1,p 0xa94a48a520528e2c518828c2),(6,p 0x5294)] [])
theorem t71704_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,9,7,5,0] [] [] t71704 = true := by
  decide +kernel
def t71703 : CertTree := (.conflictDup 0 3 7 9)
theorem t71703_ok : checkTreeNode 11 72 10 [1,2,9,4,6,8,0,7,5,0] [] [] t71703 = true := by
  decide +kernel
def t71702 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t71702_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,0,7,5,0] [9] [] t71702 = true := by
  decide +kernel
def t71701 : CertTree := (.advance 3 5 t111374)
theorem t71701_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,7,9,5,8] [] [] t71701 = true := by
  dsimp only [t71701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111374_ok]
  decide +kernel
def t71700 : CertTree := (.advance 3 5 t111373)
theorem t71700_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,7,0,5,8] [] [] t71700 = true := by
  dsimp only [t71700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111373_ok]
  decide +kernel
def t71699 : CertTree := (.conflictDup 2 4 8 10)
theorem t71699_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,7,0,5,8] [] [] t71699 = true := by
  decide +kernel
def t71698 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t71698_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,7,0,5,8] [9] [] t71698 = true := by
  decide +kernel
def t71697 : CertTree := (.advance 3 5 t111372)
theorem t71697_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,7,8,5,9] [] [] t71697 = true := by
  dsimp only [t71697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111372_ok]
  decide +kernel
def t71696 : CertTree := (.conflictDup 4 6 6 8)
theorem t71696_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,7,8,5,0] [] [] t71696 = true := by
  decide +kernel
def t71695 : CertTree := (.conflictDup 2 4 7 9)
theorem t71695_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,7,8,5,0] [] [] t71695 = true := by
  decide +kernel
def t71694 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t71694_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,7,8,5,0] [9] [] t71694 = true := by
  decide +kernel
def t71693 : CertTree := (.conflictDup 4 6 8 10)
theorem t71693_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,7,0,5,9] [] [] t71693 = true := by
  decide +kernel
def t71692 : CertTree := (.conflictDup 4 6 7 9)
theorem t71692_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,7,9,5,0] [] [] t71692 = true := by
  decide +kernel
def t71691 : CertTree := (.conflictDup 1 4 5 7)
theorem t71691_ok : checkTreeNode 11 72 10 [1,2,9,4,6,8,7,0,5,0] [] [] t71691 = true := by
  decide +kernel
def t71690 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t71690_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,7,0,5,0] [9] [] t71690 = true := by
  decide +kernel
def t39678 : CertTree := (.branch false t71790 [(2,t71791),(4,t71792),(5,t71793)])
theorem t39678_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,8,6,5,7] [] [] t39678 = true := by
  dsimp only [t39678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71790_ok,t71791_ok,t71792_ok,t71793_ok]
  decide +kernel
def t39677 : CertTree := (.branch false t71786 [(2,t71787),(4,t71788),(6,t71789)])
theorem t39677_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,0,6,5,7] [] [] t39677 = true := by
  dsimp only [t39677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71786_ok,t71787_ok,t71788_ok,t71789_ok]
  decide +kernel
def t39676 : CertTree := (.conflictDup 3 5 8 10)
theorem t39676_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,0,6,5,7] [] [] t39676 = true := by
  decide +kernel
def t39675 : CertTree := (.conflictDup 2 4 8 10)
theorem t39675_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,0,6,5,7] [] [] t39675 = true := by
  decide +kernel
def t39674 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t39674_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,0,6,5,7] [8] [] t39674 = true := by
  decide +kernel
def t39673 : CertTree := (.conflictDup 6 8 8 10)
theorem t39673_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,7,6,5,8] [] [] t39673 = true := by
  decide +kernel
def t39672 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t39672_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,7,6,5,0] [] [] t39672 = true := by
  decide +kernel
def t39671 : CertTree := (.branch false t71782 [(2,t71783),(5,t71784),(9,t71785)])
theorem t39671_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,7,6,5,0] [] [] t39671 = true := by
  dsimp only [t39671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71782_ok,t71783_ok,t71784_ok,t71785_ok]
  decide +kernel
def t39670 : CertTree := (.conflictDup 0 3 7 9)
theorem t39670_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,7,6,5,0] [] [] t39670 = true := by
  decide +kernel
def t39669 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t39669_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,7,6,5,0] [8] [] t39669 = true := by
  decide +kernel
def t39668 : CertTree := (.branch false t71778 [(2,t71779),(4,t71780),(6,t71781)])
theorem t39668_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,0,6,5,8] [] [] t39668 = true := by
  dsimp only [t39668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71778_ok,t71779_ok,t71780_ok,t71781_ok]
  decide +kernel
def t39667 : CertTree := (.branch false t71774 [(2,t71775),(4,t71776),(9,t71777)])
theorem t39667_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,8,6,5,0] [] [] t39667 = true := by
  dsimp only [t39667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71774_ok,t71775_ok,t71776_ok,t71777_ok]
  decide +kernel
def t39666 : CertTree := (.branch false t71770 [(2,t71771),(6,t71772),(9,t71773)])
theorem t39666_ok : checkTreeNode 11 72 9 [1,2,0,4,8,7,0,6,5,0] [] [] t39666 = true := by
  dsimp only [t39666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71770_ok,t71771_ok,t71772_ok,t71773_ok]
  decide +kernel
def t39665 : CertTree := (.conflictDup 0 3 7 9)
theorem t39665_ok : checkTreeNode 11 72 9 [1,2,8,4,0,7,0,6,5,0] [] [] t39665 = true := by
  decide +kernel
def t39664 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t39664_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,0,6,5,0] [8] [] t39664 = true := by
  decide +kernel
def t39663 : CertTree := (.branch false t71766 [(2,t71767),(4,t71768),(5,t71769)])
theorem t39663_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,6,8,5,7] [] [] t39663 = true := by
  dsimp only [t39663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71766_ok,t71767_ok,t71768_ok,t71769_ok]
  decide +kernel
def t39662 : CertTree := (.branch false t71762 [(2,t71763),(4,t71764),(7,t71765)])
theorem t39662_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,6,0,5,7] [] [] t39662 = true := by
  dsimp only [t39662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71762_ok,t71763_ok,t71764_ok,t71765_ok]
  decide +kernel
def t39661 : CertTree := (.conflictDup 3 5 8 10)
theorem t39661_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,6,0,5,7] [] [] t39661 = true := by
  decide +kernel
def t39660 : CertTree := (.conflictDup 2 4 8 10)
theorem t39660_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,6,0,5,7] [] [] t39660 = true := by
  decide +kernel
def t39659 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t39659_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,6,0,5,7] [8] [] t39659 = true := by
  decide +kernel
def t39658 : CertTree := (.conflictDup 6 8 8 10)
theorem t39658_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,6,7,5,8] [] [] t39658 = true := by
  decide +kernel
def t39657 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t39657_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,6,7,5,0] [] [] t39657 = true := by
  decide +kernel
def t39656 : CertTree := (.conflictDup 3 5 7 9)
theorem t39656_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,6,7,5,0] [] [] t39656 = true := by
  decide +kernel
def t39655 : CertTree := (.conflictDup 2 4 7 9)
theorem t39655_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,6,7,5,0] [] [] t39655 = true := by
  decide +kernel
def t39654 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t39654_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,6,7,5,0] [8] [] t39654 = true := by
  decide +kernel
def t39653 : CertTree := (.conflictDup 5 7 8 10)
theorem t39653_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,6,0,5,8] [] [] t39653 = true := by
  decide +kernel
def t39652 : CertTree := (.conflictDup 5 7 7 9)
theorem t39652_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,6,8,5,0] [] [] t39652 = true := by
  decide +kernel
def t39651 : CertTree := (.branch false t71758 [(2,t71759),(7,t71760),(9,t71761)])
theorem t39651_ok : checkTreeNode 11 72 9 [1,2,0,4,8,7,6,0,5,0] [] [] t39651 = true := by
  dsimp only [t39651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71758_ok,t71759_ok,t71760_ok,t71761_ok]
  decide +kernel
def t39650 : CertTree := (.dual 10000 [(385,p 0xa94a495290712830f1ca40e51852882942),(1153,p 0x2a529254941c420c3462902946),(5000,p 0x5294)] [])
theorem t39650_ok : checkTreeNode 11 72 9 [1,2,8,4,0,7,6,0,5,0] [] [] t39650 = true := by
  decide +kernel
def t39649 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t39649_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,6,0,5,0] [8] [] t39649 = true := by
  decide +kernel
def t39648 : CertTree := (.branch false t71754 [(2,t71755),(5,t71756),(7,t71757)])
theorem t39648_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,6,0,5,8] [] [] t39648 = true := by
  dsimp only [t39648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71754_ok,t71755_ok,t71756_ok,t71757_ok]
  decide +kernel
def t39647 : CertTree := (.branch false t71750 [(2,t71751),(5,t71752),(9,t71753)])
theorem t39647_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,6,8,5,0] [] [] t39647 = true := by
  dsimp only [t39647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71750_ok,t71751_ok,t71752_ok,t71753_ok]
  decide +kernel
def t39646 : CertTree := (.branch false t71746 [(2,t71747),(7,t71748),(9,t71749)])
theorem t39646_ok : checkTreeNode 11 72 9 [1,2,0,4,7,8,6,0,5,0] [] [] t39646 = true := by
  dsimp only [t39646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71746_ok,t71747_ok,t71748_ok,t71749_ok]
  decide +kernel
def t39645 : CertTree := (.conflictDup 0 3 3 5)
theorem t39645_ok : checkTreeNode 11 72 9 [1,2,8,4,7,0,6,0,5,0] [] [] t39645 = true := by
  decide +kernel
def t39644 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t39644_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,6,0,5,0] [8] [] t39644 = true := by
  decide +kernel
def t39643 : CertTree := (.branch false t71742 [(2,t71743),(4,t71744),(6,t71745)])
theorem t39643_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,0,8,5,7] [] [] t39643 = true := by
  dsimp only [t39643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71742_ok,t71743_ok,t71744_ok,t71745_ok]
  decide +kernel
def t39642 : CertTree := (.branch false t71738 [(2,t71739),(4,t71740),(7,t71741)])
theorem t39642_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,8,0,5,7] [] [] t39642 = true := by
  dsimp only [t39642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71738_ok,t71739_ok,t71740_ok,t71741_ok]
  decide +kernel
def t39641 : CertTree := (.conflictDup 3 5 8 10)
theorem t39641_ok : checkTreeNode 11 72 9 [1,2,0,4,8,6,0,0,5,7] [] [] t39641 = true := by
  decide +kernel
def t39640 : CertTree := (.conflictDup 2 4 8 10)
theorem t39640_ok : checkTreeNode 11 72 9 [1,2,8,4,0,6,0,0,5,7] [] [] t39640 = true := by
  decide +kernel
def t39639 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t39639_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,0,0,5,7] [8] [] t39639 = true := by
  decide +kernel
def t39638 : CertTree := (.branch false t71734 [(2,t71735),(4,t71736),(6,t71737)])
theorem t39638_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,0,7,5,8] [] [] t39638 = true := by
  dsimp only [t39638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71734_ok,t71735_ok,t71736_ok,t71737_ok]
  decide +kernel
def t39637 : CertTree := (.branch false t71730 [(2,t71731),(4,t71732),(9,t71733)])
theorem t39637_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,8,7,5,0] [] [] t39637 = true := by
  dsimp only [t39637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71730_ok,t71731_ok,t71732_ok,t71733_ok]
  decide +kernel
def t39636 : CertTree := (.conflictDup 3 5 7 9)
theorem t39636_ok : checkTreeNode 11 72 9 [1,2,0,4,8,6,0,7,5,0] [] [] t39636 = true := by
  decide +kernel
def t39635 : CertTree := (.conflictDup 2 4 7 9)
theorem t39635_ok : checkTreeNode 11 72 9 [1,2,8,4,0,6,0,7,5,0] [] [] t39635 = true := by
  decide +kernel
def t39634 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t39634_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,0,7,5,0] [8] [] t39634 = true := by
  decide +kernel
def t39633 : CertTree := (.conflictDup 5 7 8 10)
theorem t39633_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,7,0,5,8] [] [] t39633 = true := by
  decide +kernel
def t39632 : CertTree := (.conflictDup 5 7 7 9)
theorem t39632_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,7,8,5,0] [] [] t39632 = true := by
  decide +kernel
def t39631 : CertTree := (.branch false t71726 [(2,t71727),(7,t71728),(9,t71729)])
theorem t39631_ok : checkTreeNode 11 72 9 [1,2,0,4,8,6,7,0,5,0] [] [] t39631 = true := by
  dsimp only [t39631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71726_ok,t71727_ok,t71728_ok,t71729_ok]
  decide +kernel
def t39630 : CertTree := (.dual 10000 [(385,p 0xa94a495290712830f1ca40e51852882942),(1153,p 0x2a529254941c420c3462902946),(5000,p 0x5294)] [])
theorem t39630_ok : checkTreeNode 11 72 9 [1,2,8,4,0,6,7,0,5,0] [] [] t39630 = true := by
  decide +kernel
def t39629 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t39629_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,7,0,5,0] [8] [] t39629 = true := by
  decide +kernel
def t39628 : CertTree := (.conflictDup 4 6 8 10)
theorem t39628_ok : checkTreeNode 11 72 9 [1,2,0,4,7,6,0,0,5,8] [] [] t39628 = true := by
  decide +kernel
def t39627 : CertTree := (.conflictDup 4 6 7 9)
theorem t39627_ok : checkTreeNode 11 72 9 [1,2,0,4,7,6,0,8,5,0] [] [] t39627 = true := by
  decide +kernel
def t39626 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t39626_ok : checkTreeNode 11 72 9 [1,2,0,4,7,6,8,0,5,0] [] [] t39626 = true := by
  decide +kernel
def t39625 : CertTree := (.conflictDup 0 3 3 5)
theorem t39625_ok : checkTreeNode 11 72 9 [1,2,8,4,7,6,0,0,5,0] [] [] t39625 = true := by
  decide +kernel
def t39624 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t39624_ok : checkTreeNode 11 72 9 [1,2,0,4,7,6,0,0,5,0] [8] [] t39624 = true := by
  decide +kernel
def t39623 : CertTree := (.branch false t71722 [(2,t71723),(5,t71724),(6,t71725)])
theorem t39623_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,0,8,5,7] [] [] t39623 = true := by
  dsimp only [t39623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71722_ok,t71723_ok,t71724_ok,t71725_ok]
  decide +kernel
def t39622 : CertTree := (.branch false t71718 [(2,t71719),(5,t71720),(7,t71721)])
theorem t39622_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,8,0,5,7] [] [] t39622 = true := by
  dsimp only [t39622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71718_ok,t71719_ok,t71720_ok,t71721_ok]
  decide +kernel
def t39621 : CertTree := (.branch false t71714 [(2,t71715),(6,t71716),(7,t71717)])
theorem t39621_ok : checkTreeNode 11 72 9 [1,2,0,4,6,8,0,0,5,7] [] [] t39621 = true := by
  dsimp only [t39621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71714_ok,t71715_ok,t71716_ok,t71717_ok]
  decide +kernel
def t39620 : CertTree := (.conflictDup 2 4 8 10)
theorem t39620_ok : checkTreeNode 11 72 9 [1,2,8,4,6,0,0,0,5,7] [] [] t39620 = true := by
  decide +kernel
def t39619 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t39619_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,0,0,5,7] [8] [] t39619 = true := by
  decide +kernel
def t39618 : CertTree := (.branch false t71710 [(2,t71711),(5,t71712),(6,t71713)])
theorem t39618_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,0,7,5,8] [] [] t39618 = true := by
  dsimp only [t39618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71710_ok,t71711_ok,t71712_ok,t71713_ok]
  decide +kernel
def t39617 : CertTree := (.branch false t71706 [(2,t71707),(5,t71708),(9,t71709)])
theorem t39617_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,8,7,5,0] [] [] t39617 = true := by
  dsimp only [t39617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71706_ok,t71707_ok,t71708_ok,t71709_ok]
  decide +kernel
def t39616 : CertTree := (.branch false t71702 [(2,t71703),(6,t71704),(9,t71705)])
theorem t39616_ok : checkTreeNode 11 72 9 [1,2,0,4,6,8,0,7,5,0] [] [] t39616 = true := by
  dsimp only [t39616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71702_ok,t71703_ok,t71704_ok,t71705_ok]
  decide +kernel
def t39615 : CertTree := (.conflictDup 2 4 7 9)
theorem t39615_ok : checkTreeNode 11 72 9 [1,2,8,4,6,0,0,7,5,0] [] [] t39615 = true := by
  decide +kernel
def t39614 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t39614_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,0,7,5,0] [8] [] t39614 = true := by
  decide +kernel
def t39613 : CertTree := (.branch false t71698 [(2,t71699),(5,t71700),(7,t71701)])
theorem t39613_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,7,0,5,8] [] [] t39613 = true := by
  dsimp only [t39613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71698_ok,t71699_ok,t71700_ok,t71701_ok]
  decide +kernel
def t39612 : CertTree := (.branch false t71694 [(2,t71695),(5,t71696),(9,t71697)])
theorem t39612_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,7,8,5,0] [] [] t39612 = true := by
  dsimp only [t39612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71694_ok,t71695_ok,t71696_ok,t71697_ok]
  decide +kernel
def t39611 : CertTree := (.branch false t71690 [(2,t71691),(7,t71692),(9,t71693)])
theorem t39611_ok : checkTreeNode 11 72 9 [1,2,0,4,6,8,7,0,5,0] [] [] t39611 = true := by
  dsimp only [t39611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71690_ok,t71691_ok,t71692_ok,t71693_ok]
  decide +kernel
def t39610 : CertTree := (.conflictDup 1 3 3 5)
theorem t39610_ok : checkTreeNode 11 72 9 [1,2,8,4,6,0,7,0,5,0] [] [] t39610 = true := by
  decide +kernel
def t39609 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t39609_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,7,0,5,0] [8] [] t39609 = true := by
  decide +kernel
def t39608 : CertTree := (.conflictDup 4 6 8 10)
theorem t39608_ok : checkTreeNode 11 72 9 [1,2,0,4,6,7,0,0,5,8] [] [] t39608 = true := by
  decide +kernel
def t39607 : CertTree := (.conflictDup 4 6 7 9)
theorem t39607_ok : checkTreeNode 11 72 9 [1,2,0,4,6,7,0,8,5,0] [] [] t39607 = true := by
  decide +kernel
def t39606 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t39606_ok : checkTreeNode 11 72 9 [1,2,0,4,6,7,8,0,5,0] [] [] t39606 = true := by
  decide +kernel
def t39605 : CertTree := (.conflictDup 1 3 3 5)
theorem t39605_ok : checkTreeNode 11 72 9 [1,2,8,4,6,7,0,0,5,0] [] [] t39605 = true := by
  decide +kernel
def t39604 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t39604_ok : checkTreeNode 11 72 9 [1,2,0,4,6,7,0,0,5,0] [8] [] t39604 = true := by
  decide +kernel
def t19127 : CertTree := (.branch false t39674 [(2,t39675),(4,t39676),(5,t39677),(6,t39678)])
theorem t19127_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,0,6,5,7] [] [] t19127 = true := by
  dsimp only [t19127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39674_ok,t39675_ok,t39676_ok,t39677_ok,t39678_ok]
  decide +kernel
def t19126 : CertTree := (.branch false t39669 [(2,t39670),(4,t39671),(5,t39672),(9,t39673)])
theorem t19126_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,7,6,5,0] [] [] t19126 = true := by
  dsimp only [t19126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39669_ok,t39670_ok,t39671_ok,t39672_ok,t39673_ok]
  decide +kernel
def t19125 : CertTree := (.branch false t39664 [(2,t39665),(4,t39666),(6,t39667),(9,t39668)])
theorem t19125_ok : checkTreeNode 11 72 8 [1,2,0,4,0,7,0,6,5,0] [] [] t19125 = true := by
  dsimp only [t19125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39664_ok,t39665_ok,t39666_ok,t39667_ok,t39668_ok]
  decide +kernel
def t19124 : CertTree := (.conflictDup 3 5 7 9)
theorem t19124_ok : checkTreeNode 11 72 8 [1,2,0,4,7,0,0,6,5,0] [] [] t19124 = true := by
  decide +kernel
def t19123 : CertTree := (.conflictDup 2 4 7 9)
theorem t19123_ok : checkTreeNode 11 72 8 [1,2,7,4,0,0,0,6,5,0] [] [] t19123 = true := by
  decide +kernel
def t19122 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t19122_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,0,6,5,0] [7] [] t19122 = true := by
  decide +kernel
def t19121 : CertTree := (.branch false t39659 [(2,t39660),(4,t39661),(5,t39662),(7,t39663)])
theorem t19121_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,6,0,5,7] [] [] t19121 = true := by
  dsimp only [t19121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39659_ok,t39660_ok,t39661_ok,t39662_ok,t39663_ok]
  decide +kernel
def t19120 : CertTree := (.branch false t39654 [(2,t39655),(4,t39656),(5,t39657),(9,t39658)])
theorem t19120_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,6,7,5,0] [] [] t19120 = true := by
  dsimp only [t19120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39654_ok,t39655_ok,t39656_ok,t39657_ok,t39658_ok]
  decide +kernel
def t19119 : CertTree := (.branch false t39649 [(2,t39650),(4,t39651),(7,t39652),(9,t39653)])
theorem t19119_ok : checkTreeNode 11 72 8 [1,2,0,4,0,7,6,0,5,0] [] [] t19119 = true := by
  dsimp only [t19119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39649_ok,t39650_ok,t39651_ok,t39652_ok,t39653_ok]
  decide +kernel
def t19118 : CertTree := (.branch false t39644 [(2,t39645),(5,t39646),(7,t39647),(9,t39648)])
theorem t19118_ok : checkTreeNode 11 72 8 [1,2,0,4,7,0,6,0,5,0] [] [] t19118 = true := by
  dsimp only [t19118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39644_ok,t39645_ok,t39646_ok,t39647_ok,t39648_ok]
  decide +kernel
def t19117 : CertTree := (.dual 10000 [(294,p 0xa94a49529071e78a520528c2944),(1471,p 0x2a529254841c79e2948),(588,p 0x2a529229081e314a),(294,p 0x2a529225081a294a),(882,p 0x1529491a294a)] [])
theorem t19117_ok : checkTreeNode 11 72 8 [1,2,7,4,0,0,6,0,5,0] [] [] t19117 = true := by
  decide +kernel
def t19116 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t19116_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,6,0,5,0] [7] [] t19116 = true := by
  decide +kernel
def t19115 : CertTree := (.branch false t39639 [(2,t39640),(4,t39641),(6,t39642),(7,t39643)])
theorem t19115_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,0,0,5,7] [] [] t19115 = true := by
  dsimp only [t19115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39639_ok,t39640_ok,t39641_ok,t39642_ok,t39643_ok]
  decide +kernel
def t19114 : CertTree := (.branch false t39634 [(2,t39635),(4,t39636),(6,t39637),(9,t39638)])
theorem t19114_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,0,7,5,0] [] [] t19114 = true := by
  dsimp only [t19114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39634_ok,t39635_ok,t39636_ok,t39637_ok,t39638_ok]
  decide +kernel
def t19113 : CertTree := (.branch false t39629 [(2,t39630),(4,t39631),(7,t39632),(9,t39633)])
theorem t19113_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,7,0,5,0] [] [] t19113 = true := by
  dsimp only [t19113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39629_ok,t39630_ok,t39631_ok,t39632_ok,t39633_ok]
  decide +kernel
def t19112 : CertTree := (.branch false t39624 [(2,t39625),(6,t39626),(7,t39627),(9,t39628)])
theorem t19112_ok : checkTreeNode 11 72 8 [1,2,0,4,7,6,0,0,5,0] [] [] t19112 = true := by
  dsimp only [t19112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39624_ok,t39625_ok,t39626_ok,t39627_ok,t39628_ok]
  decide +kernel
def t19111 : CertTree := (.dual 10000 [(294,p 0xa94a49554739878a520528c2944),(1471,p 0x2a52925511ce61e2948),(588,p 0xa94a4953c7398314a),(294,p 0x2a52924c739c294a),(882,p 0xa94a48739c294a)] [])
theorem t19111_ok : checkTreeNode 11 72 8 [1,2,7,4,0,6,0,0,5,0] [] [] t19111 = true := by
  decide +kernel
def t19110 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t19110_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,0,0,5,0] [7] [] t19110 = true := by
  decide +kernel
def t19109 : CertTree := (.branch false t39619 [(2,t39620),(5,t39621),(6,t39622),(7,t39623)])
theorem t19109_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,0,0,5,7] [] [] t19109 = true := by
  dsimp only [t19109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39619_ok,t39620_ok,t39621_ok,t39622_ok,t39623_ok]
  decide +kernel
def t19108 : CertTree := (.branch false t39614 [(2,t39615),(5,t39616),(6,t39617),(9,t39618)])
theorem t19108_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,0,7,5,0] [] [] t19108 = true := by
  dsimp only [t19108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39614_ok,t39615_ok,t39616_ok,t39617_ok,t39618_ok]
  decide +kernel
def t19107 : CertTree := (.branch false t39609 [(2,t39610),(5,t39611),(7,t39612),(9,t39613)])
theorem t19107_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,7,0,5,0] [] [] t19107 = true := by
  dsimp only [t19107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39609_ok,t39610_ok,t39611_ok,t39612_ok,t39613_ok]
  decide +kernel
def t19106 : CertTree := (.branch false t39604 [(2,t39605),(6,t39606),(7,t39607),(9,t39608)])
theorem t19106_ok : checkTreeNode 11 72 8 [1,2,0,4,6,7,0,0,5,0] [] [] t19106 = true := by
  dsimp only [t19106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39604_ok,t39605_ok,t39606_ok,t39607_ok,t39608_ok]
  decide +kernel
def t19105 : CertTree := (.conflictDup 0 3 3 5)
theorem t19105_ok : checkTreeNode 11 72 8 [1,2,7,4,6,0,0,0,5,0] [] [] t19105 = true := by
  decide +kernel
def t19104 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t19104_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,0,0,5,0] [7] [] t19104 = true := by
  decide +kernel
def t6952 : CertTree := (.branch false t19122 [(2,t19123),(4,t19124),(5,t19125),(6,t19126),(9,t19127)])
theorem t6952_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,0,6,5,0] [] [] t6952 = true := by
  dsimp only [t6952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19122_ok,t19123_ok,t19124_ok,t19125_ok,t19126_ok,t19127_ok]
  decide +kernel
def t6951 : CertTree := (.branch false t19116 [(2,t19117),(4,t19118),(5,t19119),(7,t19120),(9,t19121)])
theorem t6951_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,6,0,5,0] [] [] t6951 = true := by
  dsimp only [t6951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19116_ok,t19117_ok,t19118_ok,t19119_ok,t19120_ok,t19121_ok]
  decide +kernel
def t6950 : CertTree := (.branch false t19110 [(2,t19111),(4,t19112),(6,t19113),(7,t19114),(9,t19115)])
theorem t6950_ok : checkTreeNode 11 72 7 [1,2,0,4,0,6,0,0,5,0] [] [] t6950 = true := by
  dsimp only [t6950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19110_ok,t19111_ok,t19112_ok,t19113_ok,t19114_ok,t19115_ok]
  decide +kernel
def t6949 : CertTree := (.branch false t19104 [(2,t19105),(5,t19106),(6,t19107),(7,t19108),(9,t19109)])
theorem t6949_ok : checkTreeNode 11 72 7 [1,2,0,4,6,0,0,0,5,0] [] [] t6949 = true := by
  dsimp only [t6949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19104_ok,t19105_ok,t19106_ok,t19107_ok,t19108_ok,t19109_ok]
  decide +kernel
end Pure11L72
