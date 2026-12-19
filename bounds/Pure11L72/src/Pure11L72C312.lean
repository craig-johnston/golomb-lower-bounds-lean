import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228231 : CertTree := (.conflictDup 0 3 6 10)
theorem t228231_ok : checkTreeNode 11 72 16 [7,3,15,1,12,8,14,5,4,2] [] [] t228231 = true := by
  decide +kernel
def t228230 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228230_ok : checkTreeNode 11 72 16 [7,3,0,1,12,8,14,5,4,2] [15] [] t228230 = true := by
  decide +kernel
def t225259 : CertTree := (.branch false t228230 [(2,t228231)])
theorem t225259_ok : checkTreeNode 11 72 15 [7,3,0,1,12,8,14,5,4,2] [] [] t225259 = true := by
  dsimp only [t225259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228230_ok,t228231_ok]
  decide +kernel
def t225258 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t225258_ok : checkTreeNode 11 72 15 [7,3,14,1,12,8,0,5,4,2] [] [] t225258 = true := by
  decide +kernel
def t225257 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t225257_ok : checkTreeNode 11 72 15 [7,3,0,1,12,8,0,5,4,2] [14] [] t225257 = true := by
  decide +kernel
def t225256 : CertTree := (.conflictDup 2 4 7 10)
theorem t225256_ok : checkTreeNode 11 72 15 [5,3,14,1,10,7,12,9,4,2] [] [] t225256 = true := by
  decide +kernel
def t225255 : CertTree := (.dual 4 [(1,p 0x1220c4)] [])
theorem t225255_ok : checkTreeNode 11 72 15 [5,3,0,1,10,7,12,9,4,2] [14] [] t225255 = true := by
  decide +kernel
def t219044 : CertTree := (.conflictDup 4 6 6 9)
theorem t219044_ok : checkTreeNode 11 72 14 [7,3,0,1,13,8,12,5,4,2] [] [] t219044 = true := by
  decide +kernel
def t219043 : CertTree := (.conflictDup 0 3 6 10)
theorem t219043_ok : checkTreeNode 11 72 14 [7,3,13,1,0,8,12,5,4,2] [] [] t219043 = true := by
  decide +kernel
def t219042 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t219042_ok : checkTreeNode 11 72 14 [7,3,0,1,0,8,12,5,4,2] [13] [] t219042 = true := by
  decide +kernel
def t219041 : CertTree := (.branch false t225257 [(2,t225258),(6,t225259)])
theorem t219041_ok : checkTreeNode 11 72 14 [7,3,0,1,12,8,0,5,4,2] [] [] t219041 = true := by
  dsimp only [t219041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225257_ok,t225258_ok,t225259_ok]
  decide +kernel
def t219040 : CertTree := (.branch false t225255 [(2,t225256)])
theorem t219040_ok : checkTreeNode 11 72 14 [5,3,0,1,10,7,12,9,4,2] [] [] t219040 = true := by
  dsimp only [t219040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225255_ok,t225256_ok]
  decide +kernel
def t205454 : CertTree := (.branch false t219042 [(2,t219043),(4,t219044)])
theorem t205454_ok : checkTreeNode 11 72 13 [7,3,0,1,0,8,12,5,4,2] [] [] t205454 = true := by
  dsimp only [t205454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219042_ok,t219043_ok,t219044_ok]
  decide +kernel
def t205453 : CertTree := (.advance 3 5 t219041)
theorem t205453_ok : checkTreeNode 11 72 13 [7,3,0,1,12,8,0,5,4,2] [] [] t205453 = true := by
  dsimp only [t205453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219041_ok]
  decide +kernel
def t205452 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t205452_ok : checkTreeNode 11 72 13 [7,3,12,1,0,8,0,5,4,2] [] [] t205452 = true := by
  decide +kernel
def t205451 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t205451_ok : checkTreeNode 11 72 13 [7,3,0,1,0,8,0,5,4,2] [12] [] t205451 = true := by
  decide +kernel
def t205450 : CertTree := (.conflictDup 5 7 7 10)
theorem t205450_ok : checkTreeNode 11 72 13 [7,3,0,1,8,12,5,11,4,2] [] [] t205450 = true := by
  decide +kernel
def t205449 : CertTree := (.conflictDup 1 3 7 9)
theorem t205449_ok : checkTreeNode 11 72 13 [7,3,12,1,8,0,5,11,4,2] [] [] t205449 = true := by
  decide +kernel
def t205448 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205448_ok : checkTreeNode 11 72 13 [7,3,0,1,8,0,5,11,4,2] [12] [] t205448 = true := by
  decide +kernel
def t205447 : CertTree := (.conflictDup 5 7 7 9)
theorem t205447_ok : checkTreeNode 11 72 13 [7,3,0,1,8,11,5,12,4,2] [] [] t205447 = true := by
  decide +kernel
def t205446 : CertTree := (.conflictDup 1 4 5 7)
theorem t205446_ok : checkTreeNode 11 72 13 [7,3,12,1,8,11,5,0,4,2] [] [] t205446 = true := by
  decide +kernel
def t205445 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205445_ok : checkTreeNode 11 72 13 [7,3,0,1,8,11,5,0,4,2] [12] [] t205445 = true := by
  decide +kernel
def t205444 : CertTree := (.conflictDup 5 7 7 10)
theorem t205444_ok : checkTreeNode 11 72 13 [7,3,0,1,8,5,12,11,4,2] [] [] t205444 = true := by
  decide +kernel
def t205443 : CertTree := (.conflictDup 1 3 7 9)
theorem t205443_ok : checkTreeNode 11 72 13 [7,3,12,1,8,5,0,11,4,2] [] [] t205443 = true := by
  decide +kernel
def t205442 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t205442_ok : checkTreeNode 11 72 13 [7,3,0,1,8,5,0,11,4,2] [12] [] t205442 = true := by
  decide +kernel
def t205441 : CertTree := (.conflictDup 5 7 7 9)
theorem t205441_ok : checkTreeNode 11 72 13 [7,3,0,1,8,5,11,12,4,2] [] [] t205441 = true := by
  decide +kernel
def t205440 : CertTree := (.conflictDup 1 4 5 7)
theorem t205440_ok : checkTreeNode 11 72 13 [7,3,12,1,8,5,11,0,4,2] [] [] t205440 = true := by
  decide +kernel
def t205439 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205439_ok : checkTreeNode 11 72 13 [7,3,0,1,8,5,11,0,4,2] [12] [] t205439 = true := by
  decide +kernel
def t205438 : CertTree := (.conflictDup 3 5 7 10)
theorem t205438_ok : checkTreeNode 11 72 13 [5,3,0,1,12,10,9,7,4,2] [] [] t205438 = true := by
  decide +kernel
def t205437 : CertTree := (.conflictDup 2 4 7 10)
theorem t205437_ok : checkTreeNode 11 72 13 [5,3,12,1,0,10,9,7,4,2] [] [] t205437 = true := by
  decide +kernel
def t205436 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205436_ok : checkTreeNode 11 72 13 [5,3,0,1,0,10,9,7,4,2] [12] [] t205436 = true := by
  decide +kernel
def t205435 : CertTree := (.conflictDup 3 5 7 10)
theorem t205435_ok : checkTreeNode 11 72 13 [5,3,0,1,12,9,10,7,4,2] [] [] t205435 = true := by
  decide +kernel
def t205434 : CertTree := (.conflictDup 2 4 7 10)
theorem t205434_ok : checkTreeNode 11 72 13 [5,3,12,1,0,9,10,7,4,2] [] [] t205434 = true := by
  decide +kernel
def t205433 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t205433_ok : checkTreeNode 11 72 13 [5,3,0,1,0,9,10,7,4,2] [12] [] t205433 = true := by
  decide +kernel
def t205432 : CertTree := (.conflictDup 4 6 6 10)
theorem t205432_ok : checkTreeNode 11 72 13 [5,3,0,1,10,12,7,9,4,2] [] [] t205432 = true := by
  decide +kernel
def t205431 : CertTree := (.conflictDup 1 3 7 10)
theorem t205431_ok : checkTreeNode 11 72 13 [5,3,12,1,10,0,7,9,4,2] [] [] t205431 = true := by
  decide +kernel
def t205430 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205430_ok : checkTreeNode 11 72 13 [5,3,0,1,10,0,7,9,4,2] [12] [] t205430 = true := by
  decide +kernel
def t205429 : CertTree := (.conflictDup 5 7 7 9)
theorem t205429_ok : checkTreeNode 11 72 13 [5,3,0,1,10,9,7,12,4,2] [] [] t205429 = true := by
  decide +kernel
def t205428 : CertTree := (.conflictDup 1 4 5 7)
theorem t205428_ok : checkTreeNode 11 72 13 [5,3,12,1,10,9,7,0,4,2] [] [] t205428 = true := by
  decide +kernel
def t205427 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205427_ok : checkTreeNode 11 72 13 [5,3,0,1,10,9,7,0,4,2] [12] [] t205427 = true := by
  decide +kernel
def t205426 : CertTree := (.conflictDup 0 3 7 10)
theorem t205426_ok : checkTreeNode 11 72 13 [5,3,10,1,0,9,7,12,4,2] [] [] t205426 = true := by
  decide +kernel
def t205425 : CertTree := (.conflictDup 1 3 3 5)
theorem t205425_ok : checkTreeNode 11 72 13 [5,3,10,1,12,9,7,0,4,2] [] [] t205425 = true := by
  decide +kernel
def t205424 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t205424_ok : checkTreeNode 11 72 13 [5,3,10,1,0,9,7,0,4,2] [12] [] t205424 = true := by
  decide +kernel
def t205423 : CertTree := (.conflictDup 3 6 6 9)
theorem t205423_ok : checkTreeNode 11 72 13 [5,3,0,1,9,12,7,11,4,2] [] [] t205423 = true := by
  decide +kernel
def t205422 : CertTree := (.conflictDup 1 3 7 9)
theorem t205422_ok : checkTreeNode 11 72 13 [5,3,12,1,9,0,7,11,4,2] [] [] t205422 = true := by
  decide +kernel
def t205421 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205421_ok : checkTreeNode 11 72 13 [5,3,0,1,9,0,7,11,4,2] [12] [] t205421 = true := by
  decide +kernel
def t205420 : CertTree := (.conflictDup 5 7 7 10)
theorem t205420_ok : checkTreeNode 11 72 13 [5,3,0,1,9,11,7,12,4,2] [] [] t205420 = true := by
  decide +kernel
def t205419 : CertTree := (.conflictDup 0 3 4 6)
theorem t205419_ok : checkTreeNode 11 72 13 [5,3,12,1,9,11,7,0,4,2] [] [] t205419 = true := by
  decide +kernel
def t205418 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t205418_ok : checkTreeNode 11 72 13 [5,3,0,1,9,11,7,0,4,2] [12] [] t205418 = true := by
  decide +kernel
def t205417 : CertTree := (.advance 7 9 t219040)
theorem t205417_ok : checkTreeNode 11 72 13 [5,3,0,1,10,7,12,9,4,2] [] [] t205417 = true := by
  dsimp only [t205417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219040_ok]
  decide +kernel
def t205416 : CertTree := (.conflictDup 1 3 7 10)
theorem t205416_ok : checkTreeNode 11 72 13 [5,3,12,1,10,7,0,9,4,2] [] [] t205416 = true := by
  decide +kernel
def t205415 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t205415_ok : checkTreeNode 11 72 13 [5,3,0,1,10,7,0,9,4,2] [12] [] t205415 = true := by
  decide +kernel
def t205414 : CertTree := (.conflictDup 3 6 7 10)
theorem t205414_ok : checkTreeNode 11 72 13 [5,3,0,1,10,7,9,12,4,2] [] [] t205414 = true := by
  decide +kernel
def t205413 : CertTree := (.conflictDup 1 4 5 7)
theorem t205413_ok : checkTreeNode 11 72 13 [5,3,12,1,10,7,9,0,4,2] [] [] t205413 = true := by
  decide +kernel
def t205412 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205412_ok : checkTreeNode 11 72 13 [5,3,0,1,10,7,9,0,4,2] [12] [] t205412 = true := by
  decide +kernel
def t205411 : CertTree := (.conflictDup 0 3 7 10)
theorem t205411_ok : checkTreeNode 11 72 13 [5,3,10,1,0,7,9,12,4,2] [] [] t205411 = true := by
  decide +kernel
def t205410 : CertTree := (.conflictDup 0 4 4 6)
theorem t205410_ok : checkTreeNode 11 72 13 [5,3,10,1,12,7,9,0,4,2] [] [] t205410 = true := by
  decide +kernel
def t205409 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t205409_ok : checkTreeNode 11 72 13 [5,3,10,1,0,7,9,0,4,2] [12] [] t205409 = true := by
  decide +kernel
def t205408 : CertTree := (.conflictDup 5 7 7 10)
theorem t205408_ok : checkTreeNode 11 72 13 [5,3,0,1,9,7,11,12,4,2] [] [] t205408 = true := by
  decide +kernel
def t205407 : CertTree := (.conflictDup 1 4 4 6)
theorem t205407_ok : checkTreeNode 11 72 13 [5,3,12,1,9,7,11,0,4,2] [] [] t205407 = true := by
  decide +kernel
def t205406 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205406_ok : checkTreeNode 11 72 13 [5,3,0,1,9,7,11,0,4,2] [12] [] t205406 = true := by
  decide +kernel
def t180441 : CertTree := (.branch false t205451 [(2,t205452),(4,t205453),(6,t205454)])
theorem t180441_ok : checkTreeNode 11 72 12 [7,3,0,1,0,8,0,5,4,2] [] [] t180441 = true := by
  dsimp only [t180441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205451_ok,t205452_ok,t205453_ok,t205454_ok]
  decide +kernel
def t180440 : CertTree := (.branch false t205448 [(2,t205449),(5,t205450)])
theorem t180440_ok : checkTreeNode 11 72 12 [7,3,0,1,8,0,5,11,4,2] [] [] t180440 = true := by
  dsimp only [t180440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205448_ok,t205449_ok,t205450_ok]
  decide +kernel
def t180439 : CertTree := (.branch false t205445 [(2,t205446),(7,t205447)])
theorem t180439_ok : checkTreeNode 11 72 12 [7,3,0,1,8,11,5,0,4,2] [] [] t180439 = true := by
  dsimp only [t180439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205445_ok,t205446_ok,t205447_ok]
  decide +kernel
def t180438 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t180438_ok : checkTreeNode 11 72 12 [7,3,11,1,8,0,5,0,4,2] [] [] t180438 = true := by
  decide +kernel
def t180437 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t180437_ok : checkTreeNode 11 72 12 [7,3,0,1,8,0,5,0,4,2] [11] [] t180437 = true := by
  decide +kernel
def t180436 : CertTree := (.branch false t205442 [(2,t205443),(6,t205444)])
theorem t180436_ok : checkTreeNode 11 72 12 [7,3,0,1,8,5,0,11,4,2] [] [] t180436 = true := by
  dsimp only [t180436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205442_ok,t205443_ok,t205444_ok]
  decide +kernel
def t180435 : CertTree := (.branch false t205439 [(2,t205440),(7,t205441)])
theorem t180435_ok : checkTreeNode 11 72 12 [7,3,0,1,8,5,11,0,4,2] [] [] t180435 = true := by
  dsimp only [t180435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205439_ok,t205440_ok,t205441_ok]
  decide +kernel
def t180434 : CertTree := (.conflictDup 1 3 3 6)
theorem t180434_ok : checkTreeNode 11 72 12 [7,3,11,1,8,5,0,0,4,2] [] [] t180434 = true := by
  decide +kernel
def t180433 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t180433_ok : checkTreeNode 11 72 12 [7,3,0,1,8,5,0,0,4,2] [11] [] t180433 = true := by
  decide +kernel
def t180432 : CertTree := (.branch false t205436 [(2,t205437),(4,t205438)])
theorem t180432_ok : checkTreeNode 11 72 12 [5,3,0,1,0,10,9,7,4,2] [] [] t180432 = true := by
  dsimp only [t180432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205436_ok,t205437_ok,t205438_ok]
  decide +kernel
def t180431 : CertTree := (.branch false t205433 [(2,t205434),(4,t205435)])
theorem t180431_ok : checkTreeNode 11 72 12 [5,3,0,1,0,9,10,7,4,2] [] [] t180431 = true := by
  dsimp only [t180431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205433_ok,t205434_ok,t205435_ok]
  decide +kernel
def t180430 : CertTree := (.conflictDup 3 6 6 10)
theorem t180430_ok : checkTreeNode 11 72 12 [5,3,0,1,11,10,7,9,4,2] [] [] t180430 = true := by
  decide +kernel
def t180429 : CertTree := (.conflictDup 1 4 7 10)
theorem t180429_ok : checkTreeNode 11 72 12 [5,3,11,1,0,10,7,9,4,2] [] [] t180429 = true := by
  decide +kernel
def t180428 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180428_ok : checkTreeNode 11 72 12 [5,3,0,1,0,10,7,9,4,2] [11] [] t180428 = true := by
  decide +kernel
def t180427 : CertTree := (.branch false t205430 [(2,t205431),(5,t205432)])
theorem t180427_ok : checkTreeNode 11 72 12 [5,3,0,1,10,0,7,9,4,2] [] [] t180427 = true := by
  dsimp only [t180427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205430_ok,t205431_ok,t205432_ok]
  decide +kernel
def t180426 : CertTree := (.branch false t205427 [(2,t205428),(7,t205429)])
theorem t180426_ok : checkTreeNode 11 72 12 [5,3,0,1,10,9,7,0,4,2] [] [] t180426 = true := by
  dsimp only [t180426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205427_ok,t205428_ok,t205429_ok]
  decide +kernel
def t180425 : CertTree := (.branch false t205424 [(4,t205425),(7,t205426)])
theorem t180425_ok : checkTreeNode 11 72 12 [5,3,10,1,0,9,7,0,4,2] [] [] t180425 = true := by
  dsimp only [t180425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205424_ok,t205425_ok,t205426_ok]
  decide +kernel
def t180424 : CertTree := (.branch false t205421 [(2,t205422),(5,t205423)])
theorem t180424_ok : checkTreeNode 11 72 12 [5,3,0,1,9,0,7,11,4,2] [] [] t180424 = true := by
  dsimp only [t180424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205421_ok,t205422_ok,t205423_ok]
  decide +kernel
def t180423 : CertTree := (.branch false t205418 [(2,t205419),(7,t205420)])
theorem t180423_ok : checkTreeNode 11 72 12 [5,3,0,1,9,11,7,0,4,2] [] [] t180423 = true := by
  dsimp only [t180423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205418_ok,t205419_ok,t205420_ok]
  decide +kernel
def t180422 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t180422_ok : checkTreeNode 11 72 12 [5,3,11,1,9,0,7,0,4,2] [] [] t180422 = true := by
  decide +kernel
def t180421 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180421_ok : checkTreeNode 11 72 12 [5,3,0,1,9,0,7,0,4,2] [11] [] t180421 = true := by
  decide +kernel
def t180420 : CertTree := (.conflictDup 3 6 6 8)
theorem t180420_ok : checkTreeNode 11 72 12 [5,3,0,1,11,7,10,9,4,2] [] [] t180420 = true := by
  decide +kernel
def t180419 : CertTree := (.conflictDup 1 4 7 10)
theorem t180419_ok : checkTreeNode 11 72 12 [5,3,11,1,0,7,10,9,4,2] [] [] t180419 = true := by
  decide +kernel
def t180418 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t180418_ok : checkTreeNode 11 72 12 [5,3,0,1,0,7,10,9,4,2] [11] [] t180418 = true := by
  decide +kernel
def t180417 : CertTree := (.branch false t205415 [(2,t205416),(6,t205417)])
theorem t180417_ok : checkTreeNode 11 72 12 [5,3,0,1,10,7,0,9,4,2] [] [] t180417 = true := by
  dsimp only [t180417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205415_ok,t205416_ok,t205417_ok]
  decide +kernel
def t180416 : CertTree := (.branch false t205412 [(2,t205413),(7,t205414)])
theorem t180416_ok : checkTreeNode 11 72 12 [5,3,0,1,10,7,9,0,4,2] [] [] t180416 = true := by
  dsimp only [t180416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205412_ok,t205413_ok,t205414_ok]
  decide +kernel
def t180415 : CertTree := (.branch false t205409 [(4,t205410),(7,t205411)])
theorem t180415_ok : checkTreeNode 11 72 12 [5,3,10,1,0,7,9,0,4,2] [] [] t180415 = true := by
  dsimp only [t180415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205409_ok,t205410_ok,t205411_ok]
  decide +kernel
def t180414 : CertTree := (.conflictDup 3 6 7 10)
theorem t180414_ok : checkTreeNode 11 72 12 [5,3,0,1,9,7,0,11,4,2] [] [] t180414 = true := by
  decide +kernel
def t180413 : CertTree := (.branch false t205406 [(2,t205407),(7,t205408)])
theorem t180413_ok : checkTreeNode 11 72 12 [5,3,0,1,9,7,11,0,4,2] [] [] t180413 = true := by
  dsimp only [t180413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205406_ok,t205407_ok,t205408_ok]
  decide +kernel
def t180412 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t180412_ok : checkTreeNode 11 72 12 [5,3,11,1,9,7,0,0,4,2] [] [] t180412 = true := by
  decide +kernel
def t180411 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t180411_ok : checkTreeNode 11 72 12 [5,3,0,1,9,7,0,0,4,2] [11] [] t180411 = true := by
  decide +kernel
def t146756 : CertTree := (.advance 7 10 t180441)
theorem t146756_ok : checkTreeNode 11 72 11 [7,3,0,1,0,8,0,5,4,2] [] [] t146756 = true := by
  dsimp only [t146756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180441_ok]
  decide +kernel
def t146755 : CertTree := (.branch false t180437 [(2,t180438),(5,t180439),(7,t180440)])
theorem t146755_ok : checkTreeNode 11 72 11 [7,3,0,1,8,0,5,0,4,2] [] [] t146755 = true := by
  dsimp only [t146755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180437_ok,t180438_ok,t180439_ok,t180440_ok]
  decide +kernel
def t146754 : CertTree := (.branch false t180433 [(2,t180434),(6,t180435),(7,t180436)])
theorem t146754_ok : checkTreeNode 11 72 11 [7,3,0,1,8,5,0,0,4,2] [] [] t146754 = true := by
  dsimp only [t146754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180433_ok,t180434_ok,t180435_ok,t180436_ok]
  decide +kernel
def t146753 : CertTree := (.advance 7 9 t180432)
theorem t146753_ok : checkTreeNode 11 72 11 [5,3,0,1,0,10,9,7,4,2] [] [] t146753 = true := by
  dsimp only [t146753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180432_ok]
  decide +kernel
def t146752 : CertTree := (.conflictDup 3 5 7 9)
theorem t146752_ok : checkTreeNode 11 72 11 [5,3,0,1,10,0,9,7,4,2] [] [] t146752 = true := by
  decide +kernel
def t146751 : CertTree := (.conflictDup 1 3 7 10)
theorem t146751_ok : checkTreeNode 11 72 11 [5,3,10,1,0,0,9,7,4,2] [] [] t146751 = true := by
  decide +kernel
def t146750 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t146750_ok : checkTreeNode 11 72 11 [5,3,0,1,0,0,9,7,4,2] [10] [] t146750 = true := by
  decide +kernel
def t146749 : CertTree := (.advance 7 9 t180431)
theorem t146749_ok : checkTreeNode 11 72 11 [5,3,0,1,0,9,10,7,4,2] [] [] t146749 = true := by
  dsimp only [t146749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180431_ok]
  decide +kernel
def t146748 : CertTree := (.conflictDup 3 5 7 9)
theorem t146748_ok : checkTreeNode 11 72 11 [5,3,0,1,10,9,0,7,4,2] [] [] t146748 = true := by
  decide +kernel
def t146747 : CertTree := (.conflictDup 1 3 7 10)
theorem t146747_ok : checkTreeNode 11 72 11 [5,3,10,1,0,9,0,7,4,2] [] [] t146747 = true := by
  decide +kernel
def t146746 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146746_ok : checkTreeNode 11 72 11 [5,3,0,1,0,9,0,7,4,2] [10] [] t146746 = true := by
  decide +kernel
def t146745 : CertTree := (.branch false t180428 [(2,t180429),(4,t180430)])
theorem t146745_ok : checkTreeNode 11 72 11 [5,3,0,1,0,10,7,9,4,2] [] [] t146745 = true := by
  dsimp only [t146745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180428_ok,t180429_ok,t180430_ok]
  decide +kernel
def t146744 : CertTree := (.advance 3 5 t180427)
theorem t146744_ok : checkTreeNode 11 72 11 [5,3,0,1,10,0,7,9,4,2] [] [] t146744 = true := by
  dsimp only [t146744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180427_ok]
  decide +kernel
def t146743 : CertTree := (.conflictDup 1 3 7 9)
theorem t146743_ok : checkTreeNode 11 72 11 [5,3,10,1,0,0,7,9,4,2] [] [] t146743 = true := by
  decide +kernel
def t146742 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t146742_ok : checkTreeNode 11 72 11 [5,3,0,1,0,0,7,9,4,2] [10] [] t146742 = true := by
  decide +kernel
def t146741 : CertTree := (.conflictDup 5 7 7 10)
theorem t146741_ok : checkTreeNode 11 72 11 [5,3,0,1,0,9,7,10,4,2] [] [] t146741 = true := by
  decide +kernel
def t146740 : CertTree := (.advance 3 5 t180426)
theorem t146740_ok : checkTreeNode 11 72 11 [5,3,0,1,10,9,7,0,4,2] [] [] t146740 = true := by
  dsimp only [t146740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180426_ok]
  decide +kernel
def t146739 : CertTree := (.advance 2 4 t180425)
theorem t146739_ok : checkTreeNode 11 72 11 [5,3,10,1,0,9,7,0,4,2] [] [] t146739 = true := by
  dsimp only [t146739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180425_ok]
  decide +kernel
def t146738 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t146738_ok : checkTreeNode 11 72 11 [5,3,0,1,0,9,7,0,4,2] [10] [] t146738 = true := by
  decide +kernel
def t146737 : CertTree := (.branch false t180421 [(2,t180422),(5,t180423),(7,t180424)])
theorem t146737_ok : checkTreeNode 11 72 11 [5,3,0,1,9,0,7,0,4,2] [] [] t146737 = true := by
  dsimp only [t146737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180421_ok,t180422_ok,t180423_ok,t180424_ok]
  decide +kernel
def t146736 : CertTree := (.branch false t180418 [(2,t180419),(4,t180420)])
theorem t146736_ok : checkTreeNode 11 72 11 [5,3,0,1,0,7,10,9,4,2] [] [] t146736 = true := by
  dsimp only [t146736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180418_ok,t180419_ok,t180420_ok]
  decide +kernel
def t146735 : CertTree := (.advance 3 5 t180417)
theorem t146735_ok : checkTreeNode 11 72 11 [5,3,0,1,10,7,0,9,4,2] [] [] t146735 = true := by
  dsimp only [t146735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180417_ok]
  decide +kernel
def t146734 : CertTree := (.conflictDup 1 3 7 9)
theorem t146734_ok : checkTreeNode 11 72 11 [5,3,10,1,0,7,0,9,4,2] [] [] t146734 = true := by
  decide +kernel
def t146733 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146733_ok : checkTreeNode 11 72 11 [5,3,0,1,0,7,0,9,4,2] [10] [] t146733 = true := by
  decide +kernel
def t146732 : CertTree := (.conflictDup 5 7 7 10)
theorem t146732_ok : checkTreeNode 11 72 11 [5,3,0,1,0,7,9,10,4,2] [] [] t146732 = true := by
  decide +kernel
def t146731 : CertTree := (.advance 3 5 t180416)
theorem t146731_ok : checkTreeNode 11 72 11 [5,3,0,1,10,7,9,0,4,2] [] [] t146731 = true := by
  dsimp only [t146731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180416_ok]
  decide +kernel
def t146730 : CertTree := (.advance 2 4 t180415)
theorem t146730_ok : checkTreeNode 11 72 11 [5,3,10,1,0,7,9,0,4,2] [] [] t146730 = true := by
  dsimp only [t146730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180415_ok]
  decide +kernel
def t146729 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t146729_ok : checkTreeNode 11 72 11 [5,3,0,1,0,7,9,0,4,2] [10] [] t146729 = true := by
  decide +kernel
def t146728 : CertTree := (.branch false t180411 [(2,t180412),(6,t180413),(7,t180414)])
theorem t146728_ok : checkTreeNode 11 72 11 [5,3,0,1,9,7,0,0,4,2] [] [] t146728 = true := by
  dsimp only [t146728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180411_ok,t180412_ok,t180413_ok,t180414_ok]
  decide +kernel
def t107555 : CertTree := (.advance 0 2 t146756)
theorem t107555_ok : checkTreeNode 11 72 10 [7,3,0,1,0,8,0,5,4,2] [] [] t107555 = true := by
  dsimp only [t107555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146756_ok]
  decide +kernel
def t107554 : CertTree := (.conflictDup 5 7 7 10)
theorem t107554_ok : checkTreeNode 11 72 10 [7,3,0,1,0,9,5,8,4,2] [] [] t107554 = true := by
  decide +kernel
def t107553 : CertTree := (.conflictDup 0 2 3 5)
theorem t107553_ok : checkTreeNode 11 72 10 [7,3,0,1,9,0,5,8,4,2] [] [] t107553 = true := by
  decide +kernel
def t107552 : CertTree := (.conflictDup 1 3 7 9)
theorem t107552_ok : checkTreeNode 11 72 10 [7,3,9,1,0,0,5,8,4,2] [] [] t107552 = true := by
  decide +kernel
def t107551 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t107551_ok : checkTreeNode 11 72 10 [7,3,0,1,0,0,5,8,4,2] [9] [] t107551 = true := by
  decide +kernel
def t107550 : CertTree := (.conflictDup 5 7 7 9)
theorem t107550_ok : checkTreeNode 11 72 10 [7,3,0,1,0,8,5,9,4,2] [] [] t107550 = true := by
  decide +kernel
def t107549 : CertTree := (.conflictDup 0 2 3 5)
theorem t107549_ok : checkTreeNode 11 72 10 [7,3,0,1,9,8,5,0,4,2] [] [] t107549 = true := by
  decide +kernel
def t107548 : CertTree := (.conflictDup 1 4 5 7)
theorem t107548_ok : checkTreeNode 11 72 10 [7,3,9,1,0,8,5,0,4,2] [] [] t107548 = true := by
  decide +kernel
def t107547 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107547_ok : checkTreeNode 11 72 10 [7,3,0,1,0,8,5,0,4,2] [9] [] t107547 = true := by
  decide +kernel
def t107546 : CertTree := (.advance 0 2 t146755)
theorem t107546_ok : checkTreeNode 11 72 10 [7,3,0,1,8,0,5,0,4,2] [] [] t107546 = true := by
  dsimp only [t107546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146755_ok]
  decide +kernel
def t107545 : CertTree := (.conflictDup 5 7 7 10)
theorem t107545_ok : checkTreeNode 11 72 10 [7,3,0,1,0,5,9,8,4,2] [] [] t107545 = true := by
  decide +kernel
def t107544 : CertTree := (.conflictDup 4 6 7 10)
theorem t107544_ok : checkTreeNode 11 72 10 [7,3,0,1,9,5,0,8,4,2] [] [] t107544 = true := by
  decide +kernel
def t107543 : CertTree := (.conflictDup 1 3 7 9)
theorem t107543_ok : checkTreeNode 11 72 10 [7,3,9,1,0,5,0,8,4,2] [] [] t107543 = true := by
  decide +kernel
def t107542 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107542_ok : checkTreeNode 11 72 10 [7,3,0,1,0,5,0,8,4,2] [9] [] t107542 = true := by
  decide +kernel
def t107541 : CertTree := (.conflictDup 5 7 7 9)
theorem t107541_ok : checkTreeNode 11 72 10 [7,3,0,1,0,5,8,9,4,2] [] [] t107541 = true := by
  decide +kernel
def t107540 : CertTree := (.conflictDup 0 2 3 5)
theorem t107540_ok : checkTreeNode 11 72 10 [7,3,0,1,9,5,8,0,4,2] [] [] t107540 = true := by
  decide +kernel
def t107539 : CertTree := (.conflictDup 1 4 5 7)
theorem t107539_ok : checkTreeNode 11 72 10 [7,3,9,1,0,5,8,0,4,2] [] [] t107539 = true := by
  decide +kernel
def t107538 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107538_ok : checkTreeNode 11 72 10 [7,3,0,1,0,5,8,0,4,2] [9] [] t107538 = true := by
  decide +kernel
def t107537 : CertTree := (.advance 0 2 t146754)
theorem t107537_ok : checkTreeNode 11 72 10 [7,3,0,1,8,5,0,0,4,2] [] [] t107537 = true := by
  dsimp only [t107537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146754_ok]
  decide +kernel
def t107536 : CertTree := (.branch false t146750 [(2,t146751),(4,t146752),(5,t146753)])
theorem t107536_ok : checkTreeNode 11 72 10 [5,3,0,1,0,0,9,7,4,2] [] [] t107536 = true := by
  dsimp only [t107536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146750_ok,t146751_ok,t146752_ok,t146753_ok]
  decide +kernel
def t107535 : CertTree := (.branch false t146746 [(2,t146747),(4,t146748),(6,t146749)])
theorem t107535_ok : checkTreeNode 11 72 10 [5,3,0,1,0,9,0,7,4,2] [] [] t107535 = true := by
  dsimp only [t107535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146746_ok,t146747_ok,t146748_ok,t146749_ok]
  decide +kernel
def t107534 : CertTree := (.dual 2 [(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t107534_ok : checkTreeNode 11 72 10 [5,3,0,1,9,0,0,7,4,2] [] [] t107534 = true := by
  decide +kernel
def t107533 : CertTree := (.conflictDup 1 4 7 10)
theorem t107533_ok : checkTreeNode 11 72 10 [5,3,9,1,0,0,0,7,4,2] [] [] t107533 = true := by
  decide +kernel
def t107532 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t107532_ok : checkTreeNode 11 72 10 [5,3,0,1,0,0,0,7,4,2] [9] [] t107532 = true := by
  decide +kernel
def t107531 : CertTree := (.branch false t146742 [(2,t146743),(4,t146744),(5,t146745)])
theorem t107531_ok : checkTreeNode 11 72 10 [5,3,0,1,0,0,7,9,4,2] [] [] t107531 = true := by
  dsimp only [t107531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146742_ok,t146743_ok,t146744_ok,t146745_ok]
  decide +kernel
def t107530 : CertTree := (.branch false t146738 [(2,t146739),(4,t146740),(7,t146741)])
theorem t107530_ok : checkTreeNode 11 72 10 [5,3,0,1,0,9,7,0,4,2] [] [] t107530 = true := by
  dsimp only [t107530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146738_ok,t146739_ok,t146740_ok,t146741_ok]
  decide +kernel
def t107529 : CertTree := (.advance 3 5 t146737)
theorem t107529_ok : checkTreeNode 11 72 10 [5,3,0,1,9,0,7,0,4,2] [] [] t107529 = true := by
  dsimp only [t107529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146737_ok]
  decide +kernel
def t107528 : CertTree := (.dual 10 [(1,p 0x54a41c7962948),(4,p 0x84207962948)] [])
theorem t107528_ok : checkTreeNode 11 72 10 [5,3,9,1,0,0,7,0,4,2] [] [] t107528 = true := by
  decide +kernel
def t107527 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t107527_ok : checkTreeNode 11 72 10 [5,3,0,1,0,0,7,0,4,2] [9] [] t107527 = true := by
  decide +kernel
def t107526 : CertTree := (.branch false t146733 [(2,t146734),(4,t146735),(6,t146736)])
theorem t107526_ok : checkTreeNode 11 72 10 [5,3,0,1,0,7,0,9,4,2] [] [] t107526 = true := by
  dsimp only [t107526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146733_ok,t146734_ok,t146735_ok,t146736_ok]
  decide +kernel
def t107525 : CertTree := (.branch false t146729 [(2,t146730),(4,t146731),(7,t146732)])
theorem t107525_ok : checkTreeNode 11 72 10 [5,3,0,1,0,7,9,0,4,2] [] [] t107525 = true := by
  dsimp only [t107525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146729_ok,t146730_ok,t146731_ok,t146732_ok]
  decide +kernel
def t107524 : CertTree := (.advance 3 5 t146728)
theorem t107524_ok : checkTreeNode 11 72 10 [5,3,0,1,9,7,0,0,4,2] [] [] t107524 = true := by
  dsimp only [t107524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146728_ok]
  decide +kernel
def t107523 : CertTree := (.dual 10000 [(2222,p 0xa9e39cc3452902946),(1111,p 0x153c7398294a),(3334,p 0x39ce)] [])
theorem t107523_ok : checkTreeNode 11 72 10 [5,3,9,1,0,7,0,0,4,2] [] [] t107523 = true := by
  decide +kernel
def t107522 : CertTree := (.dual 9998 [(1034,p 0x55520e61e39482c418820c2),(345,p 0x5511ce61a314824418820c2),(345,p 0xa9e39cc34629020c6)] [])
theorem t107522_ok : checkTreeNode 11 72 10 [5,3,0,1,0,7,0,0,4,2] [9] [] t107522 = true := by
  decide +kernel
def t68098 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t68098_ok : checkTreeNode 11 72 9 [0,3,0,1,0,7,8,5,4,2] [] [] t68098 = true := by
  decide +kernel
def t68097 : CertTree := (.conflictDup 3 5 7 9)
theorem t68097_ok : checkTreeNode 11 72 9 [0,3,0,1,8,7,0,5,4,2] [] [] t68097 = true := by
  decide +kernel
def t68096 : CertTree := (.conflictDup 1 3 7 10)
theorem t68096_ok : checkTreeNode 11 72 9 [0,3,8,1,0,7,0,5,4,2] [] [] t68096 = true := by
  decide +kernel
def t68095 : CertTree := (.conflictDup 0 2 7 10)
theorem t68095_ok : checkTreeNode 11 72 9 [8,3,0,1,0,7,0,5,4,2] [] [] t68095 = true := by
  decide +kernel
def t68094 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t68094_ok : checkTreeNode 11 72 9 [0,3,0,1,0,7,0,5,4,2] [8] [] t68094 = true := by
  decide +kernel
def t68093 : CertTree := (.dual 2 [(1,p 0xd2c529020c6),(1,p 0x318c)] [])
theorem t68093_ok : checkTreeNode 11 72 9 [7,3,0,1,0,0,8,5,4,2] [] [] t68093 = true := by
  decide +kernel
def t68092 : CertTree := (.advance 7 9 t107555)
theorem t68092_ok : checkTreeNode 11 72 9 [7,3,0,1,0,8,0,5,4,2] [] [] t68092 = true := by
  dsimp only [t68092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107555_ok]
  decide +kernel
def t68091 : CertTree := (.conflictDup 3 5 7 9)
theorem t68091_ok : checkTreeNode 11 72 9 [7,3,0,1,8,0,0,5,4,2] [] [] t68091 = true := by
  decide +kernel
def t68090 : CertTree := (.conflictDup 1 3 7 10)
theorem t68090_ok : checkTreeNode 11 72 9 [7,3,8,1,0,0,0,5,4,2] [] [] t68090 = true := by
  decide +kernel
def t68089 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t68089_ok : checkTreeNode 11 72 9 [7,3,0,1,0,0,0,5,4,2] [8] [] t68089 = true := by
  decide +kernel
def t68088 : CertTree := (.branch false t107551 [(2,t107552),(4,t107553),(5,t107554)])
theorem t68088_ok : checkTreeNode 11 72 9 [7,3,0,1,0,0,5,8,4,2] [] [] t68088 = true := by
  dsimp only [t68088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107551_ok,t107552_ok,t107553_ok,t107554_ok]
  decide +kernel
def t68087 : CertTree := (.branch false t107547 [(2,t107548),(4,t107549),(7,t107550)])
theorem t68087_ok : checkTreeNode 11 72 9 [7,3,0,1,0,8,5,0,4,2] [] [] t68087 = true := by
  dsimp only [t68087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107547_ok,t107548_ok,t107549_ok,t107550_ok]
  decide +kernel
def t68086 : CertTree := (.advance 3 5 t107546)
theorem t68086_ok : checkTreeNode 11 72 9 [7,3,0,1,8,0,5,0,4,2] [] [] t68086 = true := by
  dsimp only [t68086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107546_ok]
  decide +kernel
def t68085 : CertTree := (.dual 5 [(1,p 0xa92838f3462902946),(1,p 0x318c)] [])
theorem t68085_ok : checkTreeNode 11 72 9 [7,3,8,1,0,0,5,0,4,2] [] [] t68085 = true := by
  decide +kernel
def t68084 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t68084_ok : checkTreeNode 11 72 9 [7,3,0,1,0,0,5,0,4,2] [8] [] t68084 = true := by
  decide +kernel
def t68083 : CertTree := (.conflictDup 5 7 7 10)
theorem t68083_ok : checkTreeNode 11 72 9 [0,3,0,1,0,5,8,7,4,2] [] [] t68083 = true := by
  decide +kernel
def t68082 : CertTree := (.conflictDup 4 6 7 10)
theorem t68082_ok : checkTreeNode 11 72 9 [0,3,0,1,8,5,0,7,4,2] [] [] t68082 = true := by
  decide +kernel
def t68081 : CertTree := (.conflictDup 1 3 7 9)
theorem t68081_ok : checkTreeNode 11 72 9 [0,3,8,1,0,5,0,7,4,2] [] [] t68081 = true := by
  decide +kernel
def t68080 : CertTree := (.conflictDup 0 2 7 9)
theorem t68080_ok : checkTreeNode 11 72 9 [8,3,0,1,0,5,0,7,4,2] [] [] t68080 = true := by
  decide +kernel
def t68079 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t68079_ok : checkTreeNode 11 72 9 [0,3,0,1,0,5,0,7,4,2] [8] [] t68079 = true := by
  decide +kernel
def t68078 : CertTree := (.branch false t107542 [(2,t107543),(4,t107544),(6,t107545)])
theorem t68078_ok : checkTreeNode 11 72 9 [7,3,0,1,0,5,0,8,4,2] [] [] t68078 = true := by
  dsimp only [t68078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107542_ok,t107543_ok,t107544_ok,t107545_ok]
  decide +kernel
def t68077 : CertTree := (.branch false t107538 [(2,t107539),(4,t107540),(7,t107541)])
theorem t68077_ok : checkTreeNode 11 72 9 [7,3,0,1,0,5,8,0,4,2] [] [] t68077 = true := by
  dsimp only [t68077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107538_ok,t107539_ok,t107540_ok,t107541_ok]
  decide +kernel
def t68076 : CertTree := (.advance 3 5 t107537)
theorem t68076_ok : checkTreeNode 11 72 9 [7,3,0,1,8,5,0,0,4,2] [] [] t68076 = true := by
  dsimp only [t68076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107537_ok]
  decide +kernel
def t68075 : CertTree := (.dual 5 [(1,p 0xaa239cc3462902946),(1,p 0x89e39cc)] [])
theorem t68075_ok : checkTreeNode 11 72 9 [7,3,8,1,0,5,0,0,4,2] [] [] t68075 = true := by
  decide +kernel
def t68074 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68074_ok : checkTreeNode 11 72 9 [7,3,0,1,0,5,0,0,4,2] [8] [] t68074 = true := by
  decide +kernel
def t68073 : CertTree := (.branch false t107532 [(2,t107533),(4,t107534),(5,t107535),(6,t107536)])
theorem t68073_ok : checkTreeNode 11 72 9 [5,3,0,1,0,0,0,7,4,2] [] [] t68073 = true := by
  dsimp only [t68073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107532_ok,t107533_ok,t107534_ok,t107535_ok,t107536_ok]
  decide +kernel
def t68072 : CertTree := (.branch false t107527 [(2,t107528),(4,t107529),(5,t107530),(7,t107531)])
theorem t68072_ok : checkTreeNode 11 72 9 [5,3,0,1,0,0,7,0,4,2] [] [] t68072 = true := by
  dsimp only [t68072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107527_ok,t107528_ok,t107529_ok,t107530_ok,t107531_ok]
  decide +kernel
def t68071 : CertTree := (.branch false t107522 [(2,t107523),(4,t107524),(6,t107525),(7,t107526)])
theorem t68071_ok : checkTreeNode 11 72 9 [5,3,0,1,0,7,0,0,4,2] [] [] t68071 = true := by
  dsimp only [t68071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107522_ok,t107523_ok,t107524_ok,t107525_ok,t107526_ok]
  decide +kernel
def t36504 : CertTree := (.dual 2 [(1,p 0x3cb14a4083185)] [])
theorem t36504_ok : checkTreeNode 11 72 8 [0,3,0,1,0,0,7,5,4,2] [] [] t36504 = true := by
  decide +kernel
def t36503 : CertTree := (.branch false t68094 [(0,t68095),(2,t68096),(4,t68097),(6,t68098)])
theorem t36503_ok : checkTreeNode 11 72 8 [0,3,0,1,0,7,0,5,4,2] [] [] t36503 = true := by
  dsimp only [t36503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68094_ok,t68095_ok,t68096_ok,t68097_ok,t68098_ok]
  decide +kernel
def t36502 : CertTree := (.dual 10000 [(222,p 0x2aa90628731068a310b),(1556,p 0x2668c62863105883105),(2889,p 0x78c6305)] [])
theorem t36502_ok : checkTreeNode 11 72 8 [0,3,0,1,7,0,0,5,4,2] [] [] t36502 = true := by
  decide +kernel
def t36501 : CertTree := (.conflictDup 1 4 7 10)
theorem t36501_ok : checkTreeNode 11 72 8 [0,3,7,1,0,0,0,5,4,2] [] [] t36501 = true := by
  decide +kernel
def t36500 : CertTree := (.branch false t68089 [(2,t68090),(4,t68091),(5,t68092),(6,t68093)])
theorem t36500_ok : checkTreeNode 11 72 8 [7,3,0,1,0,0,0,5,4,2] [] [] t36500 = true := by
  dsimp only [t36500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68089_ok,t68090_ok,t68091_ok,t68092_ok,t68093_ok]
  decide +kernel
def t36499 : CertTree := (.dual 30 [(1,p 0x55544729068a310b),(2,p 0x5513c62905883109),(2,p 0x3cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t36499_ok : checkTreeNode 11 72 8 [0,3,0,1,0,0,0,5,4,2] [7] [] t36499 = true := by
  decide +kernel
def t36498 : CertTree := (.dual 2 [(1,p 0x3cb14a4083185)] [])
theorem t36498_ok : checkTreeNode 11 72 8 [0,3,0,1,0,0,5,7,4,2] [] [] t36498 = true := by
  decide +kernel
def t36497 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c729058a3109)] [])
theorem t36497_ok : checkTreeNode 11 72 8 [0,3,0,1,0,7,5,0,4,2] [] [] t36497 = true := by
  decide +kernel
def t36496 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t36496_ok : checkTreeNode 11 72 8 [0,3,0,1,7,0,5,0,4,2] [] [] t36496 = true := by
  decide +kernel
def t36495 : CertTree := (.dual 10002 [(1071,p 0x54a41c79e314814a30a5109),(358,p 0x1529071e68a5209),(1428,p 0x842078a5285),(714,p 0xc6305)] [])
theorem t36495_ok : checkTreeNode 11 72 8 [0,3,7,1,0,0,5,0,4,2] [] [] t36495 = true := by
  decide +kernel
def t36494 : CertTree := (.branch false t68084 [(2,t68085),(4,t68086),(5,t68087),(7,t68088)])
theorem t36494_ok : checkTreeNode 11 72 8 [7,3,0,1,0,0,5,0,4,2] [] [] t36494 = true := by
  dsimp only [t36494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68084_ok,t68085_ok,t68086_ok,t68087_ok,t68088_ok]
  decide +kernel
def t36493 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t36493_ok : checkTreeNode 11 72 8 [0,3,0,1,0,0,5,0,4,2] [7] [] t36493 = true := by
  decide +kernel
def t36492 : CertTree := (.branch false t68079 [(0,t68080),(2,t68081),(4,t68082),(6,t68083)])
theorem t36492_ok : checkTreeNode 11 72 8 [0,3,0,1,0,5,0,7,4,2] [] [] t36492 = true := by
  dsimp only [t36492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68079_ok,t68080_ok,t68081_ok,t68082_ok,t68083_ok]
  decide +kernel
def t36491 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c729068a3109)] [])
theorem t36491_ok : checkTreeNode 11 72 8 [0,3,0,1,0,5,7,0,4,2] [] [] t36491 = true := by
  decide +kernel
def t36490 : CertTree := (.dual 10000 [(476,p 0x55528e614728a39078c310d),(953,p 0x153c73984883105),(5238,p 0x3)] [])
theorem t36490_ok : checkTreeNode 11 72 8 [0,3,0,1,7,5,0,0,4,2] [] [] t36490 = true := by
  decide +kernel
def t36489 : CertTree := (.dual 9999 [(833,p 0x55524e61e314818a30a5109),(417,p 0x2a990730d18a40c5189),(208,p 0x2a88e730d14a40a5189),(625,p 0xe7383),(3542,p 0x3)] [])
theorem t36489_ok : checkTreeNode 11 72 8 [0,3,7,1,0,5,0,0,4,2] [] [] t36489 = true := by
  decide +kernel
def t36488 : CertTree := (.branch false t68074 [(2,t68075),(4,t68076),(6,t68077),(7,t68078)])
theorem t36488_ok : checkTreeNode 11 72 8 [7,3,0,1,0,5,0,0,4,2] [] [] t36488 = true := by
  dsimp only [t36488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68074_ok,t68075_ok,t68076_ok,t68077_ok,t68078_ok]
  decide +kernel
def t36487 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36487_ok : checkTreeNode 11 72 8 [0,3,0,1,0,5,0,0,4,2] [7] [] t36487 = true := by
  decide +kernel
def t36486 : CertTree := (.advance 0 2 t68073)
theorem t36486_ok : checkTreeNode 11 72 8 [5,3,0,1,0,0,0,7,4,2] [] [] t36486 = true := by
  dsimp only [t36486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68073_ok]
  decide +kernel
def t36485 : CertTree := (.advance 0 2 t68072)
theorem t36485_ok : checkTreeNode 11 72 8 [5,3,0,1,0,0,7,0,4,2] [] [] t36485 = true := by
  dsimp only [t36485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68072_ok]
  decide +kernel
def t36484 : CertTree := (.advance 0 2 t68071)
theorem t36484_ok : checkTreeNode 11 72 8 [5,3,0,1,0,7,0,0,4,2] [] [] t36484 = true := by
  dsimp only [t36484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68071_ok]
  decide +kernel
def t36483 : CertTree := (.conflictDup 0 2 3 5)
theorem t36483_ok : checkTreeNode 11 72 8 [5,3,0,1,7,0,0,0,4,2] [] [] t36483 = true := by
  decide +kernel
def t36482 : CertTree := (.conflictDup 0 2 2 4)
theorem t36482_ok : checkTreeNode 11 72 8 [5,3,7,1,0,0,0,0,4,2] [] [] t36482 = true := by
  decide +kernel
def t36481 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t36481_ok : checkTreeNode 11 72 8 [5,3,0,1,0,0,0,0,4,2] [7] [] t36481 = true := by
  decide +kernel
def t16931 : CertTree := (.branch false t36499 [(0,t36500),(2,t36501),(4,t36502),(5,t36503),(6,t36504)])
theorem t16931_ok : checkTreeNode 11 72 7 [0,3,0,1,0,0,0,5,4,2] [] [] t16931 = true := by
  dsimp only [t16931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36499_ok,t36500_ok,t36501_ok,t36502_ok,t36503_ok,t36504_ok]
  decide +kernel
def t16930 : CertTree := (.branch false t36493 [(0,t36494),(2,t36495),(4,t36496),(5,t36497),(7,t36498)])
theorem t16930_ok : checkTreeNode 11 72 7 [0,3,0,1,0,0,5,0,4,2] [] [] t16930 = true := by
  dsimp only [t16930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36493_ok,t36494_ok,t36495_ok,t36496_ok,t36497_ok,t36498_ok]
  decide +kernel
def t16929 : CertTree := (.branch false t36487 [(0,t36488),(2,t36489),(4,t36490),(6,t36491),(7,t36492)])
theorem t16929_ok : checkTreeNode 11 72 7 [0,3,0,1,0,5,0,0,4,2] [] [] t16929 = true := by
  dsimp only [t16929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36487_ok,t36488_ok,t36489_ok,t36490_ok,t36491_ok,t36492_ok]
  decide +kernel
def t16928 : CertTree := (.branch false t36481 [(2,t36482),(4,t36483),(5,t36484),(6,t36485),(7,t36486)])
theorem t16928_ok : checkTreeNode 11 72 7 [5,3,0,1,0,0,0,0,4,2] [] [] t16928 = true := by
  dsimp only [t16928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36481_ok,t36482_ok,t36483_ok,t36484_ok,t36485_ok,t36486_ok]
  decide +kernel
def t5979 : CertTree := (.advance 8 10 t16931)
theorem t5979_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,0,5,4,2] [] [] t5979 = true := by
  dsimp only [t5979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16931_ok]
  decide +kernel
def t5978 : CertTree := (.advance 8 10 t16930)
theorem t5978_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,5,0,4,2] [] [] t5978 = true := by
  dsimp only [t5978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16930_ok]
  decide +kernel
def t5977 : CertTree := (.advance 8 10 t16929)
theorem t5977_ok : checkTreeNode 11 72 6 [0,3,0,1,0,5,0,0,4,2] [] [] t5977 = true := by
  dsimp only [t5977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16929_ok]
  decide +kernel
def t5976 : CertTree := (.conflictDup 3 5 8 10)
theorem t5976_ok : checkTreeNode 11 72 6 [0,3,0,1,5,0,0,0,4,2] [] [] t5976 = true := by
  decide +kernel
def t5975 : CertTree := (.conflictDup 2 4 8 10)
theorem t5975_ok : checkTreeNode 11 72 6 [0,3,5,1,0,0,0,0,4,2] [] [] t5975 = true := by
  decide +kernel
def t5974 : CertTree := (.advance 8 10 t16928)
theorem t5974_ok : checkTreeNode 11 72 6 [5,3,0,1,0,0,0,0,4,2] [] [] t5974 = true := by
  dsimp only [t5974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16928_ok]
  decide +kernel
def t5973 : CertTree := (.dual 30 [(1,p 0x1555544729068a310b),(2,p 0x155513c62905883109),(2,p 0x153cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t5973_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,0,0,4,2] [5] [] t5973 = true := by
  decide +kernel
def t1651 : CertTree := (.dual 30 [(1,p 0x55554a39888e520d2cb),(2,p 0x55554839878c520b249),(2,p 0x5553c739868a52071c7),(1,p 0x14948739c294a145),(9,p 0x3)] [])
theorem t1651_ok : checkTreeNode 11 72 5 [0,0,0,1,0,3,0,0,0,2] [4] [] t1651 = true := by
  decide +kernel
def t1649 : CertTree := (.branch false t5973 [(0,t5974),(2,t5975),(4,t5976),(5,t5977),(6,t5978),(7,t5979)])
theorem t1649_ok : checkTreeNode 11 72 5 [0,3,0,1,0,0,0,0,4,2] [] [] t1649 = true := by
  dsimp only [t1649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5973_ok,t5974_ok,t5975_ok,t5976_ok,t5977_ok,t5978_ok,t5979_ok]
  decide +kernel
end Pure11L72
