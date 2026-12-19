import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229821 : CertTree := (.conflictDup 2 6 6 10)
theorem t229821_ok : checkTreeNode 11 72 17 [4,11,6,13,1,8,16,7,3,2] [] [] t229821 = true := by
  decide +kernel
def t229820 : CertTree := (.dual 1 [] [])
theorem t229820_ok : checkTreeNode 11 72 17 [4,11,6,13,1,8,0,7,3,2] [16] [] t229820 = true := by
  decide +kernel
def t228449 : CertTree := (.branch false t229820 [(6,t229821)])
theorem t228449_ok : checkTreeNode 11 72 16 [4,11,6,13,1,8,0,7,3,2] [] [] t228449 = true := by
  dsimp only [t228449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229820_ok,t229821_ok]
  decide +kernel
def t228448 : CertTree := (.conflictDup 3 5 7 10)
theorem t228448_ok : checkTreeNode 11 72 16 [4,6,7,15,1,8,12,11,3,2] [] [] t228448 = true := by
  decide +kernel
def t228447 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t228447_ok : checkTreeNode 11 72 16 [4,6,7,0,1,8,12,11,3,2] [15] [] t228447 = true := by
  decide +kernel
def t228446 : CertTree := (.conflictDup 3 6 7 10)
theorem t228446_ok : checkTreeNode 11 72 16 [4,6,7,11,1,8,14,15,3,2] [] [] t228446 = true := by
  decide +kernel
def t228445 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228445_ok : checkTreeNode 11 72 16 [4,6,7,11,1,8,14,0,3,2] [15] [] t228445 = true := by
  decide +kernel
def t225774 : CertTree := (.advance 0 2 t228449)
theorem t225774_ok : checkTreeNode 11 72 15 [4,11,6,13,1,8,0,7,3,2] [] [] t225774 = true := by
  dsimp only [t225774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228449_ok]
  decide +kernel
def t225773 : CertTree := (.conflictDup 1 3 7 10)
theorem t225773_ok : checkTreeNode 11 72 15 [4,6,13,11,1,8,7,14,3,2] [] [] t225773 = true := by
  decide +kernel
def t225772 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t225772_ok : checkTreeNode 11 72 15 [4,6,13,11,1,8,7,0,3,2] [14] [] t225772 = true := by
  decide +kernel
def t225771 : CertTree := (.conflictDup 1 4 6 10)
theorem t225771_ok : checkTreeNode 11 72 15 [4,6,14,7,1,11,9,13,3,2] [] [] t225771 = true := by
  decide +kernel
def t225770 : CertTree := (.dual 7 [(1,p 0x2c518818c2)] [])
theorem t225770_ok : checkTreeNode 11 72 15 [4,6,0,7,1,11,9,13,3,2] [14] [] t225770 = true := by
  decide +kernel
def t225769 : CertTree := (.branch false t228447 [(3,t228448)])
theorem t225769_ok : checkTreeNode 11 72 15 [4,6,7,0,1,8,12,11,3,2] [] [] t225769 = true := by
  dsimp only [t225769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228447_ok,t228448_ok]
  decide +kernel
def t225768 : CertTree := (.conflictDup 2 5 7 10)
theorem t225768_ok : checkTreeNode 11 72 15 [4,6,7,11,1,8,0,14,3,2] [] [] t225768 = true := by
  decide +kernel
def t225767 : CertTree := (.branch false t228445 [(7,t228446)])
theorem t225767_ok : checkTreeNode 11 72 15 [4,6,7,11,1,8,14,0,3,2] [] [] t225767 = true := by
  dsimp only [t225767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228445_ok,t228446_ok]
  decide +kernel
def t225766 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t225766_ok : checkTreeNode 11 72 15 [4,6,7,11,1,8,0,0,3,2] [14] [] t225766 = true := by
  decide +kernel
def t220228 : CertTree := (.conflictDup 0 3 5 7)
theorem t220228_ok : checkTreeNode 11 72 14 [4,11,6,0,1,8,13,7,3,2] [] [] t220228 = true := by
  decide +kernel
def t220227 : CertTree := (.advance 3 5 t225774)
theorem t220227_ok : checkTreeNode 11 72 14 [4,11,6,13,1,8,0,7,3,2] [] [] t220227 = true := by
  dsimp only [t220227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225774_ok]
  decide +kernel
def t220226 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t220226_ok : checkTreeNode 11 72 14 [4,11,6,0,1,8,0,7,3,2] [13] [] t220226 = true := by
  decide +kernel
def t220225 : CertTree := (.dual 8 [(1,p 0x162882)] [])
theorem t220225_ok : checkTreeNode 11 72 14 [4,0,6,10,1,7,13,9,3,2] [] [] t220225 = true := by
  decide +kernel
def t220224 : CertTree := (.conflictDup 0 2 2 5)
theorem t220224_ok : checkTreeNode 11 72 14 [4,13,6,10,1,7,0,9,3,2] [] [] t220224 = true := by
  decide +kernel
def t220223 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t220223_ok : checkTreeNode 11 72 14 [4,0,6,10,1,7,0,9,3,2] [13] [] t220223 = true := by
  decide +kernel
def t220222 : CertTree := (.conflictDup 4 7 7 9)
theorem t220222_ok : checkTreeNode 11 72 14 [4,6,0,11,1,8,7,13,3,2] [] [] t220222 = true := by
  decide +kernel
def t220221 : CertTree := (.branch false t225772 [(7,t225773)])
theorem t220221_ok : checkTreeNode 11 72 14 [4,6,13,11,1,8,7,0,3,2] [] [] t220221 = true := by
  dsimp only [t220221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225772_ok,t225773_ok]
  decide +kernel
def t220220 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t220220_ok : checkTreeNode 11 72 14 [4,6,0,11,1,8,7,0,3,2] [13] [] t220220 = true := by
  decide +kernel
def t220219 : CertTree := (.conflictDup 5 7 7 10)
theorem t220219_ok : checkTreeNode 11 72 14 [4,6,0,8,1,11,7,13,3,2] [] [] t220219 = true := by
  decide +kernel
def t220218 : CertTree := (.conflictDup 1 3 4 7)
theorem t220218_ok : checkTreeNode 11 72 14 [4,6,13,8,1,11,7,0,3,2] [] [] t220218 = true := by
  decide +kernel
def t220217 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t220217_ok : checkTreeNode 11 72 14 [4,6,0,8,1,11,7,0,3,2] [13] [] t220217 = true := by
  decide +kernel
def t220216 : CertTree := (.conflictDup 3 5 7 10)
theorem t220216_ok : checkTreeNode 11 72 14 [4,6,0,13,1,7,11,9,3,2] [] [] t220216 = true := by
  decide +kernel
def t220215 : CertTree := (.conflictDup 0 3 6 9)
theorem t220215_ok : checkTreeNode 11 72 14 [4,6,13,0,1,7,11,9,3,2] [] [] t220215 = true := by
  decide +kernel
def t220214 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t220214_ok : checkTreeNode 11 72 14 [4,6,0,0,1,7,11,9,3,2] [13] [] t220214 = true := by
  decide +kernel
def t220213 : CertTree := (.conflictDup 0 3 4 7)
theorem t220213_ok : checkTreeNode 11 72 14 [4,6,11,0,1,7,13,9,3,2] [] [] t220213 = true := by
  decide +kernel
def t220212 : CertTree := (.conflictDup 3 5 7 10)
theorem t220212_ok : checkTreeNode 11 72 14 [4,6,11,13,1,7,0,9,3,2] [] [] t220212 = true := by
  decide +kernel
def t220211 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t220211_ok : checkTreeNode 11 72 14 [4,6,11,0,1,7,0,9,3,2] [13] [] t220211 = true := by
  decide +kernel
def t220210 : CertTree := (.conflictDup 5 7 7 9)
theorem t220210_ok : checkTreeNode 11 72 14 [4,6,0,11,1,7,9,13,3,2] [] [] t220210 = true := by
  decide +kernel
def t220209 : CertTree := (.conflictDup 1 3 3 6)
theorem t220209_ok : checkTreeNode 11 72 14 [4,6,13,11,1,7,9,0,3,2] [] [] t220209 = true := by
  decide +kernel
def t220208 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t220208_ok : checkTreeNode 11 72 14 [4,6,0,11,1,7,9,0,3,2] [13] [] t220208 = true := by
  decide +kernel
def t220207 : CertTree := (.conflictDup 4 6 7 10)
theorem t220207_ok : checkTreeNode 11 72 14 [4,6,0,7,1,13,11,9,3,2] [] [] t220207 = true := by
  decide +kernel
def t220206 : CertTree := (.conflictDup 0 3 6 9)
theorem t220206_ok : checkTreeNode 11 72 14 [4,6,13,7,1,0,11,9,3,2] [] [] t220206 = true := by
  decide +kernel
def t220205 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t220205_ok : checkTreeNode 11 72 14 [4,6,0,7,1,0,11,9,3,2] [13] [] t220205 = true := by
  decide +kernel
def t220204 : CertTree := (.conflictDup 1 5 6 9)
theorem t220204_ok : checkTreeNode 11 72 14 [4,6,11,7,1,0,13,9,3,2] [] [] t220204 = true := by
  decide +kernel
def t220203 : CertTree := (.conflictDup 4 6 7 10)
theorem t220203_ok : checkTreeNode 11 72 14 [4,6,11,7,1,13,0,9,3,2] [] [] t220203 = true := by
  decide +kernel
def t220202 : CertTree := (.dual 30 [(1,p 0x2aa9062873103186),(2,p 0x154473143188),(2,p 0x79e318a),(1,p 0x1e318c)] [])
theorem t220202_ok : checkTreeNode 11 72 14 [4,6,11,7,1,0,0,9,3,2] [13] [] t220202 = true := by
  decide +kernel
def t220201 : CertTree := (.branch false t225770 [(2,t225771)])
theorem t220201_ok : checkTreeNode 11 72 14 [4,6,0,7,1,11,9,13,3,2] [] [] t220201 = true := by
  dsimp only [t220201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225770_ok,t225771_ok]
  decide +kernel
def t220200 : CertTree := (.conflictDup 2 4 5 7)
theorem t220200_ok : checkTreeNode 11 72 14 [4,6,13,7,1,11,9,0,3,2] [] [] t220200 = true := by
  decide +kernel
def t220199 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t220199_ok : checkTreeNode 11 72 14 [4,6,0,7,1,11,9,0,3,2] [13] [] t220199 = true := by
  decide +kernel
def t220198 : CertTree := (.advance 7 9 t225769)
theorem t220198_ok : checkTreeNode 11 72 14 [4,6,7,0,1,8,12,11,3,2] [] [] t220198 = true := by
  dsimp only [t220198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225769_ok]
  decide +kernel
def t220197 : CertTree := (.branch false t225766 [(6,t225767),(7,t225768)])
theorem t220197_ok : checkTreeNode 11 72 14 [4,6,7,11,1,8,0,0,3,2] [] [] t220197 = true := by
  dsimp only [t220197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225766_ok,t225767_ok,t225768_ok]
  decide +kernel
def t207468 : CertTree := (.branch false t220226 [(3,t220227),(6,t220228)])
theorem t207468_ok : checkTreeNode 11 72 13 [4,11,6,0,1,8,0,7,3,2] [] [] t207468 = true := by
  dsimp only [t207468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220226_ok,t220227_ok,t220228_ok]
  decide +kernel
def t207467 : CertTree := (.conflictDup 5 7 7 10)
theorem t207467_ok : checkTreeNode 11 72 13 [4,0,6,8,1,10,7,12,3,2] [] [] t207467 = true := by
  decide +kernel
def t207466 : CertTree := (.conflictDup 1 3 4 7)
theorem t207466_ok : checkTreeNode 11 72 13 [4,12,6,8,1,10,7,0,3,2] [] [] t207466 = true := by
  decide +kernel
def t207465 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t207465_ok : checkTreeNode 11 72 13 [4,0,6,8,1,10,7,0,3,2] [12] [] t207465 = true := by
  decide +kernel
def t207464 : CertTree := (.branch false t220223 [(1,t220224),(6,t220225)])
theorem t207464_ok : checkTreeNode 11 72 13 [4,0,6,10,1,7,0,9,3,2] [] [] t207464 = true := by
  dsimp only [t207464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220223_ok,t220224_ok,t220225_ok]
  decide +kernel
def t207463 : CertTree := (.conflictDup 2 6 6 10)
theorem t207463_ok : checkTreeNode 11 72 13 [4,9,6,12,1,7,10,11,3,2] [] [] t207463 = true := by
  decide +kernel
def t207462 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207462_ok : checkTreeNode 11 72 13 [4,9,6,0,1,7,10,11,3,2] [12] [] t207462 = true := by
  decide +kernel
def t207461 : CertTree := (.conflictDup 2 6 6 9)
theorem t207461_ok : checkTreeNode 11 72 13 [4,0,6,7,1,10,9,12,3,2] [] [] t207461 = true := by
  decide +kernel
def t207460 : CertTree := (.conflictDup 1 3 3 6)
theorem t207460_ok : checkTreeNode 11 72 13 [4,12,6,7,1,10,9,0,3,2] [] [] t207460 = true := by
  decide +kernel
def t207459 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t207459_ok : checkTreeNode 11 72 13 [4,0,6,7,1,10,9,0,3,2] [12] [] t207459 = true := by
  decide +kernel
def t207458 : CertTree := (.conflictDup 3 6 7 10)
theorem t207458_ok : checkTreeNode 11 72 13 [4,0,6,7,1,9,11,12,3,2] [] [] t207458 = true := by
  decide +kernel
def t207457 : CertTree := (.dual 10002 [(1667,p 0x2a520e)] [])
theorem t207457_ok : checkTreeNode 11 72 13 [4,12,6,7,1,9,11,0,3,2] [] [] t207457 = true := by
  decide +kernel
def t207456 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t207456_ok : checkTreeNode 11 72 13 [4,0,6,7,1,9,11,0,3,2] [12] [] t207456 = true := by
  decide +kernel
def t207455 : CertTree := (.conflictDup 0 3 7 10)
theorem t207455_ok : checkTreeNode 11 72 13 [4,7,6,0,1,8,10,12,3,2] [] [] t207455 = true := by
  decide +kernel
def t207454 : CertTree := (.conflictDup 2 4 5 7)
theorem t207454_ok : checkTreeNode 11 72 13 [4,7,6,12,1,8,10,0,3,2] [] [] t207454 = true := by
  decide +kernel
def t207453 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t207453_ok : checkTreeNode 11 72 13 [4,7,6,0,1,8,10,0,3,2] [12] [] t207453 = true := by
  decide +kernel
def t207452 : CertTree := (.branch false t220220 [(2,t220221),(7,t220222)])
theorem t207452_ok : checkTreeNode 11 72 13 [4,6,0,11,1,8,7,0,3,2] [] [] t207452 = true := by
  dsimp only [t207452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220220_ok,t220221_ok,t220222_ok]
  decide +kernel
def t207451 : CertTree := (.conflictDup 1 3 7 10)
theorem t207451_ok : checkTreeNode 11 72 13 [4,6,11,0,1,8,7,12,3,2] [] [] t207451 = true := by
  decide +kernel
def t207450 : CertTree := (.conflictDup 0 3 3 6)
theorem t207450_ok : checkTreeNode 11 72 13 [4,6,11,12,1,8,7,0,3,2] [] [] t207450 = true := by
  decide +kernel
def t207449 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t207449_ok : checkTreeNode 11 72 13 [4,6,11,0,1,8,7,0,3,2] [12] [] t207449 = true := by
  decide +kernel
def t207448 : CertTree := (.conflictDup 3 6 6 9)
theorem t207448_ok : checkTreeNode 11 72 13 [4,6,0,8,1,12,7,11,3,2] [] [] t207448 = true := by
  decide +kernel
def t207447 : CertTree := (.conflictDup 2 5 6 9)
theorem t207447_ok : checkTreeNode 11 72 13 [4,6,12,8,1,0,7,11,3,2] [] [] t207447 = true := by
  decide +kernel
def t207446 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t207446_ok : checkTreeNode 11 72 13 [4,6,0,8,1,0,7,11,3,2] [12] [] t207446 = true := by
  decide +kernel
def t207445 : CertTree := (.branch false t220217 [(2,t220218),(7,t220219)])
theorem t207445_ok : checkTreeNode 11 72 13 [4,6,0,8,1,11,7,0,3,2] [] [] t207445 = true := by
  dsimp only [t207445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220217_ok,t220218_ok,t220219_ok]
  decide +kernel
def t207444 : CertTree := (.conflictDup 1 3 7 10)
theorem t207444_ok : checkTreeNode 11 72 13 [4,6,11,8,1,0,7,12,3,2] [] [] t207444 = true := by
  decide +kernel
def t207443 : CertTree := (.conflictDup 2 4 5 7)
theorem t207443_ok : checkTreeNode 11 72 13 [4,6,11,8,1,12,7,0,3,2] [] [] t207443 = true := by
  decide +kernel
def t207442 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t207442_ok : checkTreeNode 11 72 13 [4,6,11,8,1,0,7,0,3,2] [12] [] t207442 = true := by
  decide +kernel
def t207441 : CertTree := (.branch false t220214 [(2,t220215),(3,t220216)])
theorem t207441_ok : checkTreeNode 11 72 13 [4,6,0,0,1,7,11,9,3,2] [] [] t207441 = true := by
  dsimp only [t207441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220214_ok,t220215_ok,t220216_ok]
  decide +kernel
def t207440 : CertTree := (.branch false t220211 [(3,t220212),(6,t220213)])
theorem t207440_ok : checkTreeNode 11 72 13 [4,6,11,0,1,7,0,9,3,2] [] [] t207440 = true := by
  dsimp only [t207440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220211_ok,t220212_ok,t220213_ok]
  decide +kernel
def t207439 : CertTree := (.branch false t220208 [(2,t220209),(7,t220210)])
theorem t207439_ok : checkTreeNode 11 72 13 [4,6,0,11,1,7,9,0,3,2] [] [] t207439 = true := by
  dsimp only [t207439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220208_ok,t220209_ok,t220210_ok]
  decide +kernel
def t207438 : CertTree := (.conflictDup 0 3 5 7)
theorem t207438_ok : checkTreeNode 11 72 13 [4,6,9,0,1,7,12,11,3,2] [] [] t207438 = true := by
  decide +kernel
def t207437 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t207437_ok : checkTreeNode 11 72 13 [4,6,9,12,1,7,0,11,3,2] [] [] t207437 = true := by
  decide +kernel
def t207436 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t207436_ok : checkTreeNode 11 72 13 [4,6,9,0,1,7,0,11,3,2] [12] [] t207436 = true := by
  decide +kernel
def t207435 : CertTree := (.branch false t220205 [(2,t220206),(5,t220207)])
theorem t207435_ok : checkTreeNode 11 72 13 [4,6,0,7,1,0,11,9,3,2] [] [] t207435 = true := by
  dsimp only [t207435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220205_ok,t220206_ok,t220207_ok]
  decide +kernel
def t207434 : CertTree := (.branch false t220202 [(5,t220203),(6,t220204)])
theorem t207434_ok : checkTreeNode 11 72 13 [4,6,11,7,1,0,0,9,3,2] [] [] t207434 = true := by
  dsimp only [t207434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220202_ok,t220203_ok,t220204_ok]
  decide +kernel
def t207433 : CertTree := (.conflictDup 3 6 6 8)
theorem t207433_ok : checkTreeNode 11 72 13 [4,6,0,7,1,12,9,11,3,2] [] [] t207433 = true := by
  decide +kernel
def t207432 : CertTree := (.conflictDup 1 4 6 10)
theorem t207432_ok : checkTreeNode 11 72 13 [4,6,12,7,1,0,9,11,3,2] [] [] t207432 = true := by
  decide +kernel
def t207431 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t207431_ok : checkTreeNode 11 72 13 [4,6,0,7,1,0,9,11,3,2] [12] [] t207431 = true := by
  decide +kernel
def t207430 : CertTree := (.branch false t220199 [(2,t220200),(7,t220201)])
theorem t207430_ok : checkTreeNode 11 72 13 [4,6,0,7,1,11,9,0,3,2] [] [] t207430 = true := by
  dsimp only [t207430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220199_ok,t220200_ok,t220201_ok]
  decide +kernel
def t207429 : CertTree := (.conflictDup 1 3 7 10)
theorem t207429_ok : checkTreeNode 11 72 13 [4,6,11,7,1,0,9,12,3,2] [] [] t207429 = true := by
  decide +kernel
def t207428 : CertTree := (.conflictDup 0 3 5 7)
theorem t207428_ok : checkTreeNode 11 72 13 [4,6,11,7,1,12,9,0,3,2] [] [] t207428 = true := by
  decide +kernel
def t207427 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207427_ok : checkTreeNode 11 72 13 [4,6,11,7,1,0,9,0,3,2] [12] [] t207427 = true := by
  decide +kernel
def t207426 : CertTree := (.conflictDup 2 5 7 10)
theorem t207426_ok : checkTreeNode 11 72 13 [4,6,9,7,1,0,11,12,3,2] [] [] t207426 = true := by
  decide +kernel
def t207425 : CertTree := (.conflictDup 1 5 5 7)
theorem t207425_ok : checkTreeNode 11 72 13 [4,6,9,7,1,12,11,0,3,2] [] [] t207425 = true := by
  decide +kernel
def t207424 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207424_ok : checkTreeNode 11 72 13 [4,6,9,7,1,0,11,0,3,2] [12] [] t207424 = true := by
  decide +kernel
def t207423 : CertTree := (.advance 1 3 t220198)
theorem t207423_ok : checkTreeNode 11 72 13 [4,6,7,0,1,8,12,11,3,2] [] [] t207423 = true := by
  dsimp only [t207423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220198_ok]
  decide +kernel
def t207422 : CertTree := (.conflictDup 1 3 3 5)
theorem t207422_ok : checkTreeNode 11 72 13 [4,6,7,12,1,8,0,11,3,2] [] [] t207422 = true := by
  decide +kernel
def t207421 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t207421_ok : checkTreeNode 11 72 13 [4,6,7,0,1,8,0,11,3,2] [12] [] t207421 = true := by
  decide +kernel
def t207420 : CertTree := (.conflictDup 0 3 7 10)
theorem t207420_ok : checkTreeNode 11 72 13 [4,6,7,0,1,8,11,12,3,2] [] [] t207420 = true := by
  decide +kernel
def t207419 : CertTree := (.conflictDup 2 4 5 7)
theorem t207419_ok : checkTreeNode 11 72 13 [4,6,7,12,1,8,11,0,3,2] [] [] t207419 = true := by
  decide +kernel
def t207418 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t207418_ok : checkTreeNode 11 72 13 [4,6,7,0,1,8,11,0,3,2] [12] [] t207418 = true := by
  decide +kernel
def t207417 : CertTree := (.advance 1 3 t220197)
theorem t207417_ok : checkTreeNode 11 72 13 [4,6,7,11,1,8,0,0,3,2] [] [] t207417 = true := by
  dsimp only [t207417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220197_ok]
  decide +kernel
def t183043 : CertTree := (.dual 10002 [(1667,p 0xd18830e1882),(3333,p 0x1084)] [])
theorem t183043_ok : checkTreeNode 11 72 12 [4,0,6,0,1,8,11,7,3,2] [] [] t183043 = true := by
  decide +kernel
def t183042 : CertTree := (.conflictDup 3 5 7 10)
theorem t183042_ok : checkTreeNode 11 72 12 [4,0,6,11,1,8,0,7,3,2] [] [] t183042 = true := by
  decide +kernel
def t183041 : CertTree := (.advance 7 10 t207468)
theorem t183041_ok : checkTreeNode 11 72 12 [4,11,6,0,1,8,0,7,3,2] [] [] t183041 = true := by
  dsimp only [t183041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207468_ok]
  decide +kernel
def t183040 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t183040_ok : checkTreeNode 11 72 12 [4,0,6,0,1,8,0,7,3,2] [11] [] t183040 = true := by
  decide +kernel
def t183039 : CertTree := (.branch false t207465 [(1,t207466),(7,t207467)])
theorem t183039_ok : checkTreeNode 11 72 12 [4,0,6,8,1,10,7,0,3,2] [] [] t183039 = true := by
  dsimp only [t183039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207465_ok,t207466_ok,t207467_ok]
  decide +kernel
def t183038 : CertTree := (.conflictDup 5 7 7 10)
theorem t183038_ok : checkTreeNode 11 72 12 [4,8,6,0,1,9,7,11,3,2] [] [] t183038 = true := by
  decide +kernel
def t183037 : CertTree := (.conflictDup 2 4 4 7)
theorem t183037_ok : checkTreeNode 11 72 12 [4,8,6,11,1,9,7,0,3,2] [] [] t183037 = true := by
  decide +kernel
def t183036 : CertTree := (.dual 13 [(1,p 0x15290714830a41478e41862082902)] [])
theorem t183036_ok : checkTreeNode 11 72 12 [4,8,6,0,1,9,7,0,3,2] [11] [] t183036 = true := by
  decide +kernel
def t183035 : CertTree := (.conflictDup 2 5 7 10)
theorem t183035_ok : checkTreeNode 11 72 12 [4,8,6,9,1,0,7,11,3,2] [] [] t183035 = true := by
  decide +kernel
def t183034 : CertTree := (.conflictDup 0 3 5 7)
theorem t183034_ok : checkTreeNode 11 72 12 [4,8,6,9,1,11,7,0,3,2] [] [] t183034 = true := by
  decide +kernel
def t183033 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183033_ok : checkTreeNode 11 72 12 [4,8,6,9,1,0,7,0,3,2] [11] [] t183033 = true := by
  decide +kernel
def t183032 : CertTree := (.conflictDup 3 5 7 9)
theorem t183032_ok : checkTreeNode 11 72 12 [4,0,6,11,1,7,10,9,3,2] [] [] t183032 = true := by
  decide +kernel
def t183031 : CertTree := (.conflictDup 1 3 5 7)
theorem t183031_ok : checkTreeNode 11 72 12 [4,11,6,0,1,7,10,9,3,2] [] [] t183031 = true := by
  decide +kernel
def t183030 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t183030_ok : checkTreeNode 11 72 12 [4,0,6,0,1,7,10,9,3,2] [11] [] t183030 = true := by
  decide +kernel
def t183029 : CertTree := (.advance 7 9 t207464)
theorem t183029_ok : checkTreeNode 11 72 12 [4,0,6,10,1,7,0,9,3,2] [] [] t183029 = true := by
  dsimp only [t183029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207464_ok]
  decide +kernel
def t183028 : CertTree := (.conflictDup 3 6 6 8)
theorem t183028_ok : checkTreeNode 11 72 12 [4,0,6,11,1,7,9,10,3,2] [] [] t183028 = true := by
  decide +kernel
def t183027 : CertTree := (.conflictDup 0 2 7 10)
theorem t183027_ok : checkTreeNode 11 72 12 [4,11,6,0,1,7,9,10,3,2] [] [] t183027 = true := by
  decide +kernel
def t183026 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t183026_ok : checkTreeNode 11 72 12 [4,0,6,0,1,7,9,10,3,2] [11] [] t183026 = true := by
  decide +kernel
def t183025 : CertTree := (.conflictDup 2 5 7 10)
theorem t183025_ok : checkTreeNode 11 72 12 [4,0,6,9,1,7,0,11,3,2] [] [] t183025 = true := by
  decide +kernel
def t183024 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051a3082),(1111,p 0x29080e1882)] [])
theorem t183024_ok : checkTreeNode 11 72 12 [4,0,6,9,1,7,11,0,3,2] [] [] t183024 = true := by
  decide +kernel
def t183023 : CertTree := (.conflictDup 1 3 3 6)
theorem t183023_ok : checkTreeNode 11 72 12 [4,11,6,9,1,7,0,0,3,2] [] [] t183023 = true := by
  decide +kernel
def t183022 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t183022_ok : checkTreeNode 11 72 12 [4,0,6,9,1,7,0,0,3,2] [11] [] t183022 = true := by
  decide +kernel
def t183021 : CertTree := (.branch false t207462 [(3,t207463)])
theorem t183021_ok : checkTreeNode 11 72 12 [4,9,6,0,1,7,10,11,3,2] [] [] t183021 = true := by
  dsimp only [t183021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207462_ok,t207463_ok]
  decide +kernel
def t183020 : CertTree := (.conflictDup 2 4 5 7)
theorem t183020_ok : checkTreeNode 11 72 12 [4,9,6,11,1,7,10,0,3,2] [] [] t183020 = true := by
  decide +kernel
def t183019 : CertTree := (.dual 13 [(1,p 0x15290714830a41478e41862082902)] [])
theorem t183019_ok : checkTreeNode 11 72 12 [4,9,6,0,1,7,10,0,3,2] [11] [] t183019 = true := by
  decide +kernel
def t183018 : CertTree := (.branch false t207459 [(1,t207460),(7,t207461)])
theorem t183018_ok : checkTreeNode 11 72 12 [4,0,6,7,1,10,9,0,3,2] [] [] t183018 = true := by
  dsimp only [t183018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207459_ok,t207460_ok,t207461_ok]
  decide +kernel
def t183017 : CertTree := (.conflictDup 2 5 7 9)
theorem t183017_ok : checkTreeNode 11 72 12 [4,0,6,7,1,9,0,11,3,2] [] [] t183017 = true := by
  decide +kernel
def t183016 : CertTree := (.branch false t207456 [(1,t207457),(7,t207458)])
theorem t183016_ok : checkTreeNode 11 72 12 [4,0,6,7,1,9,11,0,3,2] [] [] t183016 = true := by
  dsimp only [t183016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207456_ok,t207457_ok,t207458_ok]
  decide +kernel
def t183015 : CertTree := (.conflictDup 1 3 3 6)
theorem t183015_ok : checkTreeNode 11 72 12 [4,11,6,7,1,9,0,0,3,2] [] [] t183015 = true := by
  decide +kernel
def t183014 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t183014_ok : checkTreeNode 11 72 12 [4,0,6,7,1,9,0,0,3,2] [11] [] t183014 = true := by
  decide +kernel
def t183013 : CertTree := (.branch false t207453 [(3,t207454),(7,t207455)])
theorem t183013_ok : checkTreeNode 11 72 12 [4,7,6,0,1,8,10,0,3,2] [] [] t183013 = true := by
  dsimp only [t183013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207453_ok,t207454_ok,t207455_ok]
  decide +kernel
def t183012 : CertTree := (.conflictDup 4 7 7 10)
theorem t183012_ok : checkTreeNode 11 72 12 [4,6,0,0,1,8,7,11,3,2] [] [] t183012 = true := by
  decide +kernel
def t183011 : CertTree := (.advance 3 5 t207452)
theorem t183011_ok : checkTreeNode 11 72 12 [4,6,0,11,1,8,7,0,3,2] [] [] t183011 = true := by
  dsimp only [t183011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207452_ok]
  decide +kernel
def t183010 : CertTree := (.branch false t207449 [(3,t207450),(7,t207451)])
theorem t183010_ok : checkTreeNode 11 72 12 [4,6,11,0,1,8,7,0,3,2] [] [] t183010 = true := by
  dsimp only [t183010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207449_ok,t207450_ok,t207451_ok]
  decide +kernel
def t183009 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t183009_ok : checkTreeNode 11 72 12 [4,6,0,0,1,8,7,0,3,2] [11] [] t183009 = true := by
  decide +kernel
def t183008 : CertTree := (.branch false t207446 [(2,t207447),(5,t207448)])
theorem t183008_ok : checkTreeNode 11 72 12 [4,6,0,8,1,0,7,11,3,2] [] [] t183008 = true := by
  dsimp only [t183008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207446_ok,t207447_ok,t207448_ok]
  decide +kernel
def t183007 : CertTree := (.advance 4 6 t207445)
theorem t183007_ok : checkTreeNode 11 72 12 [4,6,0,8,1,11,7,0,3,2] [] [] t183007 = true := by
  dsimp only [t183007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207445_ok]
  decide +kernel
def t183006 : CertTree := (.branch false t207442 [(5,t207443),(7,t207444)])
theorem t183006_ok : checkTreeNode 11 72 12 [4,6,11,8,1,0,7,0,3,2] [] [] t183006 = true := by
  dsimp only [t183006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207442_ok,t207443_ok,t207444_ok]
  decide +kernel
def t183005 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t183005_ok : checkTreeNode 11 72 12 [4,6,0,8,1,0,7,0,3,2] [11] [] t183005 = true := by
  decide +kernel
def t183004 : CertTree := (.advance 7 9 t207441)
theorem t183004_ok : checkTreeNode 11 72 12 [4,6,0,0,1,7,11,9,3,2] [] [] t183004 = true := by
  dsimp only [t183004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207441_ok]
  decide +kernel
def t183003 : CertTree := (.conflictDup 3 5 7 9)
theorem t183003_ok : checkTreeNode 11 72 12 [4,6,0,11,1,7,0,9,3,2] [] [] t183003 = true := by
  decide +kernel
def t183002 : CertTree := (.advance 7 9 t207440)
theorem t183002_ok : checkTreeNode 11 72 12 [4,6,11,0,1,7,0,9,3,2] [] [] t183002 = true := by
  dsimp only [t183002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207440_ok]
  decide +kernel
def t183001 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t183001_ok : checkTreeNode 11 72 12 [4,6,0,0,1,7,0,9,3,2] [11] [] t183001 = true := by
  decide +kernel
def t183000 : CertTree := (.conflictDup 5 7 7 10)
theorem t183000_ok : checkTreeNode 11 72 12 [4,6,0,0,1,7,9,11,3,2] [] [] t183000 = true := by
  decide +kernel
def t182999 : CertTree := (.advance 3 5 t207439)
theorem t182999_ok : checkTreeNode 11 72 12 [4,6,0,11,1,7,9,0,3,2] [] [] t182999 = true := by
  dsimp only [t182999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207439_ok]
  decide +kernel
def t182998 : CertTree := (.conflictDup 1 3 4 7)
theorem t182998_ok : checkTreeNode 11 72 12 [4,6,11,0,1,7,9,0,3,2] [] [] t182998 = true := by
  decide +kernel
def t182997 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t182997_ok : checkTreeNode 11 72 12 [4,6,0,0,1,7,9,0,3,2] [11] [] t182997 = true := by
  decide +kernel
def t182996 : CertTree := (.branch false t207436 [(3,t207437),(6,t207438)])
theorem t182996_ok : checkTreeNode 11 72 12 [4,6,9,0,1,7,0,11,3,2] [] [] t182996 = true := by
  dsimp only [t182996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207436_ok,t207437_ok,t207438_ok]
  decide +kernel
def t182995 : CertTree := (.conflictDup 0 3 4 7)
theorem t182995_ok : checkTreeNode 11 72 12 [4,6,9,0,1,7,11,0,3,2] [] [] t182995 = true := by
  decide +kernel
def t182994 : CertTree := (.conflictDup 0 3 3 6)
theorem t182994_ok : checkTreeNode 11 72 12 [4,6,9,11,1,7,0,0,3,2] [] [] t182994 = true := by
  decide +kernel
def t182993 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39478c41862083102),(858,p 0x2a78e73073943108),(571,p 0x4210)] [])
theorem t182993_ok : checkTreeNode 11 72 12 [4,6,9,0,1,7,0,0,3,2] [11] [] t182993 = true := by
  decide +kernel
def t182992 : CertTree := (.advance 7 9 t207435)
theorem t182992_ok : checkTreeNode 11 72 12 [4,6,0,7,1,0,11,9,3,2] [] [] t182992 = true := by
  dsimp only [t182992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207435_ok]
  decide +kernel
def t182991 : CertTree := (.conflictDup 4 6 7 9)
theorem t182991_ok : checkTreeNode 11 72 12 [4,6,0,7,1,11,0,9,3,2] [] [] t182991 = true := by
  decide +kernel
def t182990 : CertTree := (.advance 7 9 t207434)
theorem t182990_ok : checkTreeNode 11 72 12 [4,6,11,7,1,0,0,9,3,2] [] [] t182990 = true := by
  dsimp only [t182990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207434_ok]
  decide +kernel
def t182989 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t182989_ok : checkTreeNode 11 72 12 [4,6,0,7,1,0,0,9,3,2] [11] [] t182989 = true := by
  decide +kernel
def t182988 : CertTree := (.branch false t207431 [(2,t207432),(5,t207433)])
theorem t182988_ok : checkTreeNode 11 72 12 [4,6,0,7,1,0,9,11,3,2] [] [] t182988 = true := by
  dsimp only [t182988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207431_ok,t207432_ok,t207433_ok]
  decide +kernel
def t182987 : CertTree := (.advance 4 6 t207430)
theorem t182987_ok : checkTreeNode 11 72 12 [4,6,0,7,1,11,9,0,3,2] [] [] t182987 = true := by
  dsimp only [t182987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207430_ok]
  decide +kernel
def t182986 : CertTree := (.branch false t207427 [(5,t207428),(7,t207429)])
theorem t182986_ok : checkTreeNode 11 72 12 [4,6,11,7,1,0,9,0,3,2] [] [] t182986 = true := by
  dsimp only [t182986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207427_ok,t207428_ok,t207429_ok]
  decide +kernel
def t182985 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182985_ok : checkTreeNode 11 72 12 [4,6,0,7,1,0,9,0,3,2] [11] [] t182985 = true := by
  decide +kernel
def t182984 : CertTree := (.conflictDup 2 4 7 10)
theorem t182984_ok : checkTreeNode 11 72 12 [4,6,9,7,1,0,0,11,3,2] [] [] t182984 = true := by
  decide +kernel
def t182983 : CertTree := (.branch false t207424 [(5,t207425),(7,t207426)])
theorem t182983_ok : checkTreeNode 11 72 12 [4,6,9,7,1,0,11,0,3,2] [] [] t182983 = true := by
  dsimp only [t182983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207424_ok,t207425_ok,t207426_ok]
  decide +kernel
def t182982 : CertTree := (.conflictDup 0 3 3 6)
theorem t182982_ok : checkTreeNode 11 72 12 [4,6,9,7,1,11,0,0,3,2] [] [] t182982 = true := by
  decide +kernel
def t182981 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t182981_ok : checkTreeNode 11 72 12 [4,6,9,7,1,0,0,0,3,2] [11] [] t182981 = true := by
  decide +kernel
def t182980 : CertTree := (.branch false t207421 [(3,t207422),(6,t207423)])
theorem t182980_ok : checkTreeNode 11 72 12 [4,6,7,0,1,8,0,11,3,2] [] [] t182980 = true := by
  dsimp only [t182980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207421_ok,t207422_ok,t207423_ok]
  decide +kernel
def t182979 : CertTree := (.branch false t207418 [(3,t207419),(7,t207420)])
theorem t182979_ok : checkTreeNode 11 72 12 [4,6,7,0,1,8,11,0,3,2] [] [] t182979 = true := by
  dsimp only [t182979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207418_ok,t207419_ok,t207420_ok]
  decide +kernel
def t182978 : CertTree := (.advance 3 5 t207417)
theorem t182978_ok : checkTreeNode 11 72 12 [4,6,7,11,1,8,0,0,3,2] [] [] t182978 = true := by
  dsimp only [t182978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207417_ok]
  decide +kernel
def t182977 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39478c41862083102),(858,p 0x2a78e73073943108),(571,p 0x4210)] [])
theorem t182977_ok : checkTreeNode 11 72 12 [4,6,7,0,1,8,0,0,3,2] [11] [] t182977 = true := by
  decide +kernel
def t150129 : CertTree := (.branch false t183040 [(1,t183041),(3,t183042),(6,t183043)])
theorem t150129_ok : checkTreeNode 11 72 11 [4,0,6,0,1,8,0,7,3,2] [] [] t150129 = true := by
  dsimp only [t150129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183040_ok,t183041_ok,t183042_ok,t183043_ok]
  decide +kernel
def t150128 : CertTree := (.conflictDup 5 7 7 10)
theorem t150128_ok : checkTreeNode 11 72 11 [4,0,6,0,1,8,7,10,3,2] [] [] t150128 = true := by
  decide +kernel
def t150127 : CertTree := (.conflictDup 2 4 4 7)
theorem t150127_ok : checkTreeNode 11 72 11 [4,0,6,10,1,8,7,0,3,2] [] [] t150127 = true := by
  decide +kernel
def t150126 : CertTree := (.conflictDup 1 3 4 7)
theorem t150126_ok : checkTreeNode 11 72 11 [4,10,6,0,1,8,7,0,3,2] [] [] t150126 = true := by
  decide +kernel
def t150125 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t150125_ok : checkTreeNode 11 72 11 [4,0,6,0,1,8,7,0,3,2] [10] [] t150125 = true := by
  decide +kernel
def t150124 : CertTree := (.conflictDup 2 5 7 10)
theorem t150124_ok : checkTreeNode 11 72 11 [4,0,6,8,1,0,7,10,3,2] [] [] t150124 = true := by
  decide +kernel
def t150123 : CertTree := (.advance 4 6 t183039)
theorem t150123_ok : checkTreeNode 11 72 11 [4,0,6,8,1,10,7,0,3,2] [] [] t150123 = true := by
  dsimp only [t150123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183039_ok]
  decide +kernel
def t150122 : CertTree := (.conflictDup 0 2 2 4)
theorem t150122_ok : checkTreeNode 11 72 11 [4,10,6,8,1,0,7,0,3,2] [] [] t150122 = true := by
  decide +kernel
def t150121 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t150121_ok : checkTreeNode 11 72 11 [4,0,6,8,1,0,7,0,3,2] [10] [] t150121 = true := by
  decide +kernel
def t150120 : CertTree := (.branch false t183036 [(3,t183037),(7,t183038)])
theorem t150120_ok : checkTreeNode 11 72 11 [4,8,6,0,1,9,7,0,3,2] [] [] t150120 = true := by
  dsimp only [t150120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183036_ok,t183037_ok,t183038_ok]
  decide +kernel
def t150119 : CertTree := (.branch false t183033 [(5,t183034),(7,t183035)])
theorem t150119_ok : checkTreeNode 11 72 11 [4,8,6,9,1,0,7,0,3,2] [] [] t150119 = true := by
  dsimp only [t150119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183033_ok,t183034_ok,t183035_ok]
  decide +kernel
def t150118 : CertTree := (.branch false t183030 [(1,t183031),(3,t183032)])
theorem t150118_ok : checkTreeNode 11 72 11 [4,0,6,0,1,7,10,9,3,2] [] [] t150118 = true := by
  dsimp only [t150118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183030_ok,t183031_ok,t183032_ok]
  decide +kernel
def t150117 : CertTree := (.advance 3 5 t183029)
theorem t150117_ok : checkTreeNode 11 72 11 [4,0,6,10,1,7,0,9,3,2] [] [] t150117 = true := by
  dsimp only [t150117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183029_ok]
  decide +kernel
def t150116 : CertTree := (.conflictDup 0 2 7 10)
theorem t150116_ok : checkTreeNode 11 72 11 [4,10,6,0,1,7,0,9,3,2] [] [] t150116 = true := by
  decide +kernel
def t150115 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t150115_ok : checkTreeNode 11 72 11 [4,0,6,0,1,7,0,9,3,2] [10] [] t150115 = true := by
  decide +kernel
def t150114 : CertTree := (.branch false t183026 [(1,t183027),(3,t183028)])
theorem t150114_ok : checkTreeNode 11 72 11 [4,0,6,0,1,7,9,10,3,2] [] [] t150114 = true := by
  dsimp only [t150114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183026_ok,t183027_ok,t183028_ok]
  decide +kernel
def t150113 : CertTree := (.conflictDup 2 4 5 7)
theorem t150113_ok : checkTreeNode 11 72 11 [4,0,6,10,1,7,9,0,3,2] [] [] t150113 = true := by
  decide +kernel
def t150112 : CertTree := (.conflictDup 1 3 5 7)
theorem t150112_ok : checkTreeNode 11 72 11 [4,10,6,0,1,7,9,0,3,2] [] [] t150112 = true := by
  decide +kernel
def t150111 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t150111_ok : checkTreeNode 11 72 11 [4,0,6,0,1,7,9,0,3,2] [10] [] t150111 = true := by
  decide +kernel
def t150110 : CertTree := (.branch false t183022 [(1,t183023),(6,t183024),(7,t183025)])
theorem t150110_ok : checkTreeNode 11 72 11 [4,0,6,9,1,7,0,0,3,2] [] [] t150110 = true := by
  dsimp only [t150110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183022_ok,t183023_ok,t183024_ok,t183025_ok]
  decide +kernel
def t150109 : CertTree := (.conflictDup 1 3 7 10)
theorem t150109_ok : checkTreeNode 11 72 11 [4,9,6,0,1,7,0,10,3,2] [] [] t150109 = true := by
  decide +kernel
def t150108 : CertTree := (.branch false t183019 [(3,t183020),(7,t183021)])
theorem t150108_ok : checkTreeNode 11 72 11 [4,9,6,0,1,7,10,0,3,2] [] [] t150108 = true := by
  dsimp only [t150108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183019_ok,t183020_ok,t183021_ok]
  decide +kernel
def t150107 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t150107_ok : checkTreeNode 11 72 11 [4,9,6,10,1,7,0,0,3,2] [] [] t150107 = true := by
  decide +kernel
def t150106 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t150106_ok : checkTreeNode 11 72 11 [4,9,6,0,1,7,0,0,3,2] [10] [] t150106 = true := by
  decide +kernel
def t150105 : CertTree := (.conflictDup 2 4 7 9)
theorem t150105_ok : checkTreeNode 11 72 11 [4,0,6,7,1,0,9,10,3,2] [] [] t150105 = true := by
  decide +kernel
def t150104 : CertTree := (.advance 4 6 t183018)
theorem t150104_ok : checkTreeNode 11 72 11 [4,0,6,7,1,10,9,0,3,2] [] [] t150104 = true := by
  dsimp only [t150104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183018_ok]
  decide +kernel
def t150103 : CertTree := (.conflictDup 0 2 2 5)
theorem t150103_ok : checkTreeNode 11 72 11 [4,10,6,7,1,0,9,0,3,2] [] [] t150103 = true := by
  decide +kernel
def t150102 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t150102_ok : checkTreeNode 11 72 11 [4,0,6,7,1,0,9,0,3,2] [10] [] t150102 = true := by
  decide +kernel
def t150101 : CertTree := (.branch false t183014 [(1,t183015),(6,t183016),(7,t183017)])
theorem t150101_ok : checkTreeNode 11 72 11 [4,0,6,7,1,9,0,0,3,2] [] [] t150101 = true := by
  dsimp only [t150101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183014_ok,t183015_ok,t183016_ok,t183017_ok]
  decide +kernel
def t150100 : CertTree := (.conflictDup 1 3 7 9)
theorem t150100_ok : checkTreeNode 11 72 11 [4,7,6,0,1,8,0,10,3,2] [] [] t150100 = true := by
  decide +kernel
def t150099 : CertTree := (.advance 0 2 t183013)
theorem t150099_ok : checkTreeNode 11 72 11 [4,7,6,0,1,8,10,0,3,2] [] [] t150099 = true := by
  dsimp only [t150099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183013_ok]
  decide +kernel
def t150098 : CertTree := (.conflictDup 0 2 3 5)
theorem t150098_ok : checkTreeNode 11 72 11 [4,7,6,10,1,8,0,0,3,2] [] [] t150098 = true := by
  decide +kernel
def t150097 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39478c41862083102),(858,p 0x2a78e73073943108),(571,p 0x4210)] [])
theorem t150097_ok : checkTreeNode 11 72 11 [4,7,6,0,1,8,0,0,3,2] [10] [] t150097 = true := by
  decide +kernel
def t150096 : CertTree := (.branch false t183009 [(2,t183010),(3,t183011),(7,t183012)])
theorem t150096_ok : checkTreeNode 11 72 11 [4,6,0,0,1,8,7,0,3,2] [] [] t150096 = true := by
  dsimp only [t150096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183009_ok,t183010_ok,t183011_ok,t183012_ok]
  decide +kernel
def t150095 : CertTree := (.branch false t183005 [(2,t183006),(5,t183007),(7,t183008)])
theorem t150095_ok : checkTreeNode 11 72 11 [4,6,0,8,1,0,7,0,3,2] [] [] t150095 = true := by
  dsimp only [t150095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183005_ok,t183006_ok,t183007_ok,t183008_ok]
  decide +kernel
def t150094 : CertTree := (.branch false t183001 [(2,t183002),(3,t183003),(6,t183004)])
theorem t150094_ok : checkTreeNode 11 72 11 [4,6,0,0,1,7,0,9,3,2] [] [] t150094 = true := by
  dsimp only [t150094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183001_ok,t183002_ok,t183003_ok,t183004_ok]
  decide +kernel
def t150093 : CertTree := (.branch false t182997 [(2,t182998),(3,t182999),(7,t183000)])
theorem t150093_ok : checkTreeNode 11 72 11 [4,6,0,0,1,7,9,0,3,2] [] [] t150093 = true := by
  dsimp only [t150093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182997_ok,t182998_ok,t182999_ok,t183000_ok]
  decide +kernel
def t150092 : CertTree := (.branch false t182993 [(3,t182994),(6,t182995),(7,t182996)])
theorem t150092_ok : checkTreeNode 11 72 11 [4,6,9,0,1,7,0,0,3,2] [] [] t150092 = true := by
  dsimp only [t150092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182993_ok,t182994_ok,t182995_ok,t182996_ok]
  decide +kernel
def t150091 : CertTree := (.branch false t182989 [(2,t182990),(5,t182991),(6,t182992)])
theorem t150091_ok : checkTreeNode 11 72 11 [4,6,0,7,1,0,0,9,3,2] [] [] t150091 = true := by
  dsimp only [t150091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182989_ok,t182990_ok,t182991_ok,t182992_ok]
  decide +kernel
def t150090 : CertTree := (.branch false t182985 [(2,t182986),(5,t182987),(7,t182988)])
theorem t150090_ok : checkTreeNode 11 72 11 [4,6,0,7,1,0,9,0,3,2] [] [] t150090 = true := by
  dsimp only [t150090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182985_ok,t182986_ok,t182987_ok,t182988_ok]
  decide +kernel
def t150089 : CertTree := (.branch false t182981 [(5,t182982),(6,t182983),(7,t182984)])
theorem t150089_ok : checkTreeNode 11 72 11 [4,6,9,7,1,0,0,0,3,2] [] [] t150089 = true := by
  dsimp only [t150089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182981_ok,t182982_ok,t182983_ok,t182984_ok]
  decide +kernel
def t150088 : CertTree := (.branch false t182977 [(3,t182978),(6,t182979),(7,t182980)])
theorem t150088_ok : checkTreeNode 11 72 11 [4,6,7,0,1,8,0,0,3,2] [] [] t150088 = true := by
  dsimp only [t150088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182977_ok,t182978_ok,t182979_ok,t182980_ok]
  decide +kernel
def t110961 : CertTree := (.advance 7 9 t150129)
theorem t110961_ok : checkTreeNode 11 72 10 [4,0,6,0,1,8,0,7,3,2] [] [] t110961 = true := by
  dsimp only [t110961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150129_ok]
  decide +kernel
def t110960 : CertTree := (.branch false t150125 [(1,t150126),(3,t150127),(7,t150128)])
theorem t110960_ok : checkTreeNode 11 72 10 [4,0,6,0,1,8,7,0,3,2] [] [] t110960 = true := by
  dsimp only [t110960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150125_ok,t150126_ok,t150127_ok,t150128_ok]
  decide +kernel
def t110959 : CertTree := (.branch false t150121 [(1,t150122),(5,t150123),(7,t150124)])
theorem t110959_ok : checkTreeNode 11 72 10 [4,0,6,8,1,0,7,0,3,2] [] [] t110959 = true := by
  dsimp only [t110959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150121_ok,t150122_ok,t150123_ok,t150124_ok]
  decide +kernel
def t110958 : CertTree := (.conflictDup 1 3 7 10)
theorem t110958_ok : checkTreeNode 11 72 10 [4,8,6,0,1,0,7,9,3,2] [] [] t110958 = true := by
  decide +kernel
def t110957 : CertTree := (.advance 4 6 t150120)
theorem t110957_ok : checkTreeNode 11 72 10 [4,8,6,0,1,9,7,0,3,2] [] [] t110957 = true := by
  dsimp only [t110957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150120_ok]
  decide +kernel
def t110956 : CertTree := (.advance 3 5 t150119)
theorem t110956_ok : checkTreeNode 11 72 10 [4,8,6,9,1,0,7,0,3,2] [] [] t110956 = true := by
  dsimp only [t110956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150119_ok]
  decide +kernel
def t110955 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t110955_ok : checkTreeNode 11 72 10 [4,8,6,0,1,0,7,0,3,2] [9] [] t110955 = true := by
  decide +kernel
def t110954 : CertTree := (.branch false t150115 [(1,t150116),(3,t150117),(6,t150118)])
theorem t110954_ok : checkTreeNode 11 72 10 [4,0,6,0,1,7,0,9,3,2] [] [] t110954 = true := by
  dsimp only [t110954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150115_ok,t150116_ok,t150117_ok,t150118_ok]
  decide +kernel
def t110953 : CertTree := (.branch false t150111 [(1,t150112),(3,t150113),(7,t150114)])
theorem t110953_ok : checkTreeNode 11 72 10 [4,0,6,0,1,7,9,0,3,2] [] [] t110953 = true := by
  dsimp only [t110953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150111_ok,t150112_ok,t150113_ok,t150114_ok]
  decide +kernel
def t110952 : CertTree := (.advance 3 5 t150110)
theorem t110952_ok : checkTreeNode 11 72 10 [4,0,6,9,1,7,0,0,3,2] [] [] t110952 = true := by
  dsimp only [t110952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150110_ok]
  decide +kernel
def t110951 : CertTree := (.branch false t150106 [(3,t150107),(6,t150108),(7,t150109)])
theorem t110951_ok : checkTreeNode 11 72 10 [4,9,6,0,1,7,0,0,3,2] [] [] t110951 = true := by
  dsimp only [t110951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150106_ok,t150107_ok,t150108_ok,t150109_ok]
  decide +kernel
def t110950 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t110950_ok : checkTreeNode 11 72 10 [4,0,6,0,1,7,0,0,3,2] [9] [] t110950 = true := by
  decide +kernel
def t110949 : CertTree := (.conflictDup 2 5 7 10)
theorem t110949_ok : checkTreeNode 11 72 10 [4,0,6,7,1,0,0,9,3,2] [] [] t110949 = true := by
  decide +kernel
def t110948 : CertTree := (.branch false t150102 [(1,t150103),(5,t150104),(7,t150105)])
theorem t110948_ok : checkTreeNode 11 72 10 [4,0,6,7,1,0,9,0,3,2] [] [] t110948 = true := by
  dsimp only [t110948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150102_ok,t150103_ok,t150104_ok,t150105_ok]
  decide +kernel
def t110947 : CertTree := (.advance 4 6 t150101)
theorem t110947_ok : checkTreeNode 11 72 10 [4,0,6,7,1,9,0,0,3,2] [] [] t110947 = true := by
  dsimp only [t110947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150101_ok]
  decide +kernel
def t110946 : CertTree := (.conflictDup 0 2 2 4)
theorem t110946_ok : checkTreeNode 11 72 10 [4,9,6,7,1,0,0,0,3,2] [] [] t110946 = true := by
  decide +kernel
def t110945 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t110945_ok : checkTreeNode 11 72 10 [4,0,6,7,1,0,0,0,3,2] [9] [] t110945 = true := by
  decide +kernel
def t110944 : CertTree := (.conflictDup 0 3 6 8)
theorem t110944_ok : checkTreeNode 11 72 10 [4,7,6,0,1,0,8,9,3,2] [] [] t110944 = true := by
  decide +kernel
def t110943 : CertTree := (.conflictDup 0 3 5 7)
theorem t110943_ok : checkTreeNode 11 72 10 [4,7,6,0,1,9,8,0,3,2] [] [] t110943 = true := by
  decide +kernel
def t110942 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t110942_ok : checkTreeNode 11 72 10 [4,7,6,9,1,0,8,0,3,2] [] [] t110942 = true := by
  decide +kernel
def t110941 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t110941_ok : checkTreeNode 11 72 10 [4,7,6,0,1,0,8,0,3,2] [9] [] t110941 = true := by
  decide +kernel
def t110940 : CertTree := (.branch false t150097 [(3,t150098),(6,t150099),(7,t150100)])
theorem t110940_ok : checkTreeNode 11 72 10 [4,7,6,0,1,8,0,0,3,2] [] [] t110940 = true := by
  dsimp only [t110940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150097_ok,t150098_ok,t150099_ok,t150100_ok]
  decide +kernel
def t110939 : CertTree := (.conflictDup 0 2 4 6)
theorem t110939_ok : checkTreeNode 11 72 10 [4,6,0,0,1,9,7,8,3,2] [] [] t110939 = true := by
  decide +kernel
def t110938 : CertTree := (.conflictDup 0 2 3 5)
theorem t110938_ok : checkTreeNode 11 72 10 [4,6,0,9,1,0,7,8,3,2] [] [] t110938 = true := by
  decide +kernel
def t110937 : CertTree := (.conflictDup 1 3 6 8)
theorem t110937_ok : checkTreeNode 11 72 10 [4,6,9,0,1,0,7,8,3,2] [] [] t110937 = true := by
  decide +kernel
def t110936 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110936_ok : checkTreeNode 11 72 10 [4,6,0,0,1,0,7,8,3,2] [9] [] t110936 = true := by
  decide +kernel
def t110935 : CertTree := (.advance 0 2 t150096)
theorem t110935_ok : checkTreeNode 11 72 10 [4,6,0,0,1,8,7,0,3,2] [] [] t110935 = true := by
  dsimp only [t110935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150096_ok]
  decide +kernel
def t110934 : CertTree := (.advance 0 2 t150095)
theorem t110934_ok : checkTreeNode 11 72 10 [4,6,0,8,1,0,7,0,3,2] [] [] t110934 = true := by
  dsimp only [t110934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150095_ok]
  decide +kernel
def t110933 : CertTree := (.conflictDup 1 3 7 10)
theorem t110933_ok : checkTreeNode 11 72 10 [4,6,8,0,1,0,7,9,3,2] [] [] t110933 = true := by
  decide +kernel
def t110932 : CertTree := (.conflictDup 0 2 4 6)
theorem t110932_ok : checkTreeNode 11 72 10 [4,6,8,0,1,9,7,0,3,2] [] [] t110932 = true := by
  decide +kernel
def t110931 : CertTree := (.conflictDup 0 2 3 5)
theorem t110931_ok : checkTreeNode 11 72 10 [4,6,8,9,1,0,7,0,3,2] [] [] t110931 = true := by
  decide +kernel
def t110930 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t110930_ok : checkTreeNode 11 72 10 [4,6,8,0,1,0,7,0,3,2] [9] [] t110930 = true := by
  decide +kernel
def t110929 : CertTree := (.advance 0 2 t150094)
theorem t110929_ok : checkTreeNode 11 72 10 [4,6,0,0,1,7,0,9,3,2] [] [] t110929 = true := by
  dsimp only [t110929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150094_ok]
  decide +kernel
def t110928 : CertTree := (.advance 0 2 t150093)
theorem t110928_ok : checkTreeNode 11 72 10 [4,6,0,0,1,7,9,0,3,2] [] [] t110928 = true := by
  dsimp only [t110928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150093_ok]
  decide +kernel
def t110927 : CertTree := (.conflictDup 0 2 3 5)
theorem t110927_ok : checkTreeNode 11 72 10 [4,6,0,9,1,7,0,0,3,2] [] [] t110927 = true := by
  decide +kernel
def t110926 : CertTree := (.advance 0 2 t150092)
theorem t110926_ok : checkTreeNode 11 72 10 [4,6,9,0,1,7,0,0,3,2] [] [] t110926 = true := by
  dsimp only [t110926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150092_ok]
  decide +kernel
def t110925 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t110925_ok : checkTreeNode 11 72 10 [4,6,0,0,1,7,0,0,3,2] [9] [] t110925 = true := by
  decide +kernel
def t110924 : CertTree := (.advance 0 2 t150091)
theorem t110924_ok : checkTreeNode 11 72 10 [4,6,0,7,1,0,0,9,3,2] [] [] t110924 = true := by
  dsimp only [t110924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150091_ok]
  decide +kernel
def t110923 : CertTree := (.advance 0 2 t150090)
theorem t110923_ok : checkTreeNode 11 72 10 [4,6,0,7,1,0,9,0,3,2] [] [] t110923 = true := by
  dsimp only [t110923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150090_ok]
  decide +kernel
def t110922 : CertTree := (.conflictDup 0 2 4 6)
theorem t110922_ok : checkTreeNode 11 72 10 [4,6,0,7,1,9,0,0,3,2] [] [] t110922 = true := by
  decide +kernel
def t110921 : CertTree := (.advance 0 2 t150089)
theorem t110921_ok : checkTreeNode 11 72 10 [4,6,9,7,1,0,0,0,3,2] [] [] t110921 = true := by
  dsimp only [t110921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150089_ok]
  decide +kernel
def t110920 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t110920_ok : checkTreeNode 11 72 10 [4,6,0,7,1,0,0,0,3,2] [9] [] t110920 = true := by
  decide +kernel
def t110919 : CertTree := (.conflictDup 0 3 6 8)
theorem t110919_ok : checkTreeNode 11 72 10 [4,6,7,0,1,0,8,9,3,2] [] [] t110919 = true := by
  decide +kernel
def t110918 : CertTree := (.conflictDup 0 3 5 7)
theorem t110918_ok : checkTreeNode 11 72 10 [4,6,7,0,1,9,8,0,3,2] [] [] t110918 = true := by
  decide +kernel
def t110917 : CertTree := (.conflictDup 0 2 3 5)
theorem t110917_ok : checkTreeNode 11 72 10 [4,6,7,9,1,0,8,0,3,2] [] [] t110917 = true := by
  decide +kernel
def t110916 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t110916_ok : checkTreeNode 11 72 10 [4,6,7,0,1,0,8,0,3,2] [9] [] t110916 = true := by
  decide +kernel
def t110915 : CertTree := (.advance 0 2 t150088)
theorem t110915_ok : checkTreeNode 11 72 10 [4,6,7,0,1,8,0,0,3,2] [] [] t110915 = true := by
  dsimp only [t110915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150088_ok]
  decide +kernel
def t71258 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71258_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,8,7,3,2] [] [] t71258 = true := by
  decide +kernel
def t71257 : CertTree := (.advance 4 6 t110961)
theorem t71257_ok : checkTreeNode 11 72 9 [4,0,6,0,1,8,0,7,3,2] [] [] t71257 = true := by
  dsimp only [t71257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110961_ok]
  decide +kernel
def t71256 : CertTree := (.dual 2 [(1,p 0x3cd18c50a1082),(1,p 0x39ce)] [])
theorem t71256_ok : checkTreeNode 11 72 9 [4,0,6,8,1,0,0,7,3,2] [] [] t71256 = true := by
  decide +kernel
def t71255 : CertTree := (.conflictDup 0 2 7 10)
theorem t71255_ok : checkTreeNode 11 72 9 [4,8,6,0,1,0,0,7,3,2] [] [] t71255 = true := by
  decide +kernel
def t71254 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t71254_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,0,7,3,2] [8] [] t71254 = true := by
  decide +kernel
def t71253 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71253_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,7,8,3,2] [] [] t71253 = true := by
  decide +kernel
def t71252 : CertTree := (.advance 4 6 t110960)
theorem t71252_ok : checkTreeNode 11 72 9 [4,0,6,0,1,8,7,0,3,2] [] [] t71252 = true := by
  dsimp only [t71252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110960_ok]
  decide +kernel
def t71251 : CertTree := (.advance 3 5 t110959)
theorem t71251_ok : checkTreeNode 11 72 9 [4,0,6,8,1,0,7,0,3,2] [] [] t71251 = true := by
  dsimp only [t71251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110959_ok]
  decide +kernel
def t71250 : CertTree := (.branch false t110955 [(3,t110956),(5,t110957),(7,t110958)])
theorem t71250_ok : checkTreeNode 11 72 9 [4,8,6,0,1,0,7,0,3,2] [] [] t71250 = true := by
  dsimp only [t71250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110955_ok,t110956_ok,t110957_ok,t110958_ok]
  decide +kernel
def t71249 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t71249_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,7,0,3,2] [8] [] t71249 = true := by
  decide +kernel
def t71248 : CertTree := (.branch false t110950 [(1,t110951),(3,t110952),(6,t110953),(7,t110954)])
theorem t71248_ok : checkTreeNode 11 72 9 [4,0,6,0,1,7,0,0,3,2] [] [] t71248 = true := by
  dsimp only [t71248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110950_ok,t110951_ok,t110952_ok,t110953_ok,t110954_ok]
  decide +kernel
def t71247 : CertTree := (.branch false t110945 [(1,t110946),(5,t110947),(6,t110948),(7,t110949)])
theorem t71247_ok : checkTreeNode 11 72 9 [4,0,6,7,1,0,0,0,3,2] [] [] t71247 = true := by
  dsimp only [t71247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110945_ok,t110946_ok,t110947_ok,t110948_ok,t110949_ok]
  decide +kernel
def t71246 : CertTree := (.conflictDup 1 3 7 10)
theorem t71246_ok : checkTreeNode 11 72 9 [4,7,6,0,1,0,0,8,3,2] [] [] t71246 = true := by
  decide +kernel
def t71245 : CertTree := (.branch false t110941 [(3,t110942),(5,t110943),(7,t110944)])
theorem t71245_ok : checkTreeNode 11 72 9 [4,7,6,0,1,0,8,0,3,2] [] [] t71245 = true := by
  dsimp only [t71245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110941_ok,t110942_ok,t110943_ok,t110944_ok]
  decide +kernel
def t71244 : CertTree := (.advance 4 6 t110940)
theorem t71244_ok : checkTreeNode 11 72 9 [4,7,6,0,1,8,0,0,3,2] [] [] t71244 = true := by
  dsimp only [t71244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110940_ok]
  decide +kernel
def t71243 : CertTree := (.dual 5 [(1,p 0x5533c73143188)] [])
theorem t71243_ok : checkTreeNode 11 72 9 [4,7,6,8,1,0,0,0,3,2] [] [] t71243 = true := by
  decide +kernel
def t71242 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t71242_ok : checkTreeNode 11 72 9 [4,7,6,0,1,0,0,0,3,2] [8] [] t71242 = true := by
  decide +kernel
def t71241 : CertTree := (.branch false t110936 [(2,t110937),(3,t110938),(5,t110939)])
theorem t71241_ok : checkTreeNode 11 72 9 [4,6,0,0,1,0,7,8,3,2] [] [] t71241 = true := by
  dsimp only [t71241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110936_ok,t110937_ok,t110938_ok,t110939_ok]
  decide +kernel
def t71240 : CertTree := (.advance 4 6 t110935)
theorem t71240_ok : checkTreeNode 11 72 9 [4,6,0,0,1,8,7,0,3,2] [] [] t71240 = true := by
  dsimp only [t71240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110935_ok]
  decide +kernel
def t71239 : CertTree := (.advance 3 5 t110934)
theorem t71239_ok : checkTreeNode 11 72 9 [4,6,0,8,1,0,7,0,3,2] [] [] t71239 = true := by
  dsimp only [t71239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110934_ok]
  decide +kernel
def t71238 : CertTree := (.branch false t110930 [(3,t110931),(5,t110932),(7,t110933)])
theorem t71238_ok : checkTreeNode 11 72 9 [4,6,8,0,1,0,7,0,3,2] [] [] t71238 = true := by
  dsimp only [t71238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110930_ok,t110931_ok,t110932_ok,t110933_ok]
  decide +kernel
def t71237 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x54841c78e628b1c318818c2)] [])
theorem t71237_ok : checkTreeNode 11 72 9 [4,6,0,0,1,0,7,0,3,2] [8] [] t71237 = true := by
  decide +kernel
def t71236 : CertTree := (.branch false t110925 [(2,t110926),(3,t110927),(6,t110928),(7,t110929)])
theorem t71236_ok : checkTreeNode 11 72 9 [4,6,0,0,1,7,0,0,3,2] [] [] t71236 = true := by
  dsimp only [t71236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110925_ok,t110926_ok,t110927_ok,t110928_ok,t110929_ok]
  decide +kernel
def t71235 : CertTree := (.branch false t110920 [(2,t110921),(5,t110922),(6,t110923),(7,t110924)])
theorem t71235_ok : checkTreeNode 11 72 9 [4,6,0,7,1,0,0,0,3,2] [] [] t71235 = true := by
  dsimp only [t71235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110920_ok,t110921_ok,t110922_ok,t110923_ok,t110924_ok]
  decide +kernel
def t71234 : CertTree := (.conflictDup 1 3 7 10)
theorem t71234_ok : checkTreeNode 11 72 9 [4,6,7,0,1,0,0,8,3,2] [] [] t71234 = true := by
  decide +kernel
def t71233 : CertTree := (.branch false t110916 [(3,t110917),(5,t110918),(7,t110919)])
theorem t71233_ok : checkTreeNode 11 72 9 [4,6,7,0,1,0,8,0,3,2] [] [] t71233 = true := by
  dsimp only [t71233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110916_ok,t110917_ok,t110918_ok,t110919_ok]
  decide +kernel
def t71232 : CertTree := (.advance 4 6 t110915)
theorem t71232_ok : checkTreeNode 11 72 9 [4,6,7,0,1,8,0,0,3,2] [] [] t71232 = true := by
  dsimp only [t71232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110915_ok]
  decide +kernel
def t71231 : CertTree := (.dual 5 [(1,p 0x5533c73143188)] [])
theorem t71231_ok : checkTreeNode 11 72 9 [4,6,7,8,1,0,0,0,3,2] [] [] t71231 = true := by
  decide +kernel
def t71230 : CertTree := (.dual 10001 [(667,p 0x55544831468a41852082902),(666,p 0x2a99e398a2c520c2904),(1334,p 0x2279a318a)] [])
theorem t71230_ok : checkTreeNode 11 72 9 [4,6,7,0,1,0,0,0,3,2] [8] [] t71230 = true := by
  decide +kernel
def t39277 : CertTree := (.branch false t71254 [(1,t71255),(3,t71256),(5,t71257),(6,t71258)])
theorem t39277_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,0,7,3,2] [] [] t39277 = true := by
  dsimp only [t39277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71254_ok,t71255_ok,t71256_ok,t71257_ok,t71258_ok]
  decide +kernel
def t39276 : CertTree := (.branch false t71249 [(1,t71250),(3,t71251),(5,t71252),(7,t71253)])
theorem t39276_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,7,0,3,2] [] [] t39276 = true := by
  dsimp only [t39276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71249_ok,t71250_ok,t71251_ok,t71252_ok,t71253_ok]
  decide +kernel
def t39275 : CertTree := (.advance 4 6 t71248)
theorem t39275_ok : checkTreeNode 11 72 8 [4,0,6,0,1,7,0,0,3,2] [] [] t39275 = true := by
  dsimp only [t39275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71248_ok]
  decide +kernel
def t39274 : CertTree := (.advance 3 5 t71247)
theorem t39274_ok : checkTreeNode 11 72 8 [4,0,6,7,1,0,0,0,3,2] [] [] t39274 = true := by
  dsimp only [t39274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71247_ok]
  decide +kernel
def t39273 : CertTree := (.branch false t71242 [(3,t71243),(5,t71244),(6,t71245),(7,t71246)])
theorem t39273_ok : checkTreeNode 11 72 8 [4,7,6,0,1,0,0,0,3,2] [] [] t39273 = true := by
  dsimp only [t39273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71242_ok,t71243_ok,t71244_ok,t71245_ok,t71246_ok]
  decide +kernel
def t39272 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t39272_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,0,0,3,2] [7] [] t39272 = true := by
  decide +kernel
def t39271 : CertTree := (.conflictDup 0 2 7 9)
theorem t39271_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,0,7,3,2] [] [] t39271 = true := by
  decide +kernel
def t39270 : CertTree := (.branch false t71237 [(2,t71238),(3,t71239),(5,t71240),(7,t71241)])
theorem t39270_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,7,0,3,2] [] [] t39270 = true := by
  dsimp only [t39270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71237_ok,t71238_ok,t71239_ok,t71240_ok,t71241_ok]
  decide +kernel
def t39269 : CertTree := (.advance 4 6 t71236)
theorem t39269_ok : checkTreeNode 11 72 8 [4,6,0,0,1,7,0,0,3,2] [] [] t39269 = true := by
  dsimp only [t39269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71236_ok]
  decide +kernel
def t39268 : CertTree := (.advance 3 5 t71235)
theorem t39268_ok : checkTreeNode 11 72 8 [4,6,0,7,1,0,0,0,3,2] [] [] t39268 = true := by
  dsimp only [t39268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71235_ok]
  decide +kernel
def t39267 : CertTree := (.branch false t71230 [(3,t71231),(5,t71232),(6,t71233),(7,t71234)])
theorem t39267_ok : checkTreeNode 11 72 8 [4,6,7,0,1,0,0,0,3,2] [] [] t39267 = true := by
  dsimp only [t39267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71230_ok,t71231_ok,t71232_ok,t71233_ok,t71234_ok]
  decide +kernel
def t39266 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t39266_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,0,0,3,2] [7] [] t39266 = true := by
  decide +kernel
def t18964 : CertTree := (.branch false t39272 [(1,t39273),(3,t39274),(5,t39275),(6,t39276),(7,t39277)])
theorem t18964_ok : checkTreeNode 11 72 7 [4,0,6,0,1,0,0,0,3,2] [] [] t18964 = true := by
  dsimp only [t18964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39272_ok,t39273_ok,t39274_ok,t39275_ok,t39276_ok,t39277_ok]
  decide +kernel
def t18963 : CertTree := (.branch false t39266 [(2,t39267),(3,t39268),(5,t39269),(6,t39270),(7,t39271)])
theorem t18963_ok : checkTreeNode 11 72 7 [4,6,0,0,1,0,0,0,3,2] [] [] t18963 = true := by
  dsimp only [t18963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39266_ok,t39267_ok,t39268_ok,t39269_ok,t39270_ok,t39271_ok]
  decide +kernel
end Pure11L72
