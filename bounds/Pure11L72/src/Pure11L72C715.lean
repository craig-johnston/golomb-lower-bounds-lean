import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228951 : CertTree := (.conflictDup 3 6 7 10)
theorem t228951_ok : checkTreeNode 11 72 17 [1,8,10,4,11,6,7,16,2,3] [12] [] t228951 = true := by
  decide +kernel
def t228950 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228950_ok : checkTreeNode 11 72 17 [1,8,10,4,11,6,7,0,2,3] [16,12] [] t228950 = true := by
  decide +kernel
def t228949 : CertTree := (.conflictDup 0 4 6 10)
theorem t228949_ok : checkTreeNode 11 72 17 [1,8,16,4,7,6,14,10,2,3] [] [] t228949 = true := by
  decide +kernel
def t228948 : CertTree := (.dual 1 [] [])
theorem t228948_ok : checkTreeNode 11 72 17 [1,8,0,4,7,6,14,10,2,3] [16] [] t228948 = true := by
  decide +kernel
def t228947 : CertTree := (.conflictDup 2 6 6 10)
theorem t228947_ok : checkTreeNode 11 72 17 [1,8,14,4,7,6,16,10,2,3] [] [] t228947 = true := by
  decide +kernel
def t228946 : CertTree := (.dual 1 [] [])
theorem t228946_ok : checkTreeNode 11 72 17 [1,8,14,4,7,6,0,10,2,3] [16] [] t228946 = true := by
  decide +kernel
def t226668 : CertTree := (.branch false t228950 [(7,t228951)])
theorem t226668_ok : checkTreeNode 11 72 16 [1,8,10,4,11,6,7,0,2,3] [12] [] t226668 = true := by
  dsimp only [t226668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228950_ok,t228951_ok]
  decide +kernel
def t226667 : CertTree := (.conflictDup 3 6 7 9)
theorem t226667_ok : checkTreeNode 11 72 16 [1,9,0,4,7,6,8,15,2,3] [12] [] t226667 = true := by
  decide +kernel
def t226666 : CertTree := (.conflictDup 0 3 3 7)
theorem t226666_ok : checkTreeNode 11 72 16 [1,9,15,4,7,6,8,0,2,3] [12] [] t226666 = true := by
  decide +kernel
def t226665 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t226665_ok : checkTreeNode 11 72 16 [1,9,0,4,7,6,8,0,2,3] [15,12] [] t226665 = true := by
  decide +kernel
def t226664 : CertTree := (.branch false t228948 [(2,t228949)])
theorem t226664_ok : checkTreeNode 11 72 16 [1,8,0,4,7,6,14,10,2,3] [] [] t226664 = true := by
  dsimp only [t226664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228948_ok,t228949_ok]
  decide +kernel
def t226663 : CertTree := (.branch false t228946 [(6,t228947)])
theorem t226663_ok : checkTreeNode 11 72 16 [1,8,14,4,7,6,0,10,2,3] [] [] t226663 = true := by
  dsimp only [t226663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228946_ok,t228947_ok]
  decide +kernel
def t222232 : CertTree := (.advance 3 5 t226668)
theorem t222232_ok : checkTreeNode 11 72 15 [1,8,10,4,11,6,7,0,2,3] [12] [] t222232 = true := by
  dsimp only [t222232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226668_ok]
  decide +kernel
def t222231 : CertTree := (.conflictDup 1 3 7 10)
theorem t222231_ok : checkTreeNode 11 72 15 [1,8,11,4,12,6,7,14,2,3] [10] [] t222231 = true := by
  decide +kernel
def t222230 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222230_ok : checkTreeNode 11 72 15 [1,8,11,4,12,6,7,0,2,3] [14,10] [] t222230 = true := by
  decide +kernel
def t222229 : CertTree := (.branch false t226665 [(2,t226666),(7,t226667)])
theorem t222229_ok : checkTreeNode 11 72 15 [1,9,0,4,7,6,8,0,2,3] [12] [] t222229 = true := by
  dsimp only [t222229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226665_ok,t226666_ok,t226667_ok]
  decide +kernel
def t222228 : CertTree := (.advance 7 10 t226664)
theorem t222228_ok : checkTreeNode 11 72 15 [1,8,0,4,7,6,14,10,2,3] [] [] t222228 = true := by
  dsimp only [t222228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226664_ok]
  decide +kernel
def t222227 : CertTree := (.advance 7 10 t226663)
theorem t222227_ok : checkTreeNode 11 72 15 [1,8,14,4,7,6,0,10,2,3] [] [] t222227 = true := by
  dsimp only [t222227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226663_ok]
  decide +kernel
def t222226 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222226_ok : checkTreeNode 11 72 15 [1,8,0,4,7,6,0,10,2,3] [14] [] t222226 = true := by
  decide +kernel
def t222225 : CertTree := (.conflictDup 5 7 7 9)
theorem t222225_ok : checkTreeNode 11 72 15 [1,8,0,4,7,6,10,14,2,3] [12] [] t222225 = true := by
  decide +kernel
def t222224 : CertTree := (.conflictDup 0 3 4 7)
theorem t222224_ok : checkTreeNode 11 72 15 [1,8,14,4,7,6,10,0,2,3] [12] [] t222224 = true := by
  decide +kernel
def t222223 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222223_ok : checkTreeNode 11 72 15 [1,8,0,4,7,6,10,0,2,3] [14,12] [] t222223 = true := by
  decide +kernel
def t211888 : CertTree := (.conflictDup 3 5 6 9)
theorem t211888_ok : checkTreeNode 11 72 14 [1,10,0,4,13,6,8,7,2,3] [] [] t211888 = true := by
  decide +kernel
def t211887 : CertTree := (.conflictDup 2 4 6 9)
theorem t211887_ok : checkTreeNode 11 72 14 [1,10,13,4,0,6,8,7,2,3] [] [] t211887 = true := by
  decide +kernel
def t211886 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t211886_ok : checkTreeNode 11 72 14 [1,10,0,4,0,6,8,7,2,3] [13] [] t211886 = true := by
  decide +kernel
def t211885 : CertTree := (.advance 2 4 t222232)
theorem t211885_ok : checkTreeNode 11 72 14 [1,8,10,4,11,6,7,0,2,3] [12] [] t211885 = true := by
  dsimp only [t211885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222232_ok]
  decide +kernel
def t211884 : CertTree := (.branch false t222230 [(7,t222231)])
theorem t211884_ok : checkTreeNode 11 72 14 [1,8,11,4,12,6,7,0,2,3] [10] [] t211884 = true := by
  dsimp only [t211884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222230_ok,t222231_ok]
  decide +kernel
def t211883 : CertTree := (.advance 5 7 t222229)
theorem t211883_ok : checkTreeNode 11 72 14 [1,9,0,4,7,6,8,0,2,3] [12] [] t211883 = true := by
  dsimp only [t211883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222229_ok]
  decide +kernel
def t211882 : CertTree := (.branch false t222226 [(2,t222227),(6,t222228)])
theorem t211882_ok : checkTreeNode 11 72 14 [1,8,0,4,7,6,0,10,2,3] [] [] t211882 = true := by
  dsimp only [t211882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222226_ok,t222227_ok,t222228_ok]
  decide +kernel
def t211881 : CertTree := (.branch false t222223 [(2,t222224),(7,t222225)])
theorem t211881_ok : checkTreeNode 11 72 14 [1,8,0,4,7,6,10,0,2,3] [12] [] t211881 = true := by
  dsimp only [t211881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222223_ok,t222224_ok,t222225_ok]
  decide +kernel
def t191454 : CertTree := (.branch false t211886 [(2,t211887),(4,t211888)])
theorem t191454_ok : checkTreeNode 11 72 13 [1,10,0,4,0,6,8,7,2,3] [] [] t191454 = true := by
  dsimp only [t191454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211886_ok,t211887_ok,t211888_ok]
  decide +kernel
def t191453 : CertTree := (.conflictDup 3 5 7 9)
theorem t191453_ok : checkTreeNode 11 72 13 [1,8,0,4,10,6,7,12,2,3] [11] [] t191453 = true := by
  decide +kernel
def t191452 : CertTree := (.conflictDup 2 4 4 6)
theorem t191452_ok : checkTreeNode 11 72 13 [1,8,12,4,10,6,7,0,2,3] [11] [] t191452 = true := by
  decide +kernel
def t191451 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191451_ok : checkTreeNode 11 72 13 [1,8,0,4,10,6,7,0,2,3] [12,11] [] t191451 = true := by
  decide +kernel
def t191450 : CertTree := (.conflictDup 4 6 7 10)
theorem t191450_ok : checkTreeNode 11 72 13 [1,8,10,4,11,6,7,12,2,3] [] [] t191450 = true := by
  decide +kernel
def t191449 : CertTree := (.advance 5 7 t211885)
theorem t191449_ok : checkTreeNode 11 72 13 [1,8,10,4,11,6,7,0,2,3] [12] [] t191449 = true := by
  dsimp only [t191449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211885_ok]
  decide +kernel
def t191448 : CertTree := (.conflictDup 2 4 7 9)
theorem t191448_ok : checkTreeNode 11 72 13 [1,8,10,4,0,6,7,12,2,3] [11] [] t191448 = true := by
  decide +kernel
def t191447 : CertTree := (.conflictDup 1 3 4 6)
theorem t191447_ok : checkTreeNode 11 72 13 [1,8,10,4,12,6,7,0,2,3] [11] [] t191447 = true := by
  decide +kernel
def t191446 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191446_ok : checkTreeNode 11 72 13 [1,8,10,4,0,6,7,0,2,3] [12,11] [] t191446 = true := by
  decide +kernel
def t191445 : CertTree := (.conflictDup 4 6 7 10)
theorem t191445_ok : checkTreeNode 11 72 13 [1,8,0,4,11,6,7,12,2,3] [10] [] t191445 = true := by
  decide +kernel
def t191444 : CertTree := (.conflictDup 1 4 4 7)
theorem t191444_ok : checkTreeNode 11 72 13 [1,8,12,4,11,6,7,0,2,3] [10] [] t191444 = true := by
  decide +kernel
def t191443 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191443_ok : checkTreeNode 11 72 13 [1,8,0,4,11,6,7,0,2,3] [12,10] [] t191443 = true := by
  decide +kernel
def t191442 : CertTree := (.conflictDup 0 4 6 10)
theorem t191442_ok : checkTreeNode 11 72 13 [1,8,11,4,0,6,7,12,2,3] [10] [] t191442 = true := by
  decide +kernel
def t191441 : CertTree := (.advance 5 7 t211884)
theorem t191441_ok : checkTreeNode 11 72 13 [1,8,11,4,12,6,7,0,2,3] [10] [] t191441 = true := by
  dsimp only [t191441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211884_ok]
  decide +kernel
def t191440 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191440_ok : checkTreeNode 11 72 13 [1,8,11,4,0,6,7,0,2,3] [12,10] [] t191440 = true := by
  decide +kernel
def t191439 : CertTree := (.conflictDup 3 6 7 10)
theorem t191439_ok : checkTreeNode 11 72 13 [1,9,0,4,7,6,8,12,2,3] [] [] t191439 = true := by
  decide +kernel
def t191438 : CertTree := (.conflictDup 1 3 4 7)
theorem t191438_ok : checkTreeNode 11 72 13 [1,9,12,4,7,6,8,0,2,3] [] [] t191438 = true := by
  decide +kernel
def t191437 : CertTree := (.advance 4 6 t211883)
theorem t191437_ok : checkTreeNode 11 72 13 [1,9,0,4,7,6,8,0,2,3] [12] [] t191437 = true := by
  dsimp only [t191437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211883_ok]
  decide +kernel
def t191436 : CertTree := (.advance 4 6 t211882)
theorem t191436_ok : checkTreeNode 11 72 13 [1,8,0,4,7,6,0,10,2,3] [] [] t191436 = true := by
  dsimp only [t191436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211882_ok]
  decide +kernel
def t191435 : CertTree := (.conflictDup 3 6 7 10)
theorem t191435_ok : checkTreeNode 11 72 13 [1,8,0,4,7,6,10,12,2,3] [] [] t191435 = true := by
  decide +kernel
def t191434 : CertTree := (.conflictDup 2 4 5 7)
theorem t191434_ok : checkTreeNode 11 72 13 [1,8,12,4,7,6,10,0,2,3] [] [] t191434 = true := by
  decide +kernel
def t191433 : CertTree := (.advance 4 6 t211881)
theorem t191433_ok : checkTreeNode 11 72 13 [1,8,0,4,7,6,10,0,2,3] [12] [] t191433 = true := by
  dsimp only [t191433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211881_ok]
  decide +kernel
def t191432 : CertTree := (.conflictDup 3 6 7 10)
theorem t191432_ok : checkTreeNode 11 72 13 [1,8,10,4,7,6,0,12,2,3] [] [] t191432 = true := by
  decide +kernel
def t191431 : CertTree := (.conflictDup 1 3 5 7)
theorem t191431_ok : checkTreeNode 11 72 13 [1,8,10,4,7,6,12,0,2,3] [] [] t191431 = true := by
  decide +kernel
def t191430 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t191430_ok : checkTreeNode 11 72 13 [1,8,10,4,7,6,0,0,2,3] [12] [] t191430 = true := by
  decide +kernel
def t191429 : CertTree := (.conflictDup 3 6 6 10)
theorem t191429_ok : checkTreeNode 11 72 13 [1,0,7,4,12,6,9,8,2,3] [] [] t191429 = true := by
  decide +kernel
def t191428 : CertTree := (.conflictDup 0 2 7 10)
theorem t191428_ok : checkTreeNode 11 72 13 [1,12,7,4,0,6,9,8,2,3] [] [] t191428 = true := by
  decide +kernel
def t191427 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t191427_ok : checkTreeNode 11 72 13 [1,0,7,4,0,6,9,8,2,3] [12] [] t191427 = true := by
  decide +kernel
def t191426 : CertTree := (.conflictDup 0 3 7 10)
theorem t191426_ok : checkTreeNode 11 72 13 [1,9,7,4,0,6,8,12,2,3] [] [] t191426 = true := by
  decide +kernel
def t191425 : CertTree := (.conflictDup 1 3 3 5)
theorem t191425_ok : checkTreeNode 11 72 13 [1,9,7,4,12,6,8,0,2,3] [] [] t191425 = true := by
  decide +kernel
def t191424 : CertTree := (.dual 5 [(1,p 0x2a4a0e3462902946)] [])
theorem t191424_ok : checkTreeNode 11 72 13 [1,9,7,4,0,6,8,0,2,3] [12] [] t191424 = true := by
  decide +kernel
def t191423 : CertTree := (.conflictDup 3 5 5 7)
theorem t191423_ok : checkTreeNode 11 72 13 [1,7,0,4,12,6,10,9,2,3] [] [] t191423 = true := by
  decide +kernel
def t191422 : CertTree := (.conflictDup 0 4 6 10)
theorem t191422_ok : checkTreeNode 11 72 13 [1,7,12,4,0,6,10,9,2,3] [] [] t191422 = true := by
  decide +kernel
def t191421 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t191421_ok : checkTreeNode 11 72 13 [1,7,0,4,0,6,10,9,2,3] [12] [] t191421 = true := by
  decide +kernel
def t191420 : CertTree := (.conflictDup 3 5 7 9)
theorem t191420_ok : checkTreeNode 11 72 13 [1,7,0,4,10,6,9,12,2,3] [11] [] t191420 = true := by
  decide +kernel
def t191419 : CertTree := (.conflictDup 2 4 4 6)
theorem t191419_ok : checkTreeNode 11 72 13 [1,7,12,4,10,6,9,0,2,3] [11] [] t191419 = true := by
  decide +kernel
def t191418 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191418_ok : checkTreeNode 11 72 13 [1,7,0,4,10,6,9,0,2,3] [12,11] [] t191418 = true := by
  decide +kernel
def t191417 : CertTree := (.conflictDup 1 3 7 10)
theorem t191417_ok : checkTreeNode 11 72 13 [1,7,10,4,0,6,9,12,2,3] [11] [] t191417 = true := by
  decide +kernel
def t191416 : CertTree := (.conflictDup 0 3 4 6)
theorem t191416_ok : checkTreeNode 11 72 13 [1,7,10,4,12,6,9,0,2,3] [11] [] t191416 = true := by
  decide +kernel
def t191415 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191415_ok : checkTreeNode 11 72 13 [1,7,10,4,0,6,9,0,2,3] [12,11] [] t191415 = true := by
  decide +kernel
def t191414 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t191414_ok : checkTreeNode 11 72 13 [1,7,0,4,9,6,10,12,2,3] [11] [] t191414 = true := by
  decide +kernel
def t191413 : CertTree := (.conflictDup 2 4 5 7)
theorem t191413_ok : checkTreeNode 11 72 13 [1,7,12,4,9,6,10,0,2,3] [11] [] t191413 = true := by
  decide +kernel
def t191412 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191412_ok : checkTreeNode 11 72 13 [1,7,0,4,9,6,10,0,2,3] [12,11] [] t191412 = true := by
  decide +kernel
def t191411 : CertTree := (.conflictDup 5 7 7 10)
theorem t191411_ok : checkTreeNode 11 72 13 [1,7,0,4,9,6,11,12,2,3] [10] [] t191411 = true := by
  decide +kernel
def t191410 : CertTree := (.conflictDup 1 3 3 6)
theorem t191410_ok : checkTreeNode 11 72 13 [1,7,12,4,9,6,11,0,2,3] [10] [] t191410 = true := by
  decide +kernel
def t191409 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191409_ok : checkTreeNode 11 72 13 [1,7,0,4,9,6,11,0,2,3] [12,10] [] t191409 = true := by
  decide +kernel
def t191408 : CertTree := (.conflictDup 4 6 7 10)
theorem t191408_ok : checkTreeNode 11 72 13 [1,7,0,4,11,6,10,12,2,3] [9] [] t191408 = true := by
  decide +kernel
def t191407 : CertTree := (.conflictDup 2 4 5 7)
theorem t191407_ok : checkTreeNode 11 72 13 [1,7,12,4,11,6,10,0,2,3] [9] [] t191407 = true := by
  decide +kernel
def t191406 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191406_ok : checkTreeNode 11 72 13 [1,7,0,4,11,6,10,0,2,3] [12,9] [] t191406 = true := by
  decide +kernel
def t191405 : CertTree := (.conflictDup 5 7 7 10)
theorem t191405_ok : checkTreeNode 11 72 13 [1,7,0,4,10,6,11,12,2,3] [9] [] t191405 = true := by
  decide +kernel
def t191404 : CertTree := (.conflictDup 2 4 4 6)
theorem t191404_ok : checkTreeNode 11 72 13 [1,7,12,4,10,6,11,0,2,3] [9] [] t191404 = true := by
  decide +kernel
def t191403 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191403_ok : checkTreeNode 11 72 13 [1,7,0,4,10,6,11,0,2,3] [12,9] [] t191403 = true := by
  decide +kernel
def t191402 : CertTree := (.conflictDup 4 6 7 10)
theorem t191402_ok : checkTreeNode 11 72 13 [1,8,0,4,11,6,10,12,2,3] [7] [] t191402 = true := by
  decide +kernel
def t191401 : CertTree := (.conflictDup 2 4 5 7)
theorem t191401_ok : checkTreeNode 11 72 13 [1,8,12,4,11,6,10,0,2,3] [7] [] t191401 = true := by
  decide +kernel
def t191400 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191400_ok : checkTreeNode 11 72 13 [1,8,0,4,11,6,10,0,2,3] [12,7] [] t191400 = true := by
  decide +kernel
def t161994 : CertTree := (.advance 7 10 t191454)
theorem t161994_ok : checkTreeNode 11 72 12 [1,10,0,4,0,6,8,7,2,3] [] [] t161994 = true := by
  dsimp only [t161994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191454_ok]
  decide +kernel
def t161993 : CertTree := (.conflictDup 5 7 7 9)
theorem t161993_ok : checkTreeNode 11 72 12 [1,9,0,4,8,6,7,11,2,3] [] [] t161993 = true := by
  decide +kernel
def t161992 : CertTree := (.conflictDup 0 3 4 7)
theorem t161992_ok : checkTreeNode 11 72 12 [1,9,11,4,8,6,7,0,2,3] [] [] t161992 = true := by
  decide +kernel
def t161991 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t161991_ok : checkTreeNode 11 72 12 [1,9,0,4,8,6,7,0,2,3] [11] [] t161991 = true := by
  decide +kernel
def t161990 : CertTree := (.conflictDup 5 7 7 9)
theorem t161990_ok : checkTreeNode 11 72 12 [1,9,8,4,0,6,7,11,2,3] [] [] t161990 = true := by
  decide +kernel
def t161989 : CertTree := (.conflictDup 1 3 4 6)
theorem t161989_ok : checkTreeNode 11 72 12 [1,9,8,4,11,6,7,0,2,3] [] [] t161989 = true := by
  decide +kernel
def t161988 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72903146)] [])
theorem t161988_ok : checkTreeNode 11 72 12 [1,9,8,4,0,6,7,0,2,3] [11] [] t161988 = true := by
  decide +kernel
def t161987 : CertTree := (.conflictDup 3 5 7 10)
theorem t161987_ok : checkTreeNode 11 72 12 [1,8,0,4,11,6,7,10,2,3] [] [] t161987 = true := by
  decide +kernel
def t161986 : CertTree := (.conflictDup 2 4 7 10)
theorem t161986_ok : checkTreeNode 11 72 12 [1,8,11,4,0,6,7,10,2,3] [] [] t161986 = true := by
  decide +kernel
def t161985 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t161985_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,7,10,2,3] [11] [] t161985 = true := by
  decide +kernel
def t161984 : CertTree := (.conflictDup 4 6 7 10)
theorem t161984_ok : checkTreeNode 11 72 12 [1,8,0,4,10,6,7,11,2,3] [] [] t161984 = true := by
  decide +kernel
def t161983 : CertTree := (.conflictDup 1 4 4 7)
theorem t161983_ok : checkTreeNode 11 72 12 [1,8,11,4,10,6,7,0,2,3] [] [] t161983 = true := by
  decide +kernel
def t161982 : CertTree := (.branch false t191451 [(2,t191452),(7,t191453)])
theorem t161982_ok : checkTreeNode 11 72 12 [1,8,0,4,10,6,7,0,2,3] [11] [] t161982 = true := by
  dsimp only [t161982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191451_ok,t191452_ok,t191453_ok]
  decide +kernel
def t161981 : CertTree := (.conflictDup 5 7 7 9)
theorem t161981_ok : checkTreeNode 11 72 12 [1,8,10,4,0,6,7,11,2,3] [] [] t161981 = true := by
  decide +kernel
def t161980 : CertTree := (.branch false t191449 [(7,t191450)])
theorem t161980_ok : checkTreeNode 11 72 12 [1,8,10,4,11,6,7,0,2,3] [] [] t161980 = true := by
  dsimp only [t161980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191449_ok,t191450_ok]
  decide +kernel
def t161979 : CertTree := (.branch false t191446 [(4,t191447),(7,t191448)])
theorem t161979_ok : checkTreeNode 11 72 12 [1,8,10,4,0,6,7,0,2,3] [11] [] t161979 = true := by
  dsimp only [t161979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191446_ok,t191447_ok,t191448_ok]
  decide +kernel
def t161978 : CertTree := (.conflictDup 5 7 7 9)
theorem t161978_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,7,11,2,3] [10] [] t161978 = true := by
  decide +kernel
def t161977 : CertTree := (.branch false t191443 [(2,t191444),(7,t191445)])
theorem t161977_ok : checkTreeNode 11 72 12 [1,8,0,4,11,6,7,0,2,3] [10] [] t161977 = true := by
  dsimp only [t161977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191443_ok,t191444_ok,t191445_ok]
  decide +kernel
def t161976 : CertTree := (.branch false t191440 [(4,t191441),(7,t191442)])
theorem t161976_ok : checkTreeNode 11 72 12 [1,8,11,4,0,6,7,0,2,3] [10] [] t161976 = true := by
  dsimp only [t161976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191440_ok,t191441_ok,t191442_ok]
  decide +kernel
def t161975 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t161975_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,7,0,2,3] [11,10] [] t161975 = true := by
  decide +kernel
def t161974 : CertTree := (.branch false t191437 [(2,t191438),(7,t191439)])
theorem t161974_ok : checkTreeNode 11 72 12 [1,9,0,4,7,6,8,0,2,3] [] [] t161974 = true := by
  dsimp only [t161974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191437_ok,t191438_ok,t191439_ok]
  decide +kernel
def t161973 : CertTree := (.advance 7 9 t191436)
theorem t161973_ok : checkTreeNode 11 72 12 [1,8,0,4,7,6,0,10,2,3] [] [] t161973 = true := by
  dsimp only [t161973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191436_ok]
  decide +kernel
def t161972 : CertTree := (.branch false t191433 [(2,t191434),(7,t191435)])
theorem t161972_ok : checkTreeNode 11 72 12 [1,8,0,4,7,6,10,0,2,3] [] [] t161972 = true := by
  dsimp only [t161972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191433_ok,t191434_ok,t191435_ok]
  decide +kernel
def t161971 : CertTree := (.branch false t191430 [(6,t191431),(7,t191432)])
theorem t161971_ok : checkTreeNode 11 72 12 [1,8,10,4,7,6,0,0,2,3] [] [] t161971 = true := by
  dsimp only [t161971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191430_ok,t191431_ok,t191432_ok]
  decide +kernel
def t161970 : CertTree := (.branch false t191427 [(1,t191428),(4,t191429)])
theorem t161970_ok : checkTreeNode 11 72 12 [1,0,7,4,0,6,9,8,2,3] [] [] t161970 = true := by
  dsimp only [t161970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191427_ok,t191428_ok,t191429_ok]
  decide +kernel
def t161969 : CertTree := (.branch false t191424 [(4,t191425),(7,t191426)])
theorem t161969_ok : checkTreeNode 11 72 12 [1,9,7,4,0,6,8,0,2,3] [] [] t161969 = true := by
  dsimp only [t161969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191424_ok,t191425_ok,t191426_ok]
  decide +kernel
def t161968 : CertTree := (.branch false t191421 [(2,t191422),(4,t191423)])
theorem t161968_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,10,9,2,3] [] [] t161968 = true := by
  dsimp only [t161968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191421_ok,t191422_ok,t191423_ok]
  decide +kernel
def t161967 : CertTree := (.conflictDup 4 6 7 10)
theorem t161967_ok : checkTreeNode 11 72 12 [1,7,0,4,10,6,9,11,2,3] [] [] t161967 = true := by
  decide +kernel
def t161966 : CertTree := (.conflictDup 2 4 5 7)
theorem t161966_ok : checkTreeNode 11 72 12 [1,7,11,4,10,6,9,0,2,3] [] [] t161966 = true := by
  decide +kernel
def t161965 : CertTree := (.branch false t191418 [(2,t191419),(7,t191420)])
theorem t161965_ok : checkTreeNode 11 72 12 [1,7,0,4,10,6,9,0,2,3] [11] [] t161965 = true := by
  dsimp only [t161965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191418_ok,t191419_ok,t191420_ok]
  decide +kernel
def t161964 : CertTree := (.conflictDup 0 4 6 9)
theorem t161964_ok : checkTreeNode 11 72 12 [1,7,10,4,0,6,9,11,2,3] [] [] t161964 = true := by
  decide +kernel
def t161963 : CertTree := (.conflictDup 3 5 5 7)
theorem t161963_ok : checkTreeNode 11 72 12 [1,7,10,4,11,6,9,0,2,3] [] [] t161963 = true := by
  decide +kernel
def t161962 : CertTree := (.branch false t191415 [(4,t191416),(7,t191417)])
theorem t161962_ok : checkTreeNode 11 72 12 [1,7,10,4,0,6,9,0,2,3] [11] [] t161962 = true := by
  dsimp only [t161962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191415_ok,t191416_ok,t191417_ok]
  decide +kernel
def t161961 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t161961_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,9,11,2,3] [10] [] t161961 = true := by
  decide +kernel
def t161960 : CertTree := (.conflictDup 3 5 5 7)
theorem t161960_ok : checkTreeNode 11 72 12 [1,7,0,4,11,6,9,0,2,3] [10] [] t161960 = true := by
  decide +kernel
def t161959 : CertTree := (.conflictDup 2 4 5 7)
theorem t161959_ok : checkTreeNode 11 72 12 [1,7,11,4,0,6,9,0,2,3] [10] [] t161959 = true := by
  decide +kernel
def t161958 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t161958_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,9,0,2,3] [11,10] [] t161958 = true := by
  decide +kernel
def t161957 : CertTree := (.conflictDup 5 7 7 10)
theorem t161957_ok : checkTreeNode 11 72 12 [1,7,0,4,9,6,10,11,2,3] [] [] t161957 = true := by
  decide +kernel
def t161956 : CertTree := (.conflictDup 2 4 4 6)
theorem t161956_ok : checkTreeNode 11 72 12 [1,7,11,4,9,6,10,0,2,3] [] [] t161956 = true := by
  decide +kernel
def t161955 : CertTree := (.branch false t191412 [(2,t191413),(7,t191414)])
theorem t161955_ok : checkTreeNode 11 72 12 [1,7,0,4,9,6,10,0,2,3] [11] [] t161955 = true := by
  dsimp only [t161955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191412_ok,t191413_ok,t191414_ok]
  decide +kernel
def t161954 : CertTree := (.conflictDup 3 5 7 9)
theorem t161954_ok : checkTreeNode 11 72 12 [1,7,10,4,9,6,0,11,2,3] [] [] t161954 = true := by
  decide +kernel
def t161953 : CertTree := (.conflictDup 1 3 5 7)
theorem t161953_ok : checkTreeNode 11 72 12 [1,7,10,4,9,6,11,0,2,3] [] [] t161953 = true := by
  decide +kernel
def t161952 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t161952_ok : checkTreeNode 11 72 12 [1,7,10,4,9,6,0,0,2,3] [11] [] t161952 = true := by
  decide +kernel
def t161951 : CertTree := (.conflictDup 3 5 7 9)
theorem t161951_ok : checkTreeNode 11 72 12 [1,7,0,4,9,6,0,11,2,3] [10] [] t161951 = true := by
  decide +kernel
def t161950 : CertTree := (.branch false t191409 [(2,t191410),(7,t191411)])
theorem t161950_ok : checkTreeNode 11 72 12 [1,7,0,4,9,6,11,0,2,3] [10] [] t161950 = true := by
  dsimp only [t161950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191409_ok,t191410_ok,t191411_ok]
  decide +kernel
def t161949 : CertTree := (.conflictDup 2 4 4 6)
theorem t161949_ok : checkTreeNode 11 72 12 [1,7,11,4,9,6,0,0,2,3] [10] [] t161949 = true := by
  decide +kernel
def t161948 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t161948_ok : checkTreeNode 11 72 12 [1,7,0,4,9,6,0,0,2,3] [11,10] [] t161948 = true := by
  decide +kernel
def t161947 : CertTree := (.conflictDup 0 4 6 8)
theorem t161947_ok : checkTreeNode 11 72 12 [1,7,9,4,0,6,11,10,2,3] [] [] t161947 = true := by
  decide +kernel
def t161946 : CertTree := (.conflictDup 3 5 7 10)
theorem t161946_ok : checkTreeNode 11 72 12 [1,7,9,4,11,6,0,10,2,3] [] [] t161946 = true := by
  decide +kernel
def t161945 : CertTree := (.dual 2 [(1,p 0xf1ce6162948)] [])
theorem t161945_ok : checkTreeNode 11 72 12 [1,7,9,4,0,6,0,10,2,3] [11] [] t161945 = true := by
  decide +kernel
def t161944 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t161944_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,11,10,2,3] [9] [] t161944 = true := by
  decide +kernel
def t161943 : CertTree := (.conflictDup 3 5 7 10)
theorem t161943_ok : checkTreeNode 11 72 12 [1,7,0,4,11,6,0,10,2,3] [9] [] t161943 = true := by
  decide +kernel
def t161942 : CertTree := (.conflictDup 2 4 7 10)
theorem t161942_ok : checkTreeNode 11 72 12 [1,7,11,4,0,6,0,10,2,3] [9] [] t161942 = true := by
  decide +kernel
def t161941 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t161941_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,0,10,2,3] [11,9] [] t161941 = true := by
  decide +kernel
def t161940 : CertTree := (.conflictDup 5 7 7 10)
theorem t161940_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,10,11,2,3] [9] [] t161940 = true := by
  decide +kernel
def t161939 : CertTree := (.branch false t191406 [(2,t191407),(7,t191408)])
theorem t161939_ok : checkTreeNode 11 72 12 [1,7,0,4,11,6,10,0,2,3] [9] [] t161939 = true := by
  dsimp only [t161939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191406_ok,t191407_ok,t191408_ok]
  decide +kernel
def t161938 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t161938_ok : checkTreeNode 11 72 12 [1,7,11,4,0,6,10,0,2,3] [9] [] t161938 = true := by
  decide +kernel
def t161937 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t161937_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,10,0,2,3] [11,9] [] t161937 = true := by
  decide +kernel
def t161936 : CertTree := (.conflictDup 4 6 7 10)
theorem t161936_ok : checkTreeNode 11 72 12 [1,7,0,4,10,6,0,11,2,3] [9] [] t161936 = true := by
  decide +kernel
def t161935 : CertTree := (.branch false t191403 [(2,t191404),(7,t191405)])
theorem t161935_ok : checkTreeNode 11 72 12 [1,7,0,4,10,6,11,0,2,3] [9] [] t161935 = true := by
  dsimp only [t161935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191403_ok,t191404_ok,t191405_ok]
  decide +kernel
def t161934 : CertTree := (.dual 9 [(1,p 0xa9e39cc),(2,p 0x2a39ce)] [])
theorem t161934_ok : checkTreeNode 11 72 12 [1,7,11,4,10,6,0,0,2,3] [9] [] t161934 = true := by
  decide +kernel
def t161933 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t161933_ok : checkTreeNode 11 72 12 [1,7,0,4,10,6,0,0,2,3] [11,9] [] t161933 = true := by
  decide +kernel
def t161932 : CertTree := (.conflictDup 5 7 7 10)
theorem t161932_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,10,11,2,3] [7] [] t161932 = true := by
  decide +kernel
def t161931 : CertTree := (.branch false t191400 [(2,t191401),(7,t191402)])
theorem t161931_ok : checkTreeNode 11 72 12 [1,8,0,4,11,6,10,0,2,3] [7] [] t161931 = true := by
  dsimp only [t161931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191400_ok,t191401_ok,t191402_ok]
  decide +kernel
def t161930 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t161930_ok : checkTreeNode 11 72 12 [1,8,11,4,0,6,10,0,2,3] [7] [] t161930 = true := by
  decide +kernel
def t161929 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t161929_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,10,0,2,3] [11,7] [] t161929 = true := by
  decide +kernel
def t125669 : CertTree := (.conflictDup 3 6 6 10)
theorem t125669_ok : checkTreeNode 11 72 11 [1,0,0,4,10,6,8,7,2,3] [] [] t125669 = true := by
  decide +kernel
def t125668 : CertTree := (.conflictDup 2 4 5 7)
theorem t125668_ok : checkTreeNode 11 72 11 [1,0,10,4,0,6,8,7,2,3] [] [] t125668 = true := by
  decide +kernel
def t125667 : CertTree := (.advance 0 2 t161994)
theorem t125667_ok : checkTreeNode 11 72 11 [1,10,0,4,0,6,8,7,2,3] [] [] t125667 = true := by
  dsimp only [t125667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161994_ok]
  decide +kernel
def t125666 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t125666_ok : checkTreeNode 11 72 11 [1,0,0,4,0,6,8,7,2,3] [10] [] t125666 = true := by
  decide +kernel
def t125665 : CertTree := (.branch false t161991 [(2,t161992),(7,t161993)])
theorem t125665_ok : checkTreeNode 11 72 11 [1,9,0,4,8,6,7,0,2,3] [] [] t125665 = true := by
  dsimp only [t125665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161991_ok,t161992_ok,t161993_ok]
  decide +kernel
def t125664 : CertTree := (.conflictDup 3 5 7 10)
theorem t125664_ok : checkTreeNode 11 72 11 [1,0,8,4,10,6,7,9,2,3] [] [] t125664 = true := by
  decide +kernel
def t125663 : CertTree := (.conflictDup 0 2 7 9)
theorem t125663_ok : checkTreeNode 11 72 11 [1,10,8,4,0,6,7,9,2,3] [] [] t125663 = true := by
  decide +kernel
def t125662 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125662_ok : checkTreeNode 11 72 11 [1,0,8,4,0,6,7,9,2,3] [10] [] t125662 = true := by
  decide +kernel
def t125661 : CertTree := (.branch false t161988 [(4,t161989),(7,t161990)])
theorem t125661_ok : checkTreeNode 11 72 11 [1,9,8,4,0,6,7,0,2,3] [] [] t125661 = true := by
  dsimp only [t125661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161988_ok,t161989_ok,t161990_ok]
  decide +kernel
def t125660 : CertTree := (.branch false t161985 [(2,t161986),(4,t161987)])
theorem t125660_ok : checkTreeNode 11 72 11 [1,8,0,4,0,6,7,10,2,3] [] [] t125660 = true := by
  dsimp only [t125660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161985_ok,t161986_ok,t161987_ok]
  decide +kernel
def t125659 : CertTree := (.branch false t161982 [(2,t161983),(7,t161984)])
theorem t125659_ok : checkTreeNode 11 72 11 [1,8,0,4,10,6,7,0,2,3] [] [] t125659 = true := by
  dsimp only [t125659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161982_ok,t161983_ok,t161984_ok]
  decide +kernel
def t125658 : CertTree := (.branch false t161979 [(4,t161980),(7,t161981)])
theorem t125658_ok : checkTreeNode 11 72 11 [1,8,10,4,0,6,7,0,2,3] [] [] t125658 = true := by
  dsimp only [t125658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161979_ok,t161980_ok,t161981_ok]
  decide +kernel
def t125657 : CertTree := (.branch false t161975 [(2,t161976),(4,t161977),(7,t161978)])
theorem t125657_ok : checkTreeNode 11 72 11 [1,8,0,4,0,6,7,0,2,3] [10] [] t125657 = true := by
  dsimp only [t125657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161975_ok,t161976_ok,t161977_ok,t161978_ok]
  decide +kernel
def t125656 : CertTree := (.advance 3 5 t161974)
theorem t125656_ok : checkTreeNode 11 72 11 [1,9,0,4,7,6,8,0,2,3] [] [] t125656 = true := by
  dsimp only [t125656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161974_ok]
  decide +kernel
def t125655 : CertTree := (.conflictDup 5 7 7 10)
theorem t125655_ok : checkTreeNode 11 72 11 [1,0,8,4,7,6,9,10,2,3] [] [] t125655 = true := by
  decide +kernel
def t125654 : CertTree := (.conflictDup 1 4 4 7)
theorem t125654_ok : checkTreeNode 11 72 11 [1,10,8,4,7,6,9,0,2,3] [] [] t125654 = true := by
  decide +kernel
def t125653 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125653_ok : checkTreeNode 11 72 11 [1,0,8,4,7,6,9,0,2,3] [10] [] t125653 = true := by
  decide +kernel
def t125652 : CertTree := (.advance 3 5 t161973)
theorem t125652_ok : checkTreeNode 11 72 11 [1,8,0,4,7,6,0,10,2,3] [] [] t125652 = true := by
  dsimp only [t125652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161973_ok]
  decide +kernel
def t125651 : CertTree := (.advance 3 5 t161972)
theorem t125651_ok : checkTreeNode 11 72 11 [1,8,0,4,7,6,10,0,2,3] [] [] t125651 = true := by
  dsimp only [t125651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161972_ok]
  decide +kernel
def t125650 : CertTree := (.advance 3 5 t161971)
theorem t125650_ok : checkTreeNode 11 72 11 [1,8,10,4,7,6,0,0,2,3] [] [] t125650 = true := by
  dsimp only [t125650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161971_ok]
  decide +kernel
def t125649 : CertTree := (.dual 10000 [(1667,p 0xa9e39cc24318818c2),(1666,p 0x153c739820c6)] [])
theorem t125649_ok : checkTreeNode 11 72 11 [1,8,0,4,7,6,0,0,2,3] [10] [] t125649 = true := by
  decide +kernel
def t125648 : CertTree := (.advance 2 4 t161970)
theorem t125648_ok : checkTreeNode 11 72 11 [1,0,7,4,0,6,9,8,2,3] [] [] t125648 = true := by
  dsimp only [t125648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161970_ok]
  decide +kernel
def t125647 : CertTree := (.conflictDup 4 6 7 10)
theorem t125647_ok : checkTreeNode 11 72 11 [1,0,7,4,9,6,8,10,2,3] [] [] t125647 = true := by
  decide +kernel
def t125646 : CertTree := (.conflictDup 0 2 2 4)
theorem t125646_ok : checkTreeNode 11 72 11 [1,10,7,4,9,6,8,0,2,3] [] [] t125646 = true := by
  decide +kernel
def t125645 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125645_ok : checkTreeNode 11 72 11 [1,0,7,4,9,6,8,0,2,3] [10] [] t125645 = true := by
  decide +kernel
def t125644 : CertTree := (.advance 2 4 t161969)
theorem t125644_ok : checkTreeNode 11 72 11 [1,9,7,4,0,6,8,0,2,3] [] [] t125644 = true := by
  dsimp only [t125644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161969_ok]
  decide +kernel
def t125643 : CertTree := (.conflictDup 5 7 7 10)
theorem t125643_ok : checkTreeNode 11 72 11 [1,0,7,4,8,6,9,10,2,3] [] [] t125643 = true := by
  decide +kernel
def t125642 : CertTree := (.conflictDup 0 3 3 6)
theorem t125642_ok : checkTreeNode 11 72 11 [1,10,7,4,8,6,9,0,2,3] [] [] t125642 = true := by
  decide +kernel
def t125641 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125641_ok : checkTreeNode 11 72 11 [1,0,7,4,8,6,9,0,2,3] [10] [] t125641 = true := by
  decide +kernel
def t125640 : CertTree := (.conflictDup 1 3 7 10)
theorem t125640_ok : checkTreeNode 11 72 11 [1,8,7,4,0,6,0,10,2,3] [] [] t125640 = true := by
  decide +kernel
def t125639 : CertTree := (.conflictDup 0 3 5 7)
theorem t125639_ok : checkTreeNode 11 72 11 [1,8,7,4,0,6,10,0,2,3] [] [] t125639 = true := by
  decide +kernel
def t125638 : CertTree := (.conflictDup 0 3 4 6)
theorem t125638_ok : checkTreeNode 11 72 11 [1,8,7,4,10,6,0,0,2,3] [] [] t125638 = true := by
  decide +kernel
def t125637 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t125637_ok : checkTreeNode 11 72 11 [1,8,7,4,0,6,0,0,2,3] [10] [] t125637 = true := by
  decide +kernel
def t125636 : CertTree := (.advance 7 9 t161968)
theorem t125636_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,10,9,2,3] [] [] t125636 = true := by
  dsimp only [t125636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161968_ok]
  decide +kernel
def t125635 : CertTree := (.conflictDup 3 5 7 10)
theorem t125635_ok : checkTreeNode 11 72 11 [1,7,0,4,10,6,0,9,2,3] [] [] t125635 = true := by
  decide +kernel
def t125634 : CertTree := (.conflictDup 2 4 7 10)
theorem t125634_ok : checkTreeNode 11 72 11 [1,7,10,4,0,6,0,9,2,3] [] [] t125634 = true := by
  decide +kernel
def t125633 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t125633_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,0,9,2,3] [10] [] t125633 = true := by
  decide +kernel
def t125632 : CertTree := (.conflictDup 5 7 7 10)
theorem t125632_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,9,10,2,3] [] [] t125632 = true := by
  decide +kernel
def t125631 : CertTree := (.branch false t161965 [(2,t161966),(7,t161967)])
theorem t125631_ok : checkTreeNode 11 72 11 [1,7,0,4,10,6,9,0,2,3] [] [] t125631 = true := by
  dsimp only [t125631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161965_ok,t161966_ok,t161967_ok]
  decide +kernel
def t125630 : CertTree := (.branch false t161962 [(4,t161963),(7,t161964)])
theorem t125630_ok : checkTreeNode 11 72 11 [1,7,10,4,0,6,9,0,2,3] [] [] t125630 = true := by
  dsimp only [t125630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161962_ok,t161963_ok,t161964_ok]
  decide +kernel
def t125629 : CertTree := (.branch false t161958 [(2,t161959),(4,t161960),(7,t161961)])
theorem t125629_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,9,0,2,3] [10] [] t125629 = true := by
  dsimp only [t125629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161958_ok,t161959_ok,t161960_ok,t161961_ok]
  decide +kernel
def t125628 : CertTree := (.conflictDup 4 6 7 10)
theorem t125628_ok : checkTreeNode 11 72 11 [1,7,0,4,9,6,0,10,2,3] [] [] t125628 = true := by
  decide +kernel
def t125627 : CertTree := (.branch false t161955 [(2,t161956),(7,t161957)])
theorem t125627_ok : checkTreeNode 11 72 11 [1,7,0,4,9,6,10,0,2,3] [] [] t125627 = true := by
  dsimp only [t125627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161955_ok,t161956_ok,t161957_ok]
  decide +kernel
def t125626 : CertTree := (.branch false t161952 [(6,t161953),(7,t161954)])
theorem t125626_ok : checkTreeNode 11 72 11 [1,7,10,4,9,6,0,0,2,3] [] [] t125626 = true := by
  dsimp only [t125626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161952_ok,t161953_ok,t161954_ok]
  decide +kernel
def t125625 : CertTree := (.branch false t161948 [(2,t161949),(6,t161950),(7,t161951)])
theorem t125625_ok : checkTreeNode 11 72 11 [1,7,0,4,9,6,0,0,2,3] [10] [] t125625 = true := by
  dsimp only [t125625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161948_ok,t161949_ok,t161950_ok,t161951_ok]
  decide +kernel
def t125624 : CertTree := (.branch false t161945 [(4,t161946),(6,t161947)])
theorem t125624_ok : checkTreeNode 11 72 11 [1,7,9,4,0,6,0,10,2,3] [] [] t125624 = true := by
  dsimp only [t125624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161945_ok,t161946_ok,t161947_ok]
  decide +kernel
def t125623 : CertTree := (.conflictDup 1 3 5 7)
theorem t125623_ok : checkTreeNode 11 72 11 [1,7,9,4,0,6,10,0,2,3] [] [] t125623 = true := by
  decide +kernel
def t125622 : CertTree := (.conflictDup 1 3 4 6)
theorem t125622_ok : checkTreeNode 11 72 11 [1,7,9,4,10,6,0,0,2,3] [] [] t125622 = true := by
  decide +kernel
def t125621 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t125621_ok : checkTreeNode 11 72 11 [1,7,9,4,0,6,0,0,2,3] [10] [] t125621 = true := by
  decide +kernel
def t125620 : CertTree := (.branch false t161941 [(2,t161942),(4,t161943),(6,t161944)])
theorem t125620_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,0,10,2,3] [9] [] t125620 = true := by
  dsimp only [t125620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161941_ok,t161942_ok,t161943_ok,t161944_ok]
  decide +kernel
def t125619 : CertTree := (.branch false t161937 [(2,t161938),(4,t161939),(7,t161940)])
theorem t125619_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,10,0,2,3] [9] [] t125619 = true := by
  dsimp only [t125619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161937_ok,t161938_ok,t161939_ok,t161940_ok]
  decide +kernel
def t125618 : CertTree := (.branch false t161933 [(2,t161934),(6,t161935),(7,t161936)])
theorem t125618_ok : checkTreeNode 11 72 11 [1,7,0,4,10,6,0,0,2,3] [9] [] t125618 = true := by
  dsimp only [t125618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161933_ok,t161934_ok,t161935_ok,t161936_ok]
  decide +kernel
def t125617 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t125617_ok : checkTreeNode 11 72 11 [1,7,10,4,0,6,0,0,2,3] [9] [] t125617 = true := by
  decide +kernel
def t125616 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t125616_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,0,0,2,3] [10,9] [] t125616 = true := by
  decide +kernel
def t125615 : CertTree := (.dual 10000 [(571,p 0x1528e61e31482c418820c2),(1429,p 0x111ce61a314824318818c2),(286,p 0x1e39cc34529018c6)] [])
theorem t125615_ok : checkTreeNode 11 72 11 [1,8,0,4,0,6,0,10,2,3] [7] [] t125615 = true := by
  decide +kernel
def t125614 : CertTree := (.branch false t161929 [(2,t161930),(4,t161931),(7,t161932)])
theorem t125614_ok : checkTreeNode 11 72 11 [1,8,0,4,0,6,10,0,2,3] [7] [] t125614 = true := by
  dsimp only [t125614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161929_ok,t161930_ok,t161931_ok,t161932_ok]
  decide +kernel
def t125613 : CertTree := (.dual 10000 [(1667,p 0xa9e39cc24318818c2),(1666,p 0x153c739820c6)] [])
theorem t125613_ok : checkTreeNode 11 72 11 [1,8,0,4,10,6,0,0,2,3] [7] [] t125613 = true := by
  decide +kernel
def t125612 : CertTree := (.dual 10003 [(53,p 0x2aa92730f1ca40e51862883142),(263,p 0xaaa41cc3c62903146),(947,p 0xaaa41cc3c62902946),(53,p 0xaa641cc3c62902946),(263,p 0xa9e39cc3462902946),(158,p 0x739c294a)] [])
theorem t125612_ok : checkTreeNode 11 72 11 [1,8,10,4,0,6,0,0,2,3] [7] [] t125612 = true := by
  decide +kernel
def t125611 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t125611_ok : checkTreeNode 11 72 11 [1,8,0,4,0,6,0,0,2,3] [10,7] [] t125611 = true := by
  decide +kernel
def t86703 : CertTree := (.branch false t125666 [(1,t125667),(2,t125668),(4,t125669)])
theorem t86703_ok : checkTreeNode 11 72 10 [1,0,0,4,0,6,8,7,2,3] [] [] t86703 = true := by
  dsimp only [t86703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125666_ok,t125667_ok,t125668_ok,t125669_ok]
  decide +kernel
def t86702 : CertTree := (.conflictDup 4 6 7 10)
theorem t86702_ok : checkTreeNode 11 72 10 [1,0,0,4,8,6,7,9,2,3] [] [] t86702 = true := by
  decide +kernel
def t86701 : CertTree := (.conflictDup 2 4 5 7)
theorem t86701_ok : checkTreeNode 11 72 10 [1,0,9,4,8,6,7,0,2,3] [] [] t86701 = true := by
  decide +kernel
def t86700 : CertTree := (.advance 0 2 t125665)
theorem t86700_ok : checkTreeNode 11 72 10 [1,9,0,4,8,6,7,0,2,3] [] [] t86700 = true := by
  dsimp only [t86700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125665_ok]
  decide +kernel
def t86699 : CertTree := (.dual 9999 [(667,p 0xa9483894185962082),(666,p 0xa9483884185922082),(1334,p 0x1084)] [])
theorem t86699_ok : checkTreeNode 11 72 10 [1,0,0,4,8,6,7,0,2,3] [9] [] t86699 = true := by
  decide +kernel
def t86698 : CertTree := (.branch false t125662 [(1,t125663),(4,t125664)])
theorem t86698_ok : checkTreeNode 11 72 10 [1,0,8,4,0,6,7,9,2,3] [] [] t86698 = true := by
  dsimp only [t86698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125662_ok,t125663_ok,t125664_ok]
  decide +kernel
def t86697 : CertTree := (.conflictDup 3 5 5 7)
theorem t86697_ok : checkTreeNode 11 72 10 [1,0,8,4,9,6,7,0,2,3] [] [] t86697 = true := by
  decide +kernel
def t86696 : CertTree := (.advance 0 2 t125661)
theorem t86696_ok : checkTreeNode 11 72 10 [1,9,8,4,0,6,7,0,2,3] [] [] t86696 = true := by
  dsimp only [t86696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125661_ok]
  decide +kernel
def t86695 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t86695_ok : checkTreeNode 11 72 10 [1,0,8,4,0,6,7,0,2,3] [9] [] t86695 = true := by
  decide +kernel
def t86694 : CertTree := (.branch false t125657 [(2,t125658),(4,t125659),(7,t125660)])
theorem t86694_ok : checkTreeNode 11 72 10 [1,8,0,4,0,6,7,0,2,3] [] [] t86694 = true := by
  dsimp only [t86694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125657_ok,t125658_ok,t125659_ok,t125660_ok]
  decide +kernel
def t86693 : CertTree := (.conflictDup 5 7 7 10)
theorem t86693_ok : checkTreeNode 11 72 10 [1,0,0,4,7,6,8,9,2,3] [] [] t86693 = true := by
  decide +kernel
def t86692 : CertTree := (.conflictDup 2 4 4 6)
theorem t86692_ok : checkTreeNode 11 72 10 [1,0,9,4,7,6,8,0,2,3] [] [] t86692 = true := by
  decide +kernel
def t86691 : CertTree := (.advance 0 2 t125656)
theorem t86691_ok : checkTreeNode 11 72 10 [1,9,0,4,7,6,8,0,2,3] [] [] t86691 = true := by
  dsimp only [t86691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125656_ok]
  decide +kernel
def t86690 : CertTree := (.dual 9998 [(417,p 0x2a520e290614828941079a3082),(416,p 0x1529071283094147962882)] [])
theorem t86690_ok : checkTreeNode 11 72 10 [1,0,0,4,7,6,8,0,2,3] [9] [] t86690 = true := by
  decide +kernel
def t86689 : CertTree := (.conflictDup 3 5 7 9)
theorem t86689_ok : checkTreeNode 11 72 10 [1,0,8,4,7,6,0,9,2,3] [] [] t86689 = true := by
  decide +kernel
def t86688 : CertTree := (.branch false t125653 [(1,t125654),(7,t125655)])
theorem t86688_ok : checkTreeNode 11 72 10 [1,0,8,4,7,6,9,0,2,3] [] [] t86688 = true := by
  dsimp only [t86688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125653_ok,t125654_ok,t125655_ok]
  decide +kernel
def t86687 : CertTree := (.conflictDup 1 3 3 6)
theorem t86687_ok : checkTreeNode 11 72 10 [1,9,8,4,7,6,0,0,2,3] [] [] t86687 = true := by
  decide +kernel
def t86686 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86686_ok : checkTreeNode 11 72 10 [1,0,8,4,7,6,0,0,2,3] [9] [] t86686 = true := by
  decide +kernel
def t86685 : CertTree := (.branch false t125649 [(2,t125650),(6,t125651),(7,t125652)])
theorem t86685_ok : checkTreeNode 11 72 10 [1,8,0,4,7,6,0,0,2,3] [] [] t86685 = true := by
  dsimp only [t86685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125649_ok,t125650_ok,t125651_ok,t125652_ok]
  decide +kernel
def t86684 : CertTree := (.advance 7 9 t125648)
theorem t86684_ok : checkTreeNode 11 72 10 [1,0,7,4,0,6,9,8,2,3] [] [] t86684 = true := by
  dsimp only [t86684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125648_ok]
  decide +kernel
def t86683 : CertTree := (.conflictDup 3 5 7 10)
theorem t86683_ok : checkTreeNode 11 72 10 [1,0,7,4,9,6,0,8,2,3] [] [] t86683 = true := by
  decide +kernel
def t86682 : CertTree := (.conflictDup 0 2 7 9)
theorem t86682_ok : checkTreeNode 11 72 10 [1,9,7,4,0,6,0,8,2,3] [] [] t86682 = true := by
  decide +kernel
def t86681 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t86681_ok : checkTreeNode 11 72 10 [1,0,7,4,0,6,0,8,2,3] [9] [] t86681 = true := by
  decide +kernel
def t86680 : CertTree := (.conflictDup 5 7 7 10)
theorem t86680_ok : checkTreeNode 11 72 10 [1,0,7,4,0,6,8,9,2,3] [] [] t86680 = true := by
  decide +kernel
def t86679 : CertTree := (.branch false t125645 [(1,t125646),(7,t125647)])
theorem t86679_ok : checkTreeNode 11 72 10 [1,0,7,4,9,6,8,0,2,3] [] [] t86679 = true := by
  dsimp only [t86679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125645_ok,t125646_ok,t125647_ok]
  decide +kernel
def t86678 : CertTree := (.advance 0 2 t125644)
theorem t86678_ok : checkTreeNode 11 72 10 [1,9,7,4,0,6,8,0,2,3] [] [] t86678 = true := by
  dsimp only [t86678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125644_ok]
  decide +kernel
def t86677 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t86677_ok : checkTreeNode 11 72 10 [1,0,7,4,0,6,8,0,2,3] [9] [] t86677 = true := by
  decide +kernel
def t86676 : CertTree := (.conflictDup 4 6 7 10)
theorem t86676_ok : checkTreeNode 11 72 10 [1,0,7,4,8,6,0,9,2,3] [] [] t86676 = true := by
  decide +kernel
def t86675 : CertTree := (.branch false t125641 [(1,t125642),(7,t125643)])
theorem t86675_ok : checkTreeNode 11 72 10 [1,0,7,4,8,6,9,0,2,3] [] [] t86675 = true := by
  dsimp only [t86675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125641_ok,t125642_ok,t125643_ok]
  decide +kernel
def t86674 : CertTree := (.dual 10000 [(3333,p 0xa9e39cc),(3334,p 0x39ce)] [])
theorem t86674_ok : checkTreeNode 11 72 10 [1,9,7,4,8,6,0,0,2,3] [] [] t86674 = true := by
  decide +kernel
def t86673 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86673_ok : checkTreeNode 11 72 10 [1,0,7,4,8,6,0,0,2,3] [9] [] t86673 = true := by
  decide +kernel
def t86672 : CertTree := (.branch false t125637 [(4,t125638),(6,t125639),(7,t125640)])
theorem t86672_ok : checkTreeNode 11 72 10 [1,8,7,4,0,6,0,0,2,3] [] [] t86672 = true := by
  dsimp only [t86672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125637_ok,t125638_ok,t125639_ok,t125640_ok]
  decide +kernel
def t86671 : CertTree := (.branch false t125633 [(2,t125634),(4,t125635),(6,t125636)])
theorem t86671_ok : checkTreeNode 11 72 10 [1,7,0,4,0,6,0,9,2,3] [] [] t86671 = true := by
  dsimp only [t86671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125633_ok,t125634_ok,t125635_ok,t125636_ok]
  decide +kernel
def t86670 : CertTree := (.branch false t125629 [(2,t125630),(4,t125631),(7,t125632)])
theorem t86670_ok : checkTreeNode 11 72 10 [1,7,0,4,0,6,9,0,2,3] [] [] t86670 = true := by
  dsimp only [t86670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125629_ok,t125630_ok,t125631_ok,t125632_ok]
  decide +kernel
def t86669 : CertTree := (.branch false t125625 [(2,t125626),(6,t125627),(7,t125628)])
theorem t86669_ok : checkTreeNode 11 72 10 [1,7,0,4,9,6,0,0,2,3] [] [] t86669 = true := by
  dsimp only [t86669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125625_ok,t125626_ok,t125627_ok,t125628_ok]
  decide +kernel
def t86668 : CertTree := (.branch false t125621 [(4,t125622),(6,t125623),(7,t125624)])
theorem t86668_ok : checkTreeNode 11 72 10 [1,7,9,4,0,6,0,0,2,3] [] [] t86668 = true := by
  dsimp only [t86668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125621_ok,t125622_ok,t125623_ok,t125624_ok]
  decide +kernel
def t86667 : CertTree := (.branch false t125616 [(2,t125617),(4,t125618),(6,t125619),(7,t125620)])
theorem t86667_ok : checkTreeNode 11 72 10 [1,7,0,4,0,6,0,0,2,3] [9] [] t86667 = true := by
  dsimp only [t86667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125616_ok,t125617_ok,t125618_ok,t125619_ok,t125620_ok]
  decide +kernel
def t86666 : CertTree := (.branch false t125611 [(2,t125612),(4,t125613),(6,t125614),(7,t125615)])
theorem t86666_ok : checkTreeNode 11 72 10 [1,8,0,4,0,6,0,0,2,3] [7] [] t86666 = true := by
  dsimp only [t86666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125611_ok,t125612_ok,t125613_ok,t125614_ok,t125615_ok]
  decide +kernel
def t52100 : CertTree := (.advance 7 9 t86703)
theorem t52100_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,8,7,2,3] [] [] t52100 = true := by
  dsimp only [t52100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86703_ok]
  decide +kernel
def t52099 : CertTree := (.conflictDup 3 5 7 10)
theorem t52099_ok : checkTreeNode 11 72 9 [1,0,0,4,8,6,0,7,2,3] [] [] t52099 = true := by
  decide +kernel
def t52098 : CertTree := (.conflictDup 2 4 7 10)
theorem t52098_ok : checkTreeNode 11 72 9 [1,0,8,4,0,6,0,7,2,3] [] [] t52098 = true := by
  decide +kernel
def t52097 : CertTree := (.conflictDup 0 2 7 9)
theorem t52097_ok : checkTreeNode 11 72 9 [1,8,0,4,0,6,0,7,2,3] [] [] t52097 = true := by
  decide +kernel
def t52096 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t52096_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,0,7,2,3] [8] [] t52096 = true := by
  decide +kernel
def t52095 : CertTree := (.conflictDup 5 7 7 10)
theorem t52095_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,7,8,2,3] [] [] t52095 = true := by
  decide +kernel
def t52094 : CertTree := (.branch false t86699 [(1,t86700),(2,t86701),(7,t86702)])
theorem t52094_ok : checkTreeNode 11 72 9 [1,0,0,4,8,6,7,0,2,3] [] [] t52094 = true := by
  dsimp only [t52094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86699_ok,t86700_ok,t86701_ok,t86702_ok]
  decide +kernel
def t52093 : CertTree := (.branch false t86695 [(1,t86696),(4,t86697),(7,t86698)])
theorem t52093_ok : checkTreeNode 11 72 9 [1,0,8,4,0,6,7,0,2,3] [] [] t52093 = true := by
  dsimp only [t52093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86695_ok,t86696_ok,t86697_ok,t86698_ok]
  decide +kernel
def t52092 : CertTree := (.advance 0 2 t86694)
theorem t52092_ok : checkTreeNode 11 72 9 [1,8,0,4,0,6,7,0,2,3] [] [] t52092 = true := by
  dsimp only [t52092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86694_ok]
  decide +kernel
def t52091 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t52091_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,7,0,2,3] [8] [] t52091 = true := by
  decide +kernel
def t52090 : CertTree := (.conflictDup 4 6 7 10)
theorem t52090_ok : checkTreeNode 11 72 9 [1,0,0,4,7,6,0,8,2,3] [] [] t52090 = true := by
  decide +kernel
def t52089 : CertTree := (.branch false t86690 [(1,t86691),(2,t86692),(7,t86693)])
theorem t52089_ok : checkTreeNode 11 72 9 [1,0,0,4,7,6,8,0,2,3] [] [] t52089 = true := by
  dsimp only [t52089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86690_ok,t86691_ok,t86692_ok,t86693_ok]
  decide +kernel
def t52088 : CertTree := (.branch false t86686 [(1,t86687),(6,t86688),(7,t86689)])
theorem t52088_ok : checkTreeNode 11 72 9 [1,0,8,4,7,6,0,0,2,3] [] [] t52088 = true := by
  dsimp only [t52088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86686_ok,t86687_ok,t86688_ok,t86689_ok]
  decide +kernel
def t52087 : CertTree := (.advance 0 2 t86685)
theorem t52087_ok : checkTreeNode 11 72 9 [1,8,0,4,7,6,0,0,2,3] [] [] t52087 = true := by
  dsimp only [t52087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86685_ok]
  decide +kernel
def t52086 : CertTree := (.dual 10000 [(417,p 0x55528e61072873906962882),(416,p 0x55524e60e72873906962882),(834,p 0x54739c48a1082),(833,p 0x1ce70a1082)] [])
theorem t52086_ok : checkTreeNode 11 72 9 [1,0,0,4,7,6,0,0,2,3] [8] [] t52086 = true := by
  decide +kernel
def t52085 : CertTree := (.branch false t86681 [(1,t86682),(4,t86683),(6,t86684)])
theorem t52085_ok : checkTreeNode 11 72 9 [1,0,7,4,0,6,0,8,2,3] [] [] t52085 = true := by
  dsimp only [t52085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86681_ok,t86682_ok,t86683_ok,t86684_ok]
  decide +kernel
def t52084 : CertTree := (.branch false t86677 [(1,t86678),(4,t86679),(7,t86680)])
theorem t52084_ok : checkTreeNode 11 72 9 [1,0,7,4,0,6,8,0,2,3] [] [] t52084 = true := by
  dsimp only [t52084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86677_ok,t86678_ok,t86679_ok,t86680_ok]
  decide +kernel
def t52083 : CertTree := (.branch false t86673 [(1,t86674),(6,t86675),(7,t86676)])
theorem t52083_ok : checkTreeNode 11 72 9 [1,0,7,4,8,6,0,0,2,3] [] [] t52083 = true := by
  dsimp only [t52083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86673_ok,t86674_ok,t86675_ok,t86676_ok]
  decide +kernel
def t52082 : CertTree := (.advance 0 2 t86672)
theorem t52082_ok : checkTreeNode 11 72 9 [1,8,7,4,0,6,0,0,2,3] [] [] t52082 = true := by
  dsimp only [t52082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86672_ok]
  decide +kernel
def t52081 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t52081_ok : checkTreeNode 11 72 9 [1,0,7,4,0,6,0,0,2,3] [8] [] t52081 = true := by
  decide +kernel
def t52080 : CertTree := (.branch false t86667 [(2,t86668),(4,t86669),(6,t86670),(7,t86671)])
theorem t52080_ok : checkTreeNode 11 72 9 [1,7,0,4,0,6,0,0,2,3] [] [] t52080 = true := by
  dsimp only [t52080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86667_ok,t86668_ok,t86669_ok,t86670_ok,t86671_ok]
  decide +kernel
def t52079 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t52079_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,0,8,2,3] [7] [] t52079 = true := by
  decide +kernel
def t52078 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t52078_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,8,0,2,3] [7] [] t52078 = true := by
  decide +kernel
def t52077 : CertTree := (.dual 10000 [(417,p 0x55528e61072873906962882),(416,p 0x55524e60e72873906962882),(834,p 0x54739c48a1082),(833,p 0x1ce70a1082)] [])
theorem t52077_ok : checkTreeNode 11 72 9 [1,0,0,4,8,6,0,0,2,3] [7] [] t52077 = true := by
  decide +kernel
def t52076 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t52076_ok : checkTreeNode 11 72 9 [1,0,8,4,0,6,0,0,2,3] [7] [] t52076 = true := by
  decide +kernel
def t52075 : CertTree := (.advance 0 2 t86666)
theorem t52075_ok : checkTreeNode 11 72 9 [1,8,0,4,0,6,0,0,2,3] [7] [] t52075 = true := by
  dsimp only [t52075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86666_ok]
  decide +kernel
def t52074 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t52074_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,0,0,2,3] [8,7] [] t52074 = true := by
  decide +kernel
def t26728 : CertTree := (.branch false t52096 [(1,t52097),(2,t52098),(4,t52099),(6,t52100)])
theorem t26728_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,0,7,2,3] [] [] t26728 = true := by
  dsimp only [t26728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52096_ok,t52097_ok,t52098_ok,t52099_ok,t52100_ok]
  decide +kernel
def t26727 : CertTree := (.branch false t52091 [(1,t52092),(2,t52093),(4,t52094),(7,t52095)])
theorem t26727_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,7,0,2,3] [] [] t26727 = true := by
  dsimp only [t26727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52091_ok,t52092_ok,t52093_ok,t52094_ok,t52095_ok]
  decide +kernel
def t26726 : CertTree := (.branch false t52086 [(1,t52087),(2,t52088),(6,t52089),(7,t52090)])
theorem t26726_ok : checkTreeNode 11 72 8 [1,0,0,4,7,6,0,0,2,3] [] [] t26726 = true := by
  dsimp only [t26726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52086_ok,t52087_ok,t52088_ok,t52089_ok,t52090_ok]
  decide +kernel
def t26725 : CertTree := (.branch false t52081 [(1,t52082),(4,t52083),(6,t52084),(7,t52085)])
theorem t26725_ok : checkTreeNode 11 72 8 [1,0,7,4,0,6,0,0,2,3] [] [] t26725 = true := by
  dsimp only [t26725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52081_ok,t52082_ok,t52083_ok,t52084_ok,t52085_ok]
  decide +kernel
def t26724 : CertTree := (.advance 0 2 t52080)
theorem t26724_ok : checkTreeNode 11 72 8 [1,7,0,4,0,6,0,0,2,3] [] [] t26724 = true := by
  dsimp only [t26724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52080_ok]
  decide +kernel
def t26723 : CertTree := (.branch false t52074 [(1,t52075),(2,t52076),(4,t52077),(6,t52078),(7,t52079)])
theorem t26723_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,0,0,2,3] [7] [] t26723 = true := by
  dsimp only [t26723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52074_ok,t52075_ok,t52076_ok,t52077_ok,t52078_ok,t52079_ok]
  decide +kernel
def t11026 : CertTree := (.branch false t26723 [(1,t26724),(2,t26725),(4,t26726),(6,t26727),(7,t26728)])
theorem t11026_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,0,0,2,3] [] [] t11026 = true := by
  dsimp only [t11026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26723_ok,t26724_ok,t26725_ok,t26726_ok,t26727_ok,t26728_ok]
  decide +kernel
end Pure11L72
