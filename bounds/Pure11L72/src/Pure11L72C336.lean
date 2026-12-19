import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230283 : CertTree := (.conflictDup 0 5 6 10)
theorem t230283_ok : checkTreeNode 11 72 18 [2,12,8,10,1,4,17,7,6,3] [] [] t230283 = true := by
  decide +kernel
def t230282 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t230282_ok : checkTreeNode 11 72 18 [2,12,8,10,1,4,0,7,6,3] [17] [] t230282 = true := by
  decide +kernel
def t229754 : CertTree := (.branch false t230282 [(6,t230283)])
theorem t229754_ok : checkTreeNode 11 72 17 [2,12,8,10,1,4,0,7,6,3] [] [] t229754 = true := by
  dsimp only [t229754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230282_ok,t230283_ok]
  decide +kernel
def t229753 : CertTree := (.conflictDup 3 6 7 9)
theorem t229753_ok : checkTreeNode 11 72 17 [2,9,6,16,1,4,8,14,7,3] [] [] t229753 = true := by
  decide +kernel
def t229752 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229752_ok : checkTreeNode 11 72 17 [2,9,6,0,1,4,8,14,7,3] [16] [] t229752 = true := by
  decide +kernel
def t228322 : CertTree := (.advance 7 10 t229754)
theorem t228322_ok : checkTreeNode 11 72 16 [2,12,8,10,1,4,0,7,6,3] [] [] t228322 = true := by
  dsimp only [t228322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229754_ok]
  decide +kernel
def t228321 : CertTree := (.branch false t229752 [(3,t229753)])
theorem t228321_ok : checkTreeNode 11 72 16 [2,9,6,0,1,4,8,14,7,3] [] [] t228321 = true := by
  dsimp only [t228321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229752_ok,t229753_ok]
  decide +kernel
def t225447 : CertTree := (.advance 3 6 t228322)
theorem t225447_ok : checkTreeNode 11 72 15 [2,12,8,10,1,4,0,7,6,3] [] [] t225447 = true := by
  dsimp only [t225447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228322_ok]
  decide +kernel
def t225446 : CertTree := (.advance 1 3 t228321)
theorem t225446_ok : checkTreeNode 11 72 15 [2,9,6,0,1,4,8,14,7,3] [] [] t225446 = true := by
  dsimp only [t225446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228321_ok]
  decide +kernel
def t225445 : CertTree := (.conflictDup 1 3 3 5)
theorem t225445_ok : checkTreeNode 11 72 15 [2,9,6,14,1,4,8,0,7,3] [] [] t225445 = true := by
  decide +kernel
def t225444 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t225444_ok : checkTreeNode 11 72 15 [2,9,6,0,1,4,8,0,7,3] [14] [] t225444 = true := by
  decide +kernel
def t225443 : CertTree := (.conflictDup 2 5 7 10)
theorem t225443_ok : checkTreeNode 11 72 15 [2,7,6,14,1,4,12,10,8,3] [] [] t225443 = true := by
  decide +kernel
def t225442 : CertTree := (.dual 5 [(1,p 0x1a2906)] [])
theorem t225442_ok : checkTreeNode 11 72 15 [2,7,6,0,1,4,12,10,8,3] [14] [] t225442 = true := by
  decide +kernel
def t225441 : CertTree := (.conflictDup 0 4 6 10)
theorem t225441_ok : checkTreeNode 11 72 15 [2,6,14,10,1,4,13,7,9,3] [] [] t225441 = true := by
  decide +kernel
def t225440 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225440_ok : checkTreeNode 11 72 15 [2,6,0,10,1,4,13,7,9,3] [14] [] t225440 = true := by
  decide +kernel
def t219494 : CertTree := (.advance 0 2 t225447)
theorem t219494_ok : checkTreeNode 11 72 14 [2,12,8,10,1,4,0,7,6,3] [] [] t219494 = true := by
  dsimp only [t219494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225447_ok]
  decide +kernel
def t219493 : CertTree := (.branch false t225444 [(3,t225445),(7,t225446)])
theorem t219493_ok : checkTreeNode 11 72 14 [2,9,6,0,1,4,8,0,7,3] [] [] t219493 = true := by
  dsimp only [t219493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225444_ok,t225445_ok,t225446_ok]
  decide +kernel
def t219492 : CertTree := (.branch false t225442 [(3,t225443)])
theorem t219492_ok : checkTreeNode 11 72 14 [2,7,6,0,1,4,12,10,8,3] [] [] t219492 = true := by
  dsimp only [t219492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225442_ok,t225443_ok]
  decide +kernel
def t219491 : CertTree := (.conflictDup 2 4 7 9)
theorem t219491_ok : checkTreeNode 11 72 14 [2,6,9,11,1,4,0,13,7,3] [] [] t219491 = true := by
  decide +kernel
def t219490 : CertTree := (.conflictDup 0 3 5 7)
theorem t219490_ok : checkTreeNode 11 72 14 [2,6,9,11,1,4,13,0,7,3] [] [] t219490 = true := by
  decide +kernel
def t219489 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t219489_ok : checkTreeNode 11 72 14 [2,6,9,11,1,4,0,0,7,3] [13] [] t219489 = true := by
  decide +kernel
def t219488 : CertTree := (.branch false t225440 [(2,t225441)])
theorem t219488_ok : checkTreeNode 11 72 14 [2,6,0,10,1,4,13,7,9,3] [] [] t219488 = true := by
  dsimp only [t219488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225440_ok,t225441_ok]
  decide +kernel
def t219487 : CertTree := (.conflictDup 1 3 7 10)
theorem t219487_ok : checkTreeNode 11 72 14 [2,6,13,10,1,4,0,7,9,3] [] [] t219487 = true := by
  decide +kernel
def t219486 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t219486_ok : checkTreeNode 11 72 14 [2,6,0,10,1,4,0,7,9,3] [13] [] t219486 = true := by
  decide +kernel
def t206267 : CertTree := (.conflictDup 5 7 7 10)
theorem t206267_ok : checkTreeNode 11 72 13 [2,0,8,10,1,4,12,7,6,3] [] [] t206267 = true := by
  decide +kernel
def t206266 : CertTree := (.advance 7 9 t219494)
theorem t206266_ok : checkTreeNode 11 72 13 [2,12,8,10,1,4,0,7,6,3] [] [] t206266 = true := by
  dsimp only [t206266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219494_ok]
  decide +kernel
def t206265 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t206265_ok : checkTreeNode 11 72 13 [2,0,8,10,1,4,0,7,6,3] [12] [] t206265 = true := by
  decide +kernel
def t206264 : CertTree := (.conflictDup 5 7 7 10)
theorem t206264_ok : checkTreeNode 11 72 13 [2,8,11,0,1,4,12,7,6,3] [] [] t206264 = true := by
  decide +kernel
def t206263 : CertTree := (.conflictDup 3 5 7 9)
theorem t206263_ok : checkTreeNode 11 72 13 [2,8,11,12,1,4,0,7,6,3] [] [] t206263 = true := by
  decide +kernel
def t206262 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t206262_ok : checkTreeNode 11 72 13 [2,8,11,0,1,4,0,7,6,3] [12] [] t206262 = true := by
  decide +kernel
def t206261 : CertTree := (.conflictDup 5 7 7 10)
theorem t206261_ok : checkTreeNode 11 72 13 [2,9,8,0,1,4,12,6,7,3] [] [] t206261 = true := by
  decide +kernel
def t206260 : CertTree := (.conflictDup 3 5 7 9)
theorem t206260_ok : checkTreeNode 11 72 13 [2,9,8,12,1,4,0,6,7,3] [] [] t206260 = true := by
  decide +kernel
def t206259 : CertTree := (.dual 11 [(1,p 0xa94730839478c41852082902)] [])
theorem t206259_ok : checkTreeNode 11 72 13 [2,9,8,0,1,4,0,6,7,3] [12] [] t206259 = true := by
  decide +kernel
def t206258 : CertTree := (.advance 4 7 t219493)
theorem t206258_ok : checkTreeNode 11 72 13 [2,9,6,0,1,4,8,0,7,3] [] [] t206258 = true := by
  dsimp only [t206258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219493_ok]
  decide +kernel
def t206257 : CertTree := (.advance 1 3 t219492)
theorem t206257_ok : checkTreeNode 11 72 13 [2,7,6,0,1,4,12,10,8,3] [] [] t206257 = true := by
  dsimp only [t206257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219492_ok]
  decide +kernel
def t206256 : CertTree := (.conflictDup 2 4 7 9)
theorem t206256_ok : checkTreeNode 11 72 13 [2,7,6,12,1,4,0,10,8,3] [] [] t206256 = true := by
  decide +kernel
def t206255 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t206255_ok : checkTreeNode 11 72 13 [2,7,6,0,1,4,0,10,8,3] [12] [] t206255 = true := by
  decide +kernel
def t206254 : CertTree := (.conflictDup 3 5 5 7)
theorem t206254_ok : checkTreeNode 11 72 13 [2,6,0,12,1,4,9,11,7,3] [] [] t206254 = true := by
  decide +kernel
def t206253 : CertTree := (.conflictDup 1 3 7 9)
theorem t206253_ok : checkTreeNode 11 72 13 [2,6,12,0,1,4,9,11,7,3] [] [] t206253 = true := by
  decide +kernel
def t206252 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206252_ok : checkTreeNode 11 72 13 [2,6,0,0,1,4,9,11,7,3] [12] [] t206252 = true := by
  decide +kernel
def t206251 : CertTree := (.conflictDup 0 3 7 9)
theorem t206251_ok : checkTreeNode 11 72 13 [2,6,11,0,1,4,9,12,7,3] [] [] t206251 = true := by
  decide +kernel
def t206250 : CertTree := (.conflictDup 3 5 5 7)
theorem t206250_ok : checkTreeNode 11 72 13 [2,6,11,12,1,4,9,0,7,3] [] [] t206250 = true := by
  decide +kernel
def t206249 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t206249_ok : checkTreeNode 11 72 13 [2,6,11,0,1,4,9,0,7,3] [12] [] t206249 = true := by
  decide +kernel
def t206248 : CertTree := (.conflictDup 0 3 4 7)
theorem t206248_ok : checkTreeNode 11 72 13 [2,6,9,0,1,4,12,11,7,3] [] [] t206248 = true := by
  decide +kernel
def t206247 : CertTree := (.conflictDup 2 4 7 10)
theorem t206247_ok : checkTreeNode 11 72 13 [2,6,9,12,1,4,0,11,7,3] [] [] t206247 = true := by
  decide +kernel
def t206246 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t206246_ok : checkTreeNode 11 72 13 [2,6,9,0,1,4,0,11,7,3] [12] [] t206246 = true := by
  decide +kernel
def t206245 : CertTree := (.branch false t219489 [(6,t219490),(7,t219491)])
theorem t206245_ok : checkTreeNode 11 72 13 [2,6,9,11,1,4,0,0,7,3] [] [] t206245 = true := by
  dsimp only [t206245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219489_ok,t219490_ok,t219491_ok]
  decide +kernel
def t206244 : CertTree := (.branch false t219486 [(2,t219487),(6,t219488)])
theorem t206244_ok : checkTreeNode 11 72 13 [2,6,0,10,1,4,0,7,9,3] [] [] t206244 = true := by
  dsimp only [t206244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219486_ok,t219487_ok,t219488_ok]
  decide +kernel
def t181521 : CertTree := (.branch false t206265 [(1,t206266),(6,t206267)])
theorem t181521_ok : checkTreeNode 11 72 12 [2,0,8,10,1,4,0,7,6,3] [] [] t181521 = true := by
  dsimp only [t181521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206265_ok,t206266_ok,t206267_ok]
  decide +kernel
def t181520 : CertTree := (.conflictDup 4 7 7 10)
theorem t181520_ok : checkTreeNode 11 72 12 [2,10,8,0,1,4,11,7,6,3] [] [] t181520 = true := by
  decide +kernel
def t181519 : CertTree := (.conflictDup 3 6 7 10)
theorem t181519_ok : checkTreeNode 11 72 12 [2,10,8,11,1,4,0,7,6,3] [] [] t181519 = true := by
  decide +kernel
def t181518 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t181518_ok : checkTreeNode 11 72 12 [2,10,8,0,1,4,0,7,6,3] [11] [] t181518 = true := by
  decide +kernel
def t181517 : CertTree := (.conflictDup 4 7 7 10)
theorem t181517_ok : checkTreeNode 11 72 12 [2,8,0,0,1,4,11,7,6,3] [] [] t181517 = true := by
  decide +kernel
def t181516 : CertTree := (.conflictDup 3 6 7 10)
theorem t181516_ok : checkTreeNode 11 72 12 [2,8,0,11,1,4,0,7,6,3] [] [] t181516 = true := by
  decide +kernel
def t181515 : CertTree := (.branch false t206262 [(3,t206263),(6,t206264)])
theorem t181515_ok : checkTreeNode 11 72 12 [2,8,11,0,1,4,0,7,6,3] [] [] t181515 = true := by
  dsimp only [t181515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206262_ok,t206263_ok,t206264_ok]
  decide +kernel
def t181514 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t181514_ok : checkTreeNode 11 72 12 [2,8,0,0,1,4,0,7,6,3] [11] [] t181514 = true := by
  decide +kernel
def t181513 : CertTree := (.conflictDup 0 3 7 9)
theorem t181513_ok : checkTreeNode 11 72 12 [2,8,7,0,1,4,0,11,6,3] [] [] t181513 = true := by
  decide +kernel
def t181512 : CertTree := (.conflictDup 1 3 5 7)
theorem t181512_ok : checkTreeNode 11 72 12 [2,8,7,0,1,4,11,0,6,3] [] [] t181512 = true := by
  decide +kernel
def t181511 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t181511_ok : checkTreeNode 11 72 12 [2,8,7,11,1,4,0,0,6,3] [] [] t181511 = true := by
  decide +kernel
def t181510 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t181510_ok : checkTreeNode 11 72 12 [2,8,7,0,1,4,0,0,6,3] [11] [] t181510 = true := by
  decide +kernel
def t181509 : CertTree := (.branch false t206259 [(3,t206260),(6,t206261)])
theorem t181509_ok : checkTreeNode 11 72 12 [2,9,8,0,1,4,0,6,7,3] [] [] t181509 = true := by
  dsimp only [t181509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206259_ok,t206260_ok,t206261_ok]
  decide +kernel
def t181508 : CertTree := (.conflictDup 4 7 7 9)
theorem t181508_ok : checkTreeNode 11 72 12 [2,7,8,0,1,4,11,6,10,3] [] [] t181508 = true := by
  decide +kernel
def t181507 : CertTree := (.conflictDup 2 4 7 10)
theorem t181507_ok : checkTreeNode 11 72 12 [2,7,8,11,1,4,0,6,10,3] [] [] t181507 = true := by
  decide +kernel
def t181506 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t181506_ok : checkTreeNode 11 72 12 [2,7,8,0,1,4,0,6,10,3] [11] [] t181506 = true := by
  decide +kernel
def t181505 : CertTree := (.advance 5 7 t206258)
theorem t181505_ok : checkTreeNode 11 72 12 [2,9,6,0,1,4,8,0,7,3] [] [] t181505 = true := by
  dsimp only [t181505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206258_ok]
  decide +kernel
def t181504 : CertTree := (.branch false t206255 [(3,t206256),(6,t206257)])
theorem t181504_ok : checkTreeNode 11 72 12 [2,7,6,0,1,4,0,10,8,3] [] [] t181504 = true := by
  dsimp only [t181504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206255_ok,t206256_ok,t206257_ok]
  decide +kernel
def t181503 : CertTree := (.conflictDup 4 7 7 9)
theorem t181503_ok : checkTreeNode 11 72 12 [2,6,0,0,1,4,11,9,7,3] [] [] t181503 = true := by
  decide +kernel
def t181502 : CertTree := (.conflictDup 3 6 7 9)
theorem t181502_ok : checkTreeNode 11 72 12 [2,6,0,11,1,4,0,9,7,3] [] [] t181502 = true := by
  decide +kernel
def t181501 : CertTree := (.conflictDup 0 3 7 10)
theorem t181501_ok : checkTreeNode 11 72 12 [2,6,11,0,1,4,0,9,7,3] [] [] t181501 = true := by
  decide +kernel
def t181500 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t181500_ok : checkTreeNode 11 72 12 [2,6,0,0,1,4,0,9,7,3] [11] [] t181500 = true := by
  decide +kernel
def t181499 : CertTree := (.branch false t206252 [(2,t206253),(3,t206254)])
theorem t181499_ok : checkTreeNode 11 72 12 [2,6,0,0,1,4,9,11,7,3] [] [] t181499 = true := by
  dsimp only [t181499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206252_ok,t206253_ok,t206254_ok]
  decide +kernel
def t181498 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t181498_ok : checkTreeNode 11 72 12 [2,6,0,11,1,4,9,0,7,3] [] [] t181498 = true := by
  decide +kernel
def t181497 : CertTree := (.branch false t206249 [(3,t206250),(7,t206251)])
theorem t181497_ok : checkTreeNode 11 72 12 [2,6,11,0,1,4,9,0,7,3] [] [] t181497 = true := by
  dsimp only [t181497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206249_ok,t206250_ok,t206251_ok]
  decide +kernel
def t181496 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t181496_ok : checkTreeNode 11 72 12 [2,6,0,0,1,4,9,0,7,3] [11] [] t181496 = true := by
  decide +kernel
def t181495 : CertTree := (.branch false t206246 [(3,t206247),(6,t206248)])
theorem t181495_ok : checkTreeNode 11 72 12 [2,6,9,0,1,4,0,11,7,3] [] [] t181495 = true := by
  dsimp only [t181495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206246_ok,t206247_ok,t206248_ok]
  decide +kernel
def t181494 : CertTree := (.conflictDup 1 3 5 7)
theorem t181494_ok : checkTreeNode 11 72 12 [2,6,9,0,1,4,11,0,7,3] [] [] t181494 = true := by
  decide +kernel
def t181493 : CertTree := (.advance 3 5 t206245)
theorem t181493_ok : checkTreeNode 11 72 12 [2,6,9,11,1,4,0,0,7,3] [] [] t181493 = true := by
  dsimp only [t181493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206245_ok]
  decide +kernel
def t181492 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t181492_ok : checkTreeNode 11 72 12 [2,6,9,0,1,4,0,0,7,3] [11] [] t181492 = true := by
  decide +kernel
def t181491 : CertTree := (.advance 8 10 t206244)
theorem t181491_ok : checkTreeNode 11 72 12 [2,6,0,10,1,4,0,7,9,3] [] [] t181491 = true := by
  dsimp only [t181491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206244_ok]
  decide +kernel
def t181490 : CertTree := (.conflictDup 3 6 8 10)
theorem t181490_ok : checkTreeNode 11 72 12 [2,6,0,9,1,4,0,7,11,3] [] [] t181490 = true := by
  decide +kernel
def t181489 : CertTree := (.dual 12 [(1,p 0x1529281493894984a4a34618830c2)] [])
theorem t181489_ok : checkTreeNode 11 72 12 [2,6,0,9,1,4,11,7,0,3] [] [] t181489 = true := by
  decide +kernel
def t181488 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t181488_ok : checkTreeNode 11 72 12 [2,6,11,9,1,4,0,7,0,3] [] [] t181488 = true := by
  decide +kernel
def t181487 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730839439c834518828c2)] [])
theorem t181487_ok : checkTreeNode 11 72 12 [2,6,0,9,1,4,0,7,0,3] [11] [] t181487 = true := by
  decide +kernel
def t181486 : CertTree := (.conflictDup 0 3 5 7)
theorem t181486_ok : checkTreeNode 11 72 12 [2,6,7,0,1,4,11,10,9,3] [] [] t181486 = true := by
  decide +kernel
def t181485 : CertTree := (.conflictDup 3 5 8 10)
theorem t181485_ok : checkTreeNode 11 72 12 [2,6,7,11,1,4,0,10,9,3] [] [] t181485 = true := by
  decide +kernel
def t181484 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t181484_ok : checkTreeNode 11 72 12 [2,6,7,0,1,4,0,10,9,3] [11] [] t181484 = true := by
  decide +kernel
def t148070 : CertTree := (.dual 7 [(1,p 0xf18830e1882)] [])
theorem t148070_ok : checkTreeNode 11 72 11 [2,0,8,0,1,4,10,7,6,3] [] [] t148070 = true := by
  decide +kernel
def t148069 : CertTree := (.advance 3 5 t181521)
theorem t148069_ok : checkTreeNode 11 72 11 [2,0,8,10,1,4,0,7,6,3] [] [] t148069 = true := by
  dsimp only [t148069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181521_ok]
  decide +kernel
def t148068 : CertTree := (.branch false t181518 [(3,t181519),(6,t181520)])
theorem t148068_ok : checkTreeNode 11 72 11 [2,10,8,0,1,4,0,7,6,3] [] [] t148068 = true := by
  dsimp only [t148068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181518_ok,t181519_ok,t181520_ok]
  decide +kernel
def t148067 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t148067_ok : checkTreeNode 11 72 11 [2,0,8,0,1,4,0,7,6,3] [10] [] t148067 = true := by
  decide +kernel
def t148066 : CertTree := (.branch false t181514 [(2,t181515),(3,t181516),(6,t181517)])
theorem t148066_ok : checkTreeNode 11 72 11 [2,8,0,0,1,4,0,7,6,3] [] [] t148066 = true := by
  dsimp only [t148066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181514_ok,t181515_ok,t181516_ok,t181517_ok]
  decide +kernel
def t148065 : CertTree := (.dual 7 [(1,p 0xf18830e1882)] [])
theorem t148065_ok : checkTreeNode 11 72 11 [2,0,8,0,1,4,7,10,6,3] [] [] t148065 = true := by
  decide +kernel
def t148064 : CertTree := (.conflictDup 3 5 5 7)
theorem t148064_ok : checkTreeNode 11 72 11 [2,0,8,10,1,4,7,0,6,3] [] [] t148064 = true := by
  decide +kernel
def t148063 : CertTree := (.conflictDup 0 2 4 7)
theorem t148063_ok : checkTreeNode 11 72 11 [2,10,8,0,1,4,7,0,6,3] [] [] t148063 = true := by
  decide +kernel
def t148062 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t148062_ok : checkTreeNode 11 72 11 [2,0,8,0,1,4,7,0,6,3] [10] [] t148062 = true := by
  decide +kernel
def t148061 : CertTree := (.conflictDup 5 7 7 9)
theorem t148061_ok : checkTreeNode 11 72 11 [2,0,7,0,1,4,10,8,6,3] [] [] t148061 = true := by
  decide +kernel
def t148060 : CertTree := (.conflictDup 2 4 7 10)
theorem t148060_ok : checkTreeNode 11 72 11 [2,0,7,10,1,4,0,8,6,3] [] [] t148060 = true := by
  decide +kernel
def t148059 : CertTree := (.conflictDup 1 3 7 10)
theorem t148059_ok : checkTreeNode 11 72 11 [2,10,7,0,1,4,0,8,6,3] [] [] t148059 = true := by
  decide +kernel
def t148058 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t148058_ok : checkTreeNode 11 72 11 [2,0,7,0,1,4,0,8,6,3] [10] [] t148058 = true := by
  decide +kernel
def t148057 : CertTree := (.dual 7 [(1,p 0xf18830e1882)] [])
theorem t148057_ok : checkTreeNode 11 72 11 [2,0,7,0,1,4,8,10,6,3] [] [] t148057 = true := by
  decide +kernel
def t148056 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t148056_ok : checkTreeNode 11 72 11 [2,0,7,10,1,4,8,0,6,3] [] [] t148056 = true := by
  decide +kernel
def t148055 : CertTree := (.conflictDup 0 2 5 7)
theorem t148055_ok : checkTreeNode 11 72 11 [2,10,7,0,1,4,8,0,6,3] [] [] t148055 = true := by
  decide +kernel
def t148054 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t148054_ok : checkTreeNode 11 72 11 [2,0,7,0,1,4,8,0,6,3] [10] [] t148054 = true := by
  decide +kernel
def t148053 : CertTree := (.branch false t181510 [(3,t181511),(6,t181512),(7,t181513)])
theorem t148053_ok : checkTreeNode 11 72 11 [2,8,7,0,1,4,0,0,6,3] [] [] t148053 = true := by
  dsimp only [t148053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181510_ok,t181511_ok,t181512_ok,t181513_ok]
  decide +kernel
def t148052 : CertTree := (.advance 0 2 t181509)
theorem t148052_ok : checkTreeNode 11 72 11 [2,9,8,0,1,4,0,6,7,3] [] [] t148052 = true := by
  dsimp only [t148052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181509_ok]
  decide +kernel
def t148051 : CertTree := (.conflictDup 5 7 7 9)
theorem t148051_ok : checkTreeNode 11 72 11 [2,7,0,0,1,4,10,6,8,3] [] [] t148051 = true := by
  decide +kernel
def t148050 : CertTree := (.conflictDup 3 5 8 10)
theorem t148050_ok : checkTreeNode 11 72 11 [2,7,0,10,1,4,0,6,8,3] [] [] t148050 = true := by
  decide +kernel
def t148049 : CertTree := (.conflictDup 1 3 7 10)
theorem t148049_ok : checkTreeNode 11 72 11 [2,7,10,0,1,4,0,6,8,3] [] [] t148049 = true := by
  decide +kernel
def t148048 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t148048_ok : checkTreeNode 11 72 11 [2,7,0,0,1,4,0,6,8,3] [10] [] t148048 = true := by
  decide +kernel
def t148047 : CertTree := (.branch false t181506 [(3,t181507),(6,t181508)])
theorem t148047_ok : checkTreeNode 11 72 11 [2,7,8,0,1,4,0,6,10,3] [] [] t148047 = true := by
  dsimp only [t148047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181506_ok,t181507_ok,t181508_ok]
  decide +kernel
def t148046 : CertTree := (.conflictDup 1 3 4 7)
theorem t148046_ok : checkTreeNode 11 72 11 [2,7,8,0,1,4,10,6,0,3] [] [] t148046 = true := by
  decide +kernel
def t148045 : CertTree := (.conflictDup 1 3 3 6)
theorem t148045_ok : checkTreeNode 11 72 11 [2,7,8,10,1,4,0,6,0,3] [] [] t148045 = true := by
  decide +kernel
def t148044 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t148044_ok : checkTreeNode 11 72 11 [2,7,8,0,1,4,0,6,0,3] [10] [] t148044 = true := by
  decide +kernel
def t148043 : CertTree := (.advance 0 2 t181505)
theorem t148043_ok : checkTreeNode 11 72 11 [2,9,6,0,1,4,8,0,7,3] [] [] t148043 = true := by
  dsimp only [t148043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181505_ok]
  decide +kernel
def t148042 : CertTree := (.advance 8 10 t181504)
theorem t148042_ok : checkTreeNode 11 72 11 [2,7,6,0,1,4,0,10,8,3] [] [] t148042 = true := by
  dsimp only [t148042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181504_ok]
  decide +kernel
def t148041 : CertTree := (.conflictDup 0 3 4 7)
theorem t148041_ok : checkTreeNode 11 72 11 [2,7,6,0,1,4,10,0,8,3] [] [] t148041 = true := by
  decide +kernel
def t148040 : CertTree := (.conflictDup 3 5 8 10)
theorem t148040_ok : checkTreeNode 11 72 11 [2,7,6,10,1,4,0,0,8,3] [] [] t148040 = true := by
  decide +kernel
def t148039 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t148039_ok : checkTreeNode 11 72 11 [2,7,6,0,1,4,0,0,8,3] [10] [] t148039 = true := by
  decide +kernel
def t148038 : CertTree := (.conflictDup 1 3 8 10)
theorem t148038_ok : checkTreeNode 11 72 11 [2,7,6,0,1,4,0,8,10,3] [] [] t148038 = true := by
  decide +kernel
def t148037 : CertTree := (.conflictDup 0 3 4 7)
theorem t148037_ok : checkTreeNode 11 72 11 [2,7,6,0,1,4,10,8,0,3] [] [] t148037 = true := by
  decide +kernel
def t148036 : CertTree := (.conflictDup 0 3 3 6)
theorem t148036_ok : checkTreeNode 11 72 11 [2,7,6,10,1,4,0,8,0,3] [] [] t148036 = true := by
  decide +kernel
def t148035 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t148035_ok : checkTreeNode 11 72 11 [2,7,6,0,1,4,0,8,0,3] [10] [] t148035 = true := by
  decide +kernel
def t148034 : CertTree := (.branch false t181500 [(2,t181501),(3,t181502),(6,t181503)])
theorem t148034_ok : checkTreeNode 11 72 11 [2,6,0,0,1,4,0,9,7,3] [] [] t148034 = true := by
  dsimp only [t148034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181500_ok,t181501_ok,t181502_ok,t181503_ok]
  decide +kernel
def t148033 : CertTree := (.branch false t181496 [(2,t181497),(3,t181498),(7,t181499)])
theorem t148033_ok : checkTreeNode 11 72 11 [2,6,0,0,1,4,9,0,7,3] [] [] t148033 = true := by
  dsimp only [t148033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181496_ok,t181497_ok,t181498_ok,t181499_ok]
  decide +kernel
def t148032 : CertTree := (.branch false t181492 [(3,t181493),(6,t181494),(7,t181495)])
theorem t148032_ok : checkTreeNode 11 72 11 [2,6,9,0,1,4,0,0,7,3] [] [] t148032 = true := by
  dsimp only [t148032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181492_ok,t181493_ok,t181494_ok,t181495_ok]
  decide +kernel
def t148031 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t148031_ok : checkTreeNode 11 72 11 [2,6,0,0,1,4,10,7,9,3] [] [] t148031 = true := by
  decide +kernel
def t148030 : CertTree := (.advance 3 5 t181491)
theorem t148030_ok : checkTreeNode 11 72 11 [2,6,0,10,1,4,0,7,9,3] [] [] t148030 = true := by
  dsimp only [t148030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181491_ok]
  decide +kernel
def t148029 : CertTree := (.conflictDup 1 3 7 9)
theorem t148029_ok : checkTreeNode 11 72 11 [2,6,10,0,1,4,0,7,9,3] [] [] t148029 = true := by
  decide +kernel
def t148028 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t148028_ok : checkTreeNode 11 72 11 [2,6,0,0,1,4,0,7,9,3] [10] [] t148028 = true := by
  decide +kernel
def t148027 : CertTree := (.branch false t181487 [(2,t181488),(6,t181489),(8,t181490)])
theorem t148027_ok : checkTreeNode 11 72 11 [2,6,0,9,1,4,0,7,0,3] [] [] t148027 = true := by
  dsimp only [t148027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181487_ok,t181488_ok,t181489_ok,t181490_ok]
  decide +kernel
def t148026 : CertTree := (.conflictDup 0 3 7 9)
theorem t148026_ok : checkTreeNode 11 72 11 [2,6,9,0,1,4,0,7,10,3] [] [] t148026 = true := by
  decide +kernel
def t148025 : CertTree := (.conflictDup 0 3 6 8)
theorem t148025_ok : checkTreeNode 11 72 11 [2,6,9,0,1,4,10,7,0,3] [] [] t148025 = true := by
  decide +kernel
def t148024 : CertTree := (.conflictDup 1 3 3 6)
theorem t148024_ok : checkTreeNode 11 72 11 [2,6,9,10,1,4,0,7,0,3] [] [] t148024 = true := by
  decide +kernel
def t148023 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t148023_ok : checkTreeNode 11 72 11 [2,6,9,0,1,4,0,7,0,3] [10] [] t148023 = true := by
  decide +kernel
def t148022 : CertTree := (.branch false t181484 [(3,t181485),(6,t181486)])
theorem t148022_ok : checkTreeNode 11 72 11 [2,6,7,0,1,4,0,10,9,3] [] [] t148022 = true := by
  dsimp only [t148022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181484_ok,t181485_ok,t181486_ok]
  decide +kernel
def t148021 : CertTree := (.conflictDup 0 3 4 7)
theorem t148021_ok : checkTreeNode 11 72 11 [2,6,7,0,1,4,10,0,9,3] [] [] t148021 = true := by
  decide +kernel
def t148020 : CertTree := (.conflictDup 0 3 3 6)
theorem t148020_ok : checkTreeNode 11 72 11 [2,6,7,10,1,4,0,0,9,3] [] [] t148020 = true := by
  decide +kernel
def t148019 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t148019_ok : checkTreeNode 11 72 11 [2,6,7,0,1,4,0,0,9,3] [10] [] t148019 = true := by
  decide +kernel
def t148018 : CertTree := (.conflictDup 1 3 8 10)
theorem t148018_ok : checkTreeNode 11 72 11 [2,6,7,0,1,4,0,9,10,3] [] [] t148018 = true := by
  decide +kernel
def t148017 : CertTree := (.conflictDup 0 3 4 7)
theorem t148017_ok : checkTreeNode 11 72 11 [2,6,7,0,1,4,10,9,0,3] [] [] t148017 = true := by
  decide +kernel
def t148016 : CertTree := (.conflictDup 0 3 3 6)
theorem t148016_ok : checkTreeNode 11 72 11 [2,6,7,10,1,4,0,9,0,3] [] [] t148016 = true := by
  decide +kernel
def t148015 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t148015_ok : checkTreeNode 11 72 11 [2,6,7,0,1,4,0,9,0,3] [10] [] t148015 = true := by
  decide +kernel
def t108772 : CertTree := (.branch false t148067 [(1,t148068),(3,t148069),(6,t148070)])
theorem t108772_ok : checkTreeNode 11 72 10 [2,0,8,0,1,4,0,7,6,3] [] [] t108772 = true := by
  dsimp only [t108772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148067_ok,t148068_ok,t148069_ok,t148070_ok]
  decide +kernel
def t108771 : CertTree := (.advance 0 2 t148066)
theorem t108771_ok : checkTreeNode 11 72 10 [2,8,0,0,1,4,0,7,6,3] [] [] t108771 = true := by
  dsimp only [t108771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148066_ok]
  decide +kernel
def t108770 : CertTree := (.branch false t148062 [(1,t148063),(3,t148064),(7,t148065)])
theorem t108770_ok : checkTreeNode 11 72 10 [2,0,8,0,1,4,7,0,6,3] [] [] t108770 = true := by
  dsimp only [t108770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148062_ok,t148063_ok,t148064_ok,t148065_ok]
  decide +kernel
def t108769 : CertTree := (.branch false t148058 [(1,t148059),(3,t148060),(6,t148061)])
theorem t108769_ok : checkTreeNode 11 72 10 [2,0,7,0,1,4,0,8,6,3] [] [] t108769 = true := by
  dsimp only [t108769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148058_ok,t148059_ok,t148060_ok,t148061_ok]
  decide +kernel
def t108768 : CertTree := (.branch false t148054 [(1,t148055),(3,t148056),(7,t148057)])
theorem t108768_ok : checkTreeNode 11 72 10 [2,0,7,0,1,4,8,0,6,3] [] [] t108768 = true := by
  dsimp only [t108768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148054_ok,t148055_ok,t148056_ok,t148057_ok]
  decide +kernel
def t108767 : CertTree := (.advance 0 2 t148053)
theorem t108767_ok : checkTreeNode 11 72 10 [2,8,7,0,1,4,0,0,6,3] [] [] t108767 = true := by
  dsimp only [t108767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148053_ok]
  decide +kernel
def t108766 : CertTree := (.conflictDup 5 7 7 9)
theorem t108766_ok : checkTreeNode 11 72 10 [2,0,8,0,1,4,9,6,7,3] [] [] t108766 = true := by
  decide +kernel
def t108765 : CertTree := (.conflictDup 3 5 8 10)
theorem t108765_ok : checkTreeNode 11 72 10 [2,0,8,9,1,4,0,6,7,3] [] [] t108765 = true := by
  decide +kernel
def t108764 : CertTree := (.advance 8 10 t148052)
theorem t108764_ok : checkTreeNode 11 72 10 [2,9,8,0,1,4,0,6,7,3] [] [] t108764 = true := by
  dsimp only [t108764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148052_ok]
  decide +kernel
def t108763 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108763_ok : checkTreeNode 11 72 10 [2,0,8,0,1,4,0,6,7,3] [9] [] t108763 = true := by
  decide +kernel
def t108762 : CertTree := (.conflictDup 4 7 7 9)
theorem t108762_ok : checkTreeNode 11 72 10 [2,0,7,0,1,4,9,6,8,3] [] [] t108762 = true := by
  decide +kernel
def t108761 : CertTree := (.conflictDup 2 5 7 10)
theorem t108761_ok : checkTreeNode 11 72 10 [2,0,7,9,1,4,0,6,8,3] [] [] t108761 = true := by
  decide +kernel
def t108760 : CertTree := (.conflictDup 0 2 8 10)
theorem t108760_ok : checkTreeNode 11 72 10 [2,9,7,0,1,4,0,6,8,3] [] [] t108760 = true := by
  decide +kernel
def t108759 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108759_ok : checkTreeNode 11 72 10 [2,0,7,0,1,4,0,6,8,3] [9] [] t108759 = true := by
  decide +kernel
def t108758 : CertTree := (.conflictDup 1 3 7 9)
theorem t108758_ok : checkTreeNode 11 72 10 [2,8,7,0,1,4,0,6,9,3] [] [] t108758 = true := by
  decide +kernel
def t108757 : CertTree := (.conflictDup 1 3 6 8)
theorem t108757_ok : checkTreeNode 11 72 10 [2,8,7,0,1,4,9,6,0,3] [] [] t108757 = true := by
  decide +kernel
def t108756 : CertTree := (.conflictDup 0 2 3 5)
theorem t108756_ok : checkTreeNode 11 72 10 [2,8,7,9,1,4,0,6,0,3] [] [] t108756 = true := by
  decide +kernel
def t108755 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t108755_ok : checkTreeNode 11 72 10 [2,8,7,0,1,4,0,6,0,3] [9] [] t108755 = true := by
  decide +kernel
def t108754 : CertTree := (.branch false t148048 [(2,t148049),(3,t148050),(6,t148051)])
theorem t108754_ok : checkTreeNode 11 72 10 [2,7,0,0,1,4,0,6,8,3] [] [] t108754 = true := by
  dsimp only [t108754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148048_ok,t148049_ok,t148050_ok,t148051_ok]
  decide +kernel
def t108753 : CertTree := (.branch false t148044 [(3,t148045),(6,t148046),(8,t148047)])
theorem t108753_ok : checkTreeNode 11 72 10 [2,7,8,0,1,4,0,6,0,3] [] [] t108753 = true := by
  dsimp only [t108753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148044_ok,t148045_ok,t148046_ok,t148047_ok]
  decide +kernel
def t108752 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(1071,p 0xe1882)] [])
theorem t108752_ok : checkTreeNode 11 72 10 [2,0,6,0,1,4,9,8,7,3] [] [] t108752 = true := by
  decide +kernel
def t108751 : CertTree := (.conflictDup 3 5 8 10)
theorem t108751_ok : checkTreeNode 11 72 10 [2,0,6,9,1,4,0,8,7,3] [] [] t108751 = true := by
  decide +kernel
def t108750 : CertTree := (.conflictDup 1 3 7 9)
theorem t108750_ok : checkTreeNode 11 72 10 [2,9,6,0,1,4,0,8,7,3] [] [] t108750 = true := by
  decide +kernel
def t108749 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t108749_ok : checkTreeNode 11 72 10 [2,0,6,0,1,4,0,8,7,3] [9] [] t108749 = true := by
  decide +kernel
def t108748 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(1071,p 0xe1882)] [])
theorem t108748_ok : checkTreeNode 11 72 10 [2,0,6,0,1,4,8,9,7,3] [] [] t108748 = true := by
  decide +kernel
def t108747 : CertTree := (.conflictDup 3 5 8 10)
theorem t108747_ok : checkTreeNode 11 72 10 [2,0,6,9,1,4,8,0,7,3] [] [] t108747 = true := by
  decide +kernel
def t108746 : CertTree := (.advance 8 10 t148043)
theorem t108746_ok : checkTreeNode 11 72 10 [2,9,6,0,1,4,8,0,7,3] [] [] t108746 = true := by
  dsimp only [t108746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148043_ok]
  decide +kernel
def t108745 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t108745_ok : checkTreeNode 11 72 10 [2,0,6,0,1,4,8,0,7,3] [9] [] t108745 = true := by
  decide +kernel
def t108744 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(1071,p 0xe1882)] [])
theorem t108744_ok : checkTreeNode 11 72 10 [2,0,6,0,1,4,9,7,8,3] [] [] t108744 = true := by
  decide +kernel
def t108743 : CertTree := (.conflictDup 2 4 7 9)
theorem t108743_ok : checkTreeNode 11 72 10 [2,0,6,9,1,4,0,7,8,3] [] [] t108743 = true := by
  decide +kernel
def t108742 : CertTree := (.conflictDup 0 2 8 10)
theorem t108742_ok : checkTreeNode 11 72 10 [2,9,6,0,1,4,0,7,8,3] [] [] t108742 = true := by
  decide +kernel
def t108741 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108741_ok : checkTreeNode 11 72 10 [2,0,6,0,1,4,0,7,8,3] [9] [] t108741 = true := by
  decide +kernel
def t108740 : CertTree := (.conflictDup 0 3 7 9)
theorem t108740_ok : checkTreeNode 11 72 10 [2,8,6,0,1,4,0,7,9,3] [] [] t108740 = true := by
  decide +kernel
def t108739 : CertTree := (.conflictDup 0 3 6 8)
theorem t108739_ok : checkTreeNode 11 72 10 [2,8,6,0,1,4,9,7,0,3] [] [] t108739 = true := by
  decide +kernel
def t108738 : CertTree := (.conflictDup 1 3 3 6)
theorem t108738_ok : checkTreeNode 11 72 10 [2,8,6,9,1,4,0,7,0,3] [] [] t108738 = true := by
  decide +kernel
def t108737 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t108737_ok : checkTreeNode 11 72 10 [2,8,6,0,1,4,0,7,0,3] [9] [] t108737 = true := by
  decide +kernel
def t108736 : CertTree := (.branch false t148039 [(3,t148040),(6,t148041),(7,t148042)])
theorem t108736_ok : checkTreeNode 11 72 10 [2,7,6,0,1,4,0,0,8,3] [] [] t108736 = true := by
  dsimp only [t108736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148039_ok,t148040_ok,t148041_ok,t148042_ok]
  decide +kernel
def t108735 : CertTree := (.branch false t148035 [(3,t148036),(6,t148037),(8,t148038)])
theorem t108735_ok : checkTreeNode 11 72 10 [2,7,6,0,1,4,0,8,0,3] [] [] t108735 = true := by
  dsimp only [t108735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148035_ok,t148036_ok,t148037_ok,t148038_ok]
  decide +kernel
def t108734 : CertTree := (.advance 8 10 t148034)
theorem t108734_ok : checkTreeNode 11 72 10 [2,6,0,0,1,4,0,9,7,3] [] [] t108734 = true := by
  dsimp only [t108734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148034_ok]
  decide +kernel
def t108733 : CertTree := (.advance 8 10 t148033)
theorem t108733_ok : checkTreeNode 11 72 10 [2,6,0,0,1,4,9,0,7,3] [] [] t108733 = true := by
  dsimp only [t108733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148033_ok]
  decide +kernel
def t108732 : CertTree := (.conflictDup 3 5 8 10)
theorem t108732_ok : checkTreeNode 11 72 10 [2,6,0,9,1,4,0,0,7,3] [] [] t108732 = true := by
  decide +kernel
def t108731 : CertTree := (.advance 8 10 t148032)
theorem t108731_ok : checkTreeNode 11 72 10 [2,6,9,0,1,4,0,0,7,3] [] [] t108731 = true := by
  dsimp only [t108731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148032_ok]
  decide +kernel
def t108730 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t108730_ok : checkTreeNode 11 72 10 [2,6,0,0,1,4,0,0,7,3] [9] [] t108730 = true := by
  decide +kernel
def t108729 : CertTree := (.branch false t148028 [(2,t148029),(3,t148030),(6,t148031)])
theorem t108729_ok : checkTreeNode 11 72 10 [2,6,0,0,1,4,0,7,9,3] [] [] t108729 = true := by
  dsimp only [t108729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148028_ok,t148029_ok,t148030_ok,t148031_ok]
  decide +kernel
def t108728 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t108728_ok : checkTreeNode 11 72 10 [2,6,0,0,1,4,9,7,0,3] [] [] t108728 = true := by
  decide +kernel
def t108727 : CertTree := (.advance 3 5 t148027)
theorem t108727_ok : checkTreeNode 11 72 10 [2,6,0,9,1,4,0,7,0,3] [] [] t108727 = true := by
  dsimp only [t108727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148027_ok]
  decide +kernel
def t108726 : CertTree := (.branch false t148023 [(3,t148024),(6,t148025),(8,t148026)])
theorem t108726_ok : checkTreeNode 11 72 10 [2,6,9,0,1,4,0,7,0,3] [] [] t108726 = true := by
  dsimp only [t108726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148023_ok,t148024_ok,t148025_ok,t148026_ok]
  decide +kernel
def t108725 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t108725_ok : checkTreeNode 11 72 10 [2,6,0,0,1,4,0,7,0,3] [9] [] t108725 = true := by
  decide +kernel
def t108724 : CertTree := (.conflictDup 4 7 8 10)
theorem t108724_ok : checkTreeNode 11 72 10 [2,6,0,0,1,4,7,0,9,3] [] [] t108724 = true := by
  decide +kernel
def t108723 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t108723_ok : checkTreeNode 11 72 10 [2,6,0,0,1,4,7,9,0,3] [] [] t108723 = true := by
  decide +kernel
def t108722 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c618830c2),(3,p 0x54842018c6)] [])
theorem t108722_ok : checkTreeNode 11 72 10 [2,6,0,9,1,4,7,0,0,3] [] [] t108722 = true := by
  decide +kernel
def t108721 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t108721_ok : checkTreeNode 11 72 10 [2,6,9,0,1,4,7,0,0,3] [] [] t108721 = true := by
  decide +kernel
def t108720 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t108720_ok : checkTreeNode 11 72 10 [2,6,0,0,1,4,7,0,0,3] [9] [] t108720 = true := by
  decide +kernel
def t108719 : CertTree := (.branch false t148019 [(3,t148020),(6,t148021),(7,t148022)])
theorem t108719_ok : checkTreeNode 11 72 10 [2,6,7,0,1,4,0,0,9,3] [] [] t108719 = true := by
  dsimp only [t108719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148019_ok,t148020_ok,t148021_ok,t148022_ok]
  decide +kernel
def t108718 : CertTree := (.branch false t148015 [(3,t148016),(6,t148017),(8,t148018)])
theorem t108718_ok : checkTreeNode 11 72 10 [2,6,7,0,1,4,0,9,0,3] [] [] t108718 = true := by
  dsimp only [t108718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148015_ok,t148016_ok,t148017_ok,t148018_ok]
  decide +kernel
def t108717 : CertTree := (.conflictDup 1 3 5 7)
theorem t108717_ok : checkTreeNode 11 72 10 [2,6,7,0,1,4,9,0,0,3] [] [] t108717 = true := by
  decide +kernel
def t108716 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t108716_ok : checkTreeNode 11 72 10 [2,6,7,9,1,4,0,0,0,3] [] [] t108716 = true := by
  decide +kernel
def t108715 : CertTree := (.dual 9998 [(714,p 0xaaaa94730a39478e41862083102),(715,p 0x2a4a10)] [])
theorem t108715_ok : checkTreeNode 11 72 10 [2,6,7,0,1,4,0,0,0,3] [9] [] t108715 = true := by
  decide +kernel
def t69250 : CertTree := (.conflictDup 4 7 7 9)
theorem t69250_ok : checkTreeNode 11 72 9 [2,0,0,0,1,4,8,7,6,3] [] [] t69250 = true := by
  decide +kernel
def t69249 : CertTree := (.conflictDup 3 5 8 10)
theorem t69249_ok : checkTreeNode 11 72 9 [2,0,0,8,1,4,0,7,6,3] [] [] t69249 = true := by
  decide +kernel
def t69248 : CertTree := (.advance 8 10 t108772)
theorem t69248_ok : checkTreeNode 11 72 9 [2,0,8,0,1,4,0,7,6,3] [] [] t69248 = true := by
  dsimp only [t69248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108772_ok]
  decide +kernel
def t69247 : CertTree := (.advance 8 10 t108771)
theorem t69247_ok : checkTreeNode 11 72 9 [2,8,0,0,1,4,0,7,6,3] [] [] t69247 = true := by
  dsimp only [t69247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108771_ok]
  decide +kernel
def t69246 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e69a3082),(555,p 0x1e39cc1ce51a38e1882),(556,p 0xf1ce61638e1882)] [])
theorem t69246_ok : checkTreeNode 11 72 9 [2,0,0,0,1,4,0,7,6,3] [8] [] t69246 = true := by
  decide +kernel
def t69245 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t69245_ok : checkTreeNode 11 72 9 [2,0,0,0,1,4,7,8,6,3] [] [] t69245 = true := by
  decide +kernel
def t69244 : CertTree := (.conflictDup 3 5 8 10)
theorem t69244_ok : checkTreeNode 11 72 9 [2,0,0,8,1,4,7,0,6,3] [] [] t69244 = true := by
  decide +kernel
def t69243 : CertTree := (.advance 8 10 t108770)
theorem t69243_ok : checkTreeNode 11 72 9 [2,0,8,0,1,4,7,0,6,3] [] [] t69243 = true := by
  dsimp only [t69243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108770_ok]
  decide +kernel
def t69242 : CertTree := (.dual 2 [(1,p 0x21081618c6),(1,p 0x842018c6)] [])
theorem t69242_ok : checkTreeNode 11 72 9 [2,8,0,0,1,4,7,0,6,3] [] [] t69242 = true := by
  decide +kernel
def t69241 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t69241_ok : checkTreeNode 11 72 9 [2,0,0,0,1,4,7,0,6,3] [8] [] t69241 = true := by
  decide +kernel
def t69240 : CertTree := (.advance 8 10 t108769)
theorem t69240_ok : checkTreeNode 11 72 9 [2,0,7,0,1,4,0,8,6,3] [] [] t69240 = true := by
  dsimp only [t69240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108769_ok]
  decide +kernel
def t69239 : CertTree := (.advance 8 10 t108768)
theorem t69239_ok : checkTreeNode 11 72 9 [2,0,7,0,1,4,8,0,6,3] [] [] t69239 = true := by
  dsimp only [t69239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108768_ok]
  decide +kernel
def t69238 : CertTree := (.conflictDup 3 5 8 10)
theorem t69238_ok : checkTreeNode 11 72 9 [2,0,7,8,1,4,0,0,6,3] [] [] t69238 = true := by
  decide +kernel
def t69237 : CertTree := (.advance 8 10 t108767)
theorem t69237_ok : checkTreeNode 11 72 9 [2,8,7,0,1,4,0,0,6,3] [] [] t69237 = true := by
  dsimp only [t69237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108767_ok]
  decide +kernel
def t69236 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t69236_ok : checkTreeNode 11 72 9 [2,0,7,0,1,4,0,0,6,3] [8] [] t69236 = true := by
  decide +kernel
def t69235 : CertTree := (.conflictDup 4 7 7 9)
theorem t69235_ok : checkTreeNode 11 72 9 [2,0,0,0,1,4,8,6,7,3] [] [] t69235 = true := by
  decide +kernel
def t69234 : CertTree := (.conflictDup 3 6 7 9)
theorem t69234_ok : checkTreeNode 11 72 9 [2,0,0,8,1,4,0,6,7,3] [] [] t69234 = true := by
  decide +kernel
def t69233 : CertTree := (.branch false t108763 [(1,t108764),(3,t108765),(6,t108766)])
theorem t69233_ok : checkTreeNode 11 72 9 [2,0,8,0,1,4,0,6,7,3] [] [] t69233 = true := by
  dsimp only [t69233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108763_ok,t108764_ok,t108765_ok,t108766_ok]
  decide +kernel
def t69232 : CertTree := (.conflictDup 0 2 8 10)
theorem t69232_ok : checkTreeNode 11 72 9 [2,8,0,0,1,4,0,6,7,3] [] [] t69232 = true := by
  decide +kernel
def t69231 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t69231_ok : checkTreeNode 11 72 9 [2,0,0,0,1,4,0,6,7,3] [8] [] t69231 = true := by
  decide +kernel
def t69230 : CertTree := (.branch false t108759 [(1,t108760),(3,t108761),(6,t108762)])
theorem t69230_ok : checkTreeNode 11 72 9 [2,0,7,0,1,4,0,6,8,3] [] [] t69230 = true := by
  dsimp only [t69230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108759_ok,t108760_ok,t108761_ok,t108762_ok]
  decide +kernel
def t69229 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t69229_ok : checkTreeNode 11 72 9 [2,0,7,0,1,4,8,6,0,3] [] [] t69229 = true := by
  decide +kernel
def t69228 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t69228_ok : checkTreeNode 11 72 9 [2,0,7,8,1,4,0,6,0,3] [] [] t69228 = true := by
  decide +kernel
def t69227 : CertTree := (.branch false t108755 [(3,t108756),(6,t108757),(8,t108758)])
theorem t69227_ok : checkTreeNode 11 72 9 [2,8,7,0,1,4,0,6,0,3] [] [] t69227 = true := by
  dsimp only [t69227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108755_ok,t108756_ok,t108757_ok,t108758_ok]
  decide +kernel
def t69226 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t69226_ok : checkTreeNode 11 72 9 [2,0,7,0,1,4,0,6,0,3] [8] [] t69226 = true := by
  decide +kernel
def t69225 : CertTree := (.advance 0 2 t108754)
theorem t69225_ok : checkTreeNode 11 72 9 [2,7,0,0,1,4,0,6,8,3] [] [] t69225 = true := by
  dsimp only [t69225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108754_ok]
  decide +kernel
def t69224 : CertTree := (.dual 9998 [(571,p 0x54a4a0524e292614928f34618830c2),(858,p 0xa94940d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t69224_ok : checkTreeNode 11 72 9 [2,7,0,0,1,4,8,6,0,3] [] [] t69224 = true := by
  decide +kernel
def t69223 : CertTree := (.conflictDup 0 2 3 5)
theorem t69223_ok : checkTreeNode 11 72 9 [2,7,0,8,1,4,0,6,0,3] [] [] t69223 = true := by
  decide +kernel
def t69222 : CertTree := (.advance 0 2 t108753)
theorem t69222_ok : checkTreeNode 11 72 9 [2,7,8,0,1,4,0,6,0,3] [] [] t69222 = true := by
  dsimp only [t69222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108753_ok]
  decide +kernel
def t69221 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t69221_ok : checkTreeNode 11 72 9 [2,7,0,0,1,4,0,6,0,3] [8] [] t69221 = true := by
  decide +kernel
def t69220 : CertTree := (.branch false t108749 [(1,t108750),(3,t108751),(6,t108752)])
theorem t69220_ok : checkTreeNode 11 72 9 [2,0,6,0,1,4,0,8,7,3] [] [] t69220 = true := by
  dsimp only [t69220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108749_ok,t108750_ok,t108751_ok,t108752_ok]
  decide +kernel
def t69219 : CertTree := (.branch false t108745 [(1,t108746),(3,t108747),(7,t108748)])
theorem t69219_ok : checkTreeNode 11 72 9 [2,0,6,0,1,4,8,0,7,3] [] [] t69219 = true := by
  dsimp only [t69219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108745_ok,t108746_ok,t108747_ok,t108748_ok]
  decide +kernel
def t69218 : CertTree := (.dual 10000 [(714,p 0x2aa94730a39439c81ce31a3082),(715,p 0x25080e1882)] [])
theorem t69218_ok : checkTreeNode 11 72 9 [2,0,6,8,1,4,0,0,7,3] [] [] t69218 = true := by
  decide +kernel
def t69217 : CertTree := (.conflictDup 0 2 8 10)
theorem t69217_ok : checkTreeNode 11 72 9 [2,8,6,0,1,4,0,0,7,3] [] [] t69217 = true := by
  decide +kernel
def t69216 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t69216_ok : checkTreeNode 11 72 9 [2,0,6,0,1,4,0,0,7,3] [8] [] t69216 = true := by
  decide +kernel
def t69215 : CertTree := (.branch false t108741 [(1,t108742),(3,t108743),(6,t108744)])
theorem t69215_ok : checkTreeNode 11 72 9 [2,0,6,0,1,4,0,7,8,3] [] [] t69215 = true := by
  dsimp only [t69215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108741_ok,t108742_ok,t108743_ok,t108744_ok]
  decide +kernel
def t69214 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t69214_ok : checkTreeNode 11 72 9 [2,0,6,0,1,4,8,7,0,3] [] [] t69214 = true := by
  decide +kernel
def t69213 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t69213_ok : checkTreeNode 11 72 9 [2,0,6,8,1,4,0,7,0,3] [] [] t69213 = true := by
  decide +kernel
def t69212 : CertTree := (.branch false t108737 [(3,t108738),(6,t108739),(8,t108740)])
theorem t69212_ok : checkTreeNode 11 72 9 [2,8,6,0,1,4,0,7,0,3] [] [] t69212 = true := by
  dsimp only [t69212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108737_ok,t108738_ok,t108739_ok,t108740_ok]
  decide +kernel
def t69211 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t69211_ok : checkTreeNode 11 72 9 [2,0,6,0,1,4,0,7,0,3] [8] [] t69211 = true := by
  decide +kernel
def t69210 : CertTree := (.advance 0 2 t108736)
theorem t69210_ok : checkTreeNode 11 72 9 [2,7,6,0,1,4,0,0,8,3] [] [] t69210 = true := by
  dsimp only [t69210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108736_ok]
  decide +kernel
def t69209 : CertTree := (.advance 0 2 t108735)
theorem t69209_ok : checkTreeNode 11 72 9 [2,7,6,0,1,4,0,8,0,3] [] [] t69209 = true := by
  dsimp only [t69209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108735_ok]
  decide +kernel
def t69208 : CertTree := (.conflictDup 1 3 4 7)
theorem t69208_ok : checkTreeNode 11 72 9 [2,7,6,0,1,4,8,0,0,3] [] [] t69208 = true := by
  decide +kernel
def t69207 : CertTree := (.conflictDup 1 3 3 6)
theorem t69207_ok : checkTreeNode 11 72 9 [2,7,6,8,1,4,0,0,0,3] [] [] t69207 = true := by
  decide +kernel
def t69206 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t69206_ok : checkTreeNode 11 72 9 [2,7,6,0,1,4,0,0,0,3] [8] [] t69206 = true := by
  decide +kernel
def t69205 : CertTree := (.branch false t108730 [(2,t108731),(3,t108732),(6,t108733),(7,t108734)])
theorem t69205_ok : checkTreeNode 11 72 9 [2,6,0,0,1,4,0,0,7,3] [] [] t69205 = true := by
  dsimp only [t69205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108730_ok,t108731_ok,t108732_ok,t108733_ok,t108734_ok]
  decide +kernel
def t69204 : CertTree := (.branch false t108725 [(2,t108726),(3,t108727),(6,t108728),(8,t108729)])
theorem t69204_ok : checkTreeNode 11 72 9 [2,6,0,0,1,4,0,7,0,3] [] [] t69204 = true := by
  dsimp only [t69204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108725_ok,t108726_ok,t108727_ok,t108728_ok,t108729_ok]
  decide +kernel
def t69203 : CertTree := (.branch false t108720 [(2,t108721),(3,t108722),(7,t108723),(8,t108724)])
theorem t69203_ok : checkTreeNode 11 72 9 [2,6,0,0,1,4,7,0,0,3] [] [] t69203 = true := by
  dsimp only [t69203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108720_ok,t108721_ok,t108722_ok,t108723_ok,t108724_ok]
  decide +kernel
def t69202 : CertTree := (.branch false t108715 [(3,t108716),(6,t108717),(7,t108718),(8,t108719)])
theorem t69202_ok : checkTreeNode 11 72 9 [2,6,7,0,1,4,0,0,0,3] [] [] t69202 = true := by
  dsimp only [t69202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108715_ok,t108716_ok,t108717_ok,t108718_ok,t108719_ok]
  decide +kernel
def t37498 : CertTree := (.branch false t69246 [(1,t69247),(2,t69248),(3,t69249),(6,t69250)])
theorem t37498_ok : checkTreeNode 11 72 8 [2,0,0,0,1,4,0,7,6,3] [] [] t37498 = true := by
  dsimp only [t37498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69246_ok,t69247_ok,t69248_ok,t69249_ok,t69250_ok]
  decide +kernel
def t37497 : CertTree := (.branch false t69241 [(1,t69242),(2,t69243),(3,t69244),(7,t69245)])
theorem t37497_ok : checkTreeNode 11 72 8 [2,0,0,0,1,4,7,0,6,3] [] [] t37497 = true := by
  dsimp only [t37497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69241_ok,t69242_ok,t69243_ok,t69244_ok,t69245_ok]
  decide +kernel
def t37496 : CertTree := (.dual 9998 [(652,p 0x55528e614728839079a3082),(218,p 0x44739c38a1082),(1304,p 0x842038a1082),(217,p 0xa1082)] [])
theorem t37496_ok : checkTreeNode 11 72 8 [2,0,0,7,1,4,0,0,6,3] [] [] t37496 = true := by
  decide +kernel
def t37495 : CertTree := (.branch false t69236 [(1,t69237),(3,t69238),(6,t69239),(7,t69240)])
theorem t37495_ok : checkTreeNode 11 72 8 [2,0,7,0,1,4,0,0,6,3] [] [] t37495 = true := by
  dsimp only [t37495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69236_ok,t69237_ok,t69238_ok,t69239_ok,t69240_ok]
  decide +kernel
def t37494 : CertTree := (.conflictDup 0 2 8 10)
theorem t37494_ok : checkTreeNode 11 72 8 [2,7,0,0,1,4,0,0,6,3] [] [] t37494 = true := by
  decide +kernel
def t37493 : CertTree := (.dual 10005 [(556,p 0xaaa51cc28e51e69a3082),(555,p 0xa9e39cc1ce51a38e1882),(556,p 0x54f1ce61638e1882)] [])
theorem t37493_ok : checkTreeNode 11 72 8 [2,0,0,0,1,4,0,0,6,3] [7] [] t37493 = true := by
  decide +kernel
def t37492 : CertTree := (.branch false t69231 [(1,t69232),(2,t69233),(3,t69234),(6,t69235)])
theorem t37492_ok : checkTreeNode 11 72 8 [2,0,0,0,1,4,0,6,7,3] [] [] t37492 = true := by
  dsimp only [t37492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69231_ok,t69232_ok,t69233_ok,t69234_ok,t69235_ok]
  decide +kernel
def t37491 : CertTree := (.dual 10005 [(556,p 0xa94940a49c524c29251e69a3082),(555,p 0x1529281a38e1882),(556,p 0x1529281638e1882)] [])
theorem t37491_ok : checkTreeNode 11 72 8 [2,0,0,0,1,4,7,6,0,3] [] [] t37491 = true := by
  decide +kernel
def t37490 : CertTree := (.dual 5000 [(278,p 0xa94941528e614728839079a3082),(69,p 0xa94941524e612728839069a3082),(556,p 0x5494a038a1082)] [])
theorem t37490_ok : checkTreeNode 11 72 8 [2,0,0,7,1,4,0,6,0,3] [] [] t37490 = true := by
  decide +kernel
def t37489 : CertTree := (.branch false t69226 [(1,t69227),(3,t69228),(6,t69229),(8,t69230)])
theorem t37489_ok : checkTreeNode 11 72 8 [2,0,7,0,1,4,0,6,0,3] [] [] t37489 = true := by
  dsimp only [t37489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69226_ok,t69227_ok,t69228_ok,t69229_ok,t69230_ok]
  decide +kernel
def t37488 : CertTree := (.branch false t69221 [(2,t69222),(3,t69223),(6,t69224),(8,t69225)])
theorem t37488_ok : checkTreeNode 11 72 8 [2,7,0,0,1,4,0,6,0,3] [] [] t37488 = true := by
  dsimp only [t37488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69221_ok,t69222_ok,t69223_ok,t69224_ok,t69225_ok]
  decide +kernel
def t37487 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t37487_ok : checkTreeNode 11 72 8 [2,0,0,0,1,4,0,6,0,3] [7] [] t37487 = true := by
  decide +kernel
def t37486 : CertTree := (.branch false t69216 [(1,t69217),(3,t69218),(6,t69219),(7,t69220)])
theorem t37486_ok : checkTreeNode 11 72 8 [2,0,6,0,1,4,0,0,7,3] [] [] t37486 = true := by
  dsimp only [t37486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69216_ok,t69217_ok,t69218_ok,t69219_ok,t69220_ok]
  decide +kernel
def t37485 : CertTree := (.branch false t69211 [(1,t69212),(3,t69213),(6,t69214),(8,t69215)])
theorem t37485_ok : checkTreeNode 11 72 8 [2,0,6,0,1,4,0,7,0,3] [] [] t37485 = true := by
  dsimp only [t37485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69211_ok,t69212_ok,t69213_ok,t69214_ok,t69215_ok]
  decide +kernel
def t37484 : CertTree := (.dual 9998 [(714,p 0xaaa520e290614828f1c831a3082),(1429,p 0x1521080a1082)] [])
theorem t37484_ok : checkTreeNode 11 72 8 [2,0,6,0,1,4,7,0,0,3] [] [] t37484 = true := by
  decide +kernel
def t37483 : CertTree := (.dual 10000 [(714,p 0xaaaa94730a39439c81ce31a3082),(715,p 0x1525080e1882)] [])
theorem t37483_ok : checkTreeNode 11 72 8 [2,0,6,7,1,4,0,0,0,3] [] [] t37483 = true := by
  decide +kernel
def t37482 : CertTree := (.branch false t69206 [(3,t69207),(6,t69208),(7,t69209),(8,t69210)])
theorem t37482_ok : checkTreeNode 11 72 8 [2,7,6,0,1,4,0,0,0,3] [] [] t37482 = true := by
  dsimp only [t37482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69206_ok,t69207_ok,t69208_ok,t69209_ok,t69210_ok]
  decide +kernel
def t37481 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t37481_ok : checkTreeNode 11 72 8 [2,0,6,0,1,4,0,0,0,3] [7] [] t37481 = true := by
  decide +kernel
def t37480 : CertTree := (.advance 0 2 t69205)
theorem t37480_ok : checkTreeNode 11 72 8 [2,6,0,0,1,4,0,0,7,3] [] [] t37480 = true := by
  dsimp only [t37480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69205_ok]
  decide +kernel
def t37479 : CertTree := (.advance 0 2 t69204)
theorem t37479_ok : checkTreeNode 11 72 8 [2,6,0,0,1,4,0,7,0,3] [] [] t37479 = true := by
  dsimp only [t37479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69204_ok]
  decide +kernel
def t37478 : CertTree := (.advance 0 2 t69203)
theorem t37478_ok : checkTreeNode 11 72 8 [2,6,0,0,1,4,7,0,0,3] [] [] t37478 = true := by
  dsimp only [t37478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69203_ok]
  decide +kernel
def t37477 : CertTree := (.conflictDup 0 2 3 5)
theorem t37477_ok : checkTreeNode 11 72 8 [2,6,0,7,1,4,0,0,0,3] [] [] t37477 = true := by
  decide +kernel
def t37476 : CertTree := (.advance 0 2 t69202)
theorem t37476_ok : checkTreeNode 11 72 8 [2,6,7,0,1,4,0,0,0,3] [] [] t37476 = true := by
  dsimp only [t37476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69202_ok]
  decide +kernel
def t37475 : CertTree := (.dual 9998 [(571,p 0x1555528e614728f34618830c2),(858,p 0x1554f1ce60e728d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t37475_ok : checkTreeNode 11 72 8 [2,6,0,0,1,4,0,0,0,3] [7] [] t37475 = true := by
  decide +kernel
def t17569 : CertTree := (.branch false t37493 [(1,t37494),(2,t37495),(3,t37496),(6,t37497),(7,t37498)])
theorem t17569_ok : checkTreeNode 11 72 7 [2,0,0,0,1,4,0,0,6,3] [] [] t17569 = true := by
  dsimp only [t17569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37493_ok,t37494_ok,t37495_ok,t37496_ok,t37497_ok,t37498_ok]
  decide +kernel
def t17568 : CertTree := (.branch false t37487 [(1,t37488),(2,t37489),(3,t37490),(6,t37491),(8,t37492)])
theorem t17568_ok : checkTreeNode 11 72 7 [2,0,0,0,1,4,0,6,0,3] [] [] t17568 = true := by
  dsimp only [t17568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37487_ok,t37488_ok,t37489_ok,t37490_ok,t37491_ok,t37492_ok]
  decide +kernel
def t17567 : CertTree := (.dual 9999 [(650,p 0x1554a41c520c29052279a2882),(31,p 0x1554a41c520c29051e68e1882),(341,p 0x1521081638a1082),(836,p 0x54842038a1082),(835,p 0x94a438a1082)] [])
theorem t17567_ok : checkTreeNode 11 72 7 [2,0,0,0,1,4,6,0,0,3] [] [] t17567 = true := by
  decide +kernel
def t17566 : CertTree := (.dual 10000 [(312,p 0x1555528e612728939079a3082),(313,p 0x1555524e610728839069a3082),(938,p 0x154c739c48a1082),(156,p 0x1544739c48a1082),(781,p 0x5511ce70a1082)] [])
theorem t17566_ok : checkTreeNode 11 72 7 [2,0,0,6,1,4,0,0,0,3] [] [] t17566 = true := by
  decide +kernel
def t17565 : CertTree := (.branch false t37481 [(1,t37482),(3,t37483),(6,t37484),(7,t37485),(8,t37486)])
theorem t17565_ok : checkTreeNode 11 72 7 [2,0,6,0,1,4,0,0,0,3] [] [] t17565 = true := by
  dsimp only [t17565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37481_ok,t37482_ok,t37483_ok,t37484_ok,t37485_ok,t37486_ok]
  decide +kernel
def t17564 : CertTree := (.branch false t37475 [(2,t37476),(3,t37477),(6,t37478),(7,t37479),(8,t37480)])
theorem t17564_ok : checkTreeNode 11 72 7 [2,6,0,0,1,4,0,0,0,3] [] [] t17564 = true := by
  dsimp only [t17564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37475_ok,t37476_ok,t37477_ok,t37478_ok,t37479_ok,t37480_ok]
  decide +kernel
def t17563 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e6962882),(2,p 0x2aaaa41cc1ce51a5922082),(2,p 0x1554f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t17563_ok : checkTreeNode 11 72 7 [2,0,0,0,1,4,0,0,0,3] [6] [] t17563 = true := by
  decide +kernel
def t6232 : CertTree := (.branch false t17563 [(1,t17564),(2,t17565),(3,t17566),(6,t17567),(7,t17568),(8,t17569)])
theorem t6232_ok : checkTreeNode 11 72 6 [2,0,0,0,1,4,0,0,0,3] [] [] t6232 = true := by
  dsimp only [t6232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17563_ok,t17564_ok,t17565_ok,t17566_ok,t17567_ok,t17568_ok,t17569_ok]
  decide +kernel
def t1729 : CertTree := (.advance 4 6 t6232)
theorem t1729_ok : checkTreeNode 11 72 5 [2,0,0,0,1,4,0,0,0,3] [] [] t1729 = true := by
  dsimp only [t1729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6232_ok]
  decide +kernel
end Pure11L72
