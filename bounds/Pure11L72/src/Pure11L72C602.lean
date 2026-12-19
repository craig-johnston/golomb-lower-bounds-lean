import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229758 : CertTree := (.conflictDup 2 4 7 10)
theorem t229758_ok : checkTreeNode 11 72 17 [2,8,11,12,1,5,9,16,4,3] [] [] t229758 = true := by
  decide +kernel
def t229757 : CertTree := (.dual 1 [] [])
theorem t229757_ok : checkTreeNode 11 72 17 [2,8,11,12,1,5,9,0,4,3] [16] [] t229757 = true := by
  decide +kernel
def t229756 : CertTree := (.conflictDup 1 3 6 10)
theorem t229756_ok : checkTreeNode 11 72 17 [2,9,16,5,1,13,10,8,4,3] [] [] t229756 = true := by
  decide +kernel
def t229755 : CertTree := (.dual 1 [] [])
theorem t229755_ok : checkTreeNode 11 72 17 [2,9,0,5,1,13,10,8,4,3] [16] [] t229755 = true := by
  decide +kernel
def t228324 : CertTree := (.branch false t229757 [(7,t229758)])
theorem t228324_ok : checkTreeNode 11 72 16 [2,8,11,12,1,5,9,0,4,3] [] [] t228324 = true := by
  dsimp only [t228324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229757_ok,t229758_ok]
  decide +kernel
def t228323 : CertTree := (.branch false t229755 [(2,t229756)])
theorem t228323_ok : checkTreeNode 11 72 16 [2,9,0,5,1,13,10,8,4,3] [] [] t228323 = true := by
  dsimp only [t228323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229755_ok,t229756_ok]
  decide +kernel
def t225474 : CertTree := (.conflictDup 2 5 7 10)
theorem t225474_ok : checkTreeNode 11 72 15 [2,9,8,12,1,5,10,14,4,3] [] [] t225474 = true := by
  decide +kernel
def t225473 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225473_ok : checkTreeNode 11 72 15 [2,9,8,12,1,5,10,0,4,3] [14] [] t225473 = true := by
  decide +kernel
def t225472 : CertTree := (.advance 4 7 t228324)
theorem t225472_ok : checkTreeNode 11 72 15 [2,8,11,12,1,5,9,0,4,3] [] [] t225472 = true := by
  dsimp only [t225472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228324_ok]
  decide +kernel
def t225471 : CertTree := (.advance 7 10 t228323)
theorem t225471_ok : checkTreeNode 11 72 15 [2,9,0,5,1,13,10,8,4,3] [] [] t225471 = true := by
  dsimp only [t225471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228323_ok]
  decide +kernel
def t225470 : CertTree := (.conflictDup 2 4 7 10)
theorem t225470_ok : checkTreeNode 11 72 15 [2,11,14,5,1,9,8,12,4,3] [] [] t225470 = true := by
  decide +kernel
def t225469 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225469_ok : checkTreeNode 11 72 15 [2,11,0,5,1,9,8,12,4,3] [14] [] t225469 = true := by
  decide +kernel
def t219531 : CertTree := (.conflictDup 2 6 6 9)
theorem t219531_ok : checkTreeNode 11 72 14 [2,0,9,10,1,5,13,8,4,3] [] [] t219531 = true := by
  decide +kernel
def t219530 : CertTree := (.conflictDup 0 2 7 10)
theorem t219530_ok : checkTreeNode 11 72 14 [2,13,9,10,1,5,0,8,4,3] [] [] t219530 = true := by
  decide +kernel
def t219529 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t219529_ok : checkTreeNode 11 72 14 [2,0,9,10,1,5,0,8,4,3] [13] [] t219529 = true := by
  decide +kernel
def t219528 : CertTree := (.conflictDup 0 3 6 8)
theorem t219528_ok : checkTreeNode 11 72 14 [2,9,10,0,1,5,13,8,4,3] [] [] t219528 = true := by
  decide +kernel
def t219527 : CertTree := (.conflictDup 1 3 3 6)
theorem t219527_ok : checkTreeNode 11 72 14 [2,9,10,13,1,5,0,8,4,3] [] [] t219527 = true := by
  decide +kernel
def t219526 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t219526_ok : checkTreeNode 11 72 14 [2,9,10,0,1,5,0,8,4,3] [13] [] t219526 = true := by
  decide +kernel
def t219525 : CertTree := (.branch false t225473 [(7,t225474)])
theorem t219525_ok : checkTreeNode 11 72 14 [2,9,8,12,1,5,10,0,4,3] [] [] t219525 = true := by
  dsimp only [t219525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225473_ok,t225474_ok]
  decide +kernel
def t219524 : CertTree := (.advance 5 7 t225472)
theorem t219524_ok : checkTreeNode 11 72 14 [2,8,11,12,1,5,9,0,4,3] [] [] t219524 = true := by
  dsimp only [t219524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225472_ok]
  decide +kernel
def t219523 : CertTree := (.advance 4 6 t225471)
theorem t219523_ok : checkTreeNode 11 72 14 [2,9,0,5,1,13,10,8,4,3] [] [] t219523 = true := by
  dsimp only [t219523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225471_ok]
  decide +kernel
def t219522 : CertTree := (.conflictDup 1 3 6 9)
theorem t219522_ok : checkTreeNode 11 72 14 [2,9,13,5,1,0,10,8,4,3] [] [] t219522 = true := by
  decide +kernel
def t219521 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219521_ok : checkTreeNode 11 72 14 [2,9,0,5,1,0,10,8,4,3] [13] [] t219521 = true := by
  decide +kernel
def t219520 : CertTree := (.branch false t225469 [(2,t225470)])
theorem t219520_ok : checkTreeNode 11 72 14 [2,11,0,5,1,9,8,12,4,3] [] [] t219520 = true := by
  dsimp only [t219520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225469_ok,t225470_ok]
  decide +kernel
def t219519 : CertTree := (.conflictDup 5 7 7 10)
theorem t219519_ok : checkTreeNode 11 72 14 [2,8,0,5,1,11,9,13,4,3] [] [] t219519 = true := by
  decide +kernel
def t219518 : CertTree := (.conflictDup 1 3 4 7)
theorem t219518_ok : checkTreeNode 11 72 14 [2,8,13,5,1,11,9,0,4,3] [] [] t219518 = true := by
  decide +kernel
def t219517 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t219517_ok : checkTreeNode 11 72 14 [2,8,0,5,1,11,9,0,4,3] [13] [] t219517 = true := by
  decide +kernel
def t206361 : CertTree := (.branch false t219529 [(1,t219530),(6,t219531)])
theorem t206361_ok : checkTreeNode 11 72 13 [2,0,9,10,1,5,0,8,4,3] [] [] t206361 = true := by
  dsimp only [t206361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219529_ok,t219530_ok,t219531_ok]
  decide +kernel
def t206360 : CertTree := (.branch false t219526 [(3,t219527),(6,t219528)])
theorem t206360_ok : checkTreeNode 11 72 13 [2,9,10,0,1,5,0,8,4,3] [] [] t206360 = true := by
  dsimp only [t206360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219526_ok,t219527_ok,t219528_ok]
  decide +kernel
def t206359 : CertTree := (.conflictDup 1 3 7 10)
theorem t206359_ok : checkTreeNode 11 72 13 [2,9,10,0,1,5,8,12,4,3] [] [] t206359 = true := by
  decide +kernel
def t206358 : CertTree := (.conflictDup 3 5 5 7)
theorem t206358_ok : checkTreeNode 11 72 13 [2,9,10,12,1,5,8,0,4,3] [] [] t206358 = true := by
  decide +kernel
def t206357 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e2906),(5000,p 0x2108)] [])
theorem t206357_ok : checkTreeNode 11 72 13 [2,9,10,0,1,5,8,0,4,3] [12] [] t206357 = true := by
  decide +kernel
def t206356 : CertTree := (.conflictDup 2 5 7 10)
theorem t206356_ok : checkTreeNode 11 72 13 [2,11,10,8,1,5,0,12,4,3] [] [] t206356 = true := by
  decide +kernel
def t206355 : CertTree := (.conflictDup 2 4 4 7)
theorem t206355_ok : checkTreeNode 11 72 13 [2,11,10,8,1,5,12,0,4,3] [] [] t206355 = true := by
  decide +kernel
def t206354 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t206354_ok : checkTreeNode 11 72 13 [2,11,10,8,1,5,0,0,4,3] [12] [] t206354 = true := by
  decide +kernel
def t206353 : CertTree := (.conflictDup 0 3 7 10)
theorem t206353_ok : checkTreeNode 11 72 13 [2,9,8,0,1,5,10,12,4,3] [] [] t206353 = true := by
  decide +kernel
def t206352 : CertTree := (.advance 3 5 t219525)
theorem t206352_ok : checkTreeNode 11 72 13 [2,9,8,12,1,5,10,0,4,3] [] [] t206352 = true := by
  dsimp only [t206352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219525_ok]
  decide +kernel
def t206351 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t206351_ok : checkTreeNode 11 72 13 [2,9,8,0,1,5,10,0,4,3] [12] [] t206351 = true := by
  decide +kernel
def t206350 : CertTree := (.conflictDup 0 3 6 8)
theorem t206350_ok : checkTreeNode 11 72 13 [2,8,11,0,1,5,12,9,4,3] [] [] t206350 = true := by
  decide +kernel
def t206349 : CertTree := (.conflictDup 3 5 7 9)
theorem t206349_ok : checkTreeNode 11 72 13 [2,8,11,12,1,5,0,9,4,3] [] [] t206349 = true := by
  decide +kernel
def t206348 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t206348_ok : checkTreeNode 11 72 13 [2,8,11,0,1,5,0,9,4,3] [12] [] t206348 = true := by
  decide +kernel
def t206347 : CertTree := (.conflictDup 1 3 7 10)
theorem t206347_ok : checkTreeNode 11 72 13 [2,8,11,0,1,5,9,12,4,3] [] [] t206347 = true := by
  decide +kernel
def t206346 : CertTree := (.advance 3 5 t219524)
theorem t206346_ok : checkTreeNode 11 72 13 [2,8,11,12,1,5,9,0,4,3] [] [] t206346 = true := by
  dsimp only [t206346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219524_ok]
  decide +kernel
def t206345 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t206345_ok : checkTreeNode 11 72 13 [2,8,11,0,1,5,9,0,4,3] [12] [] t206345 = true := by
  decide +kernel
def t206344 : CertTree := (.conflictDup 4 7 7 10)
theorem t206344_ok : checkTreeNode 11 72 13 [2,8,9,0,1,5,12,11,4,3] [] [] t206344 = true := by
  decide +kernel
def t206343 : CertTree := (.conflictDup 3 6 7 10)
theorem t206343_ok : checkTreeNode 11 72 13 [2,8,9,12,1,5,0,11,4,3] [] [] t206343 = true := by
  decide +kernel
def t206342 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t206342_ok : checkTreeNode 11 72 13 [2,8,9,0,1,5,0,11,4,3] [12] [] t206342 = true := by
  decide +kernel
def t206341 : CertTree := (.branch false t219521 [(2,t219522),(5,t219523)])
theorem t206341_ok : checkTreeNode 11 72 13 [2,9,0,5,1,0,10,8,4,3] [] [] t206341 = true := by
  dsimp only [t206341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219521_ok,t219522_ok,t219523_ok]
  decide +kernel
def t206340 : CertTree := (.advance 0 2 t219520)
theorem t206340_ok : checkTreeNode 11 72 13 [2,11,0,5,1,9,8,12,4,3] [] [] t206340 = true := by
  dsimp only [t206340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219520_ok]
  decide +kernel
def t206339 : CertTree := (.conflictDup 2 4 5 7)
theorem t206339_ok : checkTreeNode 11 72 13 [2,11,12,5,1,9,8,0,4,3] [] [] t206339 = true := by
  decide +kernel
def t206338 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206338_ok : checkTreeNode 11 72 13 [2,11,0,5,1,9,8,0,4,3] [12] [] t206338 = true := by
  decide +kernel
def t206337 : CertTree := (.conflictDup 3 6 6 8)
theorem t206337_ok : checkTreeNode 11 72 13 [2,9,0,5,1,12,8,10,4,3] [] [] t206337 = true := by
  decide +kernel
def t206336 : CertTree := (.conflictDup 2 4 7 10)
theorem t206336_ok : checkTreeNode 11 72 13 [2,9,12,5,1,0,8,10,4,3] [] [] t206336 = true := by
  decide +kernel
def t206335 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t206335_ok : checkTreeNode 11 72 13 [2,9,0,5,1,0,8,10,4,3] [12] [] t206335 = true := by
  decide +kernel
def t206334 : CertTree := (.conflictDup 1 3 7 10)
theorem t206334_ok : checkTreeNode 11 72 13 [2,9,10,5,1,0,8,12,4,3] [] [] t206334 = true := by
  decide +kernel
def t206333 : CertTree := (.conflictDup 0 3 4 7)
theorem t206333_ok : checkTreeNode 11 72 13 [2,9,10,5,1,12,8,0,4,3] [] [] t206333 = true := by
  decide +kernel
def t206332 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206332_ok : checkTreeNode 11 72 13 [2,9,10,5,1,0,8,0,4,3] [12] [] t206332 = true := by
  decide +kernel
def t206331 : CertTree := (.conflictDup 4 7 7 10)
theorem t206331_ok : checkTreeNode 11 72 13 [2,0,11,5,1,8,10,12,4,3] [] [] t206331 = true := by
  decide +kernel
def t206330 : CertTree := (.conflictDup 0 2 3 6)
theorem t206330_ok : checkTreeNode 11 72 13 [2,12,11,5,1,8,10,0,4,3] [] [] t206330 = true := by
  decide +kernel
def t206329 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t206329_ok : checkTreeNode 11 72 13 [2,0,11,5,1,8,10,0,4,3] [12] [] t206329 = true := by
  decide +kernel
def t206328 : CertTree := (.conflictDup 4 7 7 10)
theorem t206328_ok : checkTreeNode 11 72 13 [2,11,0,5,1,8,10,12,4,3] [] [] t206328 = true := by
  decide +kernel
def t206327 : CertTree := (.conflictDup 2 5 5 7)
theorem t206327_ok : checkTreeNode 11 72 13 [2,11,12,5,1,8,10,0,4,3] [] [] t206327 = true := by
  decide +kernel
def t206326 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206326_ok : checkTreeNode 11 72 13 [2,11,0,5,1,8,10,0,4,3] [12] [] t206326 = true := by
  decide +kernel
def t206325 : CertTree := (.conflictDup 5 7 7 10)
theorem t206325_ok : checkTreeNode 11 72 13 [2,0,10,5,1,8,11,12,4,3] [] [] t206325 = true := by
  decide +kernel
def t206324 : CertTree := (.conflictDup 0 2 3 6)
theorem t206324_ok : checkTreeNode 11 72 13 [2,12,10,5,1,8,11,0,4,3] [] [] t206324 = true := by
  decide +kernel
def t206323 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t206323_ok : checkTreeNode 11 72 13 [2,0,10,5,1,8,11,0,4,3] [12] [] t206323 = true := by
  decide +kernel
def t206322 : CertTree := (.conflictDup 4 6 7 9)
theorem t206322_ok : checkTreeNode 11 72 13 [2,8,0,5,1,12,11,9,4,3] [] [] t206322 = true := by
  decide +kernel
def t206321 : CertTree := (.conflictDup 0 4 6 10)
theorem t206321_ok : checkTreeNode 11 72 13 [2,8,12,5,1,0,11,9,4,3] [] [] t206321 = true := by
  decide +kernel
def t206320 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t206320_ok : checkTreeNode 11 72 13 [2,8,0,5,1,0,11,9,4,3] [12] [] t206320 = true := by
  decide +kernel
def t206319 : CertTree := (.conflictDup 3 6 7 10)
theorem t206319_ok : checkTreeNode 11 72 13 [2,8,0,5,1,12,9,11,4,3] [] [] t206319 = true := by
  decide +kernel
def t206318 : CertTree := (.conflictDup 2 5 7 10)
theorem t206318_ok : checkTreeNode 11 72 13 [2,8,12,5,1,0,9,11,4,3] [] [] t206318 = true := by
  decide +kernel
def t206317 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t206317_ok : checkTreeNode 11 72 13 [2,8,0,5,1,0,9,11,4,3] [12] [] t206317 = true := by
  decide +kernel
def t206316 : CertTree := (.branch false t219517 [(2,t219518),(7,t219519)])
theorem t206316_ok : checkTreeNode 11 72 13 [2,8,0,5,1,11,9,0,4,3] [] [] t206316 = true := by
  dsimp only [t206316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219517_ok,t219518_ok,t219519_ok]
  decide +kernel
def t206315 : CertTree := (.conflictDup 1 3 7 10)
theorem t206315_ok : checkTreeNode 11 72 13 [2,8,11,5,1,0,9,12,4,3] [] [] t206315 = true := by
  decide +kernel
def t206314 : CertTree := (.conflictDup 0 3 5 7)
theorem t206314_ok : checkTreeNode 11 72 13 [2,8,11,5,1,12,9,0,4,3] [] [] t206314 = true := by
  decide +kernel
def t206313 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206313_ok : checkTreeNode 11 72 13 [2,8,11,5,1,0,9,0,4,3] [12] [] t206313 = true := by
  decide +kernel
def t181644 : CertTree := (.advance 7 9 t206361)
theorem t181644_ok : checkTreeNode 11 72 12 [2,0,9,10,1,5,0,8,4,3] [] [] t181644 = true := by
  dsimp only [t181644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206361_ok]
  decide +kernel
def t181643 : CertTree := (.advance 7 9 t206360)
theorem t181643_ok : checkTreeNode 11 72 12 [2,9,10,0,1,5,0,8,4,3] [] [] t181643 = true := by
  dsimp only [t181643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206360_ok]
  decide +kernel
def t181642 : CertTree := (.conflictDup 1 3 6 8)
theorem t181642_ok : checkTreeNode 11 72 12 [2,10,9,0,1,5,8,11,4,3] [] [] t181642 = true := by
  decide +kernel
def t181641 : CertTree := (.conflictDup 0 2 3 5)
theorem t181641_ok : checkTreeNode 11 72 12 [2,10,9,11,1,5,8,0,4,3] [] [] t181641 = true := by
  decide +kernel
def t181640 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t181640_ok : checkTreeNode 11 72 12 [2,10,9,0,1,5,8,0,4,3] [11] [] t181640 = true := by
  decide +kernel
def t181639 : CertTree := (.branch false t206357 [(3,t206358),(7,t206359)])
theorem t181639_ok : checkTreeNode 11 72 12 [2,9,10,0,1,5,8,0,4,3] [] [] t181639 = true := by
  dsimp only [t181639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206357_ok,t206358_ok,t206359_ok]
  decide +kernel
def t181638 : CertTree := (.conflictDup 2 4 7 10)
theorem t181638_ok : checkTreeNode 11 72 12 [2,0,10,8,1,5,0,11,4,3] [] [] t181638 = true := by
  decide +kernel
def t181637 : CertTree := (.dual 13 [(1,p 0xa94838a418520a21041a3082)] [])
theorem t181637_ok : checkTreeNode 11 72 12 [2,0,10,8,1,5,11,0,4,3] [] [] t181637 = true := by
  decide +kernel
def t181636 : CertTree := (.branch false t206354 [(6,t206355),(7,t206356)])
theorem t181636_ok : checkTreeNode 11 72 12 [2,11,10,8,1,5,0,0,4,3] [] [] t181636 = true := by
  dsimp only [t181636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206354_ok,t206355_ok,t206356_ok]
  decide +kernel
def t181635 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t181635_ok : checkTreeNode 11 72 12 [2,0,10,8,1,5,0,0,4,3] [11] [] t181635 = true := by
  decide +kernel
def t181634 : CertTree := (.conflictDup 5 7 7 10)
theorem t181634_ok : checkTreeNode 11 72 12 [2,10,8,0,1,5,11,9,4,3] [] [] t181634 = true := by
  decide +kernel
def t181633 : CertTree := (.conflictDup 0 2 3 5)
theorem t181633_ok : checkTreeNode 11 72 12 [2,10,8,11,1,5,0,9,4,3] [] [] t181633 = true := by
  decide +kernel
def t181632 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t181632_ok : checkTreeNode 11 72 12 [2,10,8,0,1,5,0,9,4,3] [11] [] t181632 = true := by
  decide +kernel
def t181631 : CertTree := (.conflictDup 1 3 7 10)
theorem t181631_ok : checkTreeNode 11 72 12 [2,10,8,0,1,5,9,11,4,3] [] [] t181631 = true := by
  decide +kernel
def t181630 : CertTree := (.conflictDup 0 2 3 5)
theorem t181630_ok : checkTreeNode 11 72 12 [2,10,8,11,1,5,9,0,4,3] [] [] t181630 = true := by
  decide +kernel
def t181629 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t181629_ok : checkTreeNode 11 72 12 [2,10,8,0,1,5,9,0,4,3] [11] [] t181629 = true := by
  decide +kernel
def t181628 : CertTree := (.conflictDup 2 5 7 10)
theorem t181628_ok : checkTreeNode 11 72 12 [2,0,8,9,1,5,0,11,4,3] [] [] t181628 = true := by
  decide +kernel
def t181627 : CertTree := (.conflictDup 2 4 4 7)
theorem t181627_ok : checkTreeNode 11 72 12 [2,0,8,9,1,5,11,0,4,3] [] [] t181627 = true := by
  decide +kernel
def t181626 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t181626_ok : checkTreeNode 11 72 12 [2,11,8,9,1,5,0,0,4,3] [] [] t181626 = true := by
  decide +kernel
def t181625 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t181625_ok : checkTreeNode 11 72 12 [2,0,8,9,1,5,0,0,4,3] [11] [] t181625 = true := by
  decide +kernel
def t181624 : CertTree := (.branch false t206351 [(3,t206352),(7,t206353)])
theorem t181624_ok : checkTreeNode 11 72 12 [2,9,8,0,1,5,10,0,4,3] [] [] t181624 = true := by
  dsimp only [t181624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206351_ok,t206352_ok,t206353_ok]
  decide +kernel
def t181623 : CertTree := (.conflictDup 5 7 7 10)
theorem t181623_ok : checkTreeNode 11 72 12 [2,8,0,0,1,5,11,9,4,3] [] [] t181623 = true := by
  decide +kernel
def t181622 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t181622_ok : checkTreeNode 11 72 12 [2,8,0,11,1,5,0,9,4,3] [] [] t181622 = true := by
  decide +kernel
def t181621 : CertTree := (.branch false t206348 [(3,t206349),(6,t206350)])
theorem t181621_ok : checkTreeNode 11 72 12 [2,8,11,0,1,5,0,9,4,3] [] [] t181621 = true := by
  dsimp only [t181621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206348_ok,t206349_ok,t206350_ok]
  decide +kernel
def t181620 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t181620_ok : checkTreeNode 11 72 12 [2,8,0,0,1,5,0,9,4,3] [11] [] t181620 = true := by
  decide +kernel
def t181619 : CertTree := (.conflictDup 4 7 7 9)
theorem t181619_ok : checkTreeNode 11 72 12 [2,8,0,0,1,5,9,11,4,3] [] [] t181619 = true := by
  decide +kernel
def t181618 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t181618_ok : checkTreeNode 11 72 12 [2,8,0,11,1,5,9,0,4,3] [] [] t181618 = true := by
  decide +kernel
def t181617 : CertTree := (.branch false t206345 [(3,t206346),(7,t206347)])
theorem t181617_ok : checkTreeNode 11 72 12 [2,8,11,0,1,5,9,0,4,3] [] [] t181617 = true := by
  dsimp only [t181617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206345_ok,t206346_ok,t206347_ok]
  decide +kernel
def t181616 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t181616_ok : checkTreeNode 11 72 12 [2,8,0,0,1,5,9,0,4,3] [11] [] t181616 = true := by
  decide +kernel
def t181615 : CertTree := (.branch false t206342 [(3,t206343),(6,t206344)])
theorem t181615_ok : checkTreeNode 11 72 12 [2,8,9,0,1,5,0,11,4,3] [] [] t181615 = true := by
  dsimp only [t181615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206342_ok,t206343_ok,t206344_ok]
  decide +kernel
def t181614 : CertTree := (.conflictDup 1 3 4 7)
theorem t181614_ok : checkTreeNode 11 72 12 [2,8,9,0,1,5,11,0,4,3] [] [] t181614 = true := by
  decide +kernel
def t181613 : CertTree := (.conflictDup 1 3 3 6)
theorem t181613_ok : checkTreeNode 11 72 12 [2,8,9,11,1,5,0,0,4,3] [] [] t181613 = true := by
  decide +kernel
def t181612 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t181612_ok : checkTreeNode 11 72 12 [2,8,9,0,1,5,0,0,4,3] [11] [] t181612 = true := by
  decide +kernel
def t181611 : CertTree := (.advance 7 9 t206341)
theorem t181611_ok : checkTreeNode 11 72 12 [2,9,0,5,1,0,10,8,4,3] [] [] t181611 = true := by
  dsimp only [t181611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206341_ok]
  decide +kernel
def t181610 : CertTree := (.conflictDup 3 6 6 8)
theorem t181610_ok : checkTreeNode 11 72 12 [2,10,0,5,1,11,8,9,4,3] [] [] t181610 = true := by
  decide +kernel
def t181609 : CertTree := (.conflictDup 2 4 7 10)
theorem t181609_ok : checkTreeNode 11 72 12 [2,10,11,5,1,0,8,9,4,3] [] [] t181609 = true := by
  decide +kernel
def t181608 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t181608_ok : checkTreeNode 11 72 12 [2,10,0,5,1,0,8,9,4,3] [11] [] t181608 = true := by
  decide +kernel
def t181607 : CertTree := (.conflictDup 4 7 7 10)
theorem t181607_ok : checkTreeNode 11 72 12 [2,0,0,5,1,9,8,11,4,3] [] [] t181607 = true := by
  decide +kernel
def t181606 : CertTree := (.conflictDup 2 5 5 7)
theorem t181606_ok : checkTreeNode 11 72 12 [2,0,11,5,1,9,8,0,4,3] [] [] t181606 = true := by
  decide +kernel
def t181605 : CertTree := (.branch false t206338 [(2,t206339),(7,t206340)])
theorem t181605_ok : checkTreeNode 11 72 12 [2,11,0,5,1,9,8,0,4,3] [] [] t181605 = true := by
  dsimp only [t181605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206338_ok,t206339_ok,t206340_ok]
  decide +kernel
def t181604 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t181604_ok : checkTreeNode 11 72 12 [2,0,0,5,1,9,8,0,4,3] [11] [] t181604 = true := by
  decide +kernel
def t181603 : CertTree := (.conflictDup 2 5 7 9)
theorem t181603_ok : checkTreeNode 11 72 12 [2,10,9,5,1,0,8,11,4,3] [] [] t181603 = true := by
  decide +kernel
def t181602 : CertTree := (.conflictDup 1 3 5 7)
theorem t181602_ok : checkTreeNode 11 72 12 [2,10,9,5,1,11,8,0,4,3] [] [] t181602 = true := by
  decide +kernel
def t181601 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t181601_ok : checkTreeNode 11 72 12 [2,10,9,5,1,0,8,0,4,3] [11] [] t181601 = true := by
  decide +kernel
def t181600 : CertTree := (.branch false t206335 [(2,t206336),(5,t206337)])
theorem t181600_ok : checkTreeNode 11 72 12 [2,9,0,5,1,0,8,10,4,3] [] [] t181600 = true := by
  dsimp only [t181600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206335_ok,t206336_ok,t206337_ok]
  decide +kernel
def t181599 : CertTree := (.branch false t206332 [(5,t206333),(7,t206334)])
theorem t181599_ok : checkTreeNode 11 72 12 [2,9,10,5,1,0,8,0,4,3] [] [] t181599 = true := by
  dsimp only [t181599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206332_ok,t206333_ok,t206334_ok]
  decide +kernel
def t181598 : CertTree := (.conflictDup 5 7 7 10)
theorem t181598_ok : checkTreeNode 11 72 12 [2,0,0,5,1,8,10,11,4,3] [] [] t181598 = true := by
  decide +kernel
def t181597 : CertTree := (.branch false t206329 [(1,t206330),(7,t206331)])
theorem t181597_ok : checkTreeNode 11 72 12 [2,0,11,5,1,8,10,0,4,3] [] [] t181597 = true := by
  dsimp only [t181597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206329_ok,t206330_ok,t206331_ok]
  decide +kernel
def t181596 : CertTree := (.branch false t206326 [(2,t206327),(7,t206328)])
theorem t181596_ok : checkTreeNode 11 72 12 [2,11,0,5,1,8,10,0,4,3] [] [] t181596 = true := by
  dsimp only [t181596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206326_ok,t206327_ok,t206328_ok]
  decide +kernel
def t181595 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t181595_ok : checkTreeNode 11 72 12 [2,0,0,5,1,8,10,0,4,3] [11] [] t181595 = true := by
  decide +kernel
def t181594 : CertTree := (.conflictDup 2 4 7 9)
theorem t181594_ok : checkTreeNode 11 72 12 [2,0,10,5,1,8,0,11,4,3] [] [] t181594 = true := by
  decide +kernel
def t181593 : CertTree := (.branch false t206323 [(1,t206324),(7,t206325)])
theorem t181593_ok : checkTreeNode 11 72 12 [2,0,10,5,1,8,11,0,4,3] [] [] t181593 = true := by
  dsimp only [t181593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206323_ok,t206324_ok,t206325_ok]
  decide +kernel
def t181592 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t181592_ok : checkTreeNode 11 72 12 [2,11,10,5,1,8,0,0,4,3] [] [] t181592 = true := by
  decide +kernel
def t181591 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t181591_ok : checkTreeNode 11 72 12 [2,0,10,5,1,8,0,0,4,3] [11] [] t181591 = true := by
  decide +kernel
def t181590 : CertTree := (.branch false t206320 [(2,t206321),(5,t206322)])
theorem t181590_ok : checkTreeNode 11 72 12 [2,8,0,5,1,0,11,9,4,3] [] [] t181590 = true := by
  dsimp only [t181590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206320_ok,t206321_ok,t206322_ok]
  decide +kernel
def t181589 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t181589_ok : checkTreeNode 11 72 12 [2,8,0,5,1,11,0,9,4,3] [] [] t181589 = true := by
  decide +kernel
def t181588 : CertTree := (.conflictDup 2 4 7 10)
theorem t181588_ok : checkTreeNode 11 72 12 [2,8,11,5,1,0,0,9,4,3] [] [] t181588 = true := by
  decide +kernel
def t181587 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t181587_ok : checkTreeNode 11 72 12 [2,8,0,5,1,0,0,9,4,3] [11] [] t181587 = true := by
  decide +kernel
def t181586 : CertTree := (.branch false t206317 [(2,t206318),(5,t206319)])
theorem t181586_ok : checkTreeNode 11 72 12 [2,8,0,5,1,0,9,11,4,3] [] [] t181586 = true := by
  dsimp only [t181586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206317_ok,t206318_ok,t206319_ok]
  decide +kernel
def t181585 : CertTree := (.advance 4 6 t206316)
theorem t181585_ok : checkTreeNode 11 72 12 [2,8,0,5,1,11,9,0,4,3] [] [] t181585 = true := by
  dsimp only [t181585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206316_ok]
  decide +kernel
def t181584 : CertTree := (.branch false t206313 [(5,t206314),(7,t206315)])
theorem t181584_ok : checkTreeNode 11 72 12 [2,8,11,5,1,0,9,0,4,3] [] [] t181584 = true := by
  dsimp only [t181584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206313_ok,t206314_ok,t206315_ok]
  decide +kernel
def t181583 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t181583_ok : checkTreeNode 11 72 12 [2,8,0,5,1,0,9,0,4,3] [11] [] t181583 = true := by
  decide +kernel
def t148247 : CertTree := (.conflictDup 5 7 7 10)
theorem t148247_ok : checkTreeNode 11 72 11 [2,0,9,0,1,5,10,8,4,3] [] [] t148247 = true := by
  decide +kernel
def t148246 : CertTree := (.advance 3 5 t181644)
theorem t148246_ok : checkTreeNode 11 72 11 [2,0,9,10,1,5,0,8,4,3] [] [] t148246 = true := by
  dsimp only [t148246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181644_ok]
  decide +kernel
def t148245 : CertTree := (.conflictDup 0 2 7 9)
theorem t148245_ok : checkTreeNode 11 72 11 [2,10,9,0,1,5,0,8,4,3] [] [] t148245 = true := by
  decide +kernel
def t148244 : CertTree := (.dual 10005 [(556,p 0x1528e614728f18831a3082),(555,p 0x3c739839ca18840e1882),(556,p 0x1e39cc14840e1882)] [])
theorem t148244_ok : checkTreeNode 11 72 11 [2,0,9,0,1,5,0,8,4,3] [10] [] t148244 = true := by
  decide +kernel
def t148243 : CertTree := (.conflictDup 5 7 7 10)
theorem t148243_ok : checkTreeNode 11 72 11 [2,9,0,0,1,5,10,8,4,3] [] [] t148243 = true := by
  decide +kernel
def t148242 : CertTree := (.conflictDup 0 2 3 5)
theorem t148242_ok : checkTreeNode 11 72 11 [2,9,0,10,1,5,0,8,4,3] [] [] t148242 = true := by
  decide +kernel
def t148241 : CertTree := (.advance 0 2 t181643)
theorem t148241_ok : checkTreeNode 11 72 11 [2,9,10,0,1,5,0,8,4,3] [] [] t148241 = true := by
  dsimp only [t148241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181643_ok]
  decide +kernel
def t148240 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t148240_ok : checkTreeNode 11 72 11 [2,9,0,0,1,5,0,8,4,3] [10] [] t148240 = true := by
  decide +kernel
def t148239 : CertTree := (.conflictDup 4 7 7 9)
theorem t148239_ok : checkTreeNode 11 72 11 [2,0,9,0,1,5,8,10,4,3] [] [] t148239 = true := by
  decide +kernel
def t148238 : CertTree := (.dual 9997 [(833,p 0x54a41c520c29051a3082),(1667,p 0x1084)] [])
theorem t148238_ok : checkTreeNode 11 72 11 [2,0,9,10,1,5,8,0,4,3] [] [] t148238 = true := by
  decide +kernel
def t148237 : CertTree := (.branch false t181640 [(3,t181641),(7,t181642)])
theorem t148237_ok : checkTreeNode 11 72 11 [2,10,9,0,1,5,8,0,4,3] [] [] t148237 = true := by
  dsimp only [t148237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181640_ok,t181641_ok,t181642_ok]
  decide +kernel
def t148236 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t148236_ok : checkTreeNode 11 72 11 [2,0,9,0,1,5,8,0,4,3] [10] [] t148236 = true := by
  decide +kernel
def t148235 : CertTree := (.conflictDup 4 7 7 9)
theorem t148235_ok : checkTreeNode 11 72 11 [2,9,0,0,1,5,8,10,4,3] [] [] t148235 = true := by
  decide +kernel
def t148234 : CertTree := (.conflictDup 0 2 3 5)
theorem t148234_ok : checkTreeNode 11 72 11 [2,9,0,10,1,5,8,0,4,3] [] [] t148234 = true := by
  decide +kernel
def t148233 : CertTree := (.advance 0 2 t181639)
theorem t148233_ok : checkTreeNode 11 72 11 [2,9,10,0,1,5,8,0,4,3] [] [] t148233 = true := by
  dsimp only [t148233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181639_ok]
  decide +kernel
def t148232 : CertTree := (.dual 9997 [(571,p 0x2a520e290614828f34618830c2),(858,p 0x14840d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t148232_ok : checkTreeNode 11 72 11 [2,9,0,0,1,5,8,0,4,3] [10] [] t148232 = true := by
  decide +kernel
def t148231 : CertTree := (.conflictDup 3 6 7 9)
theorem t148231_ok : checkTreeNode 11 72 11 [2,0,0,8,1,5,0,10,4,3] [] [] t148231 = true := by
  decide +kernel
def t148230 : CertTree := (.dual 5003 [(278,p 0x2a520e290614828941079a3082),(1111,p 0x842038a1082)] [])
theorem t148230_ok : checkTreeNode 11 72 11 [2,0,0,8,1,5,10,0,4,3] [] [] t148230 = true := by
  decide +kernel
def t148229 : CertTree := (.branch false t181635 [(1,t181636),(6,t181637),(7,t181638)])
theorem t148229_ok : checkTreeNode 11 72 11 [2,0,10,8,1,5,0,0,4,3] [] [] t148229 = true := by
  dsimp only [t148229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181635_ok,t181636_ok,t181637_ok,t181638_ok]
  decide +kernel
def t148228 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t148228_ok : checkTreeNode 11 72 11 [2,10,0,8,1,5,0,0,4,3] [] [] t148228 = true := by
  decide +kernel
def t148227 : CertTree := (.dual 10005 [(556,p 0x55528e614728739069a3082),(555,p 0x2a78e730739438e1882),(556,p 0x153c739838e1882)] [])
theorem t148227_ok : checkTreeNode 11 72 11 [2,0,0,8,1,5,0,0,4,3] [10] [] t148227 = true := by
  decide +kernel
def t148226 : CertTree := (.conflictDup 4 7 7 10)
theorem t148226_ok : checkTreeNode 11 72 11 [2,0,8,0,1,5,10,9,4,3] [] [] t148226 = true := by
  decide +kernel
def t148225 : CertTree := (.conflictDup 3 6 7 10)
theorem t148225_ok : checkTreeNode 11 72 11 [2,0,8,10,1,5,0,9,4,3] [] [] t148225 = true := by
  decide +kernel
def t148224 : CertTree := (.branch false t181632 [(3,t181633),(6,t181634)])
theorem t148224_ok : checkTreeNode 11 72 11 [2,10,8,0,1,5,0,9,4,3] [] [] t148224 = true := by
  dsimp only [t148224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181632_ok,t181633_ok,t181634_ok]
  decide +kernel
def t148223 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t148223_ok : checkTreeNode 11 72 11 [2,0,8,0,1,5,0,9,4,3] [10] [] t148223 = true := by
  decide +kernel
def t148222 : CertTree := (.conflictDup 5 7 7 9)
theorem t148222_ok : checkTreeNode 11 72 11 [2,0,8,0,1,5,9,10,4,3] [] [] t148222 = true := by
  decide +kernel
def t148221 : CertTree := (.dual 9997 [(833,p 0x54a41c520c29051a3082),(1667,p 0x1084)] [])
theorem t148221_ok : checkTreeNode 11 72 11 [2,0,8,10,1,5,9,0,4,3] [] [] t148221 = true := by
  decide +kernel
def t148220 : CertTree := (.branch false t181629 [(3,t181630),(7,t181631)])
theorem t148220_ok : checkTreeNode 11 72 11 [2,10,8,0,1,5,9,0,4,3] [] [] t148220 = true := by
  dsimp only [t148220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181629_ok,t181630_ok,t181631_ok]
  decide +kernel
def t148219 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t148219_ok : checkTreeNode 11 72 11 [2,0,8,0,1,5,9,0,4,3] [10] [] t148219 = true := by
  decide +kernel
def t148218 : CertTree := (.branch false t181625 [(1,t181626),(6,t181627),(7,t181628)])
theorem t148218_ok : checkTreeNode 11 72 11 [2,0,8,9,1,5,0,0,4,3] [] [] t148218 = true := by
  dsimp only [t148218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181625_ok,t181626_ok,t181627_ok,t181628_ok]
  decide +kernel
def t148217 : CertTree := (.conflictDup 1 3 7 10)
theorem t148217_ok : checkTreeNode 11 72 11 [2,9,8,0,1,5,0,10,4,3] [] [] t148217 = true := by
  decide +kernel
def t148216 : CertTree := (.advance 0 2 t181624)
theorem t148216_ok : checkTreeNode 11 72 11 [2,9,8,0,1,5,10,0,4,3] [] [] t148216 = true := by
  dsimp only [t148216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181624_ok]
  decide +kernel
def t148215 : CertTree := (.conflictDup 0 2 3 5)
theorem t148215_ok : checkTreeNode 11 72 11 [2,9,8,10,1,5,0,0,4,3] [] [] t148215 = true := by
  decide +kernel
def t148214 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t148214_ok : checkTreeNode 11 72 11 [2,9,8,0,1,5,0,0,4,3] [10] [] t148214 = true := by
  decide +kernel
def t148213 : CertTree := (.branch false t181620 [(2,t181621),(3,t181622),(6,t181623)])
theorem t148213_ok : checkTreeNode 11 72 11 [2,8,0,0,1,5,0,9,4,3] [] [] t148213 = true := by
  dsimp only [t148213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181620_ok,t181621_ok,t181622_ok,t181623_ok]
  decide +kernel
def t148212 : CertTree := (.branch false t181616 [(2,t181617),(3,t181618),(7,t181619)])
theorem t148212_ok : checkTreeNode 11 72 11 [2,8,0,0,1,5,9,0,4,3] [] [] t148212 = true := by
  dsimp only [t148212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181616_ok,t181617_ok,t181618_ok,t181619_ok]
  decide +kernel
def t148211 : CertTree := (.branch false t181612 [(3,t181613),(6,t181614),(7,t181615)])
theorem t148211_ok : checkTreeNode 11 72 11 [2,8,9,0,1,5,0,0,4,3] [] [] t148211 = true := by
  dsimp only [t148211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181612_ok,t181613_ok,t181614_ok,t181615_ok]
  decide +kernel
def t148210 : CertTree := (.dual 4 [(1,p 0x58a1082),(1,p 0x38a1082)] [])
theorem t148210_ok : checkTreeNode 11 72 11 [2,0,0,5,1,10,9,8,4,3] [] [] t148210 = true := by
  decide +kernel
def t148209 : CertTree := (.conflictDup 2 4 7 10)
theorem t148209_ok : checkTreeNode 11 72 11 [2,0,10,5,1,0,9,8,4,3] [] [] t148209 = true := by
  decide +kernel
def t148208 : CertTree := (.conflictDup 0 2 7 9)
theorem t148208_ok : checkTreeNode 11 72 11 [2,10,0,5,1,0,9,8,4,3] [] [] t148208 = true := by
  decide +kernel
def t148207 : CertTree := (.dual 16 [(1,p 0x99262863106962882),(2,p 0x34631438e1082),(1,p 0x34631438a1082),(1,p 0x18c6)] [])
theorem t148207_ok : checkTreeNode 11 72 11 [2,0,0,5,1,0,9,8,4,3] [10] [] t148207 = true := by
  decide +kernel
def t148206 : CertTree := (.advance 0 2 t181611)
theorem t148206_ok : checkTreeNode 11 72 11 [2,9,0,5,1,0,10,8,4,3] [] [] t148206 = true := by
  dsimp only [t148206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181611_ok]
  decide +kernel
def t148205 : CertTree := (.conflictDup 0 2 4 6)
theorem t148205_ok : checkTreeNode 11 72 11 [2,9,0,5,1,10,0,8,4,3] [] [] t148205 = true := by
  decide +kernel
def t148204 : CertTree := (.conflictDup 2 4 7 10)
theorem t148204_ok : checkTreeNode 11 72 11 [2,9,10,5,1,0,0,8,4,3] [] [] t148204 = true := by
  decide +kernel
def t148203 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t148203_ok : checkTreeNode 11 72 11 [2,9,0,5,1,0,0,8,4,3] [10] [] t148203 = true := by
  decide +kernel
def t148202 : CertTree := (.conflictDup 3 6 7 10)
theorem t148202_ok : checkTreeNode 11 72 11 [2,0,0,5,1,10,8,9,4,3] [] [] t148202 = true := by
  decide +kernel
def t148201 : CertTree := (.conflictDup 2 5 7 10)
theorem t148201_ok : checkTreeNode 11 72 11 [2,0,10,5,1,0,8,9,4,3] [] [] t148201 = true := by
  decide +kernel
def t148200 : CertTree := (.branch false t181608 [(2,t181609),(5,t181610)])
theorem t148200_ok : checkTreeNode 11 72 11 [2,10,0,5,1,0,8,9,4,3] [] [] t148200 = true := by
  dsimp only [t148200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181608_ok,t181609_ok,t181610_ok]
  decide +kernel
def t148199 : CertTree := (.dual 9999 [(667,p 0x98e62873105962082),(666,p 0x88e62873105922082),(1334,p 0x1084)] [])
theorem t148199_ok : checkTreeNode 11 72 11 [2,0,0,5,1,0,8,9,4,3] [10] [] t148199 = true := by
  decide +kernel
def t148198 : CertTree := (.branch false t181604 [(1,t181605),(2,t181606),(7,t181607)])
theorem t148198_ok : checkTreeNode 11 72 11 [2,0,0,5,1,9,8,0,4,3] [] [] t148198 = true := by
  dsimp only [t148198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181604_ok,t181605_ok,t181606_ok,t181607_ok]
  decide +kernel
def t148197 : CertTree := (.conflictDup 2 4 7 9)
theorem t148197_ok : checkTreeNode 11 72 11 [2,0,9,5,1,0,8,10,4,3] [] [] t148197 = true := by
  decide +kernel
def t148196 : CertTree := (.dual 8 [(1,p 0x54a41c420c2105162882)] [])
theorem t148196_ok : checkTreeNode 11 72 11 [2,0,9,5,1,10,8,0,4,3] [] [] t148196 = true := by
  decide +kernel
def t148195 : CertTree := (.branch false t181601 [(5,t181602),(7,t181603)])
theorem t148195_ok : checkTreeNode 11 72 11 [2,10,9,5,1,0,8,0,4,3] [] [] t148195 = true := by
  dsimp only [t148195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181601_ok,t181602_ok,t181603_ok]
  decide +kernel
def t148194 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t148194_ok : checkTreeNode 11 72 11 [2,0,9,5,1,0,8,0,4,3] [10] [] t148194 = true := by
  decide +kernel
def t148193 : CertTree := (.advance 0 2 t181600)
theorem t148193_ok : checkTreeNode 11 72 11 [2,9,0,5,1,0,8,10,4,3] [] [] t148193 = true := by
  dsimp only [t148193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181600_ok]
  decide +kernel
def t148192 : CertTree := (.conflictDup 0 2 4 6)
theorem t148192_ok : checkTreeNode 11 72 11 [2,9,0,5,1,10,8,0,4,3] [] [] t148192 = true := by
  decide +kernel
def t148191 : CertTree := (.advance 0 2 t181599)
theorem t148191_ok : checkTreeNode 11 72 11 [2,9,10,5,1,0,8,0,4,3] [] [] t148191 = true := by
  dsimp only [t148191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181599_ok]
  decide +kernel
def t148190 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t148190_ok : checkTreeNode 11 72 11 [2,9,0,5,1,0,8,0,4,3] [10] [] t148190 = true := by
  decide +kernel
def t148189 : CertTree := (.conflictDup 3 6 7 9)
theorem t148189_ok : checkTreeNode 11 72 11 [2,0,0,5,1,8,0,10,4,3] [] [] t148189 = true := by
  decide +kernel
def t148188 : CertTree := (.branch false t181595 [(1,t181596),(2,t181597),(7,t181598)])
theorem t148188_ok : checkTreeNode 11 72 11 [2,0,0,5,1,8,10,0,4,3] [] [] t148188 = true := by
  dsimp only [t148188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181595_ok,t181596_ok,t181597_ok,t181598_ok]
  decide +kernel
def t148187 : CertTree := (.branch false t181591 [(1,t181592),(6,t181593),(7,t181594)])
theorem t148187_ok : checkTreeNode 11 72 11 [2,0,10,5,1,8,0,0,4,3] [] [] t148187 = true := by
  dsimp only [t148187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181591_ok,t181592_ok,t181593_ok,t181594_ok]
  decide +kernel
def t148186 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t148186_ok : checkTreeNode 11 72 11 [2,10,0,5,1,8,0,0,4,3] [] [] t148186 = true := by
  decide +kernel
def t148185 : CertTree := (.dual 8 [(1,p 0x2aa9073073945922082),(1,p 0x44739c38a1082)] [])
theorem t148185_ok : checkTreeNode 11 72 11 [2,0,0,5,1,8,0,0,4,3] [10] [] t148185 = true := by
  decide +kernel
def t148184 : CertTree := (.conflictDup 2 5 7 9)
theorem t148184_ok : checkTreeNode 11 72 11 [2,0,8,5,1,0,9,10,4,3] [] [] t148184 = true := by
  decide +kernel
def t148183 : CertTree := (.dual 8 [(1,p 0x54a41c420c2105162882)] [])
theorem t148183_ok : checkTreeNode 11 72 11 [2,0,8,5,1,10,9,0,4,3] [] [] t148183 = true := by
  decide +kernel
def t148182 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t148182_ok : checkTreeNode 11 72 11 [2,10,8,5,1,0,9,0,4,3] [] [] t148182 = true := by
  decide +kernel
def t148181 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t148181_ok : checkTreeNode 11 72 11 [2,0,8,5,1,0,9,0,4,3] [10] [] t148181 = true := by
  decide +kernel
def t148180 : CertTree := (.branch false t181587 [(2,t181588),(5,t181589),(6,t181590)])
theorem t148180_ok : checkTreeNode 11 72 11 [2,8,0,5,1,0,0,9,4,3] [] [] t148180 = true := by
  dsimp only [t148180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181587_ok,t181588_ok,t181589_ok,t181590_ok]
  decide +kernel
def t148179 : CertTree := (.branch false t181583 [(2,t181584),(5,t181585),(7,t181586)])
theorem t148179_ok : checkTreeNode 11 72 11 [2,8,0,5,1,0,9,0,4,3] [] [] t148179 = true := by
  dsimp only [t148179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181583_ok,t181584_ok,t181585_ok,t181586_ok]
  decide +kernel
def t108921 : CertTree := (.conflictDup 4 7 7 10)
theorem t108921_ok : checkTreeNode 11 72 10 [2,0,0,0,1,5,9,8,4,3] [] [] t108921 = true := by
  decide +kernel
def t108920 : CertTree := (.conflictDup 3 6 7 10)
theorem t108920_ok : checkTreeNode 11 72 10 [2,0,0,9,1,5,0,8,4,3] [] [] t108920 = true := by
  decide +kernel
def t108919 : CertTree := (.branch false t148244 [(1,t148245),(3,t148246),(6,t148247)])
theorem t108919_ok : checkTreeNode 11 72 10 [2,0,9,0,1,5,0,8,4,3] [] [] t108919 = true := by
  dsimp only [t108919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148244_ok,t148245_ok,t148246_ok,t148247_ok]
  decide +kernel
def t108918 : CertTree := (.branch false t148240 [(2,t148241),(3,t148242),(6,t148243)])
theorem t108918_ok : checkTreeNode 11 72 10 [2,9,0,0,1,5,0,8,4,3] [] [] t108918 = true := by
  dsimp only [t108918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148240_ok,t148241_ok,t148242_ok,t148243_ok]
  decide +kernel
def t108917 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e69a3082),(555,p 0x1e39cc1ce51a38e1882),(556,p 0xf1ce61638e1882)] [])
theorem t108917_ok : checkTreeNode 11 72 10 [2,0,0,0,1,5,0,8,4,3] [9] [] t108917 = true := by
  decide +kernel
def t108916 : CertTree := (.conflictDup 5 7 7 9)
theorem t108916_ok : checkTreeNode 11 72 10 [2,0,0,0,1,5,8,9,4,3] [] [] t108916 = true := by
  decide +kernel
def t108915 : CertTree := (.dual 9998 [(769,p 0x2a520e290614828841079a3082),(1154,p 0xa1082)] [])
theorem t108915_ok : checkTreeNode 11 72 10 [2,0,0,9,1,5,8,0,4,3] [] [] t108915 = true := by
  decide +kernel
def t108914 : CertTree := (.branch false t148236 [(1,t148237),(3,t148238),(7,t148239)])
theorem t108914_ok : checkTreeNode 11 72 10 [2,0,9,0,1,5,8,0,4,3] [] [] t108914 = true := by
  dsimp only [t108914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148236_ok,t148237_ok,t148238_ok,t148239_ok]
  decide +kernel
def t108913 : CertTree := (.branch false t148232 [(2,t148233),(3,t148234),(7,t148235)])
theorem t108913_ok : checkTreeNode 11 72 10 [2,9,0,0,1,5,8,0,4,3] [] [] t108913 = true := by
  dsimp only [t108913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148232_ok,t148233_ok,t148234_ok,t148235_ok]
  decide +kernel
def t108912 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e69a3082),(555,p 0x29081a38e1882),(556,p 0x29081638e1882)] [])
theorem t108912_ok : checkTreeNode 11 72 10 [2,0,0,0,1,5,8,0,4,3] [9] [] t108912 = true := by
  decide +kernel
def t108911 : CertTree := (.branch false t148227 [(1,t148228),(2,t148229),(6,t148230),(7,t148231)])
theorem t108911_ok : checkTreeNode 11 72 10 [2,0,0,8,1,5,0,0,4,3] [] [] t108911 = true := by
  dsimp only [t108911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148227_ok,t148228_ok,t148229_ok,t148230_ok,t148231_ok]
  decide +kernel
def t108910 : CertTree := (.branch false t148223 [(1,t148224),(3,t148225),(6,t148226)])
theorem t108910_ok : checkTreeNode 11 72 10 [2,0,8,0,1,5,0,9,4,3] [] [] t108910 = true := by
  dsimp only [t108910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148223_ok,t148224_ok,t148225_ok,t148226_ok]
  decide +kernel
def t108909 : CertTree := (.branch false t148219 [(1,t148220),(3,t148221),(7,t148222)])
theorem t108909_ok : checkTreeNode 11 72 10 [2,0,8,0,1,5,9,0,4,3] [] [] t108909 = true := by
  dsimp only [t108909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148219_ok,t148220_ok,t148221_ok,t148222_ok]
  decide +kernel
def t108908 : CertTree := (.advance 3 5 t148218)
theorem t108908_ok : checkTreeNode 11 72 10 [2,0,8,9,1,5,0,0,4,3] [] [] t108908 = true := by
  dsimp only [t108908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148218_ok]
  decide +kernel
def t108907 : CertTree := (.branch false t148214 [(3,t148215),(6,t148216),(7,t148217)])
theorem t108907_ok : checkTreeNode 11 72 10 [2,9,8,0,1,5,0,0,4,3] [] [] t108907 = true := by
  dsimp only [t108907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148214_ok,t148215_ok,t148216_ok,t148217_ok]
  decide +kernel
def t108906 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t108906_ok : checkTreeNode 11 72 10 [2,0,8,0,1,5,0,0,4,3] [9] [] t108906 = true := by
  decide +kernel
def t108905 : CertTree := (.advance 0 2 t148213)
theorem t108905_ok : checkTreeNode 11 72 10 [2,8,0,0,1,5,0,9,4,3] [] [] t108905 = true := by
  dsimp only [t108905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148213_ok]
  decide +kernel
def t108904 : CertTree := (.advance 0 2 t148212)
theorem t108904_ok : checkTreeNode 11 72 10 [2,8,0,0,1,5,9,0,4,3] [] [] t108904 = true := by
  dsimp only [t108904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148212_ok]
  decide +kernel
def t108903 : CertTree := (.conflictDup 0 2 3 5)
theorem t108903_ok : checkTreeNode 11 72 10 [2,8,0,9,1,5,0,0,4,3] [] [] t108903 = true := by
  decide +kernel
def t108902 : CertTree := (.advance 0 2 t148211)
theorem t108902_ok : checkTreeNode 11 72 10 [2,8,9,0,1,5,0,0,4,3] [] [] t108902 = true := by
  dsimp only [t108902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148211_ok]
  decide +kernel
def t108901 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t108901_ok : checkTreeNode 11 72 10 [2,8,0,0,1,5,0,0,4,3] [9] [] t108901 = true := by
  decide +kernel
def t108900 : CertTree := (.branch false t148207 [(1,t148208),(2,t148209),(5,t148210)])
theorem t108900_ok : checkTreeNode 11 72 10 [2,0,0,5,1,0,9,8,4,3] [] [] t108900 = true := by
  dsimp only [t108900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148207_ok,t148208_ok,t148209_ok,t148210_ok]
  decide +kernel
def t108899 : CertTree := (.conflictDup 3 6 7 10)
theorem t108899_ok : checkTreeNode 11 72 10 [2,0,0,5,1,9,0,8,4,3] [] [] t108899 = true := by
  decide +kernel
def t108898 : CertTree := (.conflictDup 2 5 7 10)
theorem t108898_ok : checkTreeNode 11 72 10 [2,0,9,5,1,0,0,8,4,3] [] [] t108898 = true := by
  decide +kernel
def t108897 : CertTree := (.branch false t148203 [(2,t148204),(5,t148205),(6,t148206)])
theorem t108897_ok : checkTreeNode 11 72 10 [2,9,0,5,1,0,0,8,4,3] [] [] t108897 = true := by
  dsimp only [t108897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148203_ok,t148204_ok,t148205_ok,t148206_ok]
  decide +kernel
def t108896 : CertTree := (.dual 8 [(1,p 0x2a88e62863105922082),(1,p 0xf34631438a1082)] [])
theorem t108896_ok : checkTreeNode 11 72 10 [2,0,0,5,1,0,0,8,4,3] [9] [] t108896 = true := by
  decide +kernel
def t108895 : CertTree := (.branch false t148199 [(1,t148200),(2,t148201),(5,t148202)])
theorem t108895_ok : checkTreeNode 11 72 10 [2,0,0,5,1,0,8,9,4,3] [] [] t108895 = true := by
  dsimp only [t108895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148199_ok,t148200_ok,t148201_ok,t148202_ok]
  decide +kernel
def t108894 : CertTree := (.advance 4 6 t148198)
theorem t108894_ok : checkTreeNode 11 72 10 [2,0,0,5,1,9,8,0,4,3] [] [] t108894 = true := by
  dsimp only [t108894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148198_ok]
  decide +kernel
def t108893 : CertTree := (.branch false t148194 [(1,t148195),(5,t148196),(7,t148197)])
theorem t108893_ok : checkTreeNode 11 72 10 [2,0,9,5,1,0,8,0,4,3] [] [] t108893 = true := by
  dsimp only [t108893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148194_ok,t148195_ok,t148196_ok,t148197_ok]
  decide +kernel
def t108892 : CertTree := (.branch false t148190 [(2,t148191),(5,t148192),(7,t148193)])
theorem t108892_ok : checkTreeNode 11 72 10 [2,9,0,5,1,0,8,0,4,3] [] [] t108892 = true := by
  dsimp only [t108892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148190_ok,t148191_ok,t148192_ok,t148193_ok]
  decide +kernel
def t108891 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t108891_ok : checkTreeNode 11 72 10 [2,0,0,5,1,0,8,0,4,3] [9] [] t108891 = true := by
  decide +kernel
def t108890 : CertTree := (.branch false t148185 [(1,t148186),(2,t148187),(6,t148188),(7,t148189)])
theorem t108890_ok : checkTreeNode 11 72 10 [2,0,0,5,1,8,0,0,4,3] [] [] t108890 = true := by
  dsimp only [t108890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148185_ok,t148186_ok,t148187_ok,t148188_ok,t148189_ok]
  decide +kernel
def t108889 : CertTree := (.conflictDup 2 4 7 9)
theorem t108889_ok : checkTreeNode 11 72 10 [2,0,8,5,1,0,0,9,4,3] [] [] t108889 = true := by
  decide +kernel
def t108888 : CertTree := (.branch false t148181 [(1,t148182),(5,t148183),(7,t148184)])
theorem t108888_ok : checkTreeNode 11 72 10 [2,0,8,5,1,0,9,0,4,3] [] [] t108888 = true := by
  dsimp only [t108888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148181_ok,t148182_ok,t148183_ok,t148184_ok]
  decide +kernel
def t108887 : CertTree := (.dual 2 [(1,p 0x131ce70a1082),(1,p 0x39ce)] [])
theorem t108887_ok : checkTreeNode 11 72 10 [2,0,8,5,1,9,0,0,4,3] [] [] t108887 = true := by
  decide +kernel
def t108886 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t108886_ok : checkTreeNode 11 72 10 [2,9,8,5,1,0,0,0,4,3] [] [] t108886 = true := by
  decide +kernel
def t108885 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t108885_ok : checkTreeNode 11 72 10 [2,0,8,5,1,0,0,0,4,3] [9] [] t108885 = true := by
  decide +kernel
def t108884 : CertTree := (.advance 0 2 t148180)
theorem t108884_ok : checkTreeNode 11 72 10 [2,8,0,5,1,0,0,9,4,3] [] [] t108884 = true := by
  dsimp only [t108884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148180_ok]
  decide +kernel
def t108883 : CertTree := (.advance 0 2 t148179)
theorem t108883_ok : checkTreeNode 11 72 10 [2,8,0,5,1,0,9,0,4,3] [] [] t108883 = true := by
  dsimp only [t108883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148179_ok]
  decide +kernel
def t108882 : CertTree := (.conflictDup 0 2 4 6)
theorem t108882_ok : checkTreeNode 11 72 10 [2,8,0,5,1,9,0,0,4,3] [] [] t108882 = true := by
  decide +kernel
def t108881 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t108881_ok : checkTreeNode 11 72 10 [2,8,9,5,1,0,0,0,4,3] [] [] t108881 = true := by
  decide +kernel
def t108880 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t108880_ok : checkTreeNode 11 72 10 [2,8,0,5,1,0,0,0,4,3] [9] [] t108880 = true := by
  decide +kernel
def t69382 : CertTree := (.branch false t108917 [(1,t108918),(2,t108919),(3,t108920),(6,t108921)])
theorem t69382_ok : checkTreeNode 11 72 9 [2,0,0,0,1,5,0,8,4,3] [] [] t69382 = true := by
  dsimp only [t69382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108917_ok,t108918_ok,t108919_ok,t108920_ok,t108921_ok]
  decide +kernel
def t69381 : CertTree := (.branch false t108912 [(1,t108913),(2,t108914),(3,t108915),(7,t108916)])
theorem t69381_ok : checkTreeNode 11 72 9 [2,0,0,0,1,5,8,0,4,3] [] [] t69381 = true := by
  dsimp only [t69381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108912_ok,t108913_ok,t108914_ok,t108915_ok,t108916_ok]
  decide +kernel
def t69380 : CertTree := (.advance 3 5 t108911)
theorem t69380_ok : checkTreeNode 11 72 9 [2,0,0,8,1,5,0,0,4,3] [] [] t69380 = true := by
  dsimp only [t69380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108911_ok]
  decide +kernel
def t69379 : CertTree := (.branch false t108906 [(1,t108907),(3,t108908),(6,t108909),(7,t108910)])
theorem t69379_ok : checkTreeNode 11 72 9 [2,0,8,0,1,5,0,0,4,3] [] [] t69379 = true := by
  dsimp only [t69379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108906_ok,t108907_ok,t108908_ok,t108909_ok,t108910_ok]
  decide +kernel
def t69378 : CertTree := (.branch false t108901 [(2,t108902),(3,t108903),(6,t108904),(7,t108905)])
theorem t69378_ok : checkTreeNode 11 72 9 [2,8,0,0,1,5,0,0,4,3] [] [] t69378 = true := by
  dsimp only [t69378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108901_ok,t108902_ok,t108903_ok,t108904_ok,t108905_ok]
  decide +kernel
def t69377 : CertTree := (.dual 10005 [(556,p 0xaaa51cc28e51e69a3082),(555,p 0xa9e39cc1ce51a38e1882),(556,p 0x54f1ce61638e1882)] [])
theorem t69377_ok : checkTreeNode 11 72 9 [2,0,0,0,1,5,0,0,4,3] [8] [] t69377 = true := by
  decide +kernel
def t69376 : CertTree := (.branch false t108896 [(1,t108897),(2,t108898),(5,t108899),(6,t108900)])
theorem t69376_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,0,8,4,3] [] [] t69376 = true := by
  dsimp only [t69376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108896_ok,t108897_ok,t108898_ok,t108899_ok,t108900_ok]
  decide +kernel
def t69375 : CertTree := (.branch false t108891 [(1,t108892),(2,t108893),(5,t108894),(7,t108895)])
theorem t69375_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,8,0,4,3] [] [] t69375 = true := by
  dsimp only [t69375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108891_ok,t108892_ok,t108893_ok,t108894_ok,t108895_ok]
  decide +kernel
def t69374 : CertTree := (.advance 4 6 t108890)
theorem t69374_ok : checkTreeNode 11 72 9 [2,0,0,5,1,8,0,0,4,3] [] [] t69374 = true := by
  dsimp only [t69374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108890_ok]
  decide +kernel
def t69373 : CertTree := (.branch false t108885 [(1,t108886),(5,t108887),(6,t108888),(7,t108889)])
theorem t69373_ok : checkTreeNode 11 72 9 [2,0,8,5,1,0,0,0,4,3] [] [] t69373 = true := by
  dsimp only [t69373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108885_ok,t108886_ok,t108887_ok,t108888_ok,t108889_ok]
  decide +kernel
def t69372 : CertTree := (.branch false t108880 [(2,t108881),(5,t108882),(6,t108883),(7,t108884)])
theorem t69372_ok : checkTreeNode 11 72 9 [2,8,0,5,1,0,0,0,4,3] [] [] t69372 = true := by
  dsimp only [t69372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108880_ok,t108881_ok,t108882_ok,t108883_ok,t108884_ok]
  decide +kernel
def t69371 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t69371_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,0,0,4,3] [8] [] t69371 = true := by
  decide +kernel
def t37592 : CertTree := (.branch false t69377 [(1,t69378),(2,t69379),(3,t69380),(6,t69381),(7,t69382)])
theorem t37592_ok : checkTreeNode 11 72 8 [2,0,0,0,1,5,0,0,4,3] [] [] t37592 = true := by
  dsimp only [t37592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69377_ok,t69378_ok,t69379_ok,t69380_ok,t69381_ok,t69382_ok]
  decide +kernel
def t37591 : CertTree := (.branch false t69371 [(1,t69372),(2,t69373),(5,t69374),(6,t69375),(7,t69376)])
theorem t37591_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,0,0,4,3] [] [] t37591 = true := by
  dsimp only [t37591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69371_ok,t69372_ok,t69373_ok,t69374_ok,t69375_ok,t69376_ok]
  decide +kernel
def t17628 : CertTree := (.advance 8 10 t37592)
theorem t17628_ok : checkTreeNode 11 72 7 [2,0,0,0,1,5,0,0,4,3] [] [] t17628 = true := by
  dsimp only [t17628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37592_ok]
  decide +kernel
def t17627 : CertTree := (.advance 8 10 t37591)
theorem t17627_ok : checkTreeNode 11 72 7 [2,0,0,5,1,0,0,0,4,3] [] [] t17627 = true := by
  dsimp only [t17627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37591_ok]
  decide +kernel
def t6251 : CertTree := (.advance 4 6 t17628)
theorem t6251_ok : checkTreeNode 11 72 6 [2,0,0,0,1,5,0,0,4,3] [] [] t6251 = true := by
  dsimp only [t6251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17628_ok]
  decide +kernel
def t6250 : CertTree := (.advance 3 5 t17627)
theorem t6250_ok : checkTreeNode 11 72 6 [2,0,0,5,1,0,0,0,4,3] [] [] t6250 = true := by
  dsimp only [t6250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17627_ok]
  decide +kernel
end Pure11L72
