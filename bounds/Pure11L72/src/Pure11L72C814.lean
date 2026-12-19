import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227534 : CertTree := (.conflictDup 3 5 7 10)
theorem t227534_ok : checkTreeNode 11 72 16 [2,1,8,15,5,12,7,6,10,4] [] [] t227534 = true := by
  decide +kernel
def t227533 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t227533_ok : checkTreeNode 11 72 16 [2,1,8,0,5,12,7,6,10,4] [15] [] t227533 = true := by
  decide +kernel
def t227532 : CertTree := (.conflictDup 2 4 6 8)
theorem t227532_ok : checkTreeNode 11 72 16 [2,1,8,13,5,7,15,6,10,4] [] [] t227532 = true := by
  decide +kernel
def t227531 : CertTree := (.dual 1 [] [])
theorem t227531_ok : checkTreeNode 11 72 16 [2,1,8,13,5,7,0,6,10,4] [15] [] t227531 = true := by
  decide +kernel
def t223971 : CertTree := (.branch false t227533 [(3,t227534)])
theorem t223971_ok : checkTreeNode 11 72 15 [2,1,8,0,5,12,7,6,10,4] [] [] t223971 = true := by
  dsimp only [t223971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227533_ok,t227534_ok]
  decide +kernel
def t223970 : CertTree := (.branch false t227531 [(6,t227532)])
theorem t223970_ok : checkTreeNode 11 72 15 [2,1,8,13,5,7,0,6,10,4] [] [] t223970 = true := by
  dsimp only [t223970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227531_ok,t227532_ok]
  decide +kernel
def t223969 : CertTree := (.conflictDup 3 5 7 10)
theorem t223969_ok : checkTreeNode 11 72 15 [2,1,7,14,5,11,12,6,9,4] [] [] t223969 = true := by
  decide +kernel
def t223968 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223968_ok : checkTreeNode 11 72 15 [2,1,7,0,5,11,12,6,9,4] [14] [] t223968 = true := by
  decide +kernel
def t223967 : CertTree := (.conflictDup 2 4 7 9)
theorem t223967_ok : checkTreeNode 11 72 15 [2,1,7,14,5,11,6,12,9,4] [] [] t223967 = true := by
  decide +kernel
def t223966 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223966_ok : checkTreeNode 11 72 15 [2,1,7,0,5,11,6,12,9,4] [14] [] t223966 = true := by
  decide +kernel
def t215565 : CertTree := (.advance 8 10 t223971)
theorem t215565_ok : checkTreeNode 11 72 14 [2,1,8,0,5,12,7,6,10,4] [] [] t215565 = true := by
  dsimp only [t215565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223971_ok]
  decide +kernel
def t215564 : CertTree := (.conflictDup 5 7 7 10)
theorem t215564_ok : checkTreeNode 11 72 14 [2,1,8,0,5,7,13,6,10,4] [] [] t215564 = true := by
  decide +kernel
def t215563 : CertTree := (.advance 8 10 t223970)
theorem t215563_ok : checkTreeNode 11 72 14 [2,1,8,13,5,7,0,6,10,4] [] [] t215563 = true := by
  dsimp only [t215563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223970_ok]
  decide +kernel
def t215562 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t215562_ok : checkTreeNode 11 72 14 [2,1,8,0,5,7,0,6,10,4] [13] [] t215562 = true := by
  decide +kernel
def t215561 : CertTree := (.conflictDup 5 7 8 10)
theorem t215561_ok : checkTreeNode 11 72 14 [2,1,8,0,5,7,10,6,13,4] [] [] t215561 = true := by
  decide +kernel
def t215560 : CertTree := (.conflictDup 1 4 4 7)
theorem t215560_ok : checkTreeNode 11 72 14 [2,1,8,13,5,7,10,6,0,4] [] [] t215560 = true := by
  decide +kernel
def t215559 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215559_ok : checkTreeNode 11 72 14 [2,1,8,0,5,7,10,6,0,4] [13] [] t215559 = true := by
  decide +kernel
def t215558 : CertTree := (.branch false t223968 [(3,t223969)])
theorem t215558_ok : checkTreeNode 11 72 14 [2,1,7,0,5,11,12,6,9,4] [] [] t215558 = true := by
  dsimp only [t215558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223968_ok,t223969_ok]
  decide +kernel
def t215557 : CertTree := (.conflictDup 3 5 7 9)
theorem t215557_ok : checkTreeNode 11 72 14 [2,1,7,13,5,9,11,6,12,4] [] [] t215557 = true := by
  decide +kernel
def t215556 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t215556_ok : checkTreeNode 11 72 14 [2,1,7,0,5,9,11,6,12,4] [13] [] t215556 = true := by
  decide +kernel
def t215555 : CertTree := (.conflictDup 5 7 7 10)
theorem t215555_ok : checkTreeNode 11 72 14 [2,1,9,0,5,13,6,8,7,4] [] [] t215555 = true := by
  decide +kernel
def t215554 : CertTree := (.conflictDup 0 4 6 10)
theorem t215554_ok : checkTreeNode 11 72 14 [2,1,9,13,5,0,6,8,7,4] [] [] t215554 = true := by
  decide +kernel
def t215553 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t215553_ok : checkTreeNode 11 72 14 [2,1,9,0,5,0,6,8,7,4] [13] [] t215553 = true := by
  decide +kernel
def t215552 : CertTree := (.branch false t223966 [(3,t223967)])
theorem t215552_ok : checkTreeNode 11 72 14 [2,1,7,0,5,11,6,12,9,4] [] [] t215552 = true := by
  dsimp only [t215552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223966_ok,t223967_ok]
  decide +kernel
def t215551 : CertTree := (.conflictDup 3 6 7 10)
theorem t215551_ok : checkTreeNode 11 72 14 [2,1,7,13,5,9,6,11,12,4] [] [] t215551 = true := by
  decide +kernel
def t215550 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t215550_ok : checkTreeNode 11 72 14 [2,1,7,0,5,9,6,11,12,4] [13] [] t215550 = true := by
  decide +kernel
def t198494 : CertTree := (.advance 6 8 t215565)
theorem t198494_ok : checkTreeNode 11 72 13 [2,1,8,0,5,12,7,6,10,4] [] [] t198494 = true := by
  dsimp only [t198494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215565_ok]
  decide +kernel
def t198493 : CertTree := (.conflictDup 2 4 7 10)
theorem t198493_ok : checkTreeNode 11 72 13 [2,1,8,12,5,0,7,6,10,4] [] [] t198493 = true := by
  decide +kernel
def t198492 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198492_ok : checkTreeNode 11 72 13 [2,1,8,0,5,0,7,6,10,4] [12] [] t198492 = true := by
  decide +kernel
def t198491 : CertTree := (.conflictDup 4 7 7 10)
theorem t198491_ok : checkTreeNode 11 72 13 [2,1,8,0,5,10,7,6,12,4] [] [] t198491 = true := by
  decide +kernel
def t198490 : CertTree := (.conflictDup 0 4 5 8)
theorem t198490_ok : checkTreeNode 11 72 13 [2,1,8,12,5,10,7,6,0,4] [] [] t198490 = true := by
  decide +kernel
def t198489 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198489_ok : checkTreeNode 11 72 13 [2,1,8,0,5,10,7,6,0,4] [12] [] t198489 = true := by
  decide +kernel
def t198488 : CertTree := (.branch false t215562 [(3,t215563),(6,t215564)])
theorem t198488_ok : checkTreeNode 11 72 13 [2,1,8,0,5,7,0,6,10,4] [] [] t198488 = true := by
  dsimp only [t198488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215562_ok,t215563_ok,t215564_ok]
  decide +kernel
def t198487 : CertTree := (.branch false t215559 [(3,t215560),(8,t215561)])
theorem t198487_ok : checkTreeNode 11 72 13 [2,1,8,0,5,7,10,6,0,4] [] [] t198487 = true := by
  dsimp only [t198487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215559_ok,t215560_ok,t215561_ok]
  decide +kernel
def t198486 : CertTree := (.conflictDup 4 6 6 8)
theorem t198486_ok : checkTreeNode 11 72 13 [2,1,7,0,5,12,11,6,9,4] [] [] t198486 = true := by
  decide +kernel
def t198485 : CertTree := (.conflictDup 2 4 7 10)
theorem t198485_ok : checkTreeNode 11 72 13 [2,1,7,12,5,0,11,6,9,4] [] [] t198485 = true := by
  decide +kernel
def t198484 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198484_ok : checkTreeNode 11 72 13 [2,1,7,0,5,0,11,6,9,4] [12] [] t198484 = true := by
  decide +kernel
def t198483 : CertTree := (.advance 8 10 t215558)
theorem t198483_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,12,6,9,4] [] [] t198483 = true := by
  dsimp only [t198483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215558_ok]
  decide +kernel
def t198482 : CertTree := (.conflictDup 2 4 7 10)
theorem t198482_ok : checkTreeNode 11 72 13 [2,1,7,12,5,11,0,6,9,4] [] [] t198482 = true := by
  decide +kernel
def t198481 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t198481_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,0,6,9,4] [12] [] t198481 = true := by
  decide +kernel
def t198480 : CertTree := (.conflictDup 4 6 8 10)
theorem t198480_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,9,6,12,4] [] [] t198480 = true := by
  decide +kernel
def t198479 : CertTree := (.conflictDup 1 4 5 7)
theorem t198479_ok : checkTreeNode 11 72 13 [2,1,7,12,5,11,9,6,0,4] [] [] t198479 = true := by
  decide +kernel
def t198478 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198478_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,9,6,0,4] [12] [] t198478 = true := by
  decide +kernel
def t198477 : CertTree := (.conflictDup 3 5 8 10)
theorem t198477_ok : checkTreeNode 11 72 13 [2,1,7,11,5,0,9,6,12,4] [] [] t198477 = true := by
  decide +kernel
def t198476 : CertTree := (.conflictDup 0 4 5 7)
theorem t198476_ok : checkTreeNode 11 72 13 [2,1,7,11,5,12,9,6,0,4] [] [] t198476 = true := by
  decide +kernel
def t198475 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t198475_ok : checkTreeNode 11 72 13 [2,1,7,11,5,0,9,6,0,4] [12] [] t198475 = true := by
  decide +kernel
def t198474 : CertTree := (.conflictDup 5 7 7 10)
theorem t198474_ok : checkTreeNode 11 72 13 [2,1,7,0,5,9,12,6,11,4] [] [] t198474 = true := by
  decide +kernel
def t198473 : CertTree := (.conflictDup 3 5 7 9)
theorem t198473_ok : checkTreeNode 11 72 13 [2,1,7,12,5,9,0,6,11,4] [] [] t198473 = true := by
  decide +kernel
def t198472 : CertTree := (.dual 10 [(1,p 0x890730839468c41852082902)] [])
theorem t198472_ok : checkTreeNode 11 72 13 [2,1,7,0,5,9,0,6,11,4] [12] [] t198472 = true := by
  decide +kernel
def t198471 : CertTree := (.branch false t215556 [(3,t215557)])
theorem t198471_ok : checkTreeNode 11 72 13 [2,1,7,0,5,9,11,6,12,4] [] [] t198471 = true := by
  dsimp only [t198471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215556_ok,t215557_ok]
  decide +kernel
def t198470 : CertTree := (.conflictDup 3 5 6 8)
theorem t198470_ok : checkTreeNode 11 72 13 [2,1,7,12,5,9,11,6,0,4] [] [] t198470 = true := by
  decide +kernel
def t198469 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198469_ok : checkTreeNode 11 72 13 [2,1,7,0,5,9,11,6,0,4] [12] [] t198469 = true := by
  decide +kernel
def t198468 : CertTree := (.branch false t215553 [(3,t215554),(5,t215555)])
theorem t198468_ok : checkTreeNode 11 72 13 [2,1,9,0,5,0,6,8,7,4] [] [] t198468 = true := by
  dsimp only [t198468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215553_ok,t215554_ok,t215555_ok]
  decide +kernel
def t198467 : CertTree := (.conflictDup 1 4 7 10)
theorem t198467_ok : checkTreeNode 11 72 13 [2,1,12,8,5,9,6,10,7,4] [] [] t198467 = true := by
  decide +kernel
def t198466 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198466_ok : checkTreeNode 11 72 13 [2,1,0,8,5,9,6,10,7,4] [12] [] t198466 = true := by
  decide +kernel
def t198465 : CertTree := (.conflictDup 4 6 7 9)
theorem t198465_ok : checkTreeNode 11 72 13 [2,1,8,0,5,12,6,7,10,4] [] [] t198465 = true := by
  decide +kernel
def t198464 : CertTree := (.conflictDup 1 4 7 10)
theorem t198464_ok : checkTreeNode 11 72 13 [2,1,8,12,5,0,6,7,10,4] [] [] t198464 = true := by
  decide +kernel
def t198463 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198463_ok : checkTreeNode 11 72 13 [2,1,8,0,5,0,6,7,10,4] [12] [] t198463 = true := by
  decide +kernel
def t198462 : CertTree := (.conflictDup 5 7 8 10)
theorem t198462_ok : checkTreeNode 11 72 13 [2,1,8,0,5,10,6,7,12,4] [] [] t198462 = true := by
  decide +kernel
def t198461 : CertTree := (.conflictDup 0 4 5 8)
theorem t198461_ok : checkTreeNode 11 72 13 [2,1,8,12,5,10,6,7,0,4] [] [] t198461 = true := by
  decide +kernel
def t198460 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198460_ok : checkTreeNode 11 72 13 [2,1,8,0,5,10,6,7,0,4] [12] [] t198460 = true := by
  decide +kernel
def t198459 : CertTree := (.conflictDup 4 6 6 8)
theorem t198459_ok : checkTreeNode 11 72 13 [2,1,7,0,5,12,6,11,9,4] [] [] t198459 = true := by
  decide +kernel
def t198458 : CertTree := (.conflictDup 2 5 7 10)
theorem t198458_ok : checkTreeNode 11 72 13 [2,1,7,12,5,0,6,11,9,4] [] [] t198458 = true := by
  decide +kernel
def t198457 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198457_ok : checkTreeNode 11 72 13 [2,1,7,0,5,0,6,11,9,4] [12] [] t198457 = true := by
  decide +kernel
def t198456 : CertTree := (.advance 8 10 t215552)
theorem t198456_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,6,12,9,4] [] [] t198456 = true := by
  dsimp only [t198456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215552_ok]
  decide +kernel
def t198455 : CertTree := (.conflictDup 3 5 5 7)
theorem t198455_ok : checkTreeNode 11 72 13 [2,1,7,12,5,11,6,0,9,4] [] [] t198455 = true := by
  decide +kernel
def t198454 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t198454_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,6,0,9,4] [12] [] t198454 = true := by
  decide +kernel
def t198453 : CertTree := (.conflictDup 0 4 7 9)
theorem t198453_ok : checkTreeNode 11 72 13 [2,1,7,11,5,0,6,12,9,4] [] [] t198453 = true := by
  decide +kernel
def t198452 : CertTree := (.conflictDup 2 4 5 7)
theorem t198452_ok : checkTreeNode 11 72 13 [2,1,7,11,5,12,6,0,9,4] [] [] t198452 = true := by
  decide +kernel
def t198451 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t198451_ok : checkTreeNode 11 72 13 [2,1,7,11,5,0,6,0,9,4] [12] [] t198451 = true := by
  decide +kernel
def t198450 : CertTree := (.conflictDup 4 6 8 10)
theorem t198450_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,6,9,12,4] [] [] t198450 = true := by
  decide +kernel
def t198449 : CertTree := (.conflictDup 3 5 5 7)
theorem t198449_ok : checkTreeNode 11 72 13 [2,1,7,12,5,11,6,9,0,4] [] [] t198449 = true := by
  decide +kernel
def t198448 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198448_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,6,9,0,4] [12] [] t198448 = true := by
  decide +kernel
def t198447 : CertTree := (.conflictDup 3 5 8 10)
theorem t198447_ok : checkTreeNode 11 72 13 [2,1,7,11,5,0,6,9,12,4] [] [] t198447 = true := by
  decide +kernel
def t198446 : CertTree := (.conflictDup 2 4 5 7)
theorem t198446_ok : checkTreeNode 11 72 13 [2,1,7,11,5,12,6,9,0,4] [] [] t198446 = true := by
  decide +kernel
def t198445 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t198445_ok : checkTreeNode 11 72 13 [2,1,7,11,5,0,6,9,0,4] [12] [] t198445 = true := by
  decide +kernel
def t198444 : CertTree := (.branch false t215550 [(3,t215551)])
theorem t198444_ok : checkTreeNode 11 72 13 [2,1,7,0,5,9,6,11,12,4] [] [] t198444 = true := by
  dsimp only [t198444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215550_ok,t215551_ok]
  decide +kernel
def t198443 : CertTree := (.conflictDup 3 5 6 8)
theorem t198443_ok : checkTreeNode 11 72 13 [2,1,7,12,5,9,6,11,0,4] [] [] t198443 = true := by
  decide +kernel
def t198442 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198442_ok : checkTreeNode 11 72 13 [2,1,7,0,5,9,6,11,0,4] [12] [] t198442 = true := by
  decide +kernel
def t170943 : CertTree := (.branch false t198492 [(3,t198493),(5,t198494)])
theorem t170943_ok : checkTreeNode 11 72 12 [2,1,8,0,5,0,7,6,10,4] [] [] t170943 = true := by
  dsimp only [t170943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198492_ok,t198493_ok,t198494_ok]
  decide +kernel
def t170942 : CertTree := (.branch false t198489 [(3,t198490),(8,t198491)])
theorem t170942_ok : checkTreeNode 11 72 12 [2,1,8,0,5,10,7,6,0,4] [] [] t170942 = true := by
  dsimp only [t170942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198489_ok,t198490_ok,t198491_ok]
  decide +kernel
def t170941 : CertTree := (.advance 4 6 t198488)
theorem t170941_ok : checkTreeNode 11 72 12 [2,1,8,0,5,7,0,6,10,4] [] [] t170941 = true := by
  dsimp only [t170941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198488_ok]
  decide +kernel
def t170940 : CertTree := (.advance 4 6 t198487)
theorem t170940_ok : checkTreeNode 11 72 12 [2,1,8,0,5,7,10,6,0,4] [] [] t170940 = true := by
  dsimp only [t170940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198487_ok]
  decide +kernel
def t170939 : CertTree := (.branch false t198484 [(3,t198485),(5,t198486)])
theorem t170939_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,11,6,9,4] [] [] t170939 = true := by
  dsimp only [t170939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198484_ok,t198485_ok,t198486_ok]
  decide +kernel
def t170938 : CertTree := (.branch false t198481 [(3,t198482),(6,t198483)])
theorem t170938_ok : checkTreeNode 11 72 12 [2,1,7,0,5,11,0,6,9,4] [] [] t170938 = true := by
  dsimp only [t170938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198481_ok,t198482_ok,t198483_ok]
  decide +kernel
def t170937 : CertTree := (.conflictDup 1 4 7 10)
theorem t170937_ok : checkTreeNode 11 72 12 [2,1,7,11,5,0,0,6,9,4] [] [] t170937 = true := by
  decide +kernel
def t170936 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t170936_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,0,6,9,4] [11] [] t170936 = true := by
  decide +kernel
def t170935 : CertTree := (.conflictDup 6 8 8 10)
theorem t170935_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,9,6,11,4] [] [] t170935 = true := by
  decide +kernel
def t170934 : CertTree := (.branch false t198478 [(3,t198479),(8,t198480)])
theorem t170934_ok : checkTreeNode 11 72 12 [2,1,7,0,5,11,9,6,0,4] [] [] t170934 = true := by
  dsimp only [t170934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198478_ok,t198479_ok,t198480_ok]
  decide +kernel
def t170933 : CertTree := (.branch false t198475 [(5,t198476),(8,t198477)])
theorem t170933_ok : checkTreeNode 11 72 12 [2,1,7,11,5,0,9,6,0,4] [] [] t170933 = true := by
  dsimp only [t170933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198475_ok,t198476_ok,t198477_ok]
  decide +kernel
def t170932 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t170932_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,9,6,0,4] [11] [] t170932 = true := by
  decide +kernel
def t170931 : CertTree := (.branch false t198472 [(3,t198473),(6,t198474)])
theorem t170931_ok : checkTreeNode 11 72 12 [2,1,7,0,5,9,0,6,11,4] [] [] t170931 = true := by
  dsimp only [t170931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198472_ok,t198473_ok,t198474_ok]
  decide +kernel
def t170930 : CertTree := (.branch false t198469 [(3,t198470),(8,t198471)])
theorem t170930_ok : checkTreeNode 11 72 12 [2,1,7,0,5,9,11,6,0,4] [] [] t170930 = true := by
  dsimp only [t170930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198469_ok,t198470_ok,t198471_ok]
  decide +kernel
def t170929 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t170929_ok : checkTreeNode 11 72 12 [2,1,7,11,5,9,0,6,0,4] [] [] t170929 = true := by
  decide +kernel
def t170928 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t170928_ok : checkTreeNode 11 72 12 [2,1,7,0,5,9,0,6,0,4] [11] [] t170928 = true := by
  decide +kernel
def t170927 : CertTree := (.advance 0 3 t198468)
theorem t170927_ok : checkTreeNode 11 72 12 [2,1,9,0,5,0,6,8,7,4] [] [] t170927 = true := by
  dsimp only [t170927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198468_ok]
  decide +kernel
def t170926 : CertTree := (.branch false t198466 [(2,t198467)])
theorem t170926_ok : checkTreeNode 11 72 12 [2,1,0,8,5,9,6,10,7,4] [] [] t170926 = true := by
  dsimp only [t170926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198466_ok,t198467_ok]
  decide +kernel
def t170925 : CertTree := (.branch false t198463 [(3,t198464),(5,t198465)])
theorem t170925_ok : checkTreeNode 11 72 12 [2,1,8,0,5,0,6,7,10,4] [] [] t170925 = true := by
  dsimp only [t170925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198463_ok,t198464_ok,t198465_ok]
  decide +kernel
def t170924 : CertTree := (.branch false t198460 [(3,t198461),(8,t198462)])
theorem t170924_ok : checkTreeNode 11 72 12 [2,1,8,0,5,10,6,7,0,4] [] [] t170924 = true := by
  dsimp only [t170924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198460_ok,t198461_ok,t198462_ok]
  decide +kernel
def t170923 : CertTree := (.branch false t198457 [(3,t198458),(5,t198459)])
theorem t170923_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,6,11,9,4] [] [] t170923 = true := by
  dsimp only [t170923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198457_ok,t198458_ok,t198459_ok]
  decide +kernel
def t170922 : CertTree := (.branch false t198454 [(3,t198455),(7,t198456)])
theorem t170922_ok : checkTreeNode 11 72 12 [2,1,7,0,5,11,6,0,9,4] [] [] t170922 = true := by
  dsimp only [t170922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198454_ok,t198455_ok,t198456_ok]
  decide +kernel
def t170921 : CertTree := (.branch false t198451 [(5,t198452),(7,t198453)])
theorem t170921_ok : checkTreeNode 11 72 12 [2,1,7,11,5,0,6,0,9,4] [] [] t170921 = true := by
  dsimp only [t170921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198451_ok,t198452_ok,t198453_ok]
  decide +kernel
def t170920 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t170920_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,6,0,9,4] [11] [] t170920 = true := by
  decide +kernel
def t170919 : CertTree := (.conflictDup 6 8 8 10)
theorem t170919_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,6,9,11,4] [] [] t170919 = true := by
  decide +kernel
def t170918 : CertTree := (.branch false t198448 [(3,t198449),(8,t198450)])
theorem t170918_ok : checkTreeNode 11 72 12 [2,1,7,0,5,11,6,9,0,4] [] [] t170918 = true := by
  dsimp only [t170918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198448_ok,t198449_ok,t198450_ok]
  decide +kernel
def t170917 : CertTree := (.branch false t198445 [(5,t198446),(8,t198447)])
theorem t170917_ok : checkTreeNode 11 72 12 [2,1,7,11,5,0,6,9,0,4] [] [] t170917 = true := by
  dsimp only [t170917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198445_ok,t198446_ok,t198447_ok]
  decide +kernel
def t170916 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t170916_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,6,9,0,4] [11] [] t170916 = true := by
  decide +kernel
def t170915 : CertTree := (.conflictDup 5 7 8 10)
theorem t170915_ok : checkTreeNode 11 72 12 [2,1,7,0,5,9,6,0,11,4] [] [] t170915 = true := by
  decide +kernel
def t170914 : CertTree := (.branch false t198442 [(3,t198443),(8,t198444)])
theorem t170914_ok : checkTreeNode 11 72 12 [2,1,7,0,5,9,6,11,0,4] [] [] t170914 = true := by
  dsimp only [t170914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198442_ok,t198443_ok,t198444_ok]
  decide +kernel
def t170913 : CertTree := (.dual 8 [(1,p 0xaaa420e),(1,p 0xaa2420e),(2,p 0x264210)] [])
theorem t170913_ok : checkTreeNode 11 72 12 [2,1,7,11,5,9,6,0,0,4] [] [] t170913 = true := by
  decide +kernel
def t170912 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t170912_ok : checkTreeNode 11 72 12 [2,1,7,0,5,9,6,0,0,4] [11] [] t170912 = true := by
  decide +kernel
def t135130 : CertTree := (.advance 0 3 t170943)
theorem t135130_ok : checkTreeNode 11 72 11 [2,1,8,0,5,0,7,6,10,4] [] [] t135130 = true := by
  dsimp only [t135130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170943_ok]
  decide +kernel
def t135129 : CertTree := (.advance 0 3 t170942)
theorem t135129_ok : checkTreeNode 11 72 11 [2,1,8,0,5,10,7,6,0,4] [] [] t135129 = true := by
  dsimp only [t135129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170942_ok]
  decide +kernel
def t135128 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t135128_ok : checkTreeNode 11 72 11 [2,1,8,10,5,0,7,6,0,4] [] [] t135128 = true := by
  decide +kernel
def t135127 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t135127_ok : checkTreeNode 11 72 11 [2,1,8,0,5,0,7,6,0,4] [10] [] t135127 = true := by
  decide +kernel
def t135126 : CertTree := (.conflictDup 3 6 7 10)
theorem t135126_ok : checkTreeNode 11 72 11 [2,1,0,8,5,7,9,6,10,4] [] [] t135126 = true := by
  decide +kernel
def t135125 : CertTree := (.conflictDup 0 4 4 7)
theorem t135125_ok : checkTreeNode 11 72 11 [2,1,10,8,5,7,9,6,0,4] [] [] t135125 = true := by
  decide +kernel
def t135124 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135124_ok : checkTreeNode 11 72 11 [2,1,0,8,5,7,9,6,0,4] [10] [] t135124 = true := by
  decide +kernel
def t135123 : CertTree := (.advance 0 3 t170941)
theorem t135123_ok : checkTreeNode 11 72 11 [2,1,8,0,5,7,0,6,10,4] [] [] t135123 = true := by
  dsimp only [t135123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170941_ok]
  decide +kernel
def t135122 : CertTree := (.advance 0 3 t170940)
theorem t135122_ok : checkTreeNode 11 72 11 [2,1,8,0,5,7,10,6,0,4] [] [] t135122 = true := by
  dsimp only [t135122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170940_ok]
  decide +kernel
def t135121 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t135121_ok : checkTreeNode 11 72 11 [2,1,8,10,5,7,0,6,0,4] [] [] t135121 = true := by
  decide +kernel
def t135120 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t135120_ok : checkTreeNode 11 72 11 [2,1,8,0,5,7,0,6,0,4] [10] [] t135120 = true := by
  decide +kernel
def t135119 : CertTree := (.conflictDup 4 6 7 9)
theorem t135119_ok : checkTreeNode 11 72 11 [2,1,0,7,5,10,8,6,9,4] [] [] t135119 = true := by
  decide +kernel
def t135118 : CertTree := (.conflictDup 0 3 8 10)
theorem t135118_ok : checkTreeNode 11 72 11 [2,1,10,7,5,0,8,6,9,4] [] [] t135118 = true := by
  decide +kernel
def t135117 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135117_ok : checkTreeNode 11 72 11 [2,1,0,7,5,0,8,6,9,4] [10] [] t135117 = true := by
  decide +kernel
def t135116 : CertTree := (.conflictDup 3 6 7 10)
theorem t135116_ok : checkTreeNode 11 72 11 [2,1,0,7,5,8,9,6,10,4] [] [] t135116 = true := by
  decide +kernel
def t135115 : CertTree := (.conflictDup 1 5 5 8)
theorem t135115_ok : checkTreeNode 11 72 11 [2,1,10,7,5,8,9,6,0,4] [] [] t135115 = true := by
  decide +kernel
def t135114 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135114_ok : checkTreeNode 11 72 11 [2,1,0,7,5,8,9,6,0,4] [10] [] t135114 = true := by
  decide +kernel
def t135113 : CertTree := (.branch false t170936 [(3,t170937),(5,t170938),(6,t170939)])
theorem t135113_ok : checkTreeNode 11 72 11 [2,1,7,0,5,0,0,6,9,4] [] [] t135113 = true := by
  dsimp only [t135113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170936_ok,t170937_ok,t170938_ok,t170939_ok]
  decide +kernel
def t135112 : CertTree := (.branch false t170932 [(3,t170933),(5,t170934),(8,t170935)])
theorem t135112_ok : checkTreeNode 11 72 11 [2,1,7,0,5,0,9,6,0,4] [] [] t135112 = true := by
  dsimp only [t135112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170932_ok,t170933_ok,t170934_ok,t170935_ok]
  decide +kernel
def t135111 : CertTree := (.branch false t170928 [(3,t170929),(6,t170930),(8,t170931)])
theorem t135111_ok : checkTreeNode 11 72 11 [2,1,7,0,5,9,0,6,0,4] [] [] t135111 = true := by
  dsimp only [t135111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170928_ok,t170929_ok,t170930_ok,t170931_ok]
  decide +kernel
def t135110 : CertTree := (.advance 8 10 t170927)
theorem t135110_ok : checkTreeNode 11 72 11 [2,1,9,0,5,0,6,8,7,4] [] [] t135110 = true := by
  dsimp only [t135110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170927_ok]
  decide +kernel
def t135109 : CertTree := (.conflictDup 3 5 6 8)
theorem t135109_ok : checkTreeNode 11 72 11 [2,1,0,10,5,8,6,9,7,4] [] [] t135109 = true := by
  decide +kernel
def t135108 : CertTree := (.conflictDup 1 3 8 10)
theorem t135108_ok : checkTreeNode 11 72 11 [2,1,10,0,5,8,6,9,7,4] [] [] t135108 = true := by
  decide +kernel
def t135107 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135107_ok : checkTreeNode 11 72 11 [2,1,0,0,5,8,6,9,7,4] [10] [] t135107 = true := by
  decide +kernel
def t135106 : CertTree := (.conflictDup 5 7 7 9)
theorem t135106_ok : checkTreeNode 11 72 11 [2,1,0,8,5,10,6,9,7,4] [] [] t135106 = true := by
  decide +kernel
def t135105 : CertTree := (.conflictDup 1 3 8 10)
theorem t135105_ok : checkTreeNode 11 72 11 [2,1,10,8,5,0,6,9,7,4] [] [] t135105 = true := by
  decide +kernel
def t135104 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t135104_ok : checkTreeNode 11 72 11 [2,1,0,8,5,0,6,9,7,4] [10] [] t135104 = true := by
  decide +kernel
def t135103 : CertTree := (.advance 8 10 t170926)
theorem t135103_ok : checkTreeNode 11 72 11 [2,1,0,8,5,9,6,10,7,4] [] [] t135103 = true := by
  dsimp only [t135103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170926_ok]
  decide +kernel
def t135102 : CertTree := (.conflictDup 1 3 8 10)
theorem t135102_ok : checkTreeNode 11 72 11 [2,1,10,8,5,9,6,0,7,4] [] [] t135102 = true := by
  decide +kernel
def t135101 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t135101_ok : checkTreeNode 11 72 11 [2,1,0,8,5,9,6,0,7,4] [10] [] t135101 = true := by
  decide +kernel
def t135100 : CertTree := (.conflictDup 4 6 7 9)
theorem t135100_ok : checkTreeNode 11 72 11 [2,1,0,9,5,10,6,7,8,4] [] [] t135100 = true := by
  decide +kernel
def t135099 : CertTree := (.conflictDup 2 4 7 10)
theorem t135099_ok : checkTreeNode 11 72 11 [2,1,10,9,5,0,6,7,8,4] [] [] t135099 = true := by
  decide +kernel
def t135098 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135098_ok : checkTreeNode 11 72 11 [2,1,0,9,5,0,6,7,8,4] [10] [] t135098 = true := by
  decide +kernel
def t135097 : CertTree := (.advance 0 3 t170925)
theorem t135097_ok : checkTreeNode 11 72 11 [2,1,8,0,5,0,6,7,10,4] [] [] t135097 = true := by
  dsimp only [t135097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170925_ok]
  decide +kernel
def t135096 : CertTree := (.advance 0 3 t170924)
theorem t135096_ok : checkTreeNode 11 72 11 [2,1,8,0,5,10,6,7,0,4] [] [] t135096 = true := by
  dsimp only [t135096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170924_ok]
  decide +kernel
def t135095 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t135095_ok : checkTreeNode 11 72 11 [2,1,8,10,5,0,6,7,0,4] [] [] t135095 = true := by
  decide +kernel
def t135094 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t135094_ok : checkTreeNode 11 72 11 [2,1,8,0,5,0,6,7,0,4] [10] [] t135094 = true := by
  decide +kernel
def t135093 : CertTree := (.conflictDup 4 7 7 10)
theorem t135093_ok : checkTreeNode 11 72 11 [2,1,0,7,5,10,6,8,9,4] [] [] t135093 = true := by
  decide +kernel
def t135092 : CertTree := (.conflictDup 0 3 8 10)
theorem t135092_ok : checkTreeNode 11 72 11 [2,1,10,7,5,0,6,8,9,4] [] [] t135092 = true := by
  decide +kernel
def t135091 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135091_ok : checkTreeNode 11 72 11 [2,1,0,7,5,0,6,8,9,4] [10] [] t135091 = true := by
  decide +kernel
def t135090 : CertTree := (.conflictDup 5 7 8 10)
theorem t135090_ok : checkTreeNode 11 72 11 [2,1,0,7,5,8,6,9,10,4] [] [] t135090 = true := by
  decide +kernel
def t135089 : CertTree := (.conflictDup 1 5 5 8)
theorem t135089_ok : checkTreeNode 11 72 11 [2,1,10,7,5,8,6,9,0,4] [] [] t135089 = true := by
  decide +kernel
def t135088 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135088_ok : checkTreeNode 11 72 11 [2,1,0,7,5,8,6,9,0,4] [10] [] t135088 = true := by
  decide +kernel
def t135087 : CertTree := (.branch false t170920 [(3,t170921),(5,t170922),(7,t170923)])
theorem t135087_ok : checkTreeNode 11 72 11 [2,1,7,0,5,0,6,0,9,4] [] [] t135087 = true := by
  dsimp only [t135087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170920_ok,t170921_ok,t170922_ok,t170923_ok]
  decide +kernel
def t135086 : CertTree := (.branch false t170916 [(3,t170917),(5,t170918),(8,t170919)])
theorem t135086_ok : checkTreeNode 11 72 11 [2,1,7,0,5,0,6,9,0,4] [] [] t135086 = true := by
  dsimp only [t135086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170916_ok,t170917_ok,t170918_ok,t170919_ok]
  decide +kernel
def t135085 : CertTree := (.branch false t170912 [(3,t170913),(7,t170914),(8,t170915)])
theorem t135085_ok : checkTreeNode 11 72 11 [2,1,7,0,5,9,6,0,0,4] [] [] t135085 = true := by
  dsimp only [t135085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170912_ok,t170913_ok,t170914_ok,t170915_ok]
  decide +kernel
def t96157 : CertTree := (.conflictDup 5 7 7 10)
theorem t96157_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,8,6,7,4] [] [] t96157 = true := by
  decide +kernel
def t96156 : CertTree := (.conflictDup 3 5 6 8)
theorem t96156_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,8,6,7,4] [] [] t96156 = true := by
  decide +kernel
def t96155 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t96155_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,8,6,7,4] [] [] t96155 = true := by
  decide +kernel
def t96154 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96154_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,8,6,7,4] [9] [] t96154 = true := by
  decide +kernel
def t96153 : CertTree := (.conflictDup 4 6 7 9)
theorem t96153_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,7,6,8,4] [] [] t96153 = true := by
  decide +kernel
def t96152 : CertTree := (.conflictDup 3 5 7 9)
theorem t96152_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,7,6,8,4] [] [] t96152 = true := by
  decide +kernel
def t96151 : CertTree := (.conflictDup 0 3 8 10)
theorem t96151_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,7,6,8,4] [] [] t96151 = true := by
  decide +kernel
def t96150 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96150_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,7,6,8,4] [9] [] t96150 = true := by
  decide +kernel
def t96149 : CertTree := (.branch false t135127 [(3,t135128),(5,t135129),(8,t135130)])
theorem t96149_ok : checkTreeNode 11 72 10 [2,1,8,0,5,0,7,6,0,4] [] [] t96149 = true := by
  dsimp only [t96149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135127_ok,t135128_ok,t135129_ok,t135130_ok]
  decide +kernel
def t96148 : CertTree := (.conflictDup 5 7 7 9)
theorem t96148_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,8,6,9,4] [] [] t96148 = true := by
  decide +kernel
def t96147 : CertTree := (.conflictDup 3 5 6 8)
theorem t96147_ok : checkTreeNode 11 72 10 [2,1,0,9,5,7,8,6,0,4] [] [] t96147 = true := by
  decide +kernel
def t96146 : CertTree := (.conflictDup 0 3 4 6)
theorem t96146_ok : checkTreeNode 11 72 10 [2,1,9,0,5,7,8,6,0,4] [] [] t96146 = true := by
  decide +kernel
def t96145 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96145_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,8,6,0,4] [9] [] t96145 = true := by
  decide +kernel
def t96144 : CertTree := (.conflictDup 3 5 8 10)
theorem t96144_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,0,6,9,4] [] [] t96144 = true := by
  decide +kernel
def t96143 : CertTree := (.branch false t135124 [(2,t135125),(8,t135126)])
theorem t96143_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,9,6,0,4] [] [] t96143 = true := by
  dsimp only [t96143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135124_ok,t135125_ok,t135126_ok]
  decide +kernel
def t96142 : CertTree := (.conflictDup 0 3 4 6)
theorem t96142_ok : checkTreeNode 11 72 10 [2,1,9,8,5,7,0,6,0,4] [] [] t96142 = true := by
  decide +kernel
def t96141 : CertTree := (.dual 5001 [(242,p 0x54a4a0a94730a39441c834618830c2),(484,p 0x1529282239cc24318818c2),(161,p 0xa94940739c18c6)] [])
theorem t96141_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,0,6,0,4] [9] [] t96141 = true := by
  decide +kernel
def t96140 : CertTree := (.branch false t135120 [(3,t135121),(6,t135122),(8,t135123)])
theorem t96140_ok : checkTreeNode 11 72 10 [2,1,8,0,5,7,0,6,0,4] [] [] t96140 = true := by
  dsimp only [t96140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135120_ok,t135121_ok,t135122_ok,t135123_ok]
  decide +kernel
def t96139 : CertTree := (.branch false t135117 [(2,t135118),(5,t135119)])
theorem t96139_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,8,6,9,4] [] [] t96139 = true := by
  dsimp only [t96139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135117_ok,t135118_ok,t135119_ok]
  decide +kernel
def t96138 : CertTree := (.conflictDup 4 6 6 8)
theorem t96138_ok : checkTreeNode 11 72 10 [2,1,0,7,5,9,8,6,0,4] [] [] t96138 = true := by
  decide +kernel
def t96137 : CertTree := (.conflictDup 0 3 3 5)
theorem t96137_ok : checkTreeNode 11 72 10 [2,1,9,7,5,0,8,6,0,4] [] [] t96137 = true := by
  decide +kernel
def t96136 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96136_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,8,6,0,4] [9] [] t96136 = true := by
  decide +kernel
def t96135 : CertTree := (.conflictDup 4 6 8 10)
theorem t96135_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,0,6,9,4] [] [] t96135 = true := by
  decide +kernel
def t96134 : CertTree := (.branch false t135114 [(2,t135115),(8,t135116)])
theorem t96134_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,9,6,0,4] [] [] t96134 = true := by
  dsimp only [t96134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135114_ok,t135115_ok,t135116_ok]
  decide +kernel
def t96133 : CertTree := (.conflictDup 0 3 3 5)
theorem t96133_ok : checkTreeNode 11 72 10 [2,1,9,7,5,8,0,6,0,4] [] [] t96133 = true := by
  decide +kernel
def t96132 : CertTree := (.dual 5001 [(242,p 0x54a4a0a94730a39441c834618830c2),(484,p 0x1529282239cc24318818c2),(161,p 0xa94940739c18c6)] [])
theorem t96132_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,0,6,0,4] [9] [] t96132 = true := by
  decide +kernel
def t96131 : CertTree := (.advance 0 3 t135113)
theorem t96131_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,0,6,9,4] [] [] t96131 = true := by
  dsimp only [t96131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135113_ok]
  decide +kernel
def t96130 : CertTree := (.advance 0 3 t135112)
theorem t96130_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,9,6,0,4] [] [] t96130 = true := by
  dsimp only [t96130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135112_ok]
  decide +kernel
def t96129 : CertTree := (.advance 0 3 t135111)
theorem t96129_ok : checkTreeNode 11 72 10 [2,1,7,0,5,9,0,6,0,4] [] [] t96129 = true := by
  dsimp only [t96129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135111_ok]
  decide +kernel
def t96128 : CertTree := (.dual 10000 [(147,p 0x54a4a0aa2418a1cc40c61863083182),(1029,p 0xa9494154473143188),(736,p 0xa9494113463143188)] [])
theorem t96128_ok : checkTreeNode 11 72 10 [2,1,7,9,5,0,0,6,0,4] [] [] t96128 = true := by
  decide +kernel
def t96127 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t96127_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,0,6,0,4] [9] [] t96127 = true := by
  decide +kernel
def t96126 : CertTree := (.conflictDup 5 7 7 9)
theorem t96126_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,6,8,7,4] [] [] t96126 = true := by
  decide +kernel
def t96125 : CertTree := (.conflictDup 3 5 6 8)
theorem t96125_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,6,8,7,4] [] [] t96125 = true := by
  decide +kernel
def t96124 : CertTree := (.advance 1 3 t135110)
theorem t96124_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,6,8,7,4] [] [] t96124 = true := by
  dsimp only [t96124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135110_ok]
  decide +kernel
def t96123 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96123_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,6,8,7,4] [9] [] t96123 = true := by
  decide +kernel
def t96122 : CertTree := (.branch false t135107 [(2,t135108),(3,t135109)])
theorem t96122_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,6,9,7,4] [] [] t96122 = true := by
  dsimp only [t96122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135107_ok,t135108_ok,t135109_ok]
  decide +kernel
def t96121 : CertTree := (.conflictDup 3 5 5 7)
theorem t96121_ok : checkTreeNode 11 72 10 [2,1,0,9,5,8,6,0,7,4] [] [] t96121 = true := by
  decide +kernel
def t96120 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t96120_ok : checkTreeNode 11 72 10 [2,1,9,0,5,8,6,0,7,4] [] [] t96120 = true := by
  decide +kernel
def t96119 : CertTree := (.dual 10001 [(667,p 0x15290710830d1c318818c2),(2666,p 0x890838b1c318818c2),(2667,p 0x2108)] [])
theorem t96119_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,6,0,7,4] [9] [] t96119 = true := by
  decide +kernel
def t96118 : CertTree := (.branch false t135104 [(2,t135105),(5,t135106)])
theorem t96118_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,6,9,7,4] [] [] t96118 = true := by
  dsimp only [t96118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135104_ok,t135105_ok,t135106_ok]
  decide +kernel
def t96117 : CertTree := (.branch false t135101 [(2,t135102),(7,t135103)])
theorem t96117_ok : checkTreeNode 11 72 10 [2,1,0,8,5,9,6,0,7,4] [] [] t96117 = true := by
  dsimp only [t96117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135101_ok,t135102_ok,t135103_ok]
  decide +kernel
def t96116 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t96116_ok : checkTreeNode 11 72 10 [2,1,9,8,5,0,6,0,7,4] [] [] t96116 = true := by
  decide +kernel
def t96115 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t96115_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,6,0,7,4] [9] [] t96115 = true := by
  decide +kernel
def t96114 : CertTree := (.conflictDup 5 7 7 9)
theorem t96114_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,6,7,8,4] [] [] t96114 = true := by
  decide +kernel
def t96113 : CertTree := (.branch false t135098 [(2,t135099),(5,t135100)])
theorem t96113_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,6,7,8,4] [] [] t96113 = true := by
  dsimp only [t96113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135098_ok,t135099_ok,t135100_ok]
  decide +kernel
def t96112 : CertTree := (.conflictDup 0 3 8 10)
theorem t96112_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,6,7,8,4] [] [] t96112 = true := by
  decide +kernel
def t96111 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96111_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,6,7,8,4] [9] [] t96111 = true := by
  decide +kernel
def t96110 : CertTree := (.branch false t135094 [(3,t135095),(5,t135096),(8,t135097)])
theorem t96110_ok : checkTreeNode 11 72 10 [2,1,8,0,5,0,6,7,0,4] [] [] t96110 = true := by
  dsimp only [t96110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135094_ok,t135095_ok,t135096_ok,t135097_ok]
  decide +kernel
def t96109 : CertTree := (.conflictDup 5 7 8 10)
theorem t96109_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,6,8,9,4] [] [] t96109 = true := by
  decide +kernel
def t96108 : CertTree := (.conflictDup 3 5 6 8)
theorem t96108_ok : checkTreeNode 11 72 10 [2,1,0,9,5,7,6,8,0,4] [] [] t96108 = true := by
  decide +kernel
def t96107 : CertTree := (.conflictDup 0 3 4 6)
theorem t96107_ok : checkTreeNode 11 72 10 [2,1,9,0,5,7,6,8,0,4] [] [] t96107 = true := by
  decide +kernel
def t96106 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96106_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,6,8,0,4] [9] [] t96106 = true := by
  decide +kernel
def t96105 : CertTree := (.branch false t135091 [(2,t135092),(5,t135093)])
theorem t96105_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,6,8,9,4] [] [] t96105 = true := by
  dsimp only [t96105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135091_ok,t135092_ok,t135093_ok]
  decide +kernel
def t96104 : CertTree := (.conflictDup 4 6 6 8)
theorem t96104_ok : checkTreeNode 11 72 10 [2,1,0,7,5,9,6,8,0,4] [] [] t96104 = true := by
  decide +kernel
def t96103 : CertTree := (.conflictDup 0 3 3 5)
theorem t96103_ok : checkTreeNode 11 72 10 [2,1,9,7,5,0,6,8,0,4] [] [] t96103 = true := by
  decide +kernel
def t96102 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96102_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,6,8,0,4] [9] [] t96102 = true := by
  decide +kernel
def t96101 : CertTree := (.conflictDup 4 6 8 10)
theorem t96101_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,6,0,9,4] [] [] t96101 = true := by
  decide +kernel
def t96100 : CertTree := (.branch false t135088 [(2,t135089),(8,t135090)])
theorem t96100_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,6,9,0,4] [] [] t96100 = true := by
  dsimp only [t96100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135088_ok,t135089_ok,t135090_ok]
  decide +kernel
def t96099 : CertTree := (.conflictDup 0 4 4 7)
theorem t96099_ok : checkTreeNode 11 72 10 [2,1,9,7,5,8,6,0,0,4] [] [] t96099 = true := by
  decide +kernel
def t96098 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96098_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,6,0,0,4] [9] [] t96098 = true := by
  decide +kernel
def t96097 : CertTree := (.advance 0 3 t135087)
theorem t96097_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,6,0,9,4] [] [] t96097 = true := by
  dsimp only [t96097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135087_ok]
  decide +kernel
def t96096 : CertTree := (.advance 0 3 t135086)
theorem t96096_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,6,9,0,4] [] [] t96096 = true := by
  dsimp only [t96096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135086_ok]
  decide +kernel
def t96095 : CertTree := (.advance 0 3 t135085)
theorem t96095_ok : checkTreeNode 11 72 10 [2,1,7,0,5,9,6,0,0,4] [] [] t96095 = true := by
  dsimp only [t96095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135085_ok]
  decide +kernel
def t96094 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t96094_ok : checkTreeNode 11 72 10 [2,1,7,9,5,0,6,0,0,4] [] [] t96094 = true := by
  decide +kernel
def t96093 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t96093_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,6,0,0,4] [9] [] t96093 = true := by
  decide +kernel
def t58753 : CertTree := (.branch false t96154 [(2,t96155),(3,t96156),(5,t96157)])
theorem t58753_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,8,6,7,4] [] [] t58753 = true := by
  dsimp only [t58753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96154_ok,t96155_ok,t96156_ok,t96157_ok]
  decide +kernel
def t58752 : CertTree := (.conflictDup 4 6 7 9)
theorem t58752_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,0,6,7,4] [] [] t58752 = true := by
  decide +kernel
def t58751 : CertTree := (.conflictDup 3 5 7 9)
theorem t58751_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,0,6,7,4] [] [] t58751 = true := by
  decide +kernel
def t58750 : CertTree := (.conflictDup 0 3 8 10)
theorem t58750_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,0,6,7,4] [] [] t58750 = true := by
  decide +kernel
def t58749 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58749_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,0,6,7,4] [8] [] t58749 = true := by
  decide +kernel
def t58748 : CertTree := (.branch false t96150 [(2,t96151),(3,t96152),(5,t96153)])
theorem t58748_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,7,6,8,4] [] [] t58748 = true := by
  dsimp only [t58748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96150_ok,t96151_ok,t96152_ok,t96153_ok]
  decide +kernel
def t58747 : CertTree := (.conflictDup 4 6 6 8)
theorem t58747_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,7,6,0,4] [] [] t58747 = true := by
  decide +kernel
def t58746 : CertTree := (.conflictDup 3 5 6 8)
theorem t58746_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,7,6,0,4] [] [] t58746 = true := by
  decide +kernel
def t58745 : CertTree := (.advance 1 3 t96149)
theorem t58745_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,7,6,0,4] [] [] t58745 = true := by
  dsimp only [t58745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96149_ok]
  decide +kernel
def t58744 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t58744_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,7,6,0,4] [8] [] t58744 = true := by
  decide +kernel
def t58743 : CertTree := (.conflictDup 4 6 8 10)
theorem t58743_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,0,6,8,4] [] [] t58743 = true := by
  decide +kernel
def t58742 : CertTree := (.branch false t96145 [(2,t96146),(3,t96147),(8,t96148)])
theorem t58742_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,8,6,0,4] [] [] t58742 = true := by
  dsimp only [t58742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96145_ok,t96146_ok,t96147_ok,t96148_ok]
  decide +kernel
def t58741 : CertTree := (.branch false t96141 [(2,t96142),(6,t96143),(8,t96144)])
theorem t58741_ok : checkTreeNode 11 72 9 [2,1,0,8,5,7,0,6,0,4] [] [] t58741 = true := by
  dsimp only [t58741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96141_ok,t96142_ok,t96143_ok,t96144_ok]
  decide +kernel
def t58740 : CertTree := (.advance 1 3 t96140)
theorem t58740_ok : checkTreeNode 11 72 9 [2,1,8,0,5,7,0,6,0,4] [] [] t58740 = true := by
  dsimp only [t58740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96140_ok]
  decide +kernel
def t58739 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t58739_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,0,6,0,4] [8] [] t58739 = true := by
  decide +kernel
def t58738 : CertTree := (.conflictDup 3 5 8 10)
theorem t58738_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,0,6,8,4] [] [] t58738 = true := by
  decide +kernel
def t58737 : CertTree := (.branch false t96136 [(2,t96137),(5,t96138),(8,t96139)])
theorem t58737_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,8,6,0,4] [] [] t58737 = true := by
  dsimp only [t58737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96136_ok,t96137_ok,t96138_ok,t96139_ok]
  decide +kernel
def t58736 : CertTree := (.branch false t96132 [(2,t96133),(6,t96134),(8,t96135)])
theorem t58736_ok : checkTreeNode 11 72 9 [2,1,0,7,5,8,0,6,0,4] [] [] t58736 = true := by
  dsimp only [t58736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96132_ok,t96133_ok,t96134_ok,t96135_ok]
  decide +kernel
def t58735 : CertTree := (.dual 10000 [(1081,p 0xa9494154473143188),(270,p 0xa9494134463143188),(541,p 0x54a4a089a318a)] [])
theorem t58735_ok : checkTreeNode 11 72 9 [2,1,8,7,5,0,0,6,0,4] [] [] t58735 = true := by
  decide +kernel
def t58734 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t58734_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,0,6,0,4] [8] [] t58734 = true := by
  decide +kernel
def t58733 : CertTree := (.branch false t96127 [(3,t96128),(5,t96129),(6,t96130),(8,t96131)])
theorem t58733_ok : checkTreeNode 11 72 9 [2,1,7,0,5,0,0,6,0,4] [] [] t58733 = true := by
  dsimp only [t58733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96127_ok,t96128_ok,t96129_ok,t96130_ok,t96131_ok]
  decide +kernel
def t58732 : CertTree := (.branch false t96123 [(2,t96124),(3,t96125),(5,t96126)])
theorem t58732_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,6,8,7,4] [] [] t58732 = true := by
  dsimp only [t58732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96123_ok,t96124_ok,t96125_ok,t96126_ok]
  decide +kernel
def t58731 : CertTree := (.branch false t96119 [(2,t96120),(3,t96121),(7,t96122)])
theorem t58731_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,6,0,7,4] [] [] t58731 = true := by
  dsimp only [t58731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96119_ok,t96120_ok,t96121_ok,t96122_ok]
  decide +kernel
def t58730 : CertTree := (.branch false t96115 [(2,t96116),(5,t96117),(7,t96118)])
theorem t58730_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,6,0,7,4] [] [] t58730 = true := by
  dsimp only [t58730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96115_ok,t96116_ok,t96117_ok,t96118_ok]
  decide +kernel
def t58729 : CertTree := (.conflictDup 0 3 8 10)
theorem t58729_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,6,0,7,4] [] [] t58729 = true := by
  decide +kernel
def t58728 : CertTree := (.dual 50 [(3,p 0x54a41c990628f2c518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0x54841c78e628b1c318818c2),(1,p 0x842078c628b1c318818c2)] [])
theorem t58728_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,6,0,7,4] [8] [] t58728 = true := by
  decide +kernel
def t58727 : CertTree := (.branch false t96111 [(2,t96112),(3,t96113),(5,t96114)])
theorem t58727_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,6,7,8,4] [] [] t58727 = true := by
  dsimp only [t58727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96111_ok,t96112_ok,t96113_ok,t96114_ok]
  decide +kernel
def t58726 : CertTree := (.conflictDup 4 6 6 8)
theorem t58726_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,6,7,0,4] [] [] t58726 = true := by
  decide +kernel
def t58725 : CertTree := (.conflictDup 3 5 6 8)
theorem t58725_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,6,7,0,4] [] [] t58725 = true := by
  decide +kernel
def t58724 : CertTree := (.advance 1 3 t96110)
theorem t58724_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,6,7,0,4] [] [] t58724 = true := by
  dsimp only [t58724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96110_ok]
  decide +kernel
def t58723 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t58723_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,6,7,0,4] [8] [] t58723 = true := by
  decide +kernel
def t58722 : CertTree := (.conflictDup 4 6 8 10)
theorem t58722_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,6,0,8,4] [] [] t58722 = true := by
  decide +kernel
def t58721 : CertTree := (.branch false t96106 [(2,t96107),(3,t96108),(8,t96109)])
theorem t58721_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,6,8,0,4] [] [] t58721 = true := by
  dsimp only [t58721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96106_ok,t96107_ok,t96108_ok,t96109_ok]
  decide +kernel
def t58720 : CertTree := (.conflictDup 3 5 5 7)
theorem t58720_ok : checkTreeNode 11 72 9 [2,1,0,8,5,7,6,0,0,4] [] [] t58720 = true := by
  decide +kernel
def t58719 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t58719_ok : checkTreeNode 11 72 9 [2,1,8,0,5,7,6,0,0,4] [] [] t58719 = true := by
  decide +kernel
def t58718 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t58718_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,6,0,0,4] [8] [] t58718 = true := by
  decide +kernel
def t58717 : CertTree := (.conflictDup 3 5 8 10)
theorem t58717_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,6,0,8,4] [] [] t58717 = true := by
  decide +kernel
def t58716 : CertTree := (.branch false t96102 [(2,t96103),(5,t96104),(8,t96105)])
theorem t58716_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,6,8,0,4] [] [] t58716 = true := by
  dsimp only [t58716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96102_ok,t96103_ok,t96104_ok,t96105_ok]
  decide +kernel
def t58715 : CertTree := (.branch false t96098 [(2,t96099),(7,t96100),(8,t96101)])
theorem t58715_ok : checkTreeNode 11 72 9 [2,1,0,7,5,8,6,0,0,4] [] [] t58715 = true := by
  dsimp only [t58715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96098_ok,t96099_ok,t96100_ok,t96101_ok]
  decide +kernel
def t58714 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188),(833,p 0x4a52)] [])
theorem t58714_ok : checkTreeNode 11 72 9 [2,1,8,7,5,0,6,0,0,4] [] [] t58714 = true := by
  decide +kernel
def t58713 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t58713_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,6,0,0,4] [8] [] t58713 = true := by
  decide +kernel
def t58712 : CertTree := (.branch false t96093 [(3,t96094),(5,t96095),(7,t96096),(8,t96097)])
theorem t58712_ok : checkTreeNode 11 72 9 [2,1,7,0,5,0,6,0,0,4] [] [] t58712 = true := by
  dsimp only [t58712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96093_ok,t96094_ok,t96095_ok,t96096_ok,t96097_ok]
  decide +kernel
def t29969 : CertTree := (.branch false t58749 [(2,t58750),(3,t58751),(5,t58752),(6,t58753)])
theorem t29969_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,0,6,7,4] [] [] t29969 = true := by
  dsimp only [t29969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58749_ok,t58750_ok,t58751_ok,t58752_ok,t58753_ok]
  decide +kernel
def t29968 : CertTree := (.branch false t58744 [(2,t58745),(3,t58746),(5,t58747),(8,t58748)])
theorem t29968_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,7,6,0,4] [] [] t29968 = true := by
  dsimp only [t29968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58744_ok,t58745_ok,t58746_ok,t58747_ok,t58748_ok]
  decide +kernel
def t29967 : CertTree := (.branch false t58739 [(2,t58740),(3,t58741),(6,t58742),(8,t58743)])
theorem t29967_ok : checkTreeNode 11 72 8 [2,1,0,0,5,7,0,6,0,4] [] [] t29967 = true := by
  dsimp only [t29967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58739_ok,t58740_ok,t58741_ok,t58742_ok,t58743_ok]
  decide +kernel
def t29966 : CertTree := (.branch false t58734 [(2,t58735),(5,t58736),(6,t58737),(8,t58738)])
theorem t29966_ok : checkTreeNode 11 72 8 [2,1,0,7,5,0,0,6,0,4] [] [] t29966 = true := by
  dsimp only [t29966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58734_ok,t58735_ok,t58736_ok,t58737_ok,t58738_ok]
  decide +kernel
def t29965 : CertTree := (.advance 1 3 t58733)
theorem t29965_ok : checkTreeNode 11 72 8 [2,1,7,0,5,0,0,6,0,4] [] [] t29965 = true := by
  dsimp only [t29965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58733_ok]
  decide +kernel
def t29964 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t29964_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,0,6,0,4] [7] [] t29964 = true := by
  decide +kernel
def t29963 : CertTree := (.branch false t58728 [(2,t58729),(3,t58730),(5,t58731),(7,t58732)])
theorem t29963_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,6,0,7,4] [] [] t29963 = true := by
  dsimp only [t29963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58728_ok,t58729_ok,t58730_ok,t58731_ok,t58732_ok]
  decide +kernel
def t29962 : CertTree := (.branch false t58723 [(2,t58724),(3,t58725),(5,t58726),(8,t58727)])
theorem t29962_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,6,7,0,4] [] [] t29962 = true := by
  dsimp only [t29962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58723_ok,t58724_ok,t58725_ok,t58726_ok,t58727_ok]
  decide +kernel
def t29961 : CertTree := (.branch false t58718 [(2,t58719),(3,t58720),(7,t58721),(8,t58722)])
theorem t29961_ok : checkTreeNode 11 72 8 [2,1,0,0,5,7,6,0,0,4] [] [] t29961 = true := by
  dsimp only [t29961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58718_ok,t58719_ok,t58720_ok,t58721_ok,t58722_ok]
  decide +kernel
def t29960 : CertTree := (.branch false t58713 [(2,t58714),(5,t58715),(7,t58716),(8,t58717)])
theorem t29960_ok : checkTreeNode 11 72 8 [2,1,0,7,5,0,6,0,0,4] [] [] t29960 = true := by
  dsimp only [t29960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58713_ok,t58714_ok,t58715_ok,t58716_ok,t58717_ok]
  decide +kernel
def t29959 : CertTree := (.advance 1 3 t58712)
theorem t29959_ok : checkTreeNode 11 72 8 [2,1,7,0,5,0,6,0,0,4] [] [] t29959 = true := by
  dsimp only [t29959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58712_ok]
  decide +kernel
def t29958 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t29958_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,6,0,0,4] [7] [] t29958 = true := by
  decide +kernel
def t12352 : CertTree := (.branch false t29964 [(2,t29965),(3,t29966),(5,t29967),(6,t29968),(8,t29969)])
theorem t12352_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,0,6,0,4] [] [] t12352 = true := by
  dsimp only [t12352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29964_ok,t29965_ok,t29966_ok,t29967_ok,t29968_ok,t29969_ok]
  decide +kernel
def t12351 : CertTree := (.branch false t29958 [(2,t29959),(3,t29960),(5,t29961),(7,t29962),(8,t29963)])
theorem t12351_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,6,0,0,4] [] [] t12351 = true := by
  dsimp only [t12351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29958_ok,t29959_ok,t29960_ok,t29961_ok,t29962_ok,t29963_ok]
  decide +kernel
end Pure11L72
