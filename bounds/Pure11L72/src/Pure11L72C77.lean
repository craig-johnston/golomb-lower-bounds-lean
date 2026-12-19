import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226003 : CertTree := (.conflictDup 0 3 6 10)
theorem t226003_ok : checkTreeNode 11 72 16 [1,6,15,2,9,12,4,10,3,5] [] [] t226003 = true := by
  decide +kernel
def t226002 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226002_ok : checkTreeNode 11 72 16 [1,6,0,2,9,12,4,10,3,5] [15] [] t226002 = true := by
  decide +kernel
def t220653 : CertTree := (.branch false t226002 [(2,t226003)])
theorem t220653_ok : checkTreeNode 11 72 15 [1,6,0,2,9,12,4,10,3,5] [] [] t220653 = true := by
  dsimp only [t220653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226002_ok,t226003_ok]
  decide +kernel
def t208489 : CertTree := (.conflictDup 0 4 7 10)
theorem t208489_ok : checkTreeNode 11 72 14 [1,11,7,2,0,6,4,13,3,5] [] [] t208489 = true := by
  decide +kernel
def t208488 : CertTree := (.conflictDup 0 3 4 6)
theorem t208488_ok : checkTreeNode 11 72 14 [1,11,7,2,13,6,4,0,3,5] [] [] t208488 = true := by
  decide +kernel
def t208487 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208487_ok : checkTreeNode 11 72 14 [1,11,7,2,0,6,4,0,3,5] [13] [] t208487 = true := by
  decide +kernel
def t208486 : CertTree := (.advance 6 8 t220653)
theorem t208486_ok : checkTreeNode 11 72 14 [1,6,0,2,9,12,4,10,3,5] [] [] t208486 = true := by
  dsimp only [t208486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220653_ok]
  decide +kernel
def t208485 : CertTree := (.conflictDup 2 5 7 10)
theorem t208485_ok : checkTreeNode 11 72 14 [1,6,10,2,9,0,4,13,3,5] [] [] t208485 = true := by
  decide +kernel
def t208484 : CertTree := (.conflictDup 0 3 5 7)
theorem t208484_ok : checkTreeNode 11 72 14 [1,6,10,2,9,13,4,0,3,5] [] [] t208484 = true := by
  decide +kernel
def t208483 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t208483_ok : checkTreeNode 11 72 14 [1,6,10,2,9,0,4,0,3,5] [13] [] t208483 = true := by
  decide +kernel
def t208482 : CertTree := (.conflictDup 2 5 7 10)
theorem t208482_ok : checkTreeNode 11 72 14 [1,6,9,2,10,0,4,13,3,5] [] [] t208482 = true := by
  decide +kernel
def t208481 : CertTree := (.conflictDup 1 4 5 7)
theorem t208481_ok : checkTreeNode 11 72 14 [1,6,9,2,10,13,4,0,3,5] [] [] t208481 = true := by
  decide +kernel
def t208480 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t208480_ok : checkTreeNode 11 72 14 [1,6,9,2,10,0,4,0,3,5] [13] [] t208480 = true := by
  decide +kernel
def t208479 : CertTree := (.conflictDup 0 3 7 9)
theorem t208479_ok : checkTreeNode 11 72 14 [1,10,5,2,0,8,4,13,3,6] [] [] t208479 = true := by
  decide +kernel
def t208478 : CertTree := (.conflictDup 1 3 3 5)
theorem t208478_ok : checkTreeNode 11 72 14 [1,10,5,2,13,8,4,0,3,6] [] [] t208478 = true := by
  decide +kernel
def t208477 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208477_ok : checkTreeNode 11 72 14 [1,10,5,2,0,8,4,0,3,6] [13] [] t208477 = true := by
  decide +kernel
def t208476 : CertTree := (.conflictDup 3 7 7 10)
theorem t208476_ok : checkTreeNode 11 72 14 [1,5,0,2,9,8,4,13,3,7] [] [] t208476 = true := by
  decide +kernel
def t208475 : CertTree := (.conflictDup 0 4 4 7)
theorem t208475_ok : checkTreeNode 11 72 14 [1,5,13,2,9,8,4,0,3,7] [] [] t208475 = true := by
  decide +kernel
def t208474 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208474_ok : checkTreeNode 11 72 14 [1,5,0,2,9,8,4,0,3,7] [13] [] t208474 = true := by
  decide +kernel
def t185479 : CertTree := (.branch false t208487 [(4,t208488),(7,t208489)])
theorem t185479_ok : checkTreeNode 11 72 13 [1,11,7,2,0,6,4,0,3,5] [] [] t185479 = true := by
  dsimp only [t185479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208487_ok,t208488_ok,t208489_ok]
  decide +kernel
def t185478 : CertTree := (.advance 7 9 t208486)
theorem t185478_ok : checkTreeNode 11 72 13 [1,6,0,2,9,12,4,10,3,5] [] [] t185478 = true := by
  dsimp only [t185478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208486_ok]
  decide +kernel
def t185477 : CertTree := (.conflictDup 1 3 7 10)
theorem t185477_ok : checkTreeNode 11 72 13 [1,6,12,2,9,0,4,10,3,5] [] [] t185477 = true := by
  decide +kernel
def t185476 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185476_ok : checkTreeNode 11 72 13 [1,6,0,2,9,0,4,10,3,5] [12] [] t185476 = true := by
  decide +kernel
def t185475 : CertTree := (.conflictDup 4 6 6 9)
theorem t185475_ok : checkTreeNode 11 72 13 [1,6,0,2,9,10,4,12,3,5] [] [] t185475 = true := by
  decide +kernel
def t185474 : CertTree := (.conflictDup 2 4 5 7)
theorem t185474_ok : checkTreeNode 11 72 13 [1,6,12,2,9,10,4,0,3,5] [] [] t185474 = true := by
  decide +kernel
def t185473 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t185473_ok : checkTreeNode 11 72 13 [1,6,0,2,9,10,4,0,3,5] [12] [] t185473 = true := by
  decide +kernel
def t185472 : CertTree := (.branch false t208483 [(5,t208484),(7,t208485)])
theorem t185472_ok : checkTreeNode 11 72 13 [1,6,10,2,9,0,4,0,3,5] [] [] t185472 = true := by
  dsimp only [t185472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208483_ok,t208484_ok,t208485_ok]
  decide +kernel
def t185471 : CertTree := (.conflictDup 1 3 7 9)
theorem t185471_ok : checkTreeNode 11 72 13 [1,6,9,2,0,10,4,12,3,5] [] [] t185471 = true := by
  decide +kernel
def t185470 : CertTree := (.conflictDup 3 5 5 7)
theorem t185470_ok : checkTreeNode 11 72 13 [1,6,9,2,12,10,4,0,3,5] [] [] t185470 = true := by
  decide +kernel
def t185469 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t185469_ok : checkTreeNode 11 72 13 [1,6,9,2,0,10,4,0,3,5] [12] [] t185469 = true := by
  decide +kernel
def t185468 : CertTree := (.branch false t208480 [(5,t208481),(7,t208482)])
theorem t185468_ok : checkTreeNode 11 72 13 [1,6,9,2,10,0,4,0,3,5] [] [] t185468 = true := by
  dsimp only [t185468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208480_ok,t208481_ok,t208482_ok]
  decide +kernel
def t185467 : CertTree := (.branch false t208477 [(4,t208478),(7,t208479)])
theorem t185467_ok : checkTreeNode 11 72 13 [1,10,5,2,0,8,4,0,3,6] [] [] t185467 = true := by
  dsimp only [t185467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208477_ok,t208478_ok,t208479_ok]
  decide +kernel
def t185466 : CertTree := (.branch false t208474 [(2,t208475),(7,t208476)])
theorem t185466_ok : checkTreeNode 11 72 13 [1,5,0,2,9,8,4,0,3,7] [] [] t185466 = true := by
  dsimp only [t185466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208474_ok,t208475_ok,t208476_ok]
  decide +kernel
def t185465 : CertTree := (.conflictDup 3 6 7 10)
theorem t185465_ok : checkTreeNode 11 72 13 [1,5,0,2,7,12,4,10,3,8] [] [] t185465 = true := by
  decide +kernel
def t185464 : CertTree := (.conflictDup 2 5 7 10)
theorem t185464_ok : checkTreeNode 11 72 13 [1,5,12,2,7,0,4,10,3,8] [] [] t185464 = true := by
  decide +kernel
def t185463 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185463_ok : checkTreeNode 11 72 13 [1,5,0,2,7,0,4,10,3,8] [12] [] t185463 = true := by
  decide +kernel
def t185462 : CertTree := (.conflictDup 3 7 7 10)
theorem t185462_ok : checkTreeNode 11 72 13 [1,5,0,2,7,10,4,12,3,8] [] [] t185462 = true := by
  decide +kernel
def t185461 : CertTree := (.conflictDup 2 4 5 7)
theorem t185461_ok : checkTreeNode 11 72 13 [1,5,12,2,7,10,4,0,3,8] [] [] t185461 = true := by
  decide +kernel
def t185460 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185460_ok : checkTreeNode 11 72 13 [1,5,0,2,7,10,4,0,3,8] [12] [] t185460 = true := by
  decide +kernel
def t153716 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t153716_ok : checkTreeNode 11 72 12 [1,0,7,2,0,6,4,11,3,5] [] [] t153716 = true := by
  decide +kernel
def t153715 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t153715_ok : checkTreeNode 11 72 12 [1,0,7,2,11,6,4,0,3,5] [] [] t153715 = true := by
  decide +kernel
def t153714 : CertTree := (.advance 0 2 t185479)
theorem t153714_ok : checkTreeNode 11 72 12 [1,11,7,2,0,6,4,0,3,5] [] [] t153714 = true := by
  dsimp only [t153714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185479_ok]
  decide +kernel
def t153713 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153713_ok : checkTreeNode 11 72 12 [1,0,7,2,0,6,4,0,3,5] [11] [] t153713 = true := by
  decide +kernel
def t153712 : CertTree := (.conflictDup 4 6 6 10)
theorem t153712_ok : checkTreeNode 11 72 12 [1,6,0,2,11,10,4,9,3,5] [] [] t153712 = true := by
  decide +kernel
def t153711 : CertTree := (.conflictDup 1 3 7 10)
theorem t153711_ok : checkTreeNode 11 72 12 [1,6,11,2,0,10,4,9,3,5] [] [] t153711 = true := by
  decide +kernel
def t153710 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153710_ok : checkTreeNode 11 72 12 [1,6,0,2,0,10,4,9,3,5] [11] [] t153710 = true := by
  decide +kernel
def t153709 : CertTree := (.conflictDup 4 6 7 10)
theorem t153709_ok : checkTreeNode 11 72 12 [1,6,0,2,10,9,4,11,3,5] [] [] t153709 = true := by
  decide +kernel
def t153708 : CertTree := (.conflictDup 2 4 5 7)
theorem t153708_ok : checkTreeNode 11 72 12 [1,6,11,2,10,9,4,0,3,5] [] [] t153708 = true := by
  decide +kernel
def t153707 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t153707_ok : checkTreeNode 11 72 12 [1,6,0,2,10,9,4,0,3,5] [11] [] t153707 = true := by
  decide +kernel
def t153706 : CertTree := (.conflictDup 0 4 7 10)
theorem t153706_ok : checkTreeNode 11 72 12 [1,6,10,2,0,9,4,11,3,5] [] [] t153706 = true := by
  decide +kernel
def t153705 : CertTree := (.conflictDup 3 5 5 7)
theorem t153705_ok : checkTreeNode 11 72 12 [1,6,10,2,11,9,4,0,3,5] [] [] t153705 = true := by
  decide +kernel
def t153704 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t153704_ok : checkTreeNode 11 72 12 [1,6,10,2,0,9,4,0,3,5] [11] [] t153704 = true := by
  decide +kernel
def t153703 : CertTree := (.branch false t185476 [(2,t185477),(5,t185478)])
theorem t153703_ok : checkTreeNode 11 72 12 [1,6,0,2,9,0,4,10,3,5] [] [] t153703 = true := by
  dsimp only [t153703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185476_ok,t185477_ok,t185478_ok]
  decide +kernel
def t153702 : CertTree := (.branch false t185473 [(2,t185474),(7,t185475)])
theorem t153702_ok : checkTreeNode 11 72 12 [1,6,0,2,9,10,4,0,3,5] [] [] t153702 = true := by
  dsimp only [t153702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185473_ok,t185474_ok,t185475_ok]
  decide +kernel
def t153701 : CertTree := (.advance 2 4 t185472)
theorem t153701_ok : checkTreeNode 11 72 12 [1,6,10,2,9,0,4,0,3,5] [] [] t153701 = true := by
  dsimp only [t153701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185472_ok]
  decide +kernel
def t153700 : CertTree := (.branch false t185469 [(4,t185470),(7,t185471)])
theorem t153700_ok : checkTreeNode 11 72 12 [1,6,9,2,0,10,4,0,3,5] [] [] t153700 = true := by
  dsimp only [t153700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185469_ok,t185470_ok,t185471_ok]
  decide +kernel
def t153699 : CertTree := (.advance 3 5 t185468)
theorem t153699_ok : checkTreeNode 11 72 12 [1,6,9,2,10,0,4,0,3,5] [] [] t153699 = true := by
  dsimp only [t153699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185468_ok]
  decide +kernel
def t153698 : CertTree := (.advance 5 7 t185467)
theorem t153698_ok : checkTreeNode 11 72 12 [1,10,5,2,0,8,4,0,3,6] [] [] t153698 = true := by
  dsimp only [t153698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185467_ok]
  decide +kernel
def t153697 : CertTree := (.advance 5 7 t185466)
theorem t153697_ok : checkTreeNode 11 72 12 [1,5,0,2,9,8,4,0,3,7] [] [] t153697 = true := by
  dsimp only [t153697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185466_ok]
  decide +kernel
def t153696 : CertTree := (.branch false t185463 [(2,t185464),(5,t185465)])
theorem t153696_ok : checkTreeNode 11 72 12 [1,5,0,2,7,0,4,10,3,8] [] [] t153696 = true := by
  dsimp only [t153696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185463_ok,t185464_ok,t185465_ok]
  decide +kernel
def t153695 : CertTree := (.branch false t185460 [(2,t185461),(7,t185462)])
theorem t153695_ok : checkTreeNode 11 72 12 [1,5,0,2,7,10,4,0,3,8] [] [] t153695 = true := by
  dsimp only [t153695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185460_ok,t185461_ok,t185462_ok]
  decide +kernel
def t115955 : CertTree := (.branch false t153713 [(1,t153714),(4,t153715),(7,t153716)])
theorem t115955_ok : checkTreeNode 11 72 11 [1,0,7,2,0,6,4,0,3,5] [] [] t115955 = true := by
  dsimp only [t115955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153713_ok,t153714_ok,t153715_ok,t153716_ok]
  decide +kernel
def t115954 : CertTree := (.branch false t153710 [(2,t153711),(4,t153712)])
theorem t115954_ok : checkTreeNode 11 72 11 [1,6,0,2,0,10,4,9,3,5] [] [] t115954 = true := by
  dsimp only [t115954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153710_ok,t153711_ok,t153712_ok]
  decide +kernel
def t115953 : CertTree := (.conflictDup 3 5 7 9)
theorem t115953_ok : checkTreeNode 11 72 11 [1,6,0,2,10,0,4,9,3,5] [] [] t115953 = true := by
  decide +kernel
def t115952 : CertTree := (.conflictDup 0 3 7 10)
theorem t115952_ok : checkTreeNode 11 72 11 [1,6,10,2,0,0,4,9,3,5] [] [] t115952 = true := by
  decide +kernel
def t115951 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115951_ok : checkTreeNode 11 72 11 [1,6,0,2,0,0,4,9,3,5] [10] [] t115951 = true := by
  decide +kernel
def t115950 : CertTree := (.conflictDup 5 7 7 9)
theorem t115950_ok : checkTreeNode 11 72 11 [1,6,0,2,0,9,4,10,3,5] [] [] t115950 = true := by
  decide +kernel
def t115949 : CertTree := (.branch false t153707 [(2,t153708),(7,t153709)])
theorem t115949_ok : checkTreeNode 11 72 11 [1,6,0,2,10,9,4,0,3,5] [] [] t115949 = true := by
  dsimp only [t115949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153707_ok,t153708_ok,t153709_ok]
  decide +kernel
def t115948 : CertTree := (.branch false t153704 [(4,t153705),(7,t153706)])
theorem t115948_ok : checkTreeNode 11 72 11 [1,6,10,2,0,9,4,0,3,5] [] [] t115948 = true := by
  dsimp only [t115948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153704_ok,t153705_ok,t153706_ok]
  decide +kernel
def t115947 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t115947_ok : checkTreeNode 11 72 11 [1,6,0,2,0,9,4,0,3,5] [10] [] t115947 = true := by
  decide +kernel
def t115946 : CertTree := (.advance 3 5 t153703)
theorem t115946_ok : checkTreeNode 11 72 11 [1,6,0,2,9,0,4,10,3,5] [] [] t115946 = true := by
  dsimp only [t115946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153703_ok]
  decide +kernel
def t115945 : CertTree := (.advance 3 5 t153702)
theorem t115945_ok : checkTreeNode 11 72 11 [1,6,0,2,9,10,4,0,3,5] [] [] t115945 = true := by
  dsimp only [t115945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153702_ok]
  decide +kernel
def t115944 : CertTree := (.advance 3 5 t153701)
theorem t115944_ok : checkTreeNode 11 72 11 [1,6,10,2,9,0,4,0,3,5] [] [] t115944 = true := by
  dsimp only [t115944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153701_ok]
  decide +kernel
def t115943 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115943_ok : checkTreeNode 11 72 11 [1,6,0,2,9,0,4,0,3,5] [10] [] t115943 = true := by
  decide +kernel
def t115942 : CertTree := (.conflictDup 0 4 7 10)
theorem t115942_ok : checkTreeNode 11 72 11 [1,6,9,2,0,0,4,10,3,5] [] [] t115942 = true := by
  decide +kernel
def t115941 : CertTree := (.advance 2 4 t153700)
theorem t115941_ok : checkTreeNode 11 72 11 [1,6,9,2,0,10,4,0,3,5] [] [] t115941 = true := by
  dsimp only [t115941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153700_ok]
  decide +kernel
def t115940 : CertTree := (.advance 2 4 t153699)
theorem t115940_ok : checkTreeNode 11 72 11 [1,6,9,2,10,0,4,0,3,5] [] [] t115940 = true := by
  dsimp only [t115940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153699_ok]
  decide +kernel
def t115939 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t115939_ok : checkTreeNode 11 72 11 [1,6,9,2,0,0,4,0,3,5] [10] [] t115939 = true := by
  decide +kernel
def t115938 : CertTree := (.conflictDup 3 6 7 10)
theorem t115938_ok : checkTreeNode 11 72 11 [1,0,0,2,5,10,4,8,3,6] [] [] t115938 = true := by
  decide +kernel
def t115937 : CertTree := (.conflictDup 2 5 7 10)
theorem t115937_ok : checkTreeNode 11 72 11 [1,0,10,2,5,0,4,8,3,6] [] [] t115937 = true := by
  decide +kernel
def t115936 : CertTree := (.conflictDup 0 2 7 9)
theorem t115936_ok : checkTreeNode 11 72 11 [1,10,0,2,5,0,4,8,3,6] [] [] t115936 = true := by
  decide +kernel
def t115935 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t115935_ok : checkTreeNode 11 72 11 [1,0,0,2,5,0,4,8,3,6] [10] [] t115935 = true := by
  decide +kernel
def t115934 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t115934_ok : checkTreeNode 11 72 11 [1,0,5,2,0,8,4,10,3,6] [] [] t115934 = true := by
  decide +kernel
def t115933 : CertTree := (.conflictDup 3 5 5 7)
theorem t115933_ok : checkTreeNode 11 72 11 [1,0,5,2,10,8,4,0,3,6] [] [] t115933 = true := by
  decide +kernel
def t115932 : CertTree := (.advance 0 2 t153698)
theorem t115932_ok : checkTreeNode 11 72 11 [1,10,5,2,0,8,4,0,3,6] [] [] t115932 = true := by
  dsimp only [t115932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153698_ok]
  decide +kernel
def t115931 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t115931_ok : checkTreeNode 11 72 11 [1,0,5,2,0,8,4,0,3,6] [10] [] t115931 = true := by
  decide +kernel
def t115930 : CertTree := (.advance 3 5 t153697)
theorem t115930_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,4,0,3,7] [] [] t115930 = true := by
  dsimp only [t115930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153697_ok]
  decide +kernel
def t115929 : CertTree := (.advance 8 10 t153696)
theorem t115929_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,4,10,3,8] [] [] t115929 = true := by
  dsimp only [t115929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153696_ok]
  decide +kernel
def t115928 : CertTree := (.advance 8 10 t153695)
theorem t115928_ok : checkTreeNode 11 72 11 [1,5,0,2,7,10,4,0,3,8] [] [] t115928 = true := by
  dsimp only [t115928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153695_ok]
  decide +kernel
def t115927 : CertTree := (.dual 7 [(1,p 0x2a520e4473143188)] [])
theorem t115927_ok : checkTreeNode 11 72 11 [1,5,10,2,7,0,4,0,3,8] [] [] t115927 = true := by
  decide +kernel
def t115926 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t115926_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,4,0,3,8] [10] [] t115926 = true := by
  decide +kernel
def t77493 : CertTree := (.advance 5 7 t115955)
theorem t77493_ok : checkTreeNode 11 72 10 [1,0,7,2,0,6,4,0,3,5] [] [] t77493 = true := by
  dsimp only [t77493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115955_ok]
  decide +kernel
def t77492 : CertTree := (.branch false t115951 [(2,t115952),(4,t115953),(5,t115954)])
theorem t77492_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,4,9,3,5] [] [] t77492 = true := by
  dsimp only [t77492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115951_ok,t115952_ok,t115953_ok,t115954_ok]
  decide +kernel
def t77491 : CertTree := (.branch false t115947 [(2,t115948),(4,t115949),(7,t115950)])
theorem t77491_ok : checkTreeNode 11 72 10 [1,6,0,2,0,9,4,0,3,5] [] [] t77491 = true := by
  dsimp only [t77491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115947_ok,t115948_ok,t115949_ok,t115950_ok]
  decide +kernel
def t77490 : CertTree := (.branch false t115943 [(2,t115944),(5,t115945),(7,t115946)])
theorem t77490_ok : checkTreeNode 11 72 10 [1,6,0,2,9,0,4,0,3,5] [] [] t77490 = true := by
  dsimp only [t77490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115943_ok,t115944_ok,t115945_ok,t115946_ok]
  decide +kernel
def t77489 : CertTree := (.branch false t115939 [(4,t115940),(5,t115941),(7,t115942)])
theorem t77489_ok : checkTreeNode 11 72 10 [1,6,9,2,0,0,4,0,3,5] [] [] t77489 = true := by
  dsimp only [t77489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115939_ok,t115940_ok,t115941_ok,t115942_ok]
  decide +kernel
def t77488 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t77488_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,4,0,3,5] [9] [] t77488 = true := by
  decide +kernel
def t77487 : CertTree := (.branch false t115935 [(1,t115936),(2,t115937),(5,t115938)])
theorem t77487_ok : checkTreeNode 11 72 10 [1,0,0,2,5,0,4,8,3,6] [] [] t77487 = true := by
  dsimp only [t77487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115935_ok,t115936_ok,t115937_ok,t115938_ok]
  decide +kernel
def t77486 : CertTree := (.branch false t115931 [(1,t115932),(4,t115933),(7,t115934)])
theorem t77486_ok : checkTreeNode 11 72 10 [1,0,5,2,0,8,4,0,3,6] [] [] t77486 = true := by
  dsimp only [t77486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115931_ok,t115932_ok,t115933_ok,t115934_ok]
  decide +kernel
def t77485 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t77485_ok : checkTreeNode 11 72 10 [1,5,0,2,0,9,4,8,3,7] [] [] t77485 = true := by
  decide +kernel
def t77484 : CertTree := (.conflictDup 3 5 7 9)
theorem t77484_ok : checkTreeNode 11 72 10 [1,5,0,2,9,0,4,8,3,7] [] [] t77484 = true := by
  decide +kernel
def t77483 : CertTree := (.conflictDup 2 4 7 9)
theorem t77483_ok : checkTreeNode 11 72 10 [1,5,9,2,0,0,4,8,3,7] [] [] t77483 = true := by
  decide +kernel
def t77482 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77482_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,4,8,3,7] [9] [] t77482 = true := by
  decide +kernel
def t77481 : CertTree := (.conflictDup 5 7 7 9)
theorem t77481_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,4,9,3,7] [] [] t77481 = true := by
  decide +kernel
def t77480 : CertTree := (.advance 8 10 t115930)
theorem t77480_ok : checkTreeNode 11 72 10 [1,5,0,2,9,8,4,0,3,7] [] [] t77480 = true := by
  dsimp only [t77480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115930_ok]
  decide +kernel
def t77479 : CertTree := (.dual 2 [(1,p 0x2508162948)] [])
theorem t77479_ok : checkTreeNode 11 72 10 [1,5,9,2,0,8,4,0,3,7] [] [] t77479 = true := by
  decide +kernel
def t77478 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t77478_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,4,0,3,7] [9] [] t77478 = true := by
  decide +kernel
def t77477 : CertTree := (.branch false t115926 [(2,t115927),(5,t115928),(7,t115929)])
theorem t77477_ok : checkTreeNode 11 72 10 [1,5,0,2,7,0,4,0,3,8] [] [] t77477 = true := by
  dsimp only [t77477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115926_ok,t115927_ok,t115928_ok,t115929_ok]
  decide +kernel
def t44373 : CertTree := (.advance 2 4 t77493)
theorem t44373_ok : checkTreeNode 11 72 9 [1,0,7,2,0,6,4,0,3,5] [] [] t44373 = true := by
  dsimp only [t44373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77493_ok]
  decide +kernel
def t44372 : CertTree := (.branch false t77488 [(2,t77489),(4,t77490),(5,t77491),(7,t77492)])
theorem t44372_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,4,0,3,5] [] [] t44372 = true := by
  dsimp only [t44372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77488_ok,t77489_ok,t77490_ok,t77491_ok,t77492_ok]
  decide +kernel
def t44371 : CertTree := (.advance 8 10 t77487)
theorem t44371_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,4,8,3,6] [] [] t44371 = true := by
  dsimp only [t44371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77487_ok]
  decide +kernel
def t44370 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t44370_ok : checkTreeNode 11 72 9 [1,0,0,2,5,8,4,0,3,6] [] [] t44370 = true := by
  decide +kernel
def t44369 : CertTree := (.dual 10002 [(313,p 0x2a520e548314398818c3162882),(937,p 0x2a520e3c7314398818c3162882)] [])
theorem t44369_ok : checkTreeNode 11 72 9 [1,0,8,2,5,0,4,0,3,6] [] [] t44369 = true := by
  decide +kernel
def t44368 : CertTree := (.conflictDup 0 2 8 10)
theorem t44368_ok : checkTreeNode 11 72 9 [1,8,0,2,5,0,4,0,3,6] [] [] t44368 = true := by
  decide +kernel
def t44367 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t44367_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,4,0,3,6] [8] [] t44367 = true := by
  decide +kernel
def t44366 : CertTree := (.dual 6 [(1,p 0x89a314818a3122082)] [])
theorem t44366_ok : checkTreeNode 11 72 9 [1,0,5,2,0,0,4,8,3,6] [] [] t44366 = true := by
  decide +kernel
def t44365 : CertTree := (.advance 8 10 t77486)
theorem t44365_ok : checkTreeNode 11 72 9 [1,0,5,2,0,8,4,0,3,6] [] [] t44365 = true := by
  dsimp only [t44365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77486_ok]
  decide +kernel
def t44364 : CertTree := (.dual 10001 [(417,p 0x2a520e4c731439881cc3162882),(833,p 0x2a520e447314318818c3162882)] [])
theorem t44364_ok : checkTreeNode 11 72 9 [1,0,5,2,8,0,4,0,3,6] [] [] t44364 = true := by
  decide +kernel
def t44363 : CertTree := (.conflictDup 0 2 8 10)
theorem t44363_ok : checkTreeNode 11 72 9 [1,8,5,2,0,0,4,0,3,6] [] [] t44363 = true := by
  decide +kernel
def t44362 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t44362_ok : checkTreeNode 11 72 9 [1,0,5,2,0,0,4,0,3,6] [8] [] t44362 = true := by
  decide +kernel
def t44361 : CertTree := (.branch false t77482 [(2,t77483),(4,t77484),(5,t77485)])
theorem t44361_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,4,8,3,7] [] [] t44361 = true := by
  dsimp only [t44361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77482_ok,t77483_ok,t77484_ok,t77485_ok]
  decide +kernel
def t44360 : CertTree := (.branch false t77478 [(2,t77479),(4,t77480),(7,t77481)])
theorem t44360_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,4,0,3,7] [] [] t44360 = true := by
  dsimp only [t44360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77478_ok,t77479_ok,t77480_ok,t77481_ok]
  decide +kernel
def t44359 : CertTree := (.conflictDup 3 5 8 10)
theorem t44359_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,4,0,3,7] [] [] t44359 = true := by
  decide +kernel
def t44358 : CertTree := (.conflictDup 2 4 8 10)
theorem t44358_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,4,0,3,7] [] [] t44358 = true := by
  decide +kernel
def t44357 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44357_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,4,0,3,7] [8] [] t44357 = true := by
  decide +kernel
def t44356 : CertTree := (.conflictDup 6 8 8 10)
theorem t44356_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,4,7,3,8] [] [] t44356 = true := by
  decide +kernel
def t44355 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t44355_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,4,7,3,0] [] [] t44355 = true := by
  decide +kernel
def t44354 : CertTree := (.conflictDup 3 5 7 9)
theorem t44354_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,4,7,3,0] [] [] t44354 = true := by
  decide +kernel
def t44353 : CertTree := (.conflictDup 2 4 7 9)
theorem t44353_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,4,7,3,0] [] [] t44353 = true := by
  decide +kernel
def t44352 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t44352_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,4,7,3,0] [8] [] t44352 = true := by
  decide +kernel
def t44351 : CertTree := (.conflictDup 5 7 8 10)
theorem t44351_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,4,0,3,8] [] [] t44351 = true := by
  decide +kernel
def t44350 : CertTree := (.conflictDup 5 7 7 9)
theorem t44350_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,4,8,3,0] [] [] t44350 = true := by
  decide +kernel
def t44349 : CertTree := (.dual 13 [(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t44349_ok : checkTreeNode 11 72 9 [1,5,0,2,8,7,4,0,3,0] [] [] t44349 = true := by
  decide +kernel
def t44348 : CertTree := (.dual 3 [(1,p 0xa94a49321071a2948)] [])
theorem t44348_ok : checkTreeNode 11 72 9 [1,5,8,2,0,7,4,0,3,0] [] [] t44348 = true := by
  decide +kernel
def t44347 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t44347_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,4,0,3,0] [8] [] t44347 = true := by
  decide +kernel
def t44346 : CertTree := (.advance 3 5 t77477)
theorem t44346_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,4,0,3,8] [] [] t44346 = true := by
  dsimp only [t44346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77477_ok]
  decide +kernel
def t44345 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t44345_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,4,8,3,0] [] [] t44345 = true := by
  decide +kernel
def t44344 : CertTree := (.dual 13 [(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t44344_ok : checkTreeNode 11 72 9 [1,5,0,2,7,8,4,0,3,0] [] [] t44344 = true := by
  decide +kernel
def t44343 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t44343_ok : checkTreeNode 11 72 9 [1,5,8,2,7,0,4,0,3,0] [] [] t44343 = true := by
  decide +kernel
def t44342 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t44342_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,4,0,3,0] [8] [] t44342 = true := by
  decide +kernel
def t21748 : CertTree := (.conflictDup 5 7 7 9)
theorem t21748_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,4,7,3,5] [] [] t21748 = true := by
  decide +kernel
def t21747 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828a41079e3882),(1000,p 0xa1082)] [])
theorem t21747_ok : checkTreeNode 11 72 8 [1,0,0,2,7,6,4,0,3,5] [] [] t21747 = true := by
  decide +kernel
def t21746 : CertTree := (.advance 8 10 t44373)
theorem t21746_ok : checkTreeNode 11 72 8 [1,0,7,2,0,6,4,0,3,5] [] [] t21746 = true := by
  dsimp only [t21746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44373_ok]
  decide +kernel
def t21745 : CertTree := (.conflictDup 0 2 8 10)
theorem t21745_ok : checkTreeNode 11 72 8 [1,7,0,2,0,6,4,0,3,5] [] [] t21745 = true := by
  decide +kernel
def t21744 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t21744_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,4,0,3,5] [7] [] t21744 = true := by
  decide +kernel
def t21743 : CertTree := (.advance 8 10 t44372)
theorem t21743_ok : checkTreeNode 11 72 8 [1,6,0,2,0,0,4,0,3,5] [] [] t21743 = true := by
  dsimp only [t21743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44372_ok]
  decide +kernel
def t21742 : CertTree := (.branch false t44367 [(1,t44368),(2,t44369),(5,t44370),(7,t44371)])
theorem t21742_ok : checkTreeNode 11 72 8 [1,0,0,2,5,0,4,0,3,6] [] [] t21742 = true := by
  dsimp only [t21742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44367_ok,t44368_ok,t44369_ok,t44370_ok,t44371_ok]
  decide +kernel
def t21741 : CertTree := (.branch false t44362 [(1,t44363),(4,t44364),(5,t44365),(7,t44366)])
theorem t21741_ok : checkTreeNode 11 72 8 [1,0,5,2,0,0,4,0,3,6] [] [] t21741 = true := by
  dsimp only [t21741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44362_ok,t44363_ok,t44364_ok,t44365_ok,t44366_ok]
  decide +kernel
def t21740 : CertTree := (.branch false t44357 [(2,t44358),(4,t44359),(5,t44360),(7,t44361)])
theorem t21740_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,4,0,3,7] [] [] t21740 = true := by
  dsimp only [t21740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44357_ok,t44358_ok,t44359_ok,t44360_ok,t44361_ok]
  decide +kernel
def t21739 : CertTree := (.branch false t44352 [(2,t44353),(4,t44354),(5,t44355),(9,t44356)])
theorem t21739_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,4,7,3,0] [] [] t21739 = true := by
  dsimp only [t21739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44352_ok,t44353_ok,t44354_ok,t44355_ok,t44356_ok]
  decide +kernel
def t21738 : CertTree := (.branch false t44347 [(2,t44348),(4,t44349),(7,t44350),(9,t44351)])
theorem t21738_ok : checkTreeNode 11 72 8 [1,5,0,2,0,7,4,0,3,0] [] [] t21738 = true := by
  dsimp only [t21738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44347_ok,t44348_ok,t44349_ok,t44350_ok,t44351_ok]
  decide +kernel
def t21737 : CertTree := (.branch false t44342 [(2,t44343),(5,t44344),(7,t44345),(9,t44346)])
theorem t21737_ok : checkTreeNode 11 72 8 [1,5,0,2,7,0,4,0,3,0] [] [] t21737 = true := by
  dsimp only [t21737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44342_ok,t44343_ok,t44344_ok,t44345_ok,t44346_ok]
  decide +kernel
def t21736 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4cf1ca40e51852882942),(1153,p 0x54a524a9283913462902946),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t21736_ok : checkTreeNode 11 72 8 [1,5,7,2,0,0,4,0,3,0] [] [] t21736 = true := by
  decide +kernel
def t21735 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t21735_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,4,0,3,0] [7] [] t21735 = true := by
  decide +kernel
def t8198 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t8198_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,4,6,3,5] [] [] t8198 = true := by
  decide +kernel
def t8197 : CertTree := (.branch false t21744 [(1,t21745),(2,t21746),(4,t21747),(7,t21748)])
theorem t8197_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,4,0,3,5] [] [] t8197 = true := by
  dsimp only [t8197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21744_ok,t21745_ok,t21746_ok,t21747_ok,t21748_ok]
  decide +kernel
def t8196 : CertTree := (.conflictDup 3 5 8 10)
theorem t8196_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,4,0,3,5] [] [] t8196 = true := by
  decide +kernel
def t8195 : CertTree := (.conflictDup 2 4 8 10)
theorem t8195_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,4,0,3,5] [] [] t8195 = true := by
  decide +kernel
def t8194 : CertTree := (.advance 0 2 t21743)
theorem t8194_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,4,0,3,5] [] [] t8194 = true := by
  dsimp only [t8194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21743_ok]
  decide +kernel
def t8193 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t8193_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,4,0,3,5] [6] [] t8193 = true := by
  decide +kernel
def t8192 : CertTree := (.conflictDup 5 7 8 10)
theorem t8192_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,4,0,3,6] [] [] t8192 = true := by
  decide +kernel
def t8191 : CertTree := (.conflictDup 5 7 7 9)
theorem t8191_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,4,6,3,0] [] [] t8191 = true := by
  decide +kernel
def t8190 : CertTree := (.dual 9998 [(690,p 0x1529492a520e25061082884106962882),(344,p 0x54a524a9483884185962882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t8190_ok : checkTreeNode 11 72 7 [1,0,0,2,6,5,4,0,3,0] [] [] t8190 = true := by
  decide +kernel
def t8189 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t8189_ok : checkTreeNode 11 72 7 [1,0,6,2,0,5,4,0,3,0] [] [] t8189 = true := by
  decide +kernel
def t8188 : CertTree := (.dual 10003 [(1429,p 0x1529492a4a0e25061e39482c418820c2),(5714,p 0x5294)] [])
theorem t8188_ok : checkTreeNode 11 72 7 [1,6,0,2,0,5,4,0,3,0] [] [] t8188 = true := by
  decide +kernel
def t8187 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t8187_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,4,0,3,0] [6] [] t8187 = true := by
  decide +kernel
def t8186 : CertTree := (.advance 3 5 t21742)
theorem t8186_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,4,0,3,6] [] [] t8186 = true := by
  dsimp only [t8186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21742_ok]
  decide +kernel
def t8185 : CertTree := (.dual 10000 [(1111,p 0x15294914a40a51c99062873105962882),(5556,p 0x5294)] [])
theorem t8185_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,4,6,3,0] [] [] t8185 = true := by
  decide +kernel
def t8184 : CertTree := (.dual 9998 [(690,p 0x1529492a520e25061082884106962882),(344,p 0x54a524a9483884185962882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t8184_ok : checkTreeNode 11 72 7 [1,0,0,2,5,6,4,0,3,0] [] [] t8184 = true := by
  decide +kernel
def t8183 : CertTree := (.dual 9998 [(690,p 0x1529492a520e4c8314418818c3162882),(344,p 0xa94a495290722398a1cc4162882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t8183_ok : checkTreeNode 11 72 7 [1,0,6,2,5,0,4,0,3,0] [] [] t8183 = true := by
  decide +kernel
def t8182 : CertTree := (.conflictDup 0 2 3 5)
theorem t8182_ok : checkTreeNode 11 72 7 [1,6,0,2,5,0,4,0,3,0] [] [] t8182 = true := by
  decide +kernel
def t8181 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t8181_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,4,0,3,0] [6] [] t8181 = true := by
  decide +kernel
def t8180 : CertTree := (.advance 2 4 t21741)
theorem t8180_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,4,0,3,6] [] [] t8180 = true := by
  dsimp only [t8180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21741_ok]
  decide +kernel
def t8179 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394818a3162882),(2,p 0x15294914a40a51c89e314814a3122082),(2,p 0x54a52452903cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t8179_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,4,6,3,0] [] [] t8179 = true := by
  decide +kernel
def t8178 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t8178_ok : checkTreeNode 11 72 7 [1,0,5,2,0,6,4,0,3,0] [] [] t8178 = true := by
  decide +kernel
def t8177 : CertTree := (.dual 9998 [(690,p 0x1529492a520e4c8314418818c3162882),(344,p 0xa94a495290722398a1cc4162882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t8177_ok : checkTreeNode 11 72 7 [1,0,5,2,6,0,4,0,3,0] [] [] t8177 = true := by
  decide +kernel
def t8176 : CertTree := (.conflictDup 0 2 2 4)
theorem t8176_ok : checkTreeNode 11 72 7 [1,6,5,2,0,0,4,0,3,0] [] [] t8176 = true := by
  decide +kernel
def t8175 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t8175_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,4,0,3,0] [6] [] t8175 = true := by
  decide +kernel
def t8174 : CertTree := (.branch false t21735 [(2,t21736),(4,t21737),(5,t21738),(7,t21739),(9,t21740)])
theorem t8174_ok : checkTreeNode 11 72 7 [1,5,0,2,0,0,4,0,3,0] [] [] t8174 = true := by
  dsimp only [t8174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21735_ok,t21736_ok,t21737_ok,t21738_ok,t21739_ok,t21740_ok]
  decide +kernel
def t2411 : CertTree := (.branch false t8193 [(1,t8194),(2,t8195),(4,t8196),(5,t8197),(7,t8198)])
theorem t2411_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,4,0,3,5] [] [] t2411 = true := by
  dsimp only [t2411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8193_ok,t8194_ok,t8195_ok,t8196_ok,t8197_ok,t8198_ok]
  decide +kernel
def t2410 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t2410_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,4,5,3,0] [] [] t2410 = true := by
  decide +kernel
def t2409 : CertTree := (.branch false t8187 [(1,t8188),(2,t8189),(4,t8190),(7,t8191),(9,t8192)])
theorem t2409_ok : checkTreeNode 11 72 6 [1,0,0,2,0,5,4,0,3,0] [] [] t2409 = true := by
  dsimp only [t2409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8187_ok,t8188_ok,t8189_ok,t8190_ok,t8191_ok,t8192_ok]
  decide +kernel
def t2408 : CertTree := (.branch false t8181 [(1,t8182),(2,t8183),(5,t8184),(7,t8185),(9,t8186)])
theorem t2408_ok : checkTreeNode 11 72 6 [1,0,0,2,5,0,4,0,3,0] [] [] t2408 = true := by
  dsimp only [t2408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8181_ok,t8182_ok,t8183_ok,t8184_ok,t8185_ok,t8186_ok]
  decide +kernel
def t2407 : CertTree := (.branch false t8175 [(1,t8176),(4,t8177),(5,t8178),(7,t8179),(9,t8180)])
theorem t2407_ok : checkTreeNode 11 72 6 [1,0,5,2,0,0,4,0,3,0] [] [] t2407 = true := by
  dsimp only [t2407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8175_ok,t8176_ok,t8177_ok,t8178_ok,t8179_ok,t8180_ok]
  decide +kernel
def t2406 : CertTree := (.advance 0 2 t8174)
theorem t2406_ok : checkTreeNode 11 72 6 [1,5,0,2,0,0,4,0,3,0] [] [] t2406 = true := by
  dsimp only [t2406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8174_ok]
  decide +kernel
def t2405 : CertTree := (.dual 30 [(1,p 0x54a524a9483954472906962882),(2,p 0x54a524a9483913c62905922082),(2,p 0x15294914840f34529038e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t2405_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,4,0,3,0] [5] [] t2405 = true := by
  decide +kernel
def t494 : CertTree := (.branch false t2405 [(1,t2406),(2,t2407),(4,t2408),(5,t2409),(7,t2410),(9,t2411)])
theorem t494_ok : checkTreeNode 11 72 5 [1,0,0,2,0,0,4,0,3,0] [] [] t494 = true := by
  dsimp only [t494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2405_ok,t2406_ok,t2407_ok,t2408_ok,t2409_ok,t2410_ok,t2411_ok]
  decide +kernel
end Pure11L72
