import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t163229 : CertTree := (.conflictDup 3 6 8 11)
theorem t163229_ok : checkTreeNode 12 85 13 [1,6,0,10,8,3,0,2,12,4,5] [] [] t163229 = true := by
  decide +kernel
def t163228 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163228_ok : checkTreeNode 12 85 13 [1,6,0,10,8,3,12,2,0,4,5] [] [] t163228 = true := by
  decide +kernel
def t163227 : CertTree := (.conflictDup 1 3 3 5)
theorem t163227_ok : checkTreeNode 12 85 13 [1,6,12,10,8,3,0,2,0,4,5] [] [] t163227 = true := by
  decide +kernel
def t163226 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163226_ok : checkTreeNode 12 85 13 [1,6,0,10,8,3,0,2,0,4,5] [12] [] t163226 = true := by
  decide +kernel
def t163225 : CertTree := (.conflictDup 1 3 8 10)
theorem t163225_ok : checkTreeNode 12 85 13 [1,6,10,0,8,3,0,2,12,4,5] [] [] t163225 = true := by
  decide +kernel
def t163224 : CertTree := (.conflictDup 0 3 5 8)
theorem t163224_ok : checkTreeNode 12 85 13 [1,6,10,0,8,3,12,2,0,4,5] [] [] t163224 = true := by
  decide +kernel
def t163223 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t163223_ok : checkTreeNode 12 85 13 [1,6,10,12,8,3,0,2,0,4,5] [] [] t163223 = true := by
  decide +kernel
def t163222 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163222_ok : checkTreeNode 12 85 13 [1,6,10,0,8,3,0,2,0,4,5] [12] [] t163222 = true := by
  decide +kernel
def t125318 : CertTree := (.branch false t163226 [(2,t163227),(6,t163228),(8,t163229)])
theorem t125318_ok : checkTreeNode 12 85 12 [1,6,0,10,8,3,0,2,0,4,5] [] [] t125318 = true := by
  dsimp only [t125318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163226_ok,t163227_ok,t163228_ok,t163229_ok]
  decide +kernel
def t125317 : CertTree := (.branch false t163222 [(3,t163223),(6,t163224),(8,t163225)])
theorem t125317_ok : checkTreeNode 12 85 12 [1,6,10,0,8,3,0,2,0,4,5] [] [] t125317 = true := by
  dsimp only [t125317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163222_ok,t163223_ok,t163224_ok,t163225_ok]
  decide +kernel
def t125316 : CertTree := (.conflictDup 4 6 7 9)
theorem t125316_ok : checkTreeNode 12 85 12 [1,6,0,8,10,3,0,2,11,4,5] [] [] t125316 = true := by
  decide +kernel
def t125315 : CertTree := (.conflictDup 4 6 6 8)
theorem t125315_ok : checkTreeNode 12 85 12 [1,6,0,8,10,3,11,2,0,4,5] [] [] t125315 = true := by
  decide +kernel
def t125314 : CertTree := (.conflictDup 0 3 3 5)
theorem t125314_ok : checkTreeNode 12 85 12 [1,6,11,8,10,3,0,2,0,4,5] [] [] t125314 = true := by
  decide +kernel
def t125313 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125313_ok : checkTreeNode 12 85 12 [1,6,0,8,10,3,0,2,0,4,5] [11] [] t125313 = true := by
  decide +kernel
def t125312 : CertTree := (.conflictDup 0 3 7 10)
theorem t125312_ok : checkTreeNode 12 85 12 [1,6,10,8,0,3,0,2,11,4,5] [] [] t125312 = true := by
  decide +kernel
def t125311 : CertTree := (.conflictDup 1 3 5 8)
theorem t125311_ok : checkTreeNode 12 85 12 [1,6,10,8,0,3,11,2,0,4,5] [] [] t125311 = true := by
  decide +kernel
def t125310 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t125310_ok : checkTreeNode 12 85 12 [1,6,10,8,11,3,0,2,0,4,5] [] [] t125310 = true := by
  decide +kernel
def t125309 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125309_ok : checkTreeNode 12 85 12 [1,6,10,8,0,3,0,2,0,4,5] [11] [] t125309 = true := by
  decide +kernel
def t125308 : CertTree := (.conflictDup 0 3 8 10)
theorem t125308_ok : checkTreeNode 12 85 12 [1,6,8,0,10,3,0,2,11,4,5] [] [] t125308 = true := by
  decide +kernel
def t125307 : CertTree := (.conflictDup 4 6 6 8)
theorem t125307_ok : checkTreeNode 12 85 12 [1,6,8,0,10,3,11,2,0,4,5] [] [] t125307 = true := by
  decide +kernel
def t125306 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t125306_ok : checkTreeNode 12 85 12 [1,6,8,11,10,3,0,2,0,4,5] [] [] t125306 = true := by
  decide +kernel
def t125305 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125305_ok : checkTreeNode 12 85 12 [1,6,8,0,10,3,0,2,0,4,5] [11] [] t125305 = true := by
  decide +kernel
def t125304 : CertTree := (.conflictDup 0 3 8 10)
theorem t125304_ok : checkTreeNode 12 85 12 [1,6,8,10,0,3,0,2,11,4,5] [] [] t125304 = true := by
  decide +kernel
def t125303 : CertTree := (.conflictDup 1 3 5 7)
theorem t125303_ok : checkTreeNode 12 85 12 [1,6,8,10,0,3,11,2,0,4,5] [] [] t125303 = true := by
  decide +kernel
def t125302 : CertTree := (.conflictDup 1 3 4 6)
theorem t125302_ok : checkTreeNode 12 85 12 [1,6,8,10,11,3,0,2,0,4,5] [] [] t125302 = true := by
  decide +kernel
def t125301 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125301_ok : checkTreeNode 12 85 12 [1,6,8,10,0,3,0,2,0,4,5] [11] [] t125301 = true := by
  decide +kernel
def t88491 : CertTree := (.conflictDup 0 3 8 10)
theorem t88491_ok : checkTreeNode 12 85 11 [1,7,6,0,0,3,0,2,10,4,5] [] [] t88491 = true := by
  decide +kernel
def t88490 : CertTree := (.conflictDup 1 3 5 7)
theorem t88490_ok : checkTreeNode 12 85 11 [1,7,6,0,0,3,10,2,0,4,5] [] [] t88490 = true := by
  decide +kernel
def t88489 : CertTree := (.conflictDup 1 3 4 6)
theorem t88489_ok : checkTreeNode 12 85 11 [1,7,6,0,10,3,0,2,0,4,5] [] [] t88489 = true := by
  decide +kernel
def t88488 : CertTree := (.dual 10000 [(714,p 0x172d282241cc4462903146),(1429,p 0xa94941120e61a2948)] [])
theorem t88488_ok : checkTreeNode 12 85 11 [1,7,6,10,0,3,0,2,0,4,5] [] [] t88488 = true := by
  decide +kernel
def t88487 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88487_ok : checkTreeNode 12 85 11 [1,7,6,0,0,3,0,2,0,4,5] [10] [] t88487 = true := by
  decide +kernel
def t88486 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t88486_ok : checkTreeNode 12 85 11 [1,6,0,0,8,3,0,2,10,4,5] [] [] t88486 = true := by
  decide +kernel
def t88485 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t88485_ok : checkTreeNode 12 85 11 [1,6,0,0,8,3,10,2,0,4,5] [] [] t88485 = true := by
  decide +kernel
def t88484 : CertTree := (.advance 4 6 t125318)
theorem t88484_ok : checkTreeNode 12 85 11 [1,6,0,10,8,3,0,2,0,4,5] [] [] t88484 = true := by
  dsimp only [t88484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125318_ok]
  decide +kernel
def t88483 : CertTree := (.advance 4 6 t125317)
theorem t88483_ok : checkTreeNode 12 85 11 [1,6,10,0,8,3,0,2,0,4,5] [] [] t88483 = true := by
  dsimp only [t88483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125317_ok]
  decide +kernel
def t88482 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88482_ok : checkTreeNode 12 85 11 [1,6,0,0,8,3,0,2,0,4,5] [10] [] t88482 = true := by
  decide +kernel
def t88481 : CertTree := (.dual 8 [(1,p 0x1120e61a314824418820c2),(1,p 0x2241cc34629020c6)] [])
theorem t88481_ok : checkTreeNode 12 85 11 [1,6,0,8,0,3,0,2,10,4,5] [] [] t88481 = true := by
  decide +kernel
def t88480 : CertTree := (.dual 10002 [(500,p 0x5cb4a05a4e2d2622414834618830c2),(333,p 0x2e5a5025271e314824418820c2),(334,p 0x1729281a314824418820c2)] [])
theorem t88480_ok : checkTreeNode 12 85 11 [1,6,0,8,0,3,10,2,0,4,5] [] [] t88480 = true := by
  decide +kernel
def t88479 : CertTree := (.branch false t125313 [(2,t125314),(6,t125315),(8,t125316)])
theorem t88479_ok : checkTreeNode 12 85 11 [1,6,0,8,10,3,0,2,0,4,5] [] [] t88479 = true := by
  dsimp only [t88479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125313_ok,t125314_ok,t125315_ok,t125316_ok]
  decide +kernel
def t88478 : CertTree := (.branch false t125309 [(4,t125310),(6,t125311),(8,t125312)])
theorem t88478_ok : checkTreeNode 12 85 11 [1,6,10,8,0,3,0,2,0,4,5] [] [] t88478 = true := by
  dsimp only [t88478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125309_ok,t125310_ok,t125311_ok,t125312_ok]
  decide +kernel
def t88477 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88477_ok : checkTreeNode 12 85 11 [1,6,0,8,0,3,0,2,0,4,5] [10] [] t88477 = true := by
  decide +kernel
def t88476 : CertTree := (.conflictDup 1 3 8 10)
theorem t88476_ok : checkTreeNode 12 85 11 [1,6,8,0,0,3,0,2,10,4,5] [] [] t88476 = true := by
  decide +kernel
def t88475 : CertTree := (.conflictDup 0 3 5 8)
theorem t88475_ok : checkTreeNode 12 85 11 [1,6,8,0,0,3,10,2,0,4,5] [] [] t88475 = true := by
  decide +kernel
def t88474 : CertTree := (.branch false t125305 [(3,t125306),(6,t125307),(8,t125308)])
theorem t88474_ok : checkTreeNode 12 85 11 [1,6,8,0,10,3,0,2,0,4,5] [] [] t88474 = true := by
  dsimp only [t88474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125305_ok,t125306_ok,t125307_ok,t125308_ok]
  decide +kernel
def t88473 : CertTree := (.branch false t125301 [(4,t125302),(6,t125303),(8,t125304)])
theorem t88473_ok : checkTreeNode 12 85 11 [1,6,8,10,0,3,0,2,0,4,5] [] [] t88473 = true := by
  dsimp only [t88473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125301_ok,t125302_ok,t125303_ok,t125304_ok]
  decide +kernel
def t88472 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88472_ok : checkTreeNode 12 85 11 [1,6,8,0,0,3,0,2,0,4,5] [10] [] t88472 = true := by
  decide +kernel
def t52545 : CertTree := (.branch false t88487 [(3,t88488),(4,t88489),(6,t88490),(8,t88491)])
theorem t52545_ok : checkTreeNode 12 85 10 [1,7,6,0,0,3,0,2,0,4,5] [] [] t52545 = true := by
  dsimp only [t52545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88487_ok,t88488_ok,t88489_ok,t88490_ok,t88491_ok]
  decide +kernel
def t52544 : CertTree := (.branch false t88482 [(2,t88483),(3,t88484),(6,t88485),(8,t88486)])
theorem t52544_ok : checkTreeNode 12 85 10 [1,6,0,0,8,3,0,2,0,4,5] [] [] t52544 = true := by
  dsimp only [t52544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88482_ok,t88483_ok,t88484_ok,t88485_ok,t88486_ok]
  decide +kernel
def t52543 : CertTree := (.branch false t88477 [(2,t88478),(4,t88479),(6,t88480),(8,t88481)])
theorem t52543_ok : checkTreeNode 12 85 10 [1,6,0,8,0,3,0,2,0,4,5] [] [] t52543 = true := by
  dsimp only [t52543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88477_ok,t88478_ok,t88479_ok,t88480_ok,t88481_ok]
  decide +kernel
def t52542 : CertTree := (.branch false t88472 [(3,t88473),(4,t88474),(6,t88475),(8,t88476)])
theorem t52542_ok : checkTreeNode 12 85 10 [1,6,8,0,0,3,0,2,0,4,5] [] [] t52542 = true := by
  dsimp only [t52542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88472_ok,t88473_ok,t88474_ok,t88475_ok,t88476_ok]
  decide +kernel
def t27732 : CertTree := (.advance 9 11 t52545)
theorem t27732_ok : checkTreeNode 12 85 9 [1,7,6,0,0,3,0,2,0,4,5] [] [] t27732 = true := by
  dsimp only [t27732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52545_ok]
  decide +kernel
def t27731 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t27731_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,0,2,8,4,5] [] [] t27731 = true := by
  decide +kernel
def t27730 : CertTree := (.dual 9 [(1,p 0xb96940a49c4a4c44d2c418820c2),(2,p 0x59218c6)] [])
theorem t27730_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,8,2,0,4,5] [] [] t27730 = true := by
  decide +kernel
def t27729 : CertTree := (.advance 9 11 t52544)
theorem t27729_ok : checkTreeNode 12 85 9 [1,6,0,0,8,3,0,2,0,4,5] [] [] t27729 = true := by
  dsimp only [t27729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52544_ok]
  decide +kernel
def t27728 : CertTree := (.advance 9 11 t52543)
theorem t27728_ok : checkTreeNode 12 85 9 [1,6,0,8,0,3,0,2,0,4,5] [] [] t27728 = true := by
  dsimp only [t27728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52543_ok]
  decide +kernel
def t27727 : CertTree := (.advance 9 11 t52542)
theorem t27727_ok : checkTreeNode 12 85 9 [1,6,8,0,0,3,0,2,0,4,5] [] [] t27727 = true := by
  dsimp only [t27727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52542_ok]
  decide +kernel
def t27726 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t27726_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,0,2,0,4,5] [8] [] t27726 = true := by
  decide +kernel
def t13978 : CertTree := (.conflictDup 7 9 9 11)
theorem t13978_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,0,2,7,4,5] [] [] t13978 = true := by
  decide +kernel
def t13977 : CertTree := (.conflictDup 6 8 9 11)
theorem t13977_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,7,2,0,4,5] [] [] t13977 = true := by
  decide +kernel
def t13976 : CertTree := (.dual 10000 [(833,p 0xb96941524e610728d1883122082),(417,p 0xb96941120e610728d1883122082),(1250,p 0xa1082)] [])
theorem t13976_ok : checkTreeNode 12 85 8 [1,0,6,0,7,3,0,2,0,4,5] [] [] t13976 = true := by
  decide +kernel
def t13975 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(119,p 0xb96941324e61e314818a3122082),(953,p 0x5ca4a0890730d18a4122082)] [])
theorem t13975_ok : checkTreeNode 12 85 8 [1,0,6,7,0,3,0,2,0,4,5] [] [] t13975 = true := by
  decide +kernel
def t13974 : CertTree := (.advance 0 2 t27732)
theorem t13974_ok : checkTreeNode 12 85 8 [1,7,6,0,0,3,0,2,0,4,5] [] [] t13974 = true := by
  dsimp only [t13974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27732_ok]
  decide +kernel
def t13973 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13973_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,0,2,0,4,5] [7] [] t13973 = true := by
  decide +kernel
def t13972 : CertTree := (.branch false t27726 [(2,t27727),(3,t27728),(4,t27729),(6,t27730),(8,t27731)])
theorem t13972_ok : checkTreeNode 12 85 8 [1,6,0,0,0,3,0,2,0,4,5] [] [] t13972 = true := by
  dsimp only [t13972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27726_ok,t27727_ok,t27728_ok,t27729_ok,t27730_ok,t27731_ok]
  decide +kernel
def t6365 : CertTree := (.dual 48 [(2,p 0x5c939889e6962882),(1,p 0x4c839879a5922082),(2,p 0x44839879a4922082),(3,p 0x44739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t6365_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,2,6,4,5] [] [] t6365 = true := by
  decide +kernel
def t6364 : CertTree := (.conflictDup 5 7 9 11)
theorem t6364_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,6,2,0,4,5] [] [] t6364 = true := by
  decide +kernel
def t6363 : CertTree := (.conflictDup 4 6 9 11)
theorem t6363_ok : checkTreeNode 12 85 7 [1,0,0,0,6,3,0,2,0,4,5] [] [] t6363 = true := by
  decide +kernel
def t6362 : CertTree := (.dual 10005 [(182,p 0x172d282e59cc4c829079a3082),(182,p 0x172d282e59cc44829069a3082),(909,p 0x172d282241cc3c62904922082),(454,p 0xa1082)] [])
theorem t6362_ok : checkTreeNode 12 85 7 [1,0,0,6,0,3,0,2,0,4,5] [] [] t6362 = true := by
  decide +kernel
def t6361 : CertTree := (.branch false t13973 [(1,t13974),(3,t13975),(4,t13976),(6,t13977),(8,t13978)])
theorem t6361_ok : checkTreeNode 12 85 7 [1,0,6,0,0,3,0,2,0,4,5] [] [] t6361 = true := by
  dsimp only [t6361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13973_ok,t13974_ok,t13975_ok,t13976_ok,t13977_ok,t13978_ok]
  decide +kernel
def t6360 : CertTree := (.advance 0 2 t13972)
theorem t6360_ok : checkTreeNode 12 85 7 [1,6,0,0,0,3,0,2,0,4,5] [] [] t6360 = true := by
  dsimp only [t6360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13972_ok]
  decide +kernel
def t6359 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t6359_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,2,0,4,5] [6] [] t6359 = true := by
  decide +kernel
def t2381 : CertTree := (.branch false t6359 [(1,t6360),(2,t6361),(3,t6362),(4,t6363),(6,t6364),(8,t6365)])
theorem t2381_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,2,0,4,5] [] [] t2381 = true := by
  dsimp only [t2381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6359_ok,t6360_ok,t6361_ok,t6362_ok,t6363_ok,t6364_ok,t6365_ok]
  decide +kernel
def t2380 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05c939889e6962882),(1,p 0xb96b50b5a45ad04c839879a5922082),(2,p 0xb96b50b5a45ad044839879a4922082),(3,p 0x5cb5a85ad244739869638e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2380_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,2,5,4,0] [] [] t2380 = true := by
  decide +kernel
def t2379 : CertTree := (.dual 6 [(1,p 0x2e5ad45cb4a089a4922082)] [])
theorem t2379_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,5,2,0,4,0] [] [] t2379 = true := by
  decide +kernel
def t2378 : CertTree := (.dual 6 [(1,p 0xb96b5172d282241cc20e51a4922082)] [])
theorem t2378_ok : checkTreeNode 12 85 6 [1,0,0,0,5,3,0,2,0,4,0] [] [] t2378 = true := by
  decide +kernel
def t2377 : CertTree := (.dual 10002 [(147,p 0xb96b5172d282e59cc44829069a3082),(147,p 0xb96b5172d282a51cc44829069a3082),(147,p 0xb96b5172d282a51cc4482906922082),(883,p 0xb96b5172d282241cc3c62904922082)] [])
theorem t2377_ok : checkTreeNode 12 85 6 [1,0,0,5,0,3,0,2,0,4,0] [] [] t2377 = true := by
  decide +kernel
def t2376 : CertTree := (.dual 20 [(2,p 0xb96b5172d282241cc44d1883122082),(1,p 0xb96b51729282241cc34910830e1882),(1,p 0xb96b51525282241cc34910830e1882)] [])
theorem t2376_ok : checkTreeNode 12 85 6 [1,0,5,0,0,3,0,2,0,4,0] [] [] t2376 = true := by
  decide +kernel
def t2375 : CertTree := (.dual 7 [(1,p 0xb96b5172d282641cc44d2c418820c2)] [])
theorem t2375_ok : checkTreeNode 12 85 6 [1,5,0,0,0,3,0,2,0,4,0] [] [] t2375 = true := by
  decide +kernel
def t2374 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505c939889e6962882),(1,p 0x172d6a2e5a504c839879a5922082),(2,p 0x172d6a2e5a5044839879a4922082),(3,p 0x5cb5a85a5244739869638e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2374_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,2,0,4,0] [5] [] t2374 = true := by
  decide +kernel
def t717 : CertTree := (.branch false t2374 [(1,t2375),(2,t2376),(3,t2377),(4,t2378),(6,t2379),(8,t2380),(10,t2381)])
theorem t717_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,0,2,0,4,0] [] [] t717 = true := by
  dsimp only [t717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2374_ok,t2375_ok,t2376_ok,t2377_ok,t2378_ok,t2379_ok,t2380_ok,t2381_ok]
  decide +kernel
end Pure12L85
