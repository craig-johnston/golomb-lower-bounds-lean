import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204540 : CertTree := (.conflictDup 6 8 9 11)
theorem t204540_ok : checkTreeNode 12 85 15 [1,3,9,0,7,8,10,6,5,14,2] [] [] t204540 = true := by
  decide +kernel
def t204539 : CertTree := (.conflictDup 3 5 6 9)
theorem t204539_ok : checkTreeNode 12 85 15 [1,3,9,14,7,8,10,6,5,0,2] [] [] t204539 = true := by
  decide +kernel
def t204538 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204538_ok : checkTreeNode 12 85 15 [1,3,9,0,7,8,10,6,5,0,2] [14] [] t204538 = true := by
  decide +kernel
def t193511 : CertTree := (.branch false t204538 [(3,t204539),(9,t204540)])
theorem t193511_ok : checkTreeNode 12 85 14 [1,3,9,0,7,8,10,6,5,0,2] [] [] t193511 = true := by
  dsimp only [t193511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204538_ok,t204539_ok,t204540_ok]
  decide +kernel
def t170615 : CertTree := (.advance 0 3 t193511)
theorem t170615_ok : checkTreeNode 12 85 13 [1,3,9,0,7,8,10,6,5,0,2] [] [] t170615 = true := by
  dsimp only [t170615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193511_ok]
  decide +kernel
def t135582 : CertTree := (.advance 1 3 t170615)
theorem t135582_ok : checkTreeNode 12 85 12 [1,3,9,0,7,8,10,6,5,0,2] [] [] t135582 = true := by
  dsimp only [t135582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170615_ok]
  decide +kernel
def t97463 : CertTree := (.conflictDup 3 5 8 11)
theorem t97463_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,0,6,5,10,2] [] [] t97463 = true := by
  decide +kernel
def t97462 : CertTree := (.conflictDup 3 5 5 7)
theorem t97462_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,10,6,5,0,2] [] [] t97462 = true := by
  decide +kernel
def t97461 : CertTree := (.dual 10002 [(233,p 0x5cb5245a9054939841ca),(930,p 0x5cb5245a904c839839ca),(465,p 0x2e5a922d482641cc)] [])
theorem t97461_ok : checkTreeNode 12 85 11 [1,3,10,9,8,7,0,6,5,0,2] [] [] t97461 = true := by
  decide +kernel
def t97460 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97460_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,0,6,5,0,2] [10] [] t97460 = true := by
  decide +kernel
def t97459 : CertTree := (.conflictDup 1 3 9 11)
theorem t97459_ok : checkTreeNode 12 85 11 [1,3,9,0,8,7,0,6,5,10,2] [] [] t97459 = true := by
  decide +kernel
def t97458 : CertTree := (.dual 6 [(1,p 0xb96a48b52068841842082102)] [])
theorem t97458_ok : checkTreeNode 12 85 11 [1,3,9,0,8,7,10,6,5,0,2] [] [] t97458 = true := by
  decide +kernel
def t97457 : CertTree := (.dual 10002 [(233,p 0x5cb5245a9054939841ca),(930,p 0x5cb5245a904c839839ca),(465,p 0x2e5a922d482641cc)] [])
theorem t97457_ok : checkTreeNode 12 85 11 [1,3,9,10,8,7,0,6,5,0,2] [] [] t97457 = true := by
  decide +kernel
def t97456 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t97456_ok : checkTreeNode 12 85 11 [1,3,9,0,8,7,0,6,5,0,2] [10] [] t97456 = true := by
  decide +kernel
def t97455 : CertTree := (.conflictDup 3 5 8 11)
theorem t97455_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,0,6,5,10,2] [] [] t97455 = true := by
  decide +kernel
def t97454 : CertTree := (.conflictDup 4 6 6 8)
theorem t97454_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,10,6,5,0,2] [] [] t97454 = true := by
  decide +kernel
def t97453 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t97453_ok : checkTreeNode 12 85 11 [1,3,10,8,9,7,0,6,5,0,2] [] [] t97453 = true := by
  decide +kernel
def t97452 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97452_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,0,6,5,0,2] [10] [] t97452 = true := by
  decide +kernel
def t97451 : CertTree := (.conflictDup 4 6 8 10)
theorem t97451_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,0,6,5,10,2] [] [] t97451 = true := by
  decide +kernel
def t97450 : CertTree := (.conflictDup 3 5 6 8)
theorem t97450_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,10,6,5,0,2] [] [] t97450 = true := by
  decide +kernel
def t97449 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t97449_ok : checkTreeNode 12 85 11 [1,3,10,9,7,8,0,6,5,0,2] [] [] t97449 = true := by
  decide +kernel
def t97448 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97448_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,0,6,5,0,2] [10] [] t97448 = true := by
  decide +kernel
def t97447 : CertTree := (.conflictDup 1 3 9 11)
theorem t97447_ok : checkTreeNode 12 85 11 [1,3,9,0,7,8,0,6,5,10,2] [] [] t97447 = true := by
  decide +kernel
def t97446 : CertTree := (.advance 7 9 t135582)
theorem t97446_ok : checkTreeNode 12 85 11 [1,3,9,0,7,8,10,6,5,0,2] [] [] t97446 = true := by
  dsimp only [t97446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135582_ok]
  decide +kernel
def t97445 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t97445_ok : checkTreeNode 12 85 11 [1,3,9,10,7,8,0,6,5,0,2] [] [] t97445 = true := by
  decide +kernel
def t97444 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t97444_ok : checkTreeNode 12 85 11 [1,3,9,0,7,8,0,6,5,0,2] [10] [] t97444 = true := by
  decide +kernel
def t97443 : CertTree := (.conflictDup 3 5 8 10)
theorem t97443_ok : checkTreeNode 12 85 11 [1,3,0,8,7,9,0,6,5,10,2] [] [] t97443 = true := by
  decide +kernel
def t97442 : CertTree := (.conflictDup 4 6 6 8)
theorem t97442_ok : checkTreeNode 12 85 11 [1,3,0,8,7,9,10,6,5,0,2] [] [] t97442 = true := by
  decide +kernel
def t97441 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t97441_ok : checkTreeNode 12 85 11 [1,3,10,8,7,9,0,6,5,0,2] [] [] t97441 = true := by
  decide +kernel
def t97440 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97440_ok : checkTreeNode 12 85 11 [1,3,0,8,7,9,0,6,5,0,2] [10] [] t97440 = true := by
  decide +kernel
def t97439 : CertTree := (.conflictDup 4 6 8 11)
theorem t97439_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,0,6,5,10,2] [] [] t97439 = true := by
  decide +kernel
def t97438 : CertTree := (.conflictDup 3 5 6 8)
theorem t97438_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,10,6,5,0,2] [] [] t97438 = true := by
  decide +kernel
def t97437 : CertTree := (.conflictDup 2 4 4 6)
theorem t97437_ok : checkTreeNode 12 85 11 [1,3,10,7,9,8,0,6,5,0,2] [] [] t97437 = true := by
  decide +kernel
def t97436 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97436_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,0,6,5,0,2] [10] [] t97436 = true := by
  decide +kernel
def t97435 : CertTree := (.conflictDup 4 6 8 11)
theorem t97435_ok : checkTreeNode 12 85 11 [1,3,0,7,8,9,0,6,5,10,2] [] [] t97435 = true := by
  decide +kernel
def t97434 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t97434_ok : checkTreeNode 12 85 11 [1,3,0,7,8,9,10,6,5,0,2] [] [] t97434 = true := by
  decide +kernel
def t97433 : CertTree := (.conflictDup 2 4 4 6)
theorem t97433_ok : checkTreeNode 12 85 11 [1,3,10,7,8,9,0,6,5,0,2] [] [] t97433 = true := by
  decide +kernel
def t97432 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97432_ok : checkTreeNode 12 85 11 [1,3,0,7,8,9,0,6,5,0,2] [10] [] t97432 = true := by
  decide +kernel
def t59863 : CertTree := (.conflictDup 7 9 9 11)
theorem t59863_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,0,6,5,9,2] [] [] t59863 = true := by
  decide +kernel
def t59862 : CertTree := (.conflictDup 4 6 6 8)
theorem t59862_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,9,6,5,0,2] [] [] t59862 = true := by
  decide +kernel
def t59861 : CertTree := (.branch false t97460 [(2,t97461),(6,t97462),(9,t97463)])
theorem t59861_ok : checkTreeNode 12 85 10 [1,3,0,9,8,7,0,6,5,0,2] [] [] t59861 = true := by
  dsimp only [t59861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97460_ok,t97461_ok,t97462_ok,t97463_ok]
  decide +kernel
def t59860 : CertTree := (.branch false t97456 [(3,t97457),(6,t97458),(9,t97459)])
theorem t59860_ok : checkTreeNode 12 85 10 [1,3,9,0,8,7,0,6,5,0,2] [] [] t59860 = true := by
  dsimp only [t59860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97456_ok,t97457_ok,t97458_ok,t97459_ok]
  decide +kernel
def t59859 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t59859_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,0,6,5,0,2] [9] [] t59859 = true := by
  decide +kernel
def t59858 : CertTree := (.conflictDup 7 9 9 11)
theorem t59858_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,0,6,5,9,2] [] [] t59858 = true := by
  decide +kernel
def t59857 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59857_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,9,6,5,0,2] [] [] t59857 = true := by
  decide +kernel
def t59856 : CertTree := (.branch false t97452 [(2,t97453),(6,t97454),(9,t97455)])
theorem t59856_ok : checkTreeNode 12 85 10 [1,3,0,8,9,7,0,6,5,0,2] [] [] t59856 = true := by
  dsimp only [t59856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97452_ok,t97453_ok,t97454_ok,t97455_ok]
  decide +kernel
def t59855 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t59855_ok : checkTreeNode 12 85 10 [1,3,9,8,0,7,0,6,5,0,2] [] [] t59855 = true := by
  decide +kernel
def t59854 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t59854_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,0,6,5,0,2] [9] [] t59854 = true := by
  decide +kernel
def t59853 : CertTree := (.conflictDup 7 9 9 11)
theorem t59853_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,8,6,5,9,2] [] [] t59853 = true := by
  decide +kernel
def t59852 : CertTree := (.dual 6 [(1,p 0x172d4916a40d24418820c2)] [])
theorem t59852_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,8,6,5,0,2] [] [] t59852 = true := by
  decide +kernel
def t59851 : CertTree := (.dual 9999 [(1000,p 0xb96a48b5205a8e4c831439882c518828c2),(333,p 0x2e5a922d481e318a1c318818c2)] [])
theorem t59851_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,8,6,5,0,2] [] [] t59851 = true := by
  decide +kernel
def t59850 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t59850_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,8,6,5,0,2] [] [] t59850 = true := by
  decide +kernel
def t59849 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t59849_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,8,6,5,0,2] [9] [] t59849 = true := by
  decide +kernel
def t59848 : CertTree := (.conflictDup 7 9 9 11)
theorem t59848_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,0,6,5,9,2] [] [] t59848 = true := by
  decide +kernel
def t59847 : CertTree := (.conflictDup 4 6 6 8)
theorem t59847_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,9,6,5,0,2] [] [] t59847 = true := by
  decide +kernel
def t59846 : CertTree := (.branch false t97448 [(2,t97449),(6,t97450),(9,t97451)])
theorem t59846_ok : checkTreeNode 12 85 10 [1,3,0,9,7,8,0,6,5,0,2] [] [] t59846 = true := by
  dsimp only [t59846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97448_ok,t97449_ok,t97450_ok,t97451_ok]
  decide +kernel
def t59845 : CertTree := (.branch false t97444 [(3,t97445),(6,t97446),(9,t97447)])
theorem t59845_ok : checkTreeNode 12 85 10 [1,3,9,0,7,8,0,6,5,0,2] [] [] t59845 = true := by
  dsimp only [t59845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97444_ok,t97445_ok,t97446_ok,t97447_ok]
  decide +kernel
def t59844 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t59844_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,0,6,5,0,2] [9] [] t59844 = true := by
  decide +kernel
def t59843 : CertTree := (.conflictDup 7 9 9 11)
theorem t59843_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,0,6,5,9,2] [] [] t59843 = true := by
  decide +kernel
def t59842 : CertTree := (.conflictDup 3 5 6 8)
theorem t59842_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,9,6,5,0,2] [] [] t59842 = true := by
  decide +kernel
def t59841 : CertTree := (.branch false t97440 [(2,t97441),(6,t97442),(9,t97443)])
theorem t59841_ok : checkTreeNode 12 85 10 [1,3,0,8,7,9,0,6,5,0,2] [] [] t59841 = true := by
  dsimp only [t59841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97440_ok,t97441_ok,t97442_ok,t97443_ok]
  decide +kernel
def t59840 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t59840_ok : checkTreeNode 12 85 10 [1,3,9,8,7,0,0,6,5,0,2] [] [] t59840 = true := by
  decide +kernel
def t59839 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t59839_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,0,6,5,0,2] [9] [] t59839 = true := by
  decide +kernel
def t59838 : CertTree := (.conflictDup 7 9 9 11)
theorem t59838_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,0,6,5,9,2] [] [] t59838 = true := by
  decide +kernel
def t59837 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59837_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,9,6,5,0,2] [] [] t59837 = true := by
  decide +kernel
def t59836 : CertTree := (.branch false t97436 [(2,t97437),(6,t97438),(9,t97439)])
theorem t59836_ok : checkTreeNode 12 85 10 [1,3,0,7,9,8,0,6,5,0,2] [] [] t59836 = true := by
  dsimp only [t59836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97436_ok,t97437_ok,t97438_ok,t97439_ok]
  decide +kernel
def t59835 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t59835_ok : checkTreeNode 12 85 10 [1,3,9,7,0,8,0,6,5,0,2] [] [] t59835 = true := by
  decide +kernel
def t59834 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t59834_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,0,6,5,0,2] [9] [] t59834 = true := by
  decide +kernel
def t59833 : CertTree := (.conflictDup 7 9 9 11)
theorem t59833_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,0,6,5,9,2] [] [] t59833 = true := by
  decide +kernel
def t59832 : CertTree := (.conflictDup 3 5 6 8)
theorem t59832_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,9,6,5,0,2] [] [] t59832 = true := by
  decide +kernel
def t59831 : CertTree := (.branch false t97432 [(2,t97433),(6,t97434),(9,t97435)])
theorem t59831_ok : checkTreeNode 12 85 10 [1,3,0,7,8,9,0,6,5,0,2] [] [] t59831 = true := by
  dsimp only [t59831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97432_ok,t97433_ok,t97434_ok,t97435_ok]
  decide +kernel
def t59830 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t59830_ok : checkTreeNode 12 85 10 [1,3,9,7,8,0,0,6,5,0,2] [] [] t59830 = true := by
  decide +kernel
def t59829 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t59829_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,0,6,5,0,2] [9] [] t59829 = true := by
  decide +kernel
def t31666 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t31666_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,0,6,5,8,2] [] [] t31666 = true := by
  decide +kernel
def t31665 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t31665_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,8,6,5,0,2] [] [] t31665 = true := by
  decide +kernel
def t31664 : CertTree := (.branch false t59859 [(2,t59860),(3,t59861),(6,t59862),(9,t59863)])
theorem t31664_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,0,6,5,0,2] [] [] t31664 = true := by
  dsimp only [t31664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59859_ok,t59860_ok,t59861_ok,t59862_ok,t59863_ok]
  decide +kernel
def t31663 : CertTree := (.branch false t59854 [(2,t59855),(4,t59856),(6,t59857),(9,t59858)])
theorem t31663_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,0,6,5,0,2] [] [] t31663 = true := by
  dsimp only [t31663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59854_ok,t59855_ok,t59856_ok,t59857_ok,t59858_ok]
  decide +kernel
def t31662 : CertTree := (.conflictDup 1 3 7 9)
theorem t31662_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,0,6,5,0,2] [] [] t31662 = true := by
  decide +kernel
def t31661 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t31661_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,0,6,5,0,2] [8] [] t31661 = true := by
  decide +kernel
def t31660 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t31660_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,0,6,5,8,2] [] [] t31660 = true := by
  decide +kernel
def t31659 : CertTree := (.branch false t59849 [(2,t59850),(3,t59851),(5,t59852),(9,t59853)])
theorem t31659_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,8,6,5,0,2] [] [] t31659 = true := by
  dsimp only [t31659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59849_ok,t59850_ok,t59851_ok,t59852_ok,t59853_ok]
  decide +kernel
def t31658 : CertTree := (.branch false t59844 [(2,t59845),(3,t59846),(6,t59847),(9,t59848)])
theorem t31658_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,0,6,5,0,2] [] [] t31658 = true := by
  dsimp only [t31658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59844_ok,t59845_ok,t59846_ok,t59847_ok,t59848_ok]
  decide +kernel
def t31657 : CertTree := (.branch false t59839 [(2,t59840),(5,t59841),(6,t59842),(9,t59843)])
theorem t31657_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,0,6,5,0,2] [] [] t31657 = true := by
  dsimp only [t31657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59839_ok,t59840_ok,t59841_ok,t59842_ok,t59843_ok]
  decide +kernel
def t31656 : CertTree := (.conflictDup 1 3 7 9)
theorem t31656_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,0,6,5,0,2] [] [] t31656 = true := by
  decide +kernel
def t31655 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t31655_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,0,6,5,0,2] [8] [] t31655 = true := by
  decide +kernel
def t31654 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t31654_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,0,6,5,8,2] [] [] t31654 = true := by
  decide +kernel
def t31653 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t31653_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,8,6,5,0,2] [] [] t31653 = true := by
  decide +kernel
def t31652 : CertTree := (.branch false t59834 [(2,t59835),(4,t59836),(6,t59837),(9,t59838)])
theorem t31652_ok : checkTreeNode 12 85 9 [1,3,0,7,0,8,0,6,5,0,2] [] [] t31652 = true := by
  dsimp only [t31652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59834_ok,t59835_ok,t59836_ok,t59837_ok,t59838_ok]
  decide +kernel
def t31651 : CertTree := (.branch false t59829 [(2,t59830),(5,t59831),(6,t59832),(9,t59833)])
theorem t31651_ok : checkTreeNode 12 85 9 [1,3,0,7,8,0,0,6,5,0,2] [] [] t31651 = true := by
  dsimp only [t31651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59829_ok,t59830_ok,t59831_ok,t59832_ok,t59833_ok]
  decide +kernel
def t31650 : CertTree := (.conflictDup 1 3 7 9)
theorem t31650_ok : checkTreeNode 12 85 9 [1,3,8,7,0,0,0,6,5,0,2] [] [] t31650 = true := by
  decide +kernel
def t31649 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t31649_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,0,6,5,0,2] [8] [] t31649 = true := by
  decide +kernel
def t15714 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t15714_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,6,5,7,2] [] [] t15714 = true := by
  decide +kernel
def t15713 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t15713_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,7,6,5,0,2] [] [] t15713 = true := by
  decide +kernel
def t15712 : CertTree := (.branch false t31661 [(2,t31662),(3,t31663),(4,t31664),(6,t31665),(9,t31666)])
theorem t15712_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,0,6,5,0,2] [] [] t15712 = true := by
  dsimp only [t15712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31661_ok,t31662_ok,t31663_ok,t31664_ok,t31665_ok,t31666_ok]
  decide +kernel
def t15711 : CertTree := (.branch false t31655 [(2,t31656),(3,t31657),(5,t31658),(6,t31659),(9,t31660)])
theorem t15711_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,0,6,5,0,2] [] [] t15711 = true := by
  dsimp only [t15711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31655_ok,t31656_ok,t31657_ok,t31658_ok,t31659_ok,t31660_ok]
  decide +kernel
def t15710 : CertTree := (.branch false t31649 [(2,t31650),(4,t31651),(5,t31652),(6,t31653),(9,t31654)])
theorem t15710_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,0,6,5,0,2] [] [] t15710 = true := by
  dsimp only [t15710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31649_ok,t31650_ok,t31651_ok,t31652_ok,t31653_ok,t31654_ok]
  decide +kernel
def t15709 : CertTree := (.conflictDup 0 3 7 9)
theorem t15709_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,0,6,5,0,2] [] [] t15709 = true := by
  decide +kernel
def t15708 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d344f34518828c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904513cd24418820c2),(3,p 0x2e5a9244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t15708_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,6,5,0,2] [7] [] t15708 = true := by
  decide +kernel
def t7247 : CertTree := (.branch false t15708 [(2,t15709),(3,t15710),(4,t15711),(5,t15712),(6,t15713),(9,t15714)])
theorem t7247_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,6,5,0,2] [] [] t7247 = true := by
  dsimp only [t7247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15708_ok,t15709_ok,t15710_ok,t15711_ok,t15712_ok,t15713_ok,t15714_ok]
  decide +kernel
end Pure12L85
