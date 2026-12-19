import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t157863 : CertTree := (.conflictDup 6 8 8 11)
theorem t157863_ok : checkTreeNode 12 85 13 [1,2,0,8,10,9,5,12,4,7,6] [] [] t157863 = true := by
  decide +kernel
def t157862 : CertTree := (.conflictDup 1 3 5 7)
theorem t157862_ok : checkTreeNode 12 85 13 [1,2,12,8,10,9,5,0,4,7,6] [] [] t157862 = true := by
  decide +kernel
def t157861 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157861_ok : checkTreeNode 12 85 13 [1,2,0,8,10,9,5,0,4,7,6] [12] [] t157861 = true := by
  decide +kernel
def t118027 : CertTree := (.branch false t157861 [(2,t157862),(7,t157863)])
theorem t118027_ok : checkTreeNode 12 85 12 [1,2,0,8,10,9,5,0,4,7,6] [] [] t118027 = true := by
  dsimp only [t118027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157861_ok,t157862_ok,t157863_ok]
  decide +kernel
def t118026 : CertTree := (.conflictDup 5 7 7 9)
theorem t118026_ok : checkTreeNode 12 85 12 [1,2,0,9,7,10,5,11,4,8,6] [] [] t118026 = true := by
  decide +kernel
def t118025 : CertTree := (.conflictDup 0 3 9 11)
theorem t118025_ok : checkTreeNode 12 85 12 [1,2,11,9,7,10,5,0,4,8,6] [] [] t118025 = true := by
  decide +kernel
def t118024 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t118024_ok : checkTreeNode 12 85 12 [1,2,0,9,7,10,5,0,4,8,6] [11] [] t118024 = true := by
  decide +kernel
def t80350 : CertTree := (.conflictDup 5 7 7 9)
theorem t80350_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,5,10,4,7,6] [] [] t80350 = true := by
  decide +kernel
def t80349 : CertTree := (.advance 8 10 t118027)
theorem t80349_ok : checkTreeNode 12 85 11 [1,2,0,8,10,9,5,0,4,7,6] [] [] t80349 = true := by
  dsimp only [t80349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118027_ok]
  decide +kernel
def t80348 : CertTree := (.conflictDup 0 3 9 11)
theorem t80348_ok : checkTreeNode 12 85 11 [1,2,10,8,0,9,5,0,4,7,6] [] [] t80348 = true := by
  decide +kernel
def t80347 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80347_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,5,0,4,7,6] [10] [] t80347 = true := by
  decide +kernel
def t80346 : CertTree := (.conflictDup 7 9 9 11)
theorem t80346_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,5,10,4,8,6] [] [] t80346 = true := by
  decide +kernel
def t80345 : CertTree := (.branch false t118024 [(2,t118025),(7,t118026)])
theorem t80345_ok : checkTreeNode 12 85 11 [1,2,0,9,7,10,5,0,4,8,6] [] [] t80345 = true := by
  dsimp only [t80345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118024_ok,t118025_ok,t118026_ok]
  decide +kernel
def t80344 : CertTree := (.conflictDup 1 3 8 10)
theorem t80344_ok : checkTreeNode 12 85 11 [1,2,10,9,7,0,5,0,4,8,6] [] [] t80344 = true := by
  decide +kernel
def t80343 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80343_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,5,0,4,8,6] [10] [] t80343 = true := by
  decide +kernel
def t44551 : CertTree := (.conflictDup 7 9 9 11)
theorem t44551_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,9,4,7,6] [] [] t44551 = true := by
  decide +kernel
def t44550 : CertTree := (.conflictDup 4 6 8 11)
theorem t44550_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,5,0,4,7,6] [] [] t44550 = true := by
  decide +kernel
def t44549 : CertTree := (.conflictDup 3 5 8 11)
theorem t44549_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,5,0,4,7,6] [] [] t44549 = true := by
  decide +kernel
def t44548 : CertTree := (.conflictDup 1 3 8 10)
theorem t44548_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,5,0,4,7,6] [] [] t44548 = true := by
  decide +kernel
def t44547 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44547_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,0,4,7,6] [9] [] t44547 = true := by
  decide +kernel
def t44546 : CertTree := (.conflictDup 7 9 9 11)
theorem t44546_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,9,4,7,6] [] [] t44546 = true := by
  decide +kernel
def t44545 : CertTree := (.branch false t80347 [(2,t80348),(4,t80349),(7,t80350)])
theorem t44545_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,5,0,4,7,6] [] [] t44545 = true := by
  dsimp only [t44545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80347_ok,t80348_ok,t80349_ok,t80350_ok]
  decide +kernel
def t44544 : CertTree := (.conflictDup 3 5 8 11)
theorem t44544_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,5,0,4,7,6] [] [] t44544 = true := by
  decide +kernel
def t44543 : CertTree := (.conflictDup 2 4 8 11)
theorem t44543_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,5,0,4,7,6] [] [] t44543 = true := by
  decide +kernel
def t44542 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44542_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,0,4,7,6] [9] [] t44542 = true := by
  decide +kernel
def t44541 : CertTree := (.conflictDup 4 6 9 11)
theorem t44541_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,5,0,4,9,6] [] [] t44541 = true := by
  decide +kernel
def t44540 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t44540_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,5,9,4,0,6] [] [] t44540 = true := by
  decide +kernel
def t44539 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t44539_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,5,0,4,0,6] [] [] t44539 = true := by
  decide +kernel
def t44538 : CertTree := (.conflictDup 0 3 5 7)
theorem t44538_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,5,0,4,0,6] [] [] t44538 = true := by
  decide +kernel
def t44537 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t44537_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,5,0,4,0,6] [9] [] t44537 = true := by
  decide +kernel
def t44536 : CertTree := (.conflictDup 6 8 9 11)
theorem t44536_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,9,4,8,6] [] [] t44536 = true := by
  decide +kernel
def t44535 : CertTree := (.conflictDup 5 7 9 11)
theorem t44535_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,5,0,4,8,6] [] [] t44535 = true := by
  decide +kernel
def t44534 : CertTree := (.branch false t80343 [(2,t80344),(5,t80345),(7,t80346)])
theorem t44534_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,5,0,4,8,6] [] [] t44534 = true := by
  dsimp only [t44534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80343_ok,t80344_ok,t80345_ok,t80346_ok]
  decide +kernel
def t44533 : CertTree := (.conflictDup 0 3 8 10)
theorem t44533_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,5,0,4,8,6] [] [] t44533 = true := by
  decide +kernel
def t44532 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44532_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,0,4,8,6] [9] [] t44532 = true := by
  decide +kernel
def t44531 : CertTree := (.conflictDup 4 6 9 11)
theorem t44531_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,5,0,4,9,6] [] [] t44531 = true := by
  decide +kernel
def t44530 : CertTree := (.conflictDup 5 7 7 9)
theorem t44530_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,5,9,4,0,6] [] [] t44530 = true := by
  decide +kernel
def t44529 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t44529_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,5,0,4,0,6] [] [] t44529 = true := by
  decide +kernel
def t44528 : CertTree := (.dual 20 [(1,p 0xb96a4972d0712830841478c41852082902),(3,p 0xb96a4932107162106)] [])
theorem t44528_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,5,0,4,0,6] [] [] t44528 = true := by
  decide +kernel
def t44527 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t44527_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,5,0,4,0,6] [9] [] t44527 = true := by
  decide +kernel
def t44526 : CertTree := (.conflictDup 7 9 9 11)
theorem t44526_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,9,4,6,7] [] [] t44526 = true := by
  decide +kernel
def t44525 : CertTree := (.conflictDup 4 6 8 11)
theorem t44525_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,5,0,4,6,7] [] [] t44525 = true := by
  decide +kernel
def t44524 : CertTree := (.conflictDup 3 5 8 11)
theorem t44524_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,5,0,4,6,7] [] [] t44524 = true := by
  decide +kernel
def t44523 : CertTree := (.dual 10001 [(1765,p 0x264a0e3c731458841842082102),(588,p 0x264a0e3c63142108),(588,p 0x1084073182108)] [])
theorem t44523_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,5,0,4,6,7] [] [] t44523 = true := by
  decide +kernel
def t44522 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44522_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,0,4,6,7] [9] [] t44522 = true := by
  decide +kernel
def t22592 : CertTree := (.conflictDup 6 8 9 11)
theorem t22592_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,8,4,7,6] [] [] t22592 = true := by
  decide +kernel
def t22591 : CertTree := (.conflictDup 5 7 9 11)
theorem t22591_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,5,0,4,7,6] [] [] t22591 = true := by
  decide +kernel
def t22590 : CertTree := (.branch false t44547 [(2,t44548),(3,t44549),(5,t44550),(7,t44551)])
theorem t22590_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,5,0,4,7,6] [] [] t22590 = true := by
  dsimp only [t22590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44547_ok,t44548_ok,t44549_ok,t44550_ok,t44551_ok]
  decide +kernel
def t22589 : CertTree := (.branch false t44542 [(2,t44543),(4,t44544),(5,t44545),(7,t44546)])
theorem t22589_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,5,0,4,7,6] [] [] t22589 = true := by
  dsimp only [t22589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44542_ok,t44543_ok,t44544_ok,t44545_ok,t44546_ok]
  decide +kernel
def t22588 : CertTree := (.conflictDup 0 3 8 10)
theorem t22588_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,5,0,4,7,6] [] [] t22588 = true := by
  decide +kernel
def t22587 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22587_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,0,4,7,6] [8] [] t22587 = true := by
  decide +kernel
def t22586 : CertTree := (.conflictDup 5 7 8 10)
theorem t22586_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,0,4,8,6] [] [] t22586 = true := by
  decide +kernel
def t22585 : CertTree := (.conflictDup 5 7 7 9)
theorem t22585_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,8,4,0,6] [] [] t22585 = true := by
  decide +kernel
def t22584 : CertTree := (.branch false t44537 [(2,t44538),(3,t44539),(7,t44540),(9,t44541)])
theorem t22584_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,5,0,4,0,6] [] [] t22584 = true := by
  dsimp only [t22584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44537_ok,t44538_ok,t44539_ok,t44540_ok,t44541_ok]
  decide +kernel
def t22583 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t22583_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,5,0,4,0,6] [] [] t22583 = true := by
  decide +kernel
def t22582 : CertTree := (.dual 10001 [(182,p 0x172d492e520e25062278e41872083902),(1363,p 0x172d492a4a0e21061e58841842082102),(273,p 0x152949162108),(1364,p 0xa528294a)] [])
theorem t22582_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,5,0,4,0,6] [] [] t22582 = true := by
  decide +kernel
def t22581 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t22581_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,0,4,0,6] [8] [] t22581 = true := by
  decide +kernel
def t22580 : CertTree := (.branch false t44532 [(2,t44533),(3,t44534),(5,t44535),(7,t44536)])
theorem t22580_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,0,4,8,6] [] [] t22580 = true := by
  dsimp only [t22580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44532_ok,t44533_ok,t44534_ok,t44535_ok,t44536_ok]
  decide +kernel
def t22579 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t22579_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,8,4,0,6] [] [] t22579 = true := by
  decide +kernel
def t22578 : CertTree := (.branch false t44527 [(2,t44528),(3,t44529),(7,t44530),(9,t44531)])
theorem t22578_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,5,0,4,0,6] [] [] t22578 = true := by
  dsimp only [t22578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44527_ok,t44528_ok,t44529_ok,t44530_ok,t44531_ok]
  decide +kernel
def t22577 : CertTree := (.dual 9999 [(833,p 0x172d492e520e4c831439882c518828c2),(278,p 0x172d492a4a0e44731439882c518828c2),(556,p 0xa528318c)] [])
theorem t22577_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,5,0,4,0,6] [] [] t22577 = true := by
  decide +kernel
def t22576 : CertTree := (.dual 16 [(3,p 0x172d49264a0e3c731458841842082102),(1,p 0x172d49264a0e3c73142108)] [])
theorem t22576_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,5,0,4,0,6] [] [] t22576 = true := by
  decide +kernel
def t22575 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t22575_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,0,4,0,6] [8] [] t22575 = true := by
  decide +kernel
def t22574 : CertTree := (.conflictDup 6 8 9 11)
theorem t22574_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,8,4,6,7] [] [] t22574 = true := by
  decide +kernel
def t22573 : CertTree := (.conflictDup 5 7 9 11)
theorem t22573_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,5,0,4,6,7] [] [] t22573 = true := by
  decide +kernel
def t22572 : CertTree := (.branch false t44522 [(2,t44523),(3,t44524),(5,t44525),(7,t44526)])
theorem t22572_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,5,0,4,6,7] [] [] t22572 = true := by
  dsimp only [t22572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44522_ok,t44523_ok,t44524_ok,t44525_ok,t44526_ok]
  decide +kernel
def t22571 : CertTree := (.dual 9 [(1,p 0x5ca41c99e39482c518828c2)] [])
theorem t22571_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,5,0,4,6,7] [] [] t22571 = true := by
  decide +kernel
def t22570 : CertTree := (.conflictDup 1 3 8 10)
theorem t22570_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,5,0,4,6,7] [] [] t22570 = true := by
  decide +kernel
def t22569 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22569_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,0,4,6,7] [8] [] t22569 = true := by
  decide +kernel
def t10930 : CertTree := (.branch false t22587 [(2,t22588),(3,t22589),(4,t22590),(5,t22591),(7,t22592)])
theorem t10930_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,0,4,7,6] [] [] t10930 = true := by
  dsimp only [t10930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22587_ok,t22588_ok,t22589_ok,t22590_ok,t22591_ok,t22592_ok]
  decide +kernel
def t10929 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t10929_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,7,4,0,6] [] [] t10929 = true := by
  decide +kernel
def t10928 : CertTree := (.branch false t22581 [(2,t22582),(3,t22583),(4,t22584),(7,t22585),(9,t22586)])
theorem t10928_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,5,0,4,0,6] [] [] t10928 = true := by
  dsimp only [t10928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22581_ok,t22582_ok,t22583_ok,t22584_ok,t22585_ok,t22586_ok]
  decide +kernel
def t10927 : CertTree := (.branch false t22575 [(2,t22576),(3,t22577),(5,t22578),(7,t22579),(9,t22580)])
theorem t10927_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,5,0,4,0,6] [] [] t10927 = true := by
  dsimp only [t10927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22575_ok,t22576_ok,t22577_ok,t22578_ok,t22579_ok,t22580_ok]
  decide +kernel
def t10926 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c99e39482c518828c2),(1,p 0xa528318c)] [])
theorem t10926_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,5,0,4,0,6] [] [] t10926 = true := by
  decide +kernel
def t10925 : CertTree := (.dual 10000 [(1951,p 0x2e5a924c941c79e58841842082102),(244,p 0x2e52924c941c79a2108),(244,p 0xb94a49325071e314a),(244,p 0x2e529221081e294a)] [])
theorem t10925_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,5,0,4,0,6] [] [] t10925 = true := by
  decide +kernel
def t10924 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t10924_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,0,4,0,6] [7] [] t10924 = true := by
  decide +kernel
def t10923 : CertTree := (.branch false t22569 [(2,t22570),(3,t22571),(4,t22572),(5,t22573),(7,t22574)])
theorem t10923_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,0,4,6,7] [] [] t10923 = true := by
  dsimp only [t10923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22569_ok,t22570_ok,t22571_ok,t22572_ok,t22573_ok,t22574_ok]
  decide +kernel
def t10922 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d6816b39344f34518828c2),(1,p 0x2e5ad42d6916b4113cd2c418820c2),(2,p 0x2e5ad42d6916b4113cd24418820c2),(3,p 0x172d6a16b48f34b1c318818c2),(1,p 0x5cb5a86962108),(15,p 0x5ad6)] [])
theorem t10922_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,7,4,6,0] [] [] t10922 = true := by
  decide +kernel
def t10921 : CertTree := (.dual 10006 [(426,p 0x5cb5a85ad25cb41c5a0c4cf3c618830c2),(638,p 0x5cb5a85ad254941c420c3cd24418820c2),(213,p 0x5cb5a842103491c318818c2)] [])
theorem t10921_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,5,0,4,6,0] [] [] t10921 = true := by
  decide +kernel
def t10920 : CertTree := (.dual 9999 [(833,p 0x5cb5a85ad25ca41c990628f2c518828c2),(834,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t10920_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,5,0,4,6,0] [] [] t10920 = true := by
  decide +kernel
def t10919 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t10919_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,5,0,4,6,0] [] [] t10919 = true := by
  decide +kernel
def t10918 : CertTree := (.conflictDup 0 3 8 10)
theorem t10918_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,5,0,4,6,0] [] [] t10918 = true := by
  decide +kernel
def t10917 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4b96839344f34518828c2),(1,p 0xb96b50b5a4b9283913cd2c418820c2),(2,p 0xb96b50b5a4b9083913cd24418820c2),(3,p 0xb96b50b5a4890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t10917_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,0,4,6,0] [7] [] t10917 = true := by
  decide +kernel
def t4475 : CertTree := (.branch false t10924 [(2,t10925),(3,t10926),(4,t10927),(5,t10928),(7,t10929),(9,t10930)])
theorem t4475_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,5,0,4,0,6] [] [] t4475 = true := by
  dsimp only [t4475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10924_ok,t10925_ok,t10926_ok,t10927_ok,t10928_ok,t10929_ok,t10930_ok]
  decide +kernel
def t4474 : CertTree := (.branch false t10917 [(2,t10918),(3,t10919),(4,t10920),(5,t10921),(7,t10922),(10,t10923)])
theorem t4474_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,5,0,4,6,0] [] [] t4474 = true := by
  dsimp only [t4474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10917_ok,t10918_ok,t10919_ok,t10920_ok,t10921_ok,t10922_ok,t10923_ok]
  decide +kernel
def t4473 : CertTree := (.dual 48 [(2,p 0xbae5a922d4816a39344f34518828c2),(1,p 0x5d72d4916a4113cd2c418820c2),(2,p 0x5d72d4916a4113cd24418820c2),(3,p 0x2eb96a48f34b1c318818c2),(1,p 0x5cb5286962108),(15,p 0x5ad6)] [])
theorem t4473_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,5,6,4,0,0] [] [] t4473 = true := by
  decide +kernel
def t4472 : CertTree := (.dual 10002 [(213,p 0xbae5a925cb41c5a0c5513c718838c2),(851,p 0xbae5a9254941c420c3cd24418820c2),(213,p 0x5d72d49264a0e3cb24318818c2),(212,p 0x5d72d4926420e3cb24318818c2),(1702,p 0x2e5294)] [])
theorem t4472_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,5,0,4,0,0] [] [] t4472 = true := by
  decide +kernel
def t4471 : CertTree := (.dual 10000 [(714,p 0xbae5a925cb41c990628f34518828c2),(715,p 0xbae5a924c841c78e628b24318818c2),(1428,p 0x2e5294)] [])
theorem t4471_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,5,0,4,0,0] [] [] t4471 = true := by
  decide +kernel
def t4470 : CertTree := (.dual 8 [(1,p 0xbae5a925ca41c89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t4470_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,5,0,4,0,0] [] [] t4470 = true := by
  decide +kernel
def t4469 : CertTree := (.dual 10004 [(313,p 0xbae5a9254a41c99e58841842082102),(1562,p 0xbae5a924c941c79e58841842082102),(313,p 0xbae5a924c941c79e2108),(312,p 0x1754a5247962108)] [])
theorem t4469_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,5,0,4,0,0] [] [] t4469 = true := by
  decide +kernel
def t4468 : CertTree := (.dual 48 [(2,p 0x175cb524b96839344f34518828c2),(1,p 0x175cb524b9283913cd2c418820c2),(2,p 0x175cb524b9083913cd24418820c2),(3,p 0x175cb524890838f34b1c318818c2),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t4468_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,5,0,4,0,0] [6] [] t4468 = true := by
  decide +kernel
def t1553 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905d344d2c418820c2),(1072,p 0x175cb5245a904d13cd2c418820c2),(357,p 0x17294a1a314a),(357,p 0x5ca528294a)] [])
theorem t1553_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,0,5,4,0,0] [] [] t1553 = true := by
  decide +kernel
def t1552 : CertTree := (.branch false t4468 [(2,t4469),(3,t4470),(4,t4471),(5,t4472),(7,t4473),(9,t4474),(10,t4475)])
theorem t1552_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,5,0,4,0,0] [] [] t1552 = true := by
  dsimp only [t1552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4468_ok,t4469_ok,t4470_ok,t4471_ok,t4472_ok,t4473_ok,t4474_ok,t4475_ok]
  decide +kernel
end Pure12L85
