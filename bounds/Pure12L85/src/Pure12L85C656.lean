import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t180454 : CertTree := (.conflictDup 6 8 8 11)
theorem t180454_ok : checkTreeNode 12 85 13 [2,1,0,8,10,9,5,12,6,7,4] [] [] t180454 = true := by
  decide +kernel
def t180453 : CertTree := (.conflictDup 1 3 8 10)
theorem t180453_ok : checkTreeNode 12 85 13 [2,1,12,8,10,9,5,0,6,7,4] [] [] t180453 = true := by
  decide +kernel
def t180452 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180452_ok : checkTreeNode 12 85 13 [2,1,0,8,10,9,5,0,6,7,4] [12] [] t180452 = true := by
  decide +kernel
def t148924 : CertTree := (.branch false t180452 [(2,t180453),(7,t180454)])
theorem t148924_ok : checkTreeNode 12 85 12 [2,1,0,8,10,9,5,0,6,7,4] [] [] t148924 = true := by
  dsimp only [t148924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180452_ok,t180453_ok,t180454_ok]
  decide +kernel
def t148923 : CertTree := (.conflictDup 3 7 7 11)
theorem t148923_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,5,11,6,9,4] [] [] t148923 = true := by
  decide +kernel
def t148922 : CertTree := (.conflictDup 2 4 8 11)
theorem t148922_ok : checkTreeNode 12 85 12 [2,1,11,8,10,7,5,0,6,9,4] [] [] t148922 = true := by
  decide +kernel
def t148921 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t148921_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,5,0,6,9,4] [11] [] t148921 = true := by
  decide +kernel
def t148920 : CertTree := (.conflictDup 4 6 7 9)
theorem t148920_ok : checkTreeNode 12 85 12 [2,1,0,9,7,10,5,11,6,8,4] [] [] t148920 = true := by
  decide +kernel
def t148919 : CertTree := (.conflictDup 1 3 9 11)
theorem t148919_ok : checkTreeNode 12 85 12 [2,1,11,9,7,10,5,0,6,8,4] [] [] t148919 = true := by
  decide +kernel
def t148918 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t148918_ok : checkTreeNode 12 85 12 [2,1,0,9,7,10,5,0,6,8,4] [11] [] t148918 = true := by
  decide +kernel
def t148917 : CertTree := (.conflictDup 4 6 9 11)
theorem t148917_ok : checkTreeNode 12 85 12 [2,1,9,0,7,8,5,0,6,11,4] [] [] t148917 = true := by
  decide +kernel
def t148916 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t148916_ok : checkTreeNode 12 85 12 [2,1,9,0,7,8,5,11,6,0,4] [] [] t148916 = true := by
  decide +kernel
def t148915 : CertTree := (.conflictDup 2 4 4 7)
theorem t148915_ok : checkTreeNode 12 85 12 [2,1,9,11,7,8,5,0,6,0,4] [] [] t148915 = true := by
  decide +kernel
def t148914 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t148914_ok : checkTreeNode 12 85 12 [2,1,9,0,7,8,5,0,6,0,4] [11] [] t148914 = true := by
  decide +kernel
def t148913 : CertTree := (.conflictDup 3 5 6 8)
theorem t148913_ok : checkTreeNode 12 85 12 [2,1,0,7,9,10,5,11,6,8,4] [] [] t148913 = true := by
  decide +kernel
def t148912 : CertTree := (.conflictDup 1 3 9 11)
theorem t148912_ok : checkTreeNode 12 85 12 [2,1,11,7,9,10,5,0,6,8,4] [] [] t148912 = true := by
  decide +kernel
def t148911 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t148911_ok : checkTreeNode 12 85 12 [2,1,0,7,9,10,5,0,6,8,4] [11] [] t148911 = true := by
  decide +kernel
def t109571 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t109571_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,5,10,6,7,4] [] [] t109571 = true := by
  decide +kernel
def t109570 : CertTree := (.advance 9 11 t148924)
theorem t109570_ok : checkTreeNode 12 85 11 [2,1,0,8,10,9,5,0,6,7,4] [] [] t109570 = true := by
  dsimp only [t109570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148924_ok]
  decide +kernel
def t109569 : CertTree := (.conflictDup 1 3 9 11)
theorem t109569_ok : checkTreeNode 12 85 11 [2,1,10,8,0,9,5,0,6,7,4] [] [] t109569 = true := by
  decide +kernel
def t109568 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109568_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,5,0,6,7,4] [10] [] t109568 = true := by
  decide +kernel
def t109567 : CertTree := (.conflictDup 4 7 8 11)
theorem t109567_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,5,0,6,10,4] [] [] t109567 = true := by
  decide +kernel
def t109566 : CertTree := (.conflictDup 4 6 6 8)
theorem t109566_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,5,10,6,0,4] [] [] t109566 = true := by
  decide +kernel
def t109565 : CertTree := (.conflictDup 1 4 4 7)
theorem t109565_ok : checkTreeNode 12 85 11 [2,1,10,9,8,7,5,0,6,0,4] [] [] t109565 = true := by
  decide +kernel
def t109564 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109564_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,5,0,6,0,4] [10] [] t109564 = true := by
  decide +kernel
def t109563 : CertTree := (.conflictDup 6 8 8 10)
theorem t109563_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,5,10,6,9,4] [] [] t109563 = true := by
  decide +kernel
def t109562 : CertTree := (.branch false t148921 [(2,t148922),(7,t148923)])
theorem t109562_ok : checkTreeNode 12 85 11 [2,1,0,8,10,7,5,0,6,9,4] [] [] t109562 = true := by
  dsimp only [t109562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148921_ok,t148922_ok,t148923_ok]
  decide +kernel
def t109561 : CertTree := (.conflictDup 0 3 9 11)
theorem t109561_ok : checkTreeNode 12 85 11 [2,1,10,8,0,7,5,0,6,9,4] [] [] t109561 = true := by
  decide +kernel
def t109560 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109560_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,5,0,6,9,4] [10] [] t109560 = true := by
  decide +kernel
def t109559 : CertTree := (.conflictDup 4 6 8 10)
theorem t109559_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,5,0,6,10,4] [] [] t109559 = true := by
  decide +kernel
def t109558 : CertTree := (.conflictDup 4 6 7 9)
theorem t109558_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,5,10,6,0,4] [] [] t109558 = true := by
  decide +kernel
def t109557 : CertTree := (.conflictDup 0 4 4 7)
theorem t109557_ok : checkTreeNode 12 85 11 [2,1,10,8,9,7,5,0,6,0,4] [] [] t109557 = true := by
  decide +kernel
def t109556 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109556_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,5,0,6,0,4] [10] [] t109556 = true := by
  decide +kernel
def t109555 : CertTree := (.conflictDup 3 5 7 9)
theorem t109555_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,5,10,6,8,4] [] [] t109555 = true := by
  decide +kernel
def t109554 : CertTree := (.branch false t148918 [(2,t148919),(7,t148920)])
theorem t109554_ok : checkTreeNode 12 85 11 [2,1,0,9,7,10,5,0,6,8,4] [] [] t109554 = true := by
  dsimp only [t109554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148918_ok,t148919_ok,t148920_ok]
  decide +kernel
def t109553 : CertTree := (.dual 16 [(1,p 0x2e4a0e3c73143988),(1,p 0x2e4a0e3c73143188),(1,p 0x264a0e3c73143188)] [])
theorem t109553_ok : checkTreeNode 12 85 11 [2,1,10,9,7,0,5,0,6,8,4] [] [] t109553 = true := by
  decide +kernel
def t109552 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109552_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,5,0,6,8,4] [10] [] t109552 = true := by
  decide +kernel
def t109551 : CertTree := (.conflictDup 4 7 8 11)
theorem t109551_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,5,0,6,10,4] [] [] t109551 = true := by
  decide +kernel
def t109550 : CertTree := (.conflictDup 3 5 7 9)
theorem t109550_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,5,10,6,0,4] [] [] t109550 = true := by
  decide +kernel
def t109549 : CertTree := (.conflictDup 0 3 5 7)
theorem t109549_ok : checkTreeNode 12 85 11 [2,1,10,9,7,8,5,0,6,0,4] [] [] t109549 = true := by
  decide +kernel
def t109548 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109548_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,5,0,6,0,4] [10] [] t109548 = true := by
  decide +kernel
def t109547 : CertTree := (.branch false t148914 [(3,t148915),(7,t148916),(9,t148917)])
theorem t109547_ok : checkTreeNode 12 85 11 [2,1,9,0,7,8,5,0,6,0,4] [] [] t109547 = true := by
  dsimp only [t109547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148914_ok,t148915_ok,t148916_ok,t148917_ok]
  decide +kernel
def t109546 : CertTree := (.conflictDup 5 7 9 11)
theorem t109546_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,5,0,6,10,4] [] [] t109546 = true := by
  decide +kernel
def t109545 : CertTree := (.conflictDup 4 6 7 9)
theorem t109545_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,5,10,6,0,4] [] [] t109545 = true := by
  decide +kernel
def t109544 : CertTree := (.conflictDup 0 4 4 7)
theorem t109544_ok : checkTreeNode 12 85 11 [2,1,10,8,7,9,5,0,6,0,4] [] [] t109544 = true := by
  decide +kernel
def t109543 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109543_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,5,0,6,0,4] [10] [] t109543 = true := by
  decide +kernel
def t109542 : CertTree := (.conflictDup 3 5 7 9)
theorem t109542_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,5,10,6,8,4] [] [] t109542 = true := by
  decide +kernel
def t109541 : CertTree := (.branch false t148911 [(2,t148912),(7,t148913)])
theorem t109541_ok : checkTreeNode 12 85 11 [2,1,0,7,9,10,5,0,6,8,4] [] [] t109541 = true := by
  dsimp only [t109541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148911_ok,t148912_ok,t148913_ok]
  decide +kernel
def t109540 : CertTree := (.conflictDup 1 4 8 11)
theorem t109540_ok : checkTreeNode 12 85 11 [2,1,10,7,9,0,5,0,6,8,4] [] [] t109540 = true := by
  decide +kernel
def t109539 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109539_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,5,0,6,8,4] [10] [] t109539 = true := by
  decide +kernel
def t109538 : CertTree := (.conflictDup 3 5 8 10)
theorem t109538_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,5,0,6,10,4] [] [] t109538 = true := by
  decide +kernel
def t109537 : CertTree := (.conflictDup 3 5 7 9)
theorem t109537_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,5,10,6,0,4] [] [] t109537 = true := by
  decide +kernel
def t109536 : CertTree := (.conflictDup 0 3 5 7)
theorem t109536_ok : checkTreeNode 12 85 11 [2,1,10,7,9,8,5,0,6,0,4] [] [] t109536 = true := by
  decide +kernel
def t109535 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109535_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,5,0,6,0,4] [10] [] t109535 = true := by
  decide +kernel
def t109534 : CertTree := (.conflictDup 5 7 9 11)
theorem t109534_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,5,0,6,10,4] [] [] t109534 = true := by
  decide +kernel
def t109533 : CertTree := (.conflictDup 3 5 6 8)
theorem t109533_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,5,10,6,0,4] [] [] t109533 = true := by
  decide +kernel
def t109532 : CertTree := (.conflictDup 2 4 4 6)
theorem t109532_ok : checkTreeNode 12 85 11 [2,1,10,7,8,9,5,0,6,0,4] [] [] t109532 = true := by
  decide +kernel
def t109531 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109531_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,5,0,6,0,4] [10] [] t109531 = true := by
  decide +kernel
def t71774 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71774_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,5,9,6,7,4] [] [] t71774 = true := by
  decide +kernel
def t71773 : CertTree := (.conflictDup 4 6 8 11)
theorem t71773_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,5,0,6,7,4] [] [] t71773 = true := by
  decide +kernel
def t71772 : CertTree := (.conflictDup 3 5 8 11)
theorem t71772_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,5,0,6,7,4] [] [] t71772 = true := by
  decide +kernel
def t71771 : CertTree := (.dual 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x26420e3c63142108)] [])
theorem t71771_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,5,0,6,7,4] [] [] t71771 = true := by
  decide +kernel
def t71770 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t71770_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,5,0,6,7,4] [9] [] t71770 = true := by
  decide +kernel
def t71769 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71769_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,5,9,6,7,4] [] [] t71769 = true := by
  decide +kernel
def t71768 : CertTree := (.branch false t109568 [(2,t109569),(4,t109570),(7,t109571)])
theorem t71768_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,5,0,6,7,4] [] [] t71768 = true := by
  dsimp only [t71768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109568_ok,t109569_ok,t109570_ok,t109571_ok]
  decide +kernel
def t71767 : CertTree := (.conflictDup 3 5 8 11)
theorem t71767_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,5,0,6,7,4] [] [] t71767 = true := by
  decide +kernel
def t71766 : CertTree := (.conflictDup 2 4 8 11)
theorem t71766_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,5,0,6,7,4] [] [] t71766 = true := by
  decide +kernel
def t71765 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t71765_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,5,0,6,7,4] [9] [] t71765 = true := by
  decide +kernel
def t71764 : CertTree := (.conflictDup 4 6 8 10)
theorem t71764_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,5,0,6,9,4] [] [] t71764 = true := by
  decide +kernel
def t71763 : CertTree := (.conflictDup 4 6 7 9)
theorem t71763_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,5,9,6,0,4] [] [] t71763 = true := by
  decide +kernel
def t71762 : CertTree := (.branch false t109564 [(2,t109565),(7,t109566),(9,t109567)])
theorem t71762_ok : checkTreeNode 12 85 10 [2,1,0,9,8,7,5,0,6,0,4] [] [] t71762 = true := by
  dsimp only [t71762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109564_ok,t109565_ok,t109566_ok,t109567_ok]
  decide +kernel
def t71761 : CertTree := (.conflictDup 0 3 5 7)
theorem t71761_ok : checkTreeNode 12 85 10 [2,1,9,0,8,7,5,0,6,0,4] [] [] t71761 = true := by
  decide +kernel
def t71760 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71760_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,5,0,6,0,4] [9] [] t71760 = true := by
  decide +kernel
def t71759 : CertTree := (.branch false t109560 [(2,t109561),(4,t109562),(7,t109563)])
theorem t71759_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,5,0,6,9,4] [] [] t71759 = true := by
  dsimp only [t71759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109560_ok,t109561_ok,t109562_ok,t109563_ok]
  decide +kernel
def t71758 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71758_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,5,9,6,0,4] [] [] t71758 = true := by
  decide +kernel
def t71757 : CertTree := (.branch false t109556 [(2,t109557),(7,t109558),(9,t109559)])
theorem t71757_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,5,0,6,0,4] [] [] t71757 = true := by
  dsimp only [t71757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109556_ok,t109557_ok,t109558_ok,t109559_ok]
  decide +kernel
def t71756 : CertTree := (.conflictDup 0 3 5 7)
theorem t71756_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,5,0,6,0,4] [] [] t71756 = true := by
  decide +kernel
def t71755 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t71755_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,5,0,6,0,4] [9] [] t71755 = true := by
  decide +kernel
def t71754 : CertTree := (.conflictDup 6 8 8 10)
theorem t71754_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,5,9,6,8,4] [] [] t71754 = true := by
  decide +kernel
def t71753 : CertTree := (.conflictDup 5 7 8 10)
theorem t71753_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,5,0,6,8,4] [] [] t71753 = true := by
  decide +kernel
def t71752 : CertTree := (.branch false t109552 [(2,t109553),(5,t109554),(7,t109555)])
theorem t71752_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,5,0,6,8,4] [] [] t71752 = true := by
  dsimp only [t71752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109552_ok,t109553_ok,t109554_ok,t109555_ok]
  decide +kernel
def t71751 : CertTree := (.conflictDup 0 3 9 11)
theorem t71751_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,5,0,6,8,4] [] [] t71751 = true := by
  decide +kernel
def t71750 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t71750_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,5,0,6,8,4] [9] [] t71750 = true := by
  decide +kernel
def t71749 : CertTree := (.conflictDup 5 7 9 11)
theorem t71749_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,5,0,6,9,4] [] [] t71749 = true := by
  decide +kernel
def t71748 : CertTree := (.conflictDup 4 6 7 9)
theorem t71748_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,5,9,6,0,4] [] [] t71748 = true := by
  decide +kernel
def t71747 : CertTree := (.branch false t109548 [(2,t109549),(7,t109550),(9,t109551)])
theorem t71747_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,5,0,6,0,4] [] [] t71747 = true := by
  dsimp only [t71747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109548_ok,t109549_ok,t109550_ok,t109551_ok]
  decide +kernel
def t71746 : CertTree := (.advance 1 3 t109547)
theorem t71746_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,5,0,6,0,4] [] [] t71746 = true := by
  dsimp only [t71746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109547_ok]
  decide +kernel
def t71745 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71745_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,5,0,6,0,4] [9] [] t71745 = true := by
  decide +kernel
def t71744 : CertTree := (.conflictDup 3 5 8 10)
theorem t71744_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,5,0,6,9,4] [] [] t71744 = true := by
  decide +kernel
def t71743 : CertTree := (.conflictDup 3 5 7 9)
theorem t71743_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,5,9,6,0,4] [] [] t71743 = true := by
  decide +kernel
def t71742 : CertTree := (.branch false t109543 [(2,t109544),(7,t109545),(9,t109546)])
theorem t71742_ok : checkTreeNode 12 85 10 [2,1,0,8,7,9,5,0,6,0,4] [] [] t71742 = true := by
  dsimp only [t71742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109543_ok,t109544_ok,t109545_ok,t109546_ok]
  decide +kernel
def t71741 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t71741_ok : checkTreeNode 12 85 10 [2,1,9,8,7,0,5,0,6,0,4] [] [] t71741 = true := by
  decide +kernel
def t71740 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t71740_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,5,0,6,0,4] [9] [] t71740 = true := by
  decide +kernel
def t71739 : CertTree := (.conflictDup 6 8 8 10)
theorem t71739_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,5,9,6,8,4] [] [] t71739 = true := by
  decide +kernel
def t71738 : CertTree := (.conflictDup 5 7 8 10)
theorem t71738_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,5,0,6,8,4] [] [] t71738 = true := by
  decide +kernel
def t71737 : CertTree := (.branch false t109539 [(2,t109540),(5,t109541),(7,t109542)])
theorem t71737_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,5,0,6,8,4] [] [] t71737 = true := by
  dsimp only [t71737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109539_ok,t109540_ok,t109541_ok,t109542_ok]
  decide +kernel
def t71736 : CertTree := (.conflictDup 0 3 9 11)
theorem t71736_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,5,0,6,8,4] [] [] t71736 = true := by
  decide +kernel
def t71735 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t71735_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,5,0,6,8,4] [9] [] t71735 = true := by
  decide +kernel
def t71734 : CertTree := (.conflictDup 5 7 9 11)
theorem t71734_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,5,0,6,9,4] [] [] t71734 = true := by
  decide +kernel
def t71733 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71733_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,5,9,6,0,4] [] [] t71733 = true := by
  decide +kernel
def t71732 : CertTree := (.branch false t109535 [(2,t109536),(7,t109537),(9,t109538)])
theorem t71732_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,5,0,6,0,4] [] [] t71732 = true := by
  dsimp only [t71732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109535_ok,t109536_ok,t109537_ok,t109538_ok]
  decide +kernel
def t71731 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t71731_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,5,0,6,0,4] [] [] t71731 = true := by
  decide +kernel
def t71730 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t71730_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,5,0,6,0,4] [9] [] t71730 = true := by
  decide +kernel
def t71729 : CertTree := (.conflictDup 3 5 8 10)
theorem t71729_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,5,0,6,9,4] [] [] t71729 = true := by
  decide +kernel
def t71728 : CertTree := (.conflictDup 3 5 7 9)
theorem t71728_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,5,9,6,0,4] [] [] t71728 = true := by
  decide +kernel
def t71727 : CertTree := (.branch false t109531 [(2,t109532),(7,t109533),(9,t109534)])
theorem t71727_ok : checkTreeNode 12 85 10 [2,1,0,7,8,9,5,0,6,0,4] [] [] t71727 = true := by
  dsimp only [t71727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109531_ok,t109532_ok,t109533_ok,t109534_ok]
  decide +kernel
def t71726 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t71726_ok : checkTreeNode 12 85 10 [2,1,9,7,8,0,5,0,6,0,4] [] [] t71726 = true := by
  decide +kernel
def t71725 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t71725_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,5,0,6,0,4] [9] [] t71725 = true := by
  decide +kernel
def t38529 : CertTree := (.conflictDup 6 8 8 10)
theorem t38529_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,8,6,7,4] [] [] t38529 = true := by
  decide +kernel
def t38528 : CertTree := (.conflictDup 5 7 8 10)
theorem t38528_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,5,0,6,7,4] [] [] t38528 = true := by
  decide +kernel
def t38527 : CertTree := (.branch false t71770 [(2,t71771),(3,t71772),(5,t71773),(7,t71774)])
theorem t38527_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,5,0,6,7,4] [] [] t38527 = true := by
  dsimp only [t38527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71770_ok,t71771_ok,t71772_ok,t71773_ok,t71774_ok]
  decide +kernel
def t38526 : CertTree := (.branch false t71765 [(2,t71766),(4,t71767),(5,t71768),(7,t71769)])
theorem t38526_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,5,0,6,7,4] [] [] t38526 = true := by
  dsimp only [t38526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71765_ok,t71766_ok,t71767_ok,t71768_ok,t71769_ok]
  decide +kernel
def t38525 : CertTree := (.conflictDup 0 3 9 11)
theorem t38525_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,5,0,6,7,4] [] [] t38525 = true := by
  decide +kernel
def t38524 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t38524_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,0,6,7,4] [8] [] t38524 = true := by
  decide +kernel
def t38523 : CertTree := (.conflictDup 5 7 9 11)
theorem t38523_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,0,6,8,4] [] [] t38523 = true := by
  decide +kernel
def t38522 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38522_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,8,6,0,4] [] [] t38522 = true := by
  decide +kernel
def t38521 : CertTree := (.branch false t71760 [(2,t71761),(3,t71762),(7,t71763),(9,t71764)])
theorem t38521_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,5,0,6,0,4] [] [] t38521 = true := by
  dsimp only [t38521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71760_ok,t71761_ok,t71762_ok,t71763_ok,t71764_ok]
  decide +kernel
def t38520 : CertTree := (.branch false t71755 [(2,t71756),(4,t71757),(7,t71758),(9,t71759)])
theorem t38520_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,5,0,6,0,4] [] [] t38520 = true := by
  dsimp only [t38520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71755_ok,t71756_ok,t71757_ok,t71758_ok,t71759_ok]
  decide +kernel
def t38519 : CertTree := (.dual 10001 [(833,p 0x172d49264a0e21061e58841842082102),(834,p 0xb96a49325071e58841842082102),(833,p 0x2e5a924c841c6922106),(1667,p 0x294a)] [])
theorem t38519_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,5,0,6,0,4] [] [] t38519 = true := by
  decide +kernel
def t38518 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t38518_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,0,6,0,4] [8] [] t38518 = true := by
  decide +kernel
def t38517 : CertTree := (.branch false t71750 [(2,t71751),(3,t71752),(5,t71753),(7,t71754)])
theorem t38517_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,5,0,6,8,4] [] [] t38517 = true := by
  dsimp only [t38517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71750_ok,t71751_ok,t71752_ok,t71753_ok,t71754_ok]
  decide +kernel
def t38516 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38516_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,5,8,6,0,4] [] [] t38516 = true := by
  decide +kernel
def t38515 : CertTree := (.branch false t71745 [(2,t71746),(3,t71747),(7,t71748),(9,t71749)])
theorem t38515_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,5,0,6,0,4] [] [] t38515 = true := by
  dsimp only [t38515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71745_ok,t71746_ok,t71747_ok,t71748_ok,t71749_ok]
  decide +kernel
def t38514 : CertTree := (.branch false t71740 [(2,t71741),(5,t71742),(7,t71743),(9,t71744)])
theorem t38514_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,5,0,6,0,4] [] [] t38514 = true := by
  dsimp only [t38514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71740_ok,t71741_ok,t71742_ok,t71743_ok,t71744_ok]
  decide +kernel
def t38513 : CertTree := (.dual 5 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x14a508420318c)] [])
theorem t38513_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,5,0,6,0,4] [] [] t38513 = true := by
  decide +kernel
def t38512 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t38512_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,5,0,6,0,4] [8] [] t38512 = true := by
  decide +kernel
def t38511 : CertTree := (.branch false t71735 [(2,t71736),(4,t71737),(5,t71738),(7,t71739)])
theorem t38511_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,5,0,6,8,4] [] [] t38511 = true := by
  dsimp only [t38511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71735_ok,t71736_ok,t71737_ok,t71738_ok,t71739_ok]
  decide +kernel
def t38510 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38510_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,5,8,6,0,4] [] [] t38510 = true := by
  decide +kernel
def t38509 : CertTree := (.branch false t71730 [(2,t71731),(4,t71732),(7,t71733),(9,t71734)])
theorem t38509_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,5,0,6,0,4] [] [] t38509 = true := by
  dsimp only [t38509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71730_ok,t71731_ok,t71732_ok,t71733_ok,t71734_ok]
  decide +kernel
def t38508 : CertTree := (.branch false t71725 [(2,t71726),(5,t71727),(7,t71728),(9,t71729)])
theorem t38508_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,5,0,6,0,4] [] [] t38508 = true := by
  dsimp only [t38508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71725_ok,t71726_ok,t71727_ok,t71728_ok,t71729_ok]
  decide +kernel
def t38507 : CertTree := (.dual 10000 [(64,p 0x172d492e4a0e44f18a40c51852882942),(1019,p 0x5cb524b9283913c62902946),(63,p 0x5cb52499283913c62902946),(128,p 0x2e5a924c841c89e2948),(382,p 0x2e5a9244841c79a2948),(382,p 0x5a9421081a314a),(64,p 0x529421081a314a),(382,p 0x529421081a294a)] [])
theorem t38507_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,5,0,6,0,4] [] [] t38507 = true := by
  decide +kernel
def t38506 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t38506_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,5,0,6,0,4] [8] [] t38506 = true := by
  decide +kernel
def t19203 : CertTree := (.branch false t38524 [(2,t38525),(3,t38526),(4,t38527),(5,t38528),(7,t38529)])
theorem t19203_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,0,6,7,4] [] [] t19203 = true := by
  dsimp only [t19203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38524_ok,t38525_ok,t38526_ok,t38527_ok,t38528_ok,t38529_ok]
  decide +kernel
def t19202 : CertTree := (.dual 73 [(3,p 0x2e5a922d4816a3954cf2c518828c2),(1,p 0x2e5a922d4816a3933cd2c518828c2),(3,p 0x2e5a922d4816a3933cd2c518820c2),(1,p 0x172d4916a4113cd24418820c2),(2,p 0xb96a48f34b1c318818c2)] [])
theorem t19202_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,7,6,0,4] [] [] t19202 = true := by
  decide +kernel
def t19201 : CertTree := (.branch false t38518 [(2,t38519),(3,t38520),(4,t38521),(7,t38522),(9,t38523)])
theorem t19201_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,5,0,6,0,4] [] [] t19201 = true := by
  dsimp only [t19201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38518_ok,t38519_ok,t38520_ok,t38521_ok,t38522_ok,t38523_ok]
  decide +kernel
def t19200 : CertTree := (.branch false t38512 [(2,t38513),(3,t38514),(5,t38515),(7,t38516),(9,t38517)])
theorem t19200_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,5,0,6,0,4] [] [] t19200 = true := by
  dsimp only [t19200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38512_ok,t38513_ok,t38514_ok,t38515_ok,t38516_ok,t38517_ok]
  decide +kernel
def t19199 : CertTree := (.branch false t38506 [(2,t38507),(4,t38508),(5,t38509),(7,t38510),(9,t38511)])
theorem t19199_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,5,0,6,0,4] [] [] t19199 = true := by
  dsimp only [t19199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38506_ok,t38507_ok,t38508_ok,t38509_ok,t38510_ok,t38511_ok]
  decide +kernel
def t19198 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c79a58841842082102),(833,p 0xb96a49325071e6922106),(2500,p 0x1a294a),(833,p 0x294a)] [])
theorem t19198_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,5,0,6,0,4] [] [] t19198 = true := by
  decide +kernel
def t19197 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t19197_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,0,6,0,4] [7] [] t19197 = true := by
  decide +kernel
def t8877 : CertTree := (.dual 20 [(2,p 0x5d72d282689e68a41842082102),(1,p 0x5d525282289a58841842082102),(1,p 0x1725291e6962108),(2,p 0x5494a479a294a),(1,p 0xa52879a294a)] [])
theorem t8877_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,0,5,0,0,4] [] [] t8877 = true := by
  decide +kernel
def t8876 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f34518828c2),(1,p 0xbae5a504d13cd2c418820c2),(2,p 0xbae5a504513cd24418820c2),(3,p 0x2e5a5244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t8876_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,5,0,0,4] [6] [] t8876 = true := by
  decide +kernel
def t8874 : CertTree := (.branch false t19197 [(2,t19198),(3,t19199),(4,t19200),(5,t19201),(7,t19202),(9,t19203)])
theorem t8874_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,5,0,6,0,4] [] [] t8874 = true := by
  dsimp only [t8874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19197_ok,t19198_ok,t19199_ok,t19200_ok,t19201_ok,t19202_ok,t19203_ok]
  decide +kernel
end Pure12L85
