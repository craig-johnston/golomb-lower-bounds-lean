import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200154 : CertTree := (.conflictDup 6 8 8 11)
theorem t200154_ok : checkTreeNode 12 85 14 [3,1,0,9,8,7,13,5,6,10,2] [] [] t200154 = true := by
  decide +kernel
def t200153 : CertTree := (.conflictDup 1 4 7 11)
theorem t200153_ok : checkTreeNode 12 85 14 [3,1,13,9,8,7,0,5,6,10,2] [] [] t200153 = true := by
  decide +kernel
def t200152 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t200152_ok : checkTreeNode 12 85 14 [3,1,0,9,8,7,0,5,6,10,2] [13] [] t200152 = true := by
  decide +kernel
def t200151 : CertTree := (.conflictDup 6 8 8 11)
theorem t200151_ok : checkTreeNode 12 85 14 [3,1,0,7,8,9,13,5,6,10,2] [] [] t200151 = true := by
  decide +kernel
def t200150 : CertTree := (.conflictDup 1 4 7 10)
theorem t200150_ok : checkTreeNode 12 85 14 [3,1,13,7,8,9,0,5,6,10,2] [] [] t200150 = true := by
  decide +kernel
def t200149 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t200149_ok : checkTreeNode 12 85 14 [3,1,0,7,8,9,0,5,6,10,2] [13] [] t200149 = true := by
  decide +kernel
def t183223 : CertTree := (.branch false t200152 [(2,t200153),(6,t200154)])
theorem t183223_ok : checkTreeNode 12 85 13 [3,1,0,9,8,7,0,5,6,10,2] [] [] t183223 = true := by
  dsimp only [t183223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200152_ok,t200153_ok,t200154_ok]
  decide +kernel
def t183222 : CertTree := (.branch false t200149 [(2,t200150),(6,t200151)])
theorem t183222_ok : checkTreeNode 12 85 13 [3,1,0,7,8,9,0,5,6,10,2] [] [] t183222 = true := by
  dsimp only [t183222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200149_ok,t200150_ok,t200151_ok]
  decide +kernel
def t153181 : CertTree := (.advance 9 11 t183223)
theorem t153181_ok : checkTreeNode 12 85 12 [3,1,0,9,8,7,0,5,6,10,2] [] [] t153181 = true := by
  dsimp only [t153181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183223_ok]
  decide +kernel
def t153180 : CertTree := (.advance 9 11 t183222)
theorem t153180_ok : checkTreeNode 12 85 12 [3,1,0,7,8,9,0,5,6,10,2] [] [] t153180 = true := by
  dsimp only [t153180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183222_ok]
  decide +kernel
def t113542 : CertTree := (.advance 7 9 t153181)
theorem t113542_ok : checkTreeNode 12 85 11 [3,1,0,9,8,7,0,5,6,10,2] [] [] t113542 = true := by
  dsimp only [t113542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153181_ok]
  decide +kernel
def t113541 : CertTree := (.conflictDup 4 6 6 8)
theorem t113541_ok : checkTreeNode 12 85 11 [3,1,0,9,8,7,10,5,6,0,2] [] [] t113541 = true := by
  decide +kernel
def t113540 : CertTree := (.conflictDup 1 3 7 9)
theorem t113540_ok : checkTreeNode 12 85 11 [3,1,10,9,8,7,0,5,6,0,2] [] [] t113540 = true := by
  decide +kernel
def t113539 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113539_ok : checkTreeNode 12 85 11 [3,1,0,9,8,7,0,5,6,0,2] [10] [] t113539 = true := by
  decide +kernel
def t113538 : CertTree := (.conflictDup 4 6 8 10)
theorem t113538_ok : checkTreeNode 12 85 11 [3,1,0,8,9,7,0,5,6,10,2] [] [] t113538 = true := by
  decide +kernel
def t113537 : CertTree := (.conflictDup 3 5 5 7)
theorem t113537_ok : checkTreeNode 12 85 11 [3,1,0,8,9,7,10,5,6,0,2] [] [] t113537 = true := by
  decide +kernel
def t113536 : CertTree := (.conflictDup 1 3 7 9)
theorem t113536_ok : checkTreeNode 12 85 11 [3,1,10,8,9,7,0,5,6,0,2] [] [] t113536 = true := by
  decide +kernel
def t113535 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113535_ok : checkTreeNode 12 85 11 [3,1,0,8,9,7,0,5,6,0,2] [10] [] t113535 = true := by
  decide +kernel
def t113534 : CertTree := (.conflictDup 3 5 8 10)
theorem t113534_ok : checkTreeNode 12 85 11 [3,1,0,9,7,8,0,5,6,10,2] [] [] t113534 = true := by
  decide +kernel
def t113533 : CertTree := (.conflictDup 4 6 6 8)
theorem t113533_ok : checkTreeNode 12 85 11 [3,1,0,9,7,8,10,5,6,0,2] [] [] t113533 = true := by
  decide +kernel
def t113532 : CertTree := (.conflictDup 1 3 7 9)
theorem t113532_ok : checkTreeNode 12 85 11 [3,1,10,9,7,8,0,5,6,0,2] [] [] t113532 = true := by
  decide +kernel
def t113531 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113531_ok : checkTreeNode 12 85 11 [3,1,0,9,7,8,0,5,6,0,2] [10] [] t113531 = true := by
  decide +kernel
def t113530 : CertTree := (.conflictDup 4 6 8 10)
theorem t113530_ok : checkTreeNode 12 85 11 [3,1,0,8,7,9,0,5,6,10,2] [] [] t113530 = true := by
  decide +kernel
def t113529 : CertTree := (.conflictDup 3 5 6 8)
theorem t113529_ok : checkTreeNode 12 85 11 [3,1,0,8,7,9,10,5,6,0,2] [] [] t113529 = true := by
  decide +kernel
def t113528 : CertTree := (.conflictDup 1 3 7 9)
theorem t113528_ok : checkTreeNode 12 85 11 [3,1,10,8,7,9,0,5,6,0,2] [] [] t113528 = true := by
  decide +kernel
def t113527 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113527_ok : checkTreeNode 12 85 11 [3,1,0,8,7,9,0,5,6,0,2] [10] [] t113527 = true := by
  decide +kernel
def t113526 : CertTree := (.conflictDup 3 5 8 10)
theorem t113526_ok : checkTreeNode 12 85 11 [3,1,0,7,9,8,0,5,6,10,2] [] [] t113526 = true := by
  decide +kernel
def t113525 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t113525_ok : checkTreeNode 12 85 11 [3,1,0,7,9,8,10,5,6,0,2] [] [] t113525 = true := by
  decide +kernel
def t113524 : CertTree := (.conflictDup 1 3 7 9)
theorem t113524_ok : checkTreeNode 12 85 11 [3,1,10,7,9,8,0,5,6,0,2] [] [] t113524 = true := by
  decide +kernel
def t113523 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113523_ok : checkTreeNode 12 85 11 [3,1,0,7,9,8,0,5,6,0,2] [10] [] t113523 = true := by
  decide +kernel
def t113522 : CertTree := (.advance 7 9 t153180)
theorem t113522_ok : checkTreeNode 12 85 11 [3,1,0,7,8,9,0,5,6,10,2] [] [] t113522 = true := by
  dsimp only [t113522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153180_ok]
  decide +kernel
def t113521 : CertTree := (.conflictDup 3 5 6 8)
theorem t113521_ok : checkTreeNode 12 85 11 [3,1,0,7,8,9,10,5,6,0,2] [] [] t113521 = true := by
  decide +kernel
def t113520 : CertTree := (.conflictDup 1 3 7 9)
theorem t113520_ok : checkTreeNode 12 85 11 [3,1,10,7,8,9,0,5,6,0,2] [] [] t113520 = true := by
  decide +kernel
def t113519 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113519_ok : checkTreeNode 12 85 11 [3,1,0,7,8,9,0,5,6,0,2] [10] [] t113519 = true := by
  decide +kernel
def t74752 : CertTree := (.conflictDup 7 9 9 11)
theorem t74752_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,0,5,6,9,2] [] [] t74752 = true := by
  decide +kernel
def t74751 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74751_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,9,5,6,0,2] [] [] t74751 = true := by
  decide +kernel
def t74750 : CertTree := (.branch false t113539 [(2,t113540),(6,t113541),(9,t113542)])
theorem t74750_ok : checkTreeNode 12 85 10 [3,1,0,9,8,7,0,5,6,0,2] [] [] t74750 = true := by
  dsimp only [t74750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113539_ok,t113540_ok,t113541_ok,t113542_ok]
  decide +kernel
def t74749 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468a41852082102),(2,p 0x16a50739c2108)] [])
theorem t74749_ok : checkTreeNode 12 85 10 [3,1,9,0,8,7,0,5,6,0,2] [] [] t74749 = true := by
  decide +kernel
def t74748 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t74748_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,0,5,6,0,2] [9] [] t74748 = true := by
  decide +kernel
def t74747 : CertTree := (.conflictDup 7 9 9 11)
theorem t74747_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,0,5,6,9,2] [] [] t74747 = true := by
  decide +kernel
def t74746 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74746_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,9,5,6,0,2] [] [] t74746 = true := by
  decide +kernel
def t74745 : CertTree := (.branch false t113535 [(2,t113536),(6,t113537),(9,t113538)])
theorem t74745_ok : checkTreeNode 12 85 10 [3,1,0,8,9,7,0,5,6,0,2] [] [] t74745 = true := by
  dsimp only [t74745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113535_ok,t113536_ok,t113537_ok,t113538_ok]
  decide +kernel
def t74744 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t74744_ok : checkTreeNode 12 85 10 [3,1,9,8,0,7,0,5,6,0,2] [] [] t74744 = true := by
  decide +kernel
def t74743 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74743_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,0,5,6,0,2] [9] [] t74743 = true := by
  decide +kernel
def t74742 : CertTree := (.conflictDup 7 9 9 11)
theorem t74742_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,0,5,6,9,2] [] [] t74742 = true := by
  decide +kernel
def t74741 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74741_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,9,5,6,0,2] [] [] t74741 = true := by
  decide +kernel
def t74740 : CertTree := (.branch false t113531 [(2,t113532),(6,t113533),(9,t113534)])
theorem t74740_ok : checkTreeNode 12 85 10 [3,1,0,9,7,8,0,5,6,0,2] [] [] t74740 = true := by
  dsimp only [t74740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113531_ok,t113532_ok,t113533_ok,t113534_ok]
  decide +kernel
def t74739 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468a41852082102),(2,p 0x16a50739c2108)] [])
theorem t74739_ok : checkTreeNode 12 85 10 [3,1,9,0,7,8,0,5,6,0,2] [] [] t74739 = true := by
  decide +kernel
def t74738 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t74738_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,0,5,6,0,2] [9] [] t74738 = true := by
  decide +kernel
def t74737 : CertTree := (.conflictDup 7 9 9 11)
theorem t74737_ok : checkTreeNode 12 85 10 [3,1,0,8,7,0,0,5,6,9,2] [] [] t74737 = true := by
  decide +kernel
def t74736 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t74736_ok : checkTreeNode 12 85 10 [3,1,0,8,7,0,9,5,6,0,2] [] [] t74736 = true := by
  decide +kernel
def t74735 : CertTree := (.branch false t113527 [(2,t113528),(6,t113529),(9,t113530)])
theorem t74735_ok : checkTreeNode 12 85 10 [3,1,0,8,7,9,0,5,6,0,2] [] [] t74735 = true := by
  dsimp only [t74735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113527_ok,t113528_ok,t113529_ok,t113530_ok]
  decide +kernel
def t74734 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t74734_ok : checkTreeNode 12 85 10 [3,1,9,8,7,0,0,5,6,0,2] [] [] t74734 = true := by
  decide +kernel
def t74733 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t74733_ok : checkTreeNode 12 85 10 [3,1,0,8,7,0,0,5,6,0,2] [9] [] t74733 = true := by
  decide +kernel
def t74732 : CertTree := (.conflictDup 7 9 9 11)
theorem t74732_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,0,5,6,9,2] [] [] t74732 = true := by
  decide +kernel
def t74731 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74731_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,9,5,6,0,2] [] [] t74731 = true := by
  decide +kernel
def t74730 : CertTree := (.branch false t113523 [(2,t113524),(6,t113525),(9,t113526)])
theorem t74730_ok : checkTreeNode 12 85 10 [3,1,0,7,9,8,0,5,6,0,2] [] [] t74730 = true := by
  dsimp only [t74730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113523_ok,t113524_ok,t113525_ok,t113526_ok]
  decide +kernel
def t74729 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t74729_ok : checkTreeNode 12 85 10 [3,1,9,7,0,8,0,5,6,0,2] [] [] t74729 = true := by
  decide +kernel
def t74728 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74728_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,0,5,6,0,2] [9] [] t74728 = true := by
  decide +kernel
def t74727 : CertTree := (.conflictDup 7 9 9 11)
theorem t74727_ok : checkTreeNode 12 85 10 [3,1,0,7,8,0,0,5,6,9,2] [] [] t74727 = true := by
  decide +kernel
def t74726 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t74726_ok : checkTreeNode 12 85 10 [3,1,0,7,8,0,9,5,6,0,2] [] [] t74726 = true := by
  decide +kernel
def t74725 : CertTree := (.branch false t113519 [(2,t113520),(6,t113521),(9,t113522)])
theorem t74725_ok : checkTreeNode 12 85 10 [3,1,0,7,8,9,0,5,6,0,2] [] [] t74725 = true := by
  dsimp only [t74725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113519_ok,t113520_ok,t113521_ok,t113522_ok]
  decide +kernel
def t74724 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t74724_ok : checkTreeNode 12 85 10 [3,1,9,7,8,0,0,5,6,0,2] [] [] t74724 = true := by
  decide +kernel
def t74723 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t74723_ok : checkTreeNode 12 85 10 [3,1,0,7,8,0,0,5,6,0,2] [9] [] t74723 = true := by
  decide +kernel
def t40234 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t40234_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,0,5,6,8,2] [] [] t40234 = true := by
  decide +kernel
def t40233 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40233_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,8,5,6,0,2] [] [] t40233 = true := by
  decide +kernel
def t40232 : CertTree := (.branch false t74748 [(2,t74749),(3,t74750),(6,t74751),(9,t74752)])
theorem t40232_ok : checkTreeNode 12 85 9 [3,1,0,0,8,7,0,5,6,0,2] [] [] t40232 = true := by
  dsimp only [t40232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74748_ok,t74749_ok,t74750_ok,t74751_ok,t74752_ok]
  decide +kernel
def t40231 : CertTree := (.branch false t74743 [(2,t74744),(4,t74745),(6,t74746),(9,t74747)])
theorem t40231_ok : checkTreeNode 12 85 9 [3,1,0,8,0,7,0,5,6,0,2] [] [] t40231 = true := by
  dsimp only [t40231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74743_ok,t74744_ok,t74745_ok,t74746_ok,t74747_ok]
  decide +kernel
def t40230 : CertTree := (.dual 10003 [(1053,p 0x172d4916a41324e61e68a41852082102),(526,p 0xb94a4911ce61a2108),(526,p 0x5a941ce71a2108),(527,p 0x5a941ce7162108)] [])
theorem t40230_ok : checkTreeNode 12 85 9 [3,1,8,0,0,7,0,5,6,0,2] [] [] t40230 = true := by
  decide +kernel
def t40229 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t40229_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,0,5,6,0,2] [8] [] t40229 = true := by
  decide +kernel
def t40228 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t40228_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,0,5,6,8,2] [] [] t40228 = true := by
  decide +kernel
def t40227 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40227_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,8,5,6,0,2] [] [] t40227 = true := by
  decide +kernel
def t40226 : CertTree := (.branch false t74738 [(2,t74739),(3,t74740),(6,t74741),(9,t74742)])
theorem t40226_ok : checkTreeNode 12 85 9 [3,1,0,0,7,8,0,5,6,0,2] [] [] t40226 = true := by
  dsimp only [t40226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74738_ok,t74739_ok,t74740_ok,t74741_ok,t74742_ok]
  decide +kernel
def t40225 : CertTree := (.branch false t74733 [(2,t74734),(5,t74735),(6,t74736),(9,t74737)])
theorem t40225_ok : checkTreeNode 12 85 9 [3,1,0,8,7,0,0,5,6,0,2] [] [] t40225 = true := by
  dsimp only [t40225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74733_ok,t74734_ok,t74735_ok,t74736_ok,t74737_ok]
  decide +kernel
def t40224 : CertTree := (.dual 9998 [(833,p 0x172d4916a41344831468a41852082902),(1667,p 0x16a5113463142108),(833,p 0x5a943c63182108)] [])
theorem t40224_ok : checkTreeNode 12 85 9 [3,1,8,0,7,0,0,5,6,0,2] [] [] t40224 = true := by
  decide +kernel
def t40223 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t40223_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,0,5,6,0,2] [8] [] t40223 = true := by
  decide +kernel
def t40222 : CertTree := (.dual 5 [(1,p 0x2679a314824418818c2),(1,p 0x79a294a)] [])
theorem t40222_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,0,5,6,8,2] [] [] t40222 = true := by
  decide +kernel
def t40221 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40221_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,8,5,6,0,2] [] [] t40221 = true := by
  decide +kernel
def t40220 : CertTree := (.branch false t74728 [(2,t74729),(4,t74730),(6,t74731),(9,t74732)])
theorem t40220_ok : checkTreeNode 12 85 9 [3,1,0,7,0,8,0,5,6,0,2] [] [] t40220 = true := by
  dsimp only [t40220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74728_ok,t74729_ok,t74730_ok,t74731_ok,t74732_ok]
  decide +kernel
def t40219 : CertTree := (.branch false t74723 [(2,t74724),(5,t74725),(6,t74726),(9,t74727)])
theorem t40219_ok : checkTreeNode 12 85 9 [3,1,0,7,8,0,0,5,6,0,2] [] [] t40219 = true := by
  dsimp only [t40219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74723_ok,t74724_ok,t74725_ok,t74726_ok,t74727_ok]
  decide +kernel
def t40218 : CertTree := (.dual 48 [(2,p 0x172d4916a4174d11ca40c51852882942),(1,p 0x5cb5245a904d13c62902946),(2,p 0x2e5a922d482289e3148),(3,p 0x172d492279a2948),(1,p 0xb52879a294a)] [])
theorem t40218_ok : checkTreeNode 12 85 9 [3,1,8,7,0,0,0,5,6,0,2] [] [] t40218 = true := by
  decide +kernel
def t40217 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t40217_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,0,5,6,0,2] [8] [] t40217 = true := by
  decide +kernel
def t19811 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t19811_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,0,5,6,7,2] [] [] t19811 = true := by
  decide +kernel
def t19810 : CertTree := (.dual 73 [(3,p 0x2e5a922d4816a3954cf2c518828c2),(1,p 0x2e5a922d4816a3933cd2c518828c2),(3,p 0x2e5a922d4816a3933cd2c518820c2),(1,p 0x172d4916a4113cd24418820c2),(2,p 0xb96a48f34b1c318818c2)] [])
theorem t19810_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,7,5,6,0,2] [] [] t19810 = true := by
  decide +kernel
def t19809 : CertTree := (.branch false t40229 [(2,t40230),(3,t40231),(4,t40232),(6,t40233),(9,t40234)])
theorem t19809_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,0,5,6,0,2] [] [] t19809 = true := by
  dsimp only [t19809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40229_ok,t40230_ok,t40231_ok,t40232_ok,t40233_ok,t40234_ok]
  decide +kernel
def t19808 : CertTree := (.branch false t40223 [(2,t40224),(3,t40225),(5,t40226),(6,t40227),(9,t40228)])
theorem t19808_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,0,5,6,0,2] [] [] t19808 = true := by
  dsimp only [t19808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40223_ok,t40224_ok,t40225_ok,t40226_ok,t40227_ok,t40228_ok]
  decide +kernel
def t19807 : CertTree := (.branch false t40217 [(2,t40218),(4,t40219),(5,t40220),(6,t40221),(9,t40222)])
theorem t19807_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,0,5,6,0,2] [] [] t19807 = true := by
  dsimp only [t19807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40217_ok,t40218_ok,t40219_ok,t40220_ok,t40221_ok,t40222_ok]
  decide +kernel
def t19806 : CertTree := (.conflictDup 0 3 7 9)
theorem t19806_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,0,5,6,0,2] [] [] t19806 = true := by
  decide +kernel
def t19805 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d344f34518828c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904513cd24418820c2),(3,p 0x2e5a9244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t19805_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,0,5,6,0,2] [7] [] t19805 = true := by
  decide +kernel
def t9090 : CertTree := (.dual 10001 [(1667,p 0x5cb5249a279a58841842082102),(1666,p 0xb52889e6962108),(3334,p 0x2279a294a)] [])
theorem t9090_ok : checkTreeNode 12 85 7 [3,1,6,0,0,0,0,0,5,0,2] [] [] t9090 = true := by
  decide +kernel
def t9089 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f34518828c2),(1,p 0xb96a4974d13cd2c418820c2),(2,p 0xb96a4974513cd24418820c2),(3,p 0xb96a49144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t9089_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,0,5,0,2] [6] [] t9089 = true := by
  decide +kernel
def t9087 : CertTree := (.branch false t19805 [(2,t19806),(3,t19807),(4,t19808),(5,t19809),(6,t19810),(9,t19811)])
theorem t9087_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,5,6,0,2] [] [] t9087 = true := by
  dsimp only [t9087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19805_ok,t19806_ok,t19807_ok,t19808_ok,t19809_ok,t19810_ok,t19811_ok]
  decide +kernel
end Pure12L85
