import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186603 : CertTree := (.conflictDup 6 8 8 11)
theorem t186603_ok : checkTreeNode 12 85 14 [1,2,0,10,8,4,7,13,6,9,5] [] [] t186603 = true := by
  decide +kernel
def t186602 : CertTree := (.conflictDup 1 3 8 10)
theorem t186602_ok : checkTreeNode 12 85 14 [1,2,13,10,8,4,7,0,6,9,5] [] [] t186602 = true := by
  decide +kernel
def t186601 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186601_ok : checkTreeNode 12 85 14 [1,2,0,10,8,4,7,0,6,9,5] [13] [] t186601 = true := by
  decide +kernel
def t157770 : CertTree := (.branch false t186601 [(2,t186602),(7,t186603)])
theorem t157770_ok : checkTreeNode 12 85 13 [1,2,0,10,8,4,7,0,6,9,5] [] [] t157770 = true := by
  dsimp only [t157770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186601_ok,t186602_ok,t186603_ok]
  decide +kernel
def t157769 : CertTree := (.conflictDup 4 7 7 10)
theorem t157769_ok : checkTreeNode 12 85 13 [1,2,0,10,7,4,12,9,6,8,5] [] [] t157769 = true := by
  decide +kernel
def t157768 : CertTree := (.conflictDup 1 3 8 10)
theorem t157768_ok : checkTreeNode 12 85 13 [1,2,12,10,7,4,0,9,6,8,5] [] [] t157768 = true := by
  decide +kernel
def t157767 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157767_ok : checkTreeNode 12 85 13 [1,2,0,10,7,4,0,9,6,8,5] [12] [] t157767 = true := by
  decide +kernel
def t117906 : CertTree := (.advance 4 6 t157770)
theorem t117906_ok : checkTreeNode 12 85 12 [1,2,0,10,8,4,7,0,6,9,5] [] [] t117906 = true := by
  dsimp only [t117906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157770_ok]
  decide +kernel
def t117905 : CertTree := (.branch false t157767 [(2,t157768),(6,t157769)])
theorem t117905_ok : checkTreeNode 12 85 12 [1,2,0,10,7,4,0,9,6,8,5] [] [] t117905 = true := by
  dsimp only [t117905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157767_ok,t157768_ok,t157769_ok]
  decide +kernel
def t79745 : CertTree := (.conflictDup 6 8 8 11)
theorem t79745_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,10,8,6,7,5] [] [] t79745 = true := by
  decide +kernel
def t79744 : CertTree := (.conflictDup 4 6 7 9)
theorem t79744_ok : checkTreeNode 12 85 11 [1,2,0,9,10,4,0,8,6,7,5] [] [] t79744 = true := by
  decide +kernel
def t79743 : CertTree := (.conflictDup 1 3 9 11)
theorem t79743_ok : checkTreeNode 12 85 11 [1,2,10,9,0,4,0,8,6,7,5] [] [] t79743 = true := by
  decide +kernel
def t79742 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79742_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,0,8,6,7,5] [10] [] t79742 = true := by
  decide +kernel
def t79741 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79741_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,10,9,6,7,5] [] [] t79741 = true := by
  decide +kernel
def t79740 : CertTree := (.conflictDup 3 5 8 11)
theorem t79740_ok : checkTreeNode 12 85 11 [1,2,0,8,10,4,0,9,6,7,5] [] [] t79740 = true := by
  decide +kernel
def t79739 : CertTree := (.conflictDup 1 3 9 11)
theorem t79739_ok : checkTreeNode 12 85 11 [1,2,10,8,0,4,0,9,6,7,5] [] [] t79739 = true := by
  decide +kernel
def t79738 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79738_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,0,9,6,7,5] [10] [] t79738 = true := by
  decide +kernel
def t79737 : CertTree := (.conflictDup 5 7 9 11)
theorem t79737_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,10,7,6,9,5] [] [] t79737 = true := by
  decide +kernel
def t79736 : CertTree := (.conflictDup 3 6 7 10)
theorem t79736_ok : checkTreeNode 12 85 11 [1,2,0,10,8,4,0,7,6,9,5] [] [] t79736 = true := by
  decide +kernel
def t79735 : CertTree := (.conflictDup 0 3 7 9)
theorem t79735_ok : checkTreeNode 12 85 11 [1,2,10,0,8,4,0,7,6,9,5] [] [] t79735 = true := by
  decide +kernel
def t79734 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79734_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,0,7,6,9,5] [10] [] t79734 = true := by
  decide +kernel
def t79733 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t79733_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,7,10,6,8,5] [] [] t79733 = true := by
  decide +kernel
def t79732 : CertTree := (.conflictDup 3 5 8 11)
theorem t79732_ok : checkTreeNode 12 85 11 [1,2,0,9,10,4,7,0,6,8,5] [] [] t79732 = true := by
  decide +kernel
def t79731 : CertTree := (.conflictDup 0 3 9 11)
theorem t79731_ok : checkTreeNode 12 85 11 [1,2,10,9,0,4,7,0,6,8,5] [] [] t79731 = true := by
  decide +kernel
def t79730 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79730_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,7,0,6,8,5] [10] [] t79730 = true := by
  decide +kernel
def t79729 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t79729_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,7,10,6,9,5] [] [] t79729 = true := by
  decide +kernel
def t79728 : CertTree := (.advance 5 7 t117906)
theorem t79728_ok : checkTreeNode 12 85 11 [1,2,0,10,8,4,7,0,6,9,5] [] [] t79728 = true := by
  dsimp only [t79728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117906_ok]
  decide +kernel
def t79727 : CertTree := (.conflictDup 1 3 4 6)
theorem t79727_ok : checkTreeNode 12 85 11 [1,2,10,0,8,4,7,0,6,9,5] [] [] t79727 = true := by
  decide +kernel
def t79726 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t79726_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,7,0,6,9,5] [10] [] t79726 = true := by
  decide +kernel
def t79725 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79725_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,7,10,6,9,5] [] [] t79725 = true := by
  decide +kernel
def t79724 : CertTree := (.conflictDup 4 6 9 11)
theorem t79724_ok : checkTreeNode 12 85 11 [1,2,0,8,10,4,7,0,6,9,5] [] [] t79724 = true := by
  decide +kernel
def t79723 : CertTree := (.conflictDup 1 4 8 11)
theorem t79723_ok : checkTreeNode 12 85 11 [1,2,10,8,0,4,7,0,6,9,5] [] [] t79723 = true := by
  decide +kernel
def t79722 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79722_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,7,0,6,9,5] [10] [] t79722 = true := by
  decide +kernel
def t79721 : CertTree := (.conflictDup 6 8 8 11)
theorem t79721_ok : checkTreeNode 12 85 11 [1,2,0,0,7,4,10,9,6,8,5] [] [] t79721 = true := by
  decide +kernel
def t79720 : CertTree := (.advance 4 6 t117905)
theorem t79720_ok : checkTreeNode 12 85 11 [1,2,0,10,7,4,0,9,6,8,5] [] [] t79720 = true := by
  dsimp only [t79720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117905_ok]
  decide +kernel
def t79719 : CertTree := (.conflictDup 0 3 9 11)
theorem t79719_ok : checkTreeNode 12 85 11 [1,2,10,0,7,4,0,9,6,8,5] [] [] t79719 = true := by
  decide +kernel
def t79718 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79718_ok : checkTreeNode 12 85 11 [1,2,0,0,7,4,0,9,6,8,5] [10] [] t79718 = true := by
  decide +kernel
def t79717 : CertTree := (.conflictDup 3 5 7 9)
theorem t79717_ok : checkTreeNode 12 85 11 [1,2,0,9,7,4,0,10,6,8,5] [] [] t79717 = true := by
  decide +kernel
def t79716 : CertTree := (.conflictDup 5 7 8 10)
theorem t79716_ok : checkTreeNode 12 85 11 [1,2,0,9,7,4,10,0,6,8,5] [] [] t79716 = true := by
  decide +kernel
def t79715 : CertTree := (.conflictDup 0 3 9 11)
theorem t79715_ok : checkTreeNode 12 85 11 [1,2,10,9,7,4,0,0,6,8,5] [] [] t79715 = true := by
  decide +kernel
def t79714 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t79714_ok : checkTreeNode 12 85 11 [1,2,0,9,7,4,0,0,6,8,5] [10] [] t79714 = true := by
  decide +kernel
def t79713 : CertTree := (.conflictDup 6 8 8 11)
theorem t79713_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,10,9,6,8,5] [] [] t79713 = true := by
  decide +kernel
def t79712 : CertTree := (.conflictDup 4 6 8 10)
theorem t79712_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,0,9,6,8,5] [] [] t79712 = true := by
  decide +kernel
def t79711 : CertTree := (.conflictDup 0 3 9 11)
theorem t79711_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,0,9,6,8,5] [] [] t79711 = true := by
  decide +kernel
def t79710 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79710_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,0,9,6,8,5] [10] [] t79710 = true := by
  decide +kernel
def t79709 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79709_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,8,10,6,9,5] [] [] t79709 = true := by
  decide +kernel
def t79708 : CertTree := (.conflictDup 4 6 9 11)
theorem t79708_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,8,0,6,9,5] [] [] t79708 = true := by
  decide +kernel
def t79707 : CertTree := (.conflictDup 0 4 8 11)
theorem t79707_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,8,0,6,9,5] [] [] t79707 = true := by
  decide +kernel
def t79706 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79706_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,8,0,6,9,5] [10] [] t79706 = true := by
  decide +kernel
def t43904 : CertTree := (.conflictDup 5 7 8 10)
theorem t43904_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,9,8,6,7,5] [] [] t43904 = true := by
  decide +kernel
def t43903 : CertTree := (.conflictDup 4 6 8 10)
theorem t43903_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,0,8,6,7,5] [] [] t43903 = true := by
  decide +kernel
def t43902 : CertTree := (.branch false t79742 [(2,t79743),(4,t79744),(6,t79745)])
theorem t43902_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,0,8,6,7,5] [] [] t43902 = true := by
  dsimp only [t43902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79742_ok,t79743_ok,t79744_ok,t79745_ok]
  decide +kernel
def t43901 : CertTree := (.conflictDup 0 3 9 11)
theorem t43901_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,0,8,6,7,5] [] [] t43901 = true := by
  decide +kernel
def t43900 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t43900_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,0,8,6,7,5] [9] [] t43900 = true := by
  decide +kernel
def t43899 : CertTree := (.branch false t79738 [(2,t79739),(4,t79740),(6,t79741)])
theorem t43899_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,9,6,7,5] [] [] t43899 = true := by
  dsimp only [t43899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79738_ok,t79739_ok,t79740_ok,t79741_ok]
  decide +kernel
def t43898 : CertTree := (.conflictDup 5 7 8 10)
theorem t43898_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,9,0,6,7,5] [] [] t43898 = true := by
  decide +kernel
def t43897 : CertTree := (.conflictDup 4 6 8 10)
theorem t43897_ok : checkTreeNode 12 85 10 [1,2,0,8,9,4,0,0,6,7,5] [] [] t43897 = true := by
  decide +kernel
def t43896 : CertTree := (.conflictDup 0 3 9 11)
theorem t43896_ok : checkTreeNode 12 85 10 [1,2,9,8,0,4,0,0,6,7,5] [] [] t43896 = true := by
  decide +kernel
def t43895 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43895_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,0,6,7,5] [9] [] t43895 = true := by
  decide +kernel
def t43894 : CertTree := (.branch false t79734 [(2,t79735),(3,t79736),(6,t79737)])
theorem t43894_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,0,7,6,9,5] [] [] t43894 = true := by
  dsimp only [t43894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79734_ok,t79735_ok,t79736_ok,t79737_ok]
  decide +kernel
def t43893 : CertTree := (.conflictDup 5 7 7 9)
theorem t43893_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,9,7,6,0,5] [] [] t43893 = true := by
  decide +kernel
def t43892 : CertTree := (.dual 9998 [(417,p 0xb96a48b520b94730939441c834618830c2),(416,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t43892_ok : checkTreeNode 12 85 10 [1,2,0,9,8,4,0,7,6,0,5] [] [] t43892 = true := by
  decide +kernel
def t43891 : CertTree := (.conflictDup 0 3 4 6)
theorem t43891_ok : checkTreeNode 12 85 10 [1,2,9,0,8,4,0,7,6,0,5] [] [] t43891 = true := by
  decide +kernel
def t43890 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t43890_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,0,7,6,0,5] [9] [] t43890 = true := by
  decide +kernel
def t43889 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t43889_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,7,9,6,8,5] [] [] t43889 = true := by
  decide +kernel
def t43888 : CertTree := (.conflictDup 4 6 9 11)
theorem t43888_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,7,0,6,8,5] [] [] t43888 = true := by
  decide +kernel
def t43887 : CertTree := (.branch false t79730 [(2,t79731),(4,t79732),(7,t79733)])
theorem t43887_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,7,0,6,8,5] [] [] t43887 = true := by
  dsimp only [t43887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79730_ok,t79731_ok,t79732_ok,t79733_ok]
  decide +kernel
def t43886 : CertTree := (.conflictDup 1 3 5 7)
theorem t43886_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,7,0,6,8,5] [] [] t43886 = true := by
  decide +kernel
def t43885 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t43885_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,7,0,6,8,5] [9] [] t43885 = true := by
  decide +kernel
def t43884 : CertTree := (.branch false t79726 [(2,t79727),(3,t79728),(7,t79729)])
theorem t43884_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,7,0,6,9,5] [] [] t43884 = true := by
  dsimp only [t43884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79726_ok,t79727_ok,t79728_ok,t79729_ok]
  decide +kernel
def t43883 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t43883_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,7,9,6,0,5] [] [] t43883 = true := by
  decide +kernel
def t43882 : CertTree := (.dual 42 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb524b948389418420a34618830c2)] [])
theorem t43882_ok : checkTreeNode 12 85 10 [1,2,0,9,8,4,7,0,6,0,5] [] [] t43882 = true := by
  decide +kernel
def t43881 : CertTree := (.conflictDup 1 3 5 7)
theorem t43881_ok : checkTreeNode 12 85 10 [1,2,9,0,8,4,7,0,6,0,5] [] [] t43881 = true := by
  decide +kernel
def t43880 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t43880_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,7,0,6,0,5] [9] [] t43880 = true := by
  decide +kernel
def t43879 : CertTree := (.branch false t79722 [(2,t79723),(4,t79724),(7,t79725)])
theorem t43879_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,7,0,6,9,5] [] [] t43879 = true := by
  dsimp only [t43879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79722_ok,t79723_ok,t79724_ok,t79725_ok]
  decide +kernel
def t43878 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t43878_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,7,9,6,0,5] [] [] t43878 = true := by
  decide +kernel
def t43877 : CertTree := (.dual 42 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb524b948389418420a34618830c2)] [])
theorem t43877_ok : checkTreeNode 12 85 10 [1,2,0,8,9,4,7,0,6,0,5] [] [] t43877 = true := by
  decide +kernel
def t43876 : CertTree := (.conflictDup 1 3 5 7)
theorem t43876_ok : checkTreeNode 12 85 10 [1,2,9,8,0,4,7,0,6,0,5] [] [] t43876 = true := by
  decide +kernel
def t43875 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t43875_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,7,0,6,0,5] [9] [] t43875 = true := by
  decide +kernel
def t43874 : CertTree := (.branch false t79718 [(2,t79719),(3,t79720),(6,t79721)])
theorem t43874_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,0,9,6,8,5] [] [] t43874 = true := by
  dsimp only [t43874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79718_ok,t79719_ok,t79720_ok,t79721_ok]
  decide +kernel
def t43873 : CertTree := (.conflictDup 5 7 9 11)
theorem t43873_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,9,0,6,8,5] [] [] t43873 = true := by
  decide +kernel
def t43872 : CertTree := (.branch false t79714 [(2,t79715),(6,t79716),(7,t79717)])
theorem t43872_ok : checkTreeNode 12 85 10 [1,2,0,9,7,4,0,0,6,8,5] [] [] t43872 = true := by
  dsimp only [t43872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79714_ok,t79715_ok,t79716_ok,t79717_ok]
  decide +kernel
def t43871 : CertTree := (.conflictDup 1 3 4 6)
theorem t43871_ok : checkTreeNode 12 85 10 [1,2,9,0,7,4,0,0,6,8,5] [] [] t43871 = true := by
  decide +kernel
def t43870 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t43870_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,0,0,6,8,5] [9] [] t43870 = true := by
  decide +kernel
def t43869 : CertTree := (.conflictDup 7 9 9 11)
theorem t43869_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,0,8,6,9,5] [] [] t43869 = true := by
  decide +kernel
def t43868 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t43868_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,9,8,6,0,5] [] [] t43868 = true := by
  decide +kernel
def t43867 : CertTree := (.dual 9998 [(417,p 0xb96a48b520b94730939441c834618830c2),(416,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t43867_ok : checkTreeNode 12 85 10 [1,2,0,9,7,4,0,8,6,0,5] [] [] t43867 = true := by
  decide +kernel
def t43866 : CertTree := (.conflictDup 1 3 4 6)
theorem t43866_ok : checkTreeNode 12 85 10 [1,2,9,0,7,4,0,8,6,0,5] [] [] t43866 = true := by
  decide +kernel
def t43865 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t43865_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,0,8,6,0,5] [9] [] t43865 = true := by
  decide +kernel
def t43864 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t43864_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,8,0,6,9,5] [] [] t43864 = true := by
  decide +kernel
def t43863 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t43863_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,8,9,6,0,5] [] [] t43863 = true := by
  decide +kernel
def t43862 : CertTree := (.dual 42 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb524b948389418420a34618830c2)] [])
theorem t43862_ok : checkTreeNode 12 85 10 [1,2,0,9,7,4,8,0,6,0,5] [] [] t43862 = true := by
  decide +kernel
def t43861 : CertTree := (.conflictDup 0 3 5 7)
theorem t43861_ok : checkTreeNode 12 85 10 [1,2,9,0,7,4,8,0,6,0,5] [] [] t43861 = true := by
  decide +kernel
def t43860 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t43860_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,8,0,6,0,5] [9] [] t43860 = true := by
  decide +kernel
def t43859 : CertTree := (.branch false t79710 [(2,t79711),(4,t79712),(6,t79713)])
theorem t43859_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,9,6,8,5] [] [] t43859 = true := by
  dsimp only [t43859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79710_ok,t79711_ok,t79712_ok,t79713_ok]
  decide +kernel
def t43858 : CertTree := (.conflictDup 5 7 9 11)
theorem t43858_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,9,0,6,8,5] [] [] t43858 = true := by
  decide +kernel
def t43857 : CertTree := (.conflictDup 4 6 9 11)
theorem t43857_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,0,0,6,8,5] [] [] t43857 = true := by
  decide +kernel
def t43856 : CertTree := (.conflictDup 0 4 8 11)
theorem t43856_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,0,0,6,8,5] [] [] t43856 = true := by
  decide +kernel
def t43855 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43855_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,0,6,8,5] [9] [] t43855 = true := by
  decide +kernel
def t43854 : CertTree := (.conflictDup 7 9 9 11)
theorem t43854_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,8,6,9,5] [] [] t43854 = true := by
  decide +kernel
def t43853 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t43853_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,9,8,6,0,5] [] [] t43853 = true := by
  decide +kernel
def t43852 : CertTree := (.dual 9998 [(417,p 0xb96a48b520b94730939441c834618830c2),(416,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t43852_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,0,8,6,0,5] [] [] t43852 = true := by
  decide +kernel
def t43851 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t43851_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,0,8,6,0,5] [] [] t43851 = true := by
  decide +kernel
def t43850 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t43850_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,8,6,0,5] [9] [] t43850 = true := by
  decide +kernel
def t43849 : CertTree := (.branch false t79706 [(2,t79707),(4,t79708),(7,t79709)])
theorem t43849_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,8,0,6,9,5] [] [] t43849 = true := by
  dsimp only [t43849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79706_ok,t79707_ok,t79708_ok,t79709_ok]
  decide +kernel
def t43848 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t43848_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,8,9,6,0,5] [] [] t43848 = true := by
  decide +kernel
def t43847 : CertTree := (.dual 42 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb524b948389418420a34618830c2)] [])
theorem t43847_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,8,0,6,0,5] [] [] t43847 = true := by
  decide +kernel
def t43846 : CertTree := (.conflictDup 0 3 5 7)
theorem t43846_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,8,0,6,0,5] [] [] t43846 = true := by
  decide +kernel
def t43845 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t43845_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,8,0,6,0,5] [9] [] t43845 = true := by
  decide +kernel
def t43844 : CertTree := (.conflictDup 3 5 8 10)
theorem t43844_ok : checkTreeNode 12 85 10 [1,2,0,7,8,4,0,0,6,9,5] [] [] t43844 = true := by
  decide +kernel
def t43843 : CertTree := (.conflictDup 3 5 7 9)
theorem t43843_ok : checkTreeNode 12 85 10 [1,2,0,7,8,4,0,9,6,0,5] [] [] t43843 = true := by
  decide +kernel
def t43842 : CertTree := (.dual 42 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb524b948389418420a34618830c2)] [])
theorem t43842_ok : checkTreeNode 12 85 10 [1,2,0,7,8,4,9,0,6,0,5] [] [] t43842 = true := by
  decide +kernel
def t43841 : CertTree := (.conflictDup 0 3 4 6)
theorem t43841_ok : checkTreeNode 12 85 10 [1,2,9,7,8,4,0,0,6,0,5] [] [] t43841 = true := by
  decide +kernel
def t43840 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t43840_ok : checkTreeNode 12 85 10 [1,2,0,7,8,4,0,0,6,0,5] [9] [] t43840 = true := by
  decide +kernel
def t22178 : CertTree := (.branch false t43900 [(2,t43901),(3,t43902),(4,t43903),(6,t43904)])
theorem t22178_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,8,6,7,5] [] [] t22178 = true := by
  dsimp only [t22178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43900_ok,t43901_ok,t43902_ok,t43903_ok,t43904_ok]
  decide +kernel
def t22177 : CertTree := (.conflictDup 5 7 9 11)
theorem t22177_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,0,6,7,5] [] [] t22177 = true := by
  decide +kernel
def t22176 : CertTree := (.conflictDup 4 6 9 11)
theorem t22176_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,0,6,7,5] [] [] t22176 = true := by
  decide +kernel
def t22175 : CertTree := (.branch false t43895 [(2,t43896),(4,t43897),(6,t43898),(7,t43899)])
theorem t22175_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,0,6,7,5] [] [] t22175 = true := by
  dsimp only [t22175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43895_ok,t43896_ok,t43897_ok,t43898_ok,t43899_ok]
  decide +kernel
def t22174 : CertTree := (.dual 10002 [(1429,p 0x5d120e61e68841842082102),(1428,p 0x44f1ce61a2108)] [])
theorem t22174_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,0,6,7,5] [] [] t22174 = true := by
  decide +kernel
def t22173 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22173_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,0,6,7,5] [8] [] t22173 = true := by
  decide +kernel
def t22172 : CertTree := (.conflictDup 7 9 9 11)
theorem t22172_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,7,6,8,5] [] [] t22172 = true := by
  decide +kernel
def t22171 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22171_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,7,6,0,5] [] [] t22171 = true := by
  decide +kernel
def t22170 : CertTree := (.branch false t43890 [(2,t43891),(3,t43892),(6,t43893),(9,t43894)])
theorem t22170_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,7,6,0,5] [] [] t22170 = true := by
  dsimp only [t22170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43890_ok,t43891_ok,t43892_ok,t43893_ok,t43894_ok]
  decide +kernel
def t22169 : CertTree := (.dual 4999 [(52,p 0x172d4916a41728e626414834618830c2),(52,p 0x172d4916a41524e622394834618830c2),(625,p 0x172d4916a41320e61e314824418820c2),(417,p 0xa528294a)] [])
theorem t22169_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,7,6,0,5] [] [] t22169 = true := by
  decide +kernel
def t22168 : CertTree := (.dual 9998 [(313,p 0x172d4916a41324e62268a41842082102),(312,p 0x172d4916a41320e61e68a41842082102),(937,p 0x172d4916a41320e61e68841842082102),(625,p 0xa528314a)] [])
theorem t22168_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,7,6,0,5] [] [] t22168 = true := by
  decide +kernel
def t22167 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t22167_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,7,6,0,5] [8] [] t22167 = true := by
  decide +kernel
def t22166 : CertTree := (.branch false t43885 [(2,t43886),(3,t43887),(4,t43888),(7,t43889)])
theorem t22166_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,7,0,6,8,5] [] [] t22166 = true := by
  dsimp only [t22166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43885_ok,t43886_ok,t43887_ok,t43888_ok,t43889_ok]
  decide +kernel
def t22165 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22165_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,7,8,6,0,5] [] [] t22165 = true := by
  decide +kernel
def t22164 : CertTree := (.branch false t43880 [(2,t43881),(3,t43882),(7,t43883),(9,t43884)])
theorem t22164_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,7,0,6,0,5] [] [] t22164 = true := by
  dsimp only [t22164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43880_ok,t43881_ok,t43882_ok,t43883_ok,t43884_ok]
  decide +kernel
def t22163 : CertTree := (.branch false t43875 [(2,t43876),(4,t43877),(7,t43878),(9,t43879)])
theorem t22163_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,7,0,6,0,5] [] [] t22163 = true := by
  dsimp only [t22163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43875_ok,t43876_ok,t43877_ok,t43878_ok,t43879_ok]
  decide +kernel
def t22162 : CertTree := (.conflictDup 0 3 5 7)
theorem t22162_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,7,0,6,0,5] [] [] t22162 = true := by
  decide +kernel
def t22161 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t22161_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,7,0,6,0,5] [8] [] t22161 = true := by
  decide +kernel
def t22160 : CertTree := (.branch false t43870 [(2,t43871),(3,t43872),(6,t43873),(7,t43874)])
theorem t22160_ok : checkTreeNode 12 85 9 [1,2,0,0,7,4,0,0,6,8,5] [] [] t22160 = true := by
  dsimp only [t22160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43870_ok,t43871_ok,t43872_ok,t43873_ok,t43874_ok]
  decide +kernel
def t22159 : CertTree := (.branch false t43865 [(2,t43866),(3,t43867),(6,t43868),(9,t43869)])
theorem t22159_ok : checkTreeNode 12 85 9 [1,2,0,0,7,4,0,8,6,0,5] [] [] t22159 = true := by
  dsimp only [t22159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43865_ok,t43866_ok,t43867_ok,t43868_ok,t43869_ok]
  decide +kernel
def t22158 : CertTree := (.branch false t43860 [(2,t43861),(3,t43862),(7,t43863),(9,t43864)])
theorem t22158_ok : checkTreeNode 12 85 9 [1,2,0,0,7,4,8,0,6,0,5] [] [] t22158 = true := by
  dsimp only [t22158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43860_ok,t43861_ok,t43862_ok,t43863_ok,t43864_ok]
  decide +kernel
def t22157 : CertTree := (.dual 9997 [(278,p 0x172d492eb94730939441c834618830c2),(555,p 0x172d492ea92730939439c834618830c2)] [])
theorem t22157_ok : checkTreeNode 12 85 9 [1,2,0,8,7,4,0,0,6,0,5] [] [] t22157 = true := by
  decide +kernel
def t22156 : CertTree := (.conflictDup 0 3 4 6)
theorem t22156_ok : checkTreeNode 12 85 9 [1,2,8,0,7,4,0,0,6,0,5] [] [] t22156 = true := by
  decide +kernel
def t22155 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t22155_ok : checkTreeNode 12 85 9 [1,2,0,0,7,4,0,0,6,0,5] [8] [] t22155 = true := by
  decide +kernel
def t22154 : CertTree := (.branch false t43855 [(2,t43856),(4,t43857),(6,t43858),(7,t43859)])
theorem t22154_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,0,6,8,5] [] [] t22154 = true := by
  dsimp only [t22154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43855_ok,t43856_ok,t43857_ok,t43858_ok,t43859_ok]
  decide +kernel
def t22153 : CertTree := (.branch false t43850 [(2,t43851),(4,t43852),(6,t43853),(9,t43854)])
theorem t22153_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,8,6,0,5] [] [] t22153 = true := by
  dsimp only [t22153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43850_ok,t43851_ok,t43852_ok,t43853_ok,t43854_ok]
  decide +kernel
def t22152 : CertTree := (.branch false t43845 [(2,t43846),(4,t43847),(7,t43848),(9,t43849)])
theorem t22152_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,8,0,6,0,5] [] [] t22152 = true := by
  dsimp only [t22152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43845_ok,t43846_ok,t43847_ok,t43848_ok,t43849_ok]
  decide +kernel
def t22151 : CertTree := (.branch false t43840 [(2,t43841),(6,t43842),(7,t43843),(9,t43844)])
theorem t22151_ok : checkTreeNode 12 85 9 [1,2,0,7,8,4,0,0,6,0,5] [] [] t22151 = true := by
  dsimp only [t22151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43840_ok,t43841_ok,t43842_ok,t43843_ok,t43844_ok]
  decide +kernel
def t22150 : CertTree := (.dual 10001 [(909,p 0x5cb524ba641cc3c62902946),(455,p 0x2e5a924d120e61a3148),(454,p 0x2e5a924511ce61a2948),(455,p 0x5a944511ce61a2948)] [])
theorem t22150_ok : checkTreeNode 12 85 9 [1,2,8,7,0,4,0,0,6,0,5] [] [] t22150 = true := by
  decide +kernel
def t22149 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t22149_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,0,6,0,5] [8] [] t22149 = true := by
  decide +kernel
def t10720 : CertTree := (.branch false t22173 [(2,t22174),(3,t22175),(4,t22176),(6,t22177),(7,t22178)])
theorem t10720_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,0,6,7,5] [] [] t10720 = true := by
  dsimp only [t10720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22173_ok,t22174_ok,t22175_ok,t22176_ok,t22177_ok,t22178_ok]
  decide +kernel
def t10719 : CertTree := (.branch false t22167 [(2,t22168),(3,t22169),(4,t22170),(6,t22171),(9,t22172)])
theorem t10719_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,7,6,0,5] [] [] t10719 = true := by
  dsimp only [t10719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22167_ok,t22168_ok,t22169_ok,t22170_ok,t22171_ok,t22172_ok]
  decide +kernel
def t10718 : CertTree := (.branch false t22161 [(2,t22162),(3,t22163),(4,t22164),(7,t22165),(9,t22166)])
theorem t10718_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,7,0,6,0,5] [] [] t10718 = true := by
  dsimp only [t10718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22161_ok,t22162_ok,t22163_ok,t22164_ok,t22165_ok,t22166_ok]
  decide +kernel
def t10717 : CertTree := (.branch false t22155 [(2,t22156),(3,t22157),(6,t22158),(7,t22159),(9,t22160)])
theorem t10717_ok : checkTreeNode 12 85 8 [1,2,0,0,7,4,0,0,6,0,5] [] [] t10717 = true := by
  dsimp only [t10717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22155_ok,t22156_ok,t22157_ok,t22158_ok,t22159_ok,t22160_ok]
  decide +kernel
def t10716 : CertTree := (.branch false t22149 [(2,t22150),(4,t22151),(6,t22152),(7,t22153),(9,t22154)])
theorem t10716_ok : checkTreeNode 12 85 8 [1,2,0,7,0,4,0,0,6,0,5] [] [] t10716 = true := by
  dsimp only [t10716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22149_ok,t22150_ok,t22151_ok,t22152_ok,t22153_ok,t22154_ok]
  decide +kernel
def t10715 : CertTree := (.dual 10003 [(244,p 0x2e5a925d524e62278c41862083102),(732,p 0x2e5a9255320e61e68841842082102),(244,p 0x2e5a924d11ce61a58841842082102),(1219,p 0x2e52924cf1ce61a2108)] [])
theorem t10715_ok : checkTreeNode 12 85 8 [1,2,7,0,0,4,0,0,6,0,5] [] [] t10715 = true := by
  decide +kernel
def t10714 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t10714_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,0,6,0,5] [7] [] t10714 = true := by
  decide +kernel
def t4378 : CertTree := (.branch false t10714 [(2,t10715),(3,t10716),(4,t10717),(6,t10718),(7,t10719),(9,t10720)])
theorem t4378_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,0,6,0,5] [] [] t4378 = true := by
  dsimp only [t4378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10714_ok,t10715_ok,t10716_ok,t10717_ok,t10718_ok,t10719_ok,t10720_ok]
  decide +kernel
end Pure12L85
