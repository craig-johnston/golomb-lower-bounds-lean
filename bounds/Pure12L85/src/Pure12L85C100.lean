import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t184421 : CertTree := (.conflictDup 3 6 8 11)
theorem t184421_ok : checkTreeNode 12 85 13 [5,1,0,10,8,3,0,4,12,7,2] [] [] t184421 = true := by
  decide +kernel
def t184420 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c718828c2)] [])
theorem t184420_ok : checkTreeNode 12 85 13 [5,1,0,10,8,3,12,4,0,7,2] [] [] t184420 = true := by
  decide +kernel
def t184419 : CertTree := (.conflictDup 0 3 3 5)
theorem t184419_ok : checkTreeNode 12 85 13 [5,1,12,10,8,3,0,4,0,7,2] [] [] t184419 = true := by
  decide +kernel
def t184418 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184418_ok : checkTreeNode 12 85 13 [5,1,0,10,8,3,0,4,0,7,2] [12] [] t184418 = true := by
  decide +kernel
def t184417 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t184417_ok : checkTreeNode 12 85 13 [5,1,0,4,0,3,8,12,10,7,2] [] [] t184417 = true := by
  decide +kernel
def t184416 : CertTree := (.conflictDup 3 6 8 11)
theorem t184416_ok : checkTreeNode 12 85 13 [5,1,0,4,12,3,8,0,10,7,2] [] [] t184416 = true := by
  decide +kernel
def t184415 : CertTree := (.conflictDup 1 4 8 10)
theorem t184415_ok : checkTreeNode 12 85 13 [5,1,12,4,0,3,8,0,10,7,2] [] [] t184415 = true := by
  decide +kernel
def t184414 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184414_ok : checkTreeNode 12 85 13 [5,1,0,4,0,3,8,0,10,7,2] [12] [] t184414 = true := by
  decide +kernel
def t154928 : CertTree := (.branch false t184418 [(2,t184419),(6,t184420),(8,t184421)])
theorem t154928_ok : checkTreeNode 12 85 12 [5,1,0,10,8,3,0,4,0,7,2] [] [] t154928 = true := by
  dsimp only [t154928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184418_ok,t184419_ok,t184420_ok,t184421_ok]
  decide +kernel
def t154927 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t154927_ok : checkTreeNode 12 85 12 [5,1,0,4,0,3,11,10,8,7,2] [] [] t154927 = true := by
  decide +kernel
def t154926 : CertTree := (.conflictDup 3 5 8 10)
theorem t154926_ok : checkTreeNode 12 85 12 [5,1,0,4,11,3,0,10,8,7,2] [] [] t154926 = true := by
  decide +kernel
def t154925 : CertTree := (.conflictDup 0 3 8 11)
theorem t154925_ok : checkTreeNode 12 85 12 [5,1,11,4,0,3,0,10,8,7,2] [] [] t154925 = true := by
  decide +kernel
def t154924 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154924_ok : checkTreeNode 12 85 12 [5,1,0,4,0,3,0,10,8,7,2] [11] [] t154924 = true := by
  decide +kernel
def t154923 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t154923_ok : checkTreeNode 12 85 12 [5,1,0,4,0,3,10,11,8,7,2] [] [] t154923 = true := by
  decide +kernel
def t154922 : CertTree := (.conflictDup 3 5 8 10)
theorem t154922_ok : checkTreeNode 12 85 12 [5,1,0,4,11,3,10,0,8,7,2] [] [] t154922 = true := by
  decide +kernel
def t154921 : CertTree := (.conflictDup 0 3 8 11)
theorem t154921_ok : checkTreeNode 12 85 12 [5,1,11,4,0,3,10,0,8,7,2] [] [] t154921 = true := by
  decide +kernel
def t154920 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154920_ok : checkTreeNode 12 85 12 [5,1,0,4,0,3,10,0,8,7,2] [11] [] t154920 = true := by
  decide +kernel
def t154919 : CertTree := (.branch false t184414 [(2,t184415),(4,t184416),(7,t184417)])
theorem t154919_ok : checkTreeNode 12 85 12 [5,1,0,4,0,3,8,0,10,7,2] [] [] t154919 = true := by
  dsimp only [t154919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184414_ok,t184415_ok,t184416_ok,t184417_ok]
  decide +kernel
def t154918 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154918_ok : checkTreeNode 12 85 12 [5,1,0,4,0,3,9,11,7,8,2] [] [] t154918 = true := by
  decide +kernel
def t154917 : CertTree := (.conflictDup 3 5 8 10)
theorem t154917_ok : checkTreeNode 12 85 12 [5,1,0,4,11,3,9,0,7,8,2] [] [] t154917 = true := by
  decide +kernel
def t154916 : CertTree := (.conflictDup 0 3 8 11)
theorem t154916_ok : checkTreeNode 12 85 12 [5,1,11,4,0,3,9,0,7,8,2] [] [] t154916 = true := by
  decide +kernel
def t154915 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154915_ok : checkTreeNode 12 85 12 [5,1,0,4,0,3,9,0,7,8,2] [11] [] t154915 = true := by
  decide +kernel
def t114895 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t114895_ok : checkTreeNode 12 85 11 [5,1,0,0,8,3,0,4,10,7,2] [] [] t114895 = true := by
  decide +kernel
def t114894 : CertTree := (.dual 10002 [(556,p 0x5cb4a05a4e2d2612929134618830c2),(277,p 0x2e5a50252712930d24418820c2),(556,p 0x1294891c318818c2)] [])
theorem t114894_ok : checkTreeNode 12 85 11 [5,1,0,0,8,3,10,4,0,7,2] [] [] t114894 = true := by
  decide +kernel
def t114893 : CertTree := (.advance 4 6 t154928)
theorem t114893_ok : checkTreeNode 12 85 11 [5,1,0,10,8,3,0,4,0,7,2] [] [] t114893 = true := by
  dsimp only [t114893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154928_ok]
  decide +kernel
def t114892 : CertTree := (.conflictDup 1 3 4 6)
theorem t114892_ok : checkTreeNode 12 85 11 [5,1,10,0,8,3,0,4,0,7,2] [] [] t114892 = true := by
  decide +kernel
def t114891 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t114891_ok : checkTreeNode 12 85 11 [5,1,0,0,8,3,0,4,0,7,2] [10] [] t114891 = true := by
  decide +kernel
def t114890 : CertTree := (.branch false t154924 [(2,t154925),(4,t154926),(6,t154927)])
theorem t114890_ok : checkTreeNode 12 85 11 [5,1,0,4,0,3,0,10,8,7,2] [] [] t114890 = true := by
  dsimp only [t114890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154924_ok,t154925_ok,t154926_ok,t154927_ok]
  decide +kernel
def t114889 : CertTree := (.branch false t154920 [(2,t154921),(4,t154922),(7,t154923)])
theorem t114889_ok : checkTreeNode 12 85 11 [5,1,0,4,0,3,10,0,8,7,2] [] [] t114889 = true := by
  dsimp only [t114889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154920_ok,t154921_ok,t154922_ok,t154923_ok]
  decide +kernel
def t114888 : CertTree := (.conflictDup 3 6 8 11)
theorem t114888_ok : checkTreeNode 12 85 11 [5,1,0,4,10,3,0,0,8,7,2] [] [] t114888 = true := by
  decide +kernel
def t114887 : CertTree := (.conflictDup 1 4 8 10)
theorem t114887_ok : checkTreeNode 12 85 11 [5,1,10,4,0,3,0,0,8,7,2] [] [] t114887 = true := by
  decide +kernel
def t114886 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114886_ok : checkTreeNode 12 85 11 [5,1,0,4,0,3,0,0,8,7,2] [10] [] t114886 = true := by
  decide +kernel
def t114885 : CertTree := (.advance 5 7 t154919)
theorem t114885_ok : checkTreeNode 12 85 11 [5,1,0,4,0,3,8,0,10,7,2] [] [] t114885 = true := by
  dsimp only [t114885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154919_ok]
  decide +kernel
def t114884 : CertTree := (.dual 10000 [(244,p 0x5cb4a05a4e2d2622414834618828c2),(732,p 0x2e5a5025271e394824418820c2),(487,p 0x1725281e314824418820c2)] [])
theorem t114884_ok : checkTreeNode 12 85 11 [5,1,0,4,0,3,8,10,0,7,2] [] [] t114884 = true := by
  decide +kernel
def t114883 : CertTree := (.dual 5 [(1,p 0x174c841c420c24418818c2),(1,p 0x264210)] [])
theorem t114883_ok : checkTreeNode 12 85 11 [5,1,0,4,10,3,8,0,0,7,2] [] [] t114883 = true := by
  decide +kernel
def t114882 : CertTree := (.conflictDup 1 3 5 7)
theorem t114882_ok : checkTreeNode 12 85 11 [5,1,10,4,0,3,8,0,0,7,2] [] [] t114882 = true := by
  decide +kernel
def t114881 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114881_ok : checkTreeNode 12 85 11 [5,1,0,4,0,3,8,0,0,7,2] [10] [] t114881 = true := by
  decide +kernel
def t114880 : CertTree := (.branch false t154915 [(2,t154916),(4,t154917),(7,t154918)])
theorem t114880_ok : checkTreeNode 12 85 11 [5,1,0,4,0,3,9,0,7,8,2] [] [] t114880 = true := by
  dsimp only [t114880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154915_ok,t154916_ok,t154917_ok,t154918_ok]
  decide +kernel
def t75696 : CertTree := (.dual 10001 [(1429,p 0x1120e61e314824418818c2),(1428,p 0x1e39cc18a50e18c4)] [])
theorem t75696_ok : checkTreeNode 12 85 10 [5,1,0,7,0,3,0,9,4,8,2] [] [] t75696 = true := by
  decide +kernel
def t75695 : CertTree := (.conflictDup 5 7 8 10)
theorem t75695_ok : checkTreeNode 12 85 10 [5,1,0,7,0,3,9,0,4,8,2] [] [] t75695 = true := by
  decide +kernel
def t75694 : CertTree := (.conflictDup 4 6 8 10)
theorem t75694_ok : checkTreeNode 12 85 10 [5,1,0,7,9,3,0,0,4,8,2] [] [] t75694 = true := by
  decide +kernel
def t75693 : CertTree := (.conflictDup 1 3 9 11)
theorem t75693_ok : checkTreeNode 12 85 10 [5,1,9,7,0,3,0,0,4,8,2] [] [] t75693 = true := by
  decide +kernel
def t75692 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t75692_ok : checkTreeNode 12 85 10 [5,1,0,7,0,3,0,0,4,8,2] [9] [] t75692 = true := by
  decide +kernel
def t75691 : CertTree := (.conflictDup 5 7 9 11)
theorem t75691_ok : checkTreeNode 12 85 10 [5,1,0,7,0,3,8,0,4,9,2] [] [] t75691 = true := by
  decide +kernel
def t75690 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75690_ok : checkTreeNode 12 85 10 [5,1,0,7,0,3,8,9,4,0,2] [] [] t75690 = true := by
  decide +kernel
def t75689 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75689_ok : checkTreeNode 12 85 10 [5,1,0,7,9,3,8,0,4,0,2] [] [] t75689 = true := by
  decide +kernel
def t75688 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t75688_ok : checkTreeNode 12 85 10 [5,1,9,7,0,3,8,0,4,0,2] [] [] t75688 = true := by
  decide +kernel
def t75687 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75687_ok : checkTreeNode 12 85 10 [5,1,0,7,0,3,8,0,4,0,2] [9] [] t75687 = true := by
  decide +kernel
def t75686 : CertTree := (.branch false t114891 [(2,t114892),(3,t114893),(6,t114894),(8,t114895)])
theorem t75686_ok : checkTreeNode 12 85 10 [5,1,0,0,8,3,0,4,0,7,2] [] [] t75686 = true := by
  dsimp only [t75686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114891_ok,t114892_ok,t114893_ok,t114894_ok,t114895_ok]
  decide +kernel
def t75685 : CertTree := (.branch false t114886 [(2,t114887),(4,t114888),(6,t114889),(7,t114890)])
theorem t75685_ok : checkTreeNode 12 85 10 [5,1,0,4,0,3,0,0,8,7,2] [] [] t75685 = true := by
  dsimp only [t75685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114886_ok,t114887_ok,t114888_ok,t114889_ok,t114890_ok]
  decide +kernel
def t75684 : CertTree := (.branch false t114881 [(2,t114882),(4,t114883),(7,t114884),(8,t114885)])
theorem t75684_ok : checkTreeNode 12 85 10 [5,1,0,4,0,3,8,0,0,7,2] [] [] t75684 = true := by
  dsimp only [t75684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114881_ok,t114882_ok,t114883_ok,t114884_ok,t114885_ok]
  decide +kernel
def t75683 : CertTree := (.dual 10003 [(278,p 0x172ce626494834618830c2),(1111,p 0x1120e61e314824418820c2)] [])
theorem t75683_ok : checkTreeNode 12 85 10 [5,1,0,4,0,3,0,9,7,8,2] [] [] t75683 = true := by
  decide +kernel
def t75682 : CertTree := (.advance 9 11 t114880)
theorem t75682_ok : checkTreeNode 12 85 10 [5,1,0,4,0,3,9,0,7,8,2] [] [] t75682 = true := by
  dsimp only [t75682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114880_ok]
  decide +kernel
def t75681 : CertTree := (.dual 2 [(1,p 0x4cf1ce60e18c4)] [])
theorem t75681_ok : checkTreeNode 12 85 10 [5,1,0,4,9,3,0,0,7,8,2] [] [] t75681 = true := by
  decide +kernel
def t75680 : CertTree := (.conflictDup 1 3 9 11)
theorem t75680_ok : checkTreeNode 12 85 10 [5,1,9,4,0,3,0,0,7,8,2] [] [] t75680 = true := by
  decide +kernel
def t75679 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t75679_ok : checkTreeNode 12 85 10 [5,1,0,4,0,3,0,0,7,8,2] [9] [] t75679 = true := by
  decide +kernel
def t40787 : CertTree := (.conflictDup 5 7 9 11)
theorem t40787_ok : checkTreeNode 12 85 9 [5,1,0,0,0,3,7,0,4,8,2] [] [] t40787 = true := by
  decide +kernel
def t40786 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40786_ok : checkTreeNode 12 85 9 [5,1,0,0,0,3,7,8,4,0,2] [] [] t40786 = true := by
  decide +kernel
def t40785 : CertTree := (.dual 10000 [(588,p 0x172d492e5a0e290612828f34618828c2),(588,p 0x172d4912840d1c318818c2),(589,p 0x172d4912840b1c318818c2)] [])
theorem t40785_ok : checkTreeNode 12 85 9 [5,1,0,0,8,3,7,0,4,0,2] [] [] t40785 = true := by
  decide +kernel
def t40784 : CertTree := (.dual 10001 [(926,p 0x172d492e4a0e25061e394824418820c2),(741,p 0xb96a49321071e314824418818c2),(370,p 0x5cb524421018a50e18c4)] [])
theorem t40784_ok : checkTreeNode 12 85 9 [5,1,0,8,0,3,7,0,4,0,2] [] [] t40784 = true := by
  decide +kernel
def t40783 : CertTree := (.dual 10000 [(385,p 0x172d49264a0e25061e68841842082102),(769,p 0x172d49264a0e21061e68841842082102),(384,p 0xb96a493250710830f24420c2104),(1154,p 0x5a9421081a2108),(770,p 0x5a942108162108)] [])
theorem t40783_ok : checkTreeNode 12 85 9 [5,1,8,0,0,3,7,0,4,0,2] [] [] t40783 = true := by
  decide +kernel
def t40782 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t40782_ok : checkTreeNode 12 85 9 [5,1,0,0,0,3,7,0,4,0,2] [8] [] t40782 = true := by
  decide +kernel
def t40781 : CertTree := (.branch false t75692 [(2,t75693),(4,t75694),(6,t75695),(7,t75696)])
theorem t40781_ok : checkTreeNode 12 85 9 [5,1,0,7,0,3,0,0,4,8,2] [] [] t40781 = true := by
  dsimp only [t40781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75692_ok,t75693_ok,t75694_ok,t75695_ok,t75696_ok]
  decide +kernel
def t40780 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t40780_ok : checkTreeNode 12 85 9 [5,1,0,7,0,3,0,8,4,0,2] [] [] t40780 = true := by
  decide +kernel
def t40779 : CertTree := (.branch false t75687 [(2,t75688),(4,t75689),(7,t75690),(9,t75691)])
theorem t40779_ok : checkTreeNode 12 85 9 [5,1,0,7,0,3,8,0,4,0,2] [] [] t40779 = true := by
  dsimp only [t40779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75687_ok,t75688_ok,t75689_ok,t75690_ok,t75691_ok]
  decide +kernel
def t40778 : CertTree := (.dual 16 [(1,p 0x172d492eb92730939439c834618830c2),(2,p 0x2e5a924cf1ce60e18c4)] [])
theorem t40778_ok : checkTreeNode 12 85 9 [5,1,0,7,8,3,0,0,4,0,2] [] [] t40778 = true := by
  decide +kernel
def t40777 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t40777_ok : checkTreeNode 12 85 9 [5,1,8,7,0,3,0,0,4,0,2] [] [] t40777 = true := by
  decide +kernel
def t40776 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t40776_ok : checkTreeNode 12 85 9 [5,1,0,7,0,3,0,0,4,0,2] [8] [] t40776 = true := by
  decide +kernel
def t40775 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t40775_ok : checkTreeNode 12 85 9 [5,1,0,0,0,3,0,4,8,7,2] [] [] t40775 = true := by
  decide +kernel
def t40774 : CertTree := (.dual 10003 [(1429,p 0x5cb4a04a4e44d24418820c2),(714,p 0x1648e18c4),(714,p 0x162108)] [])
theorem t40774_ok : checkTreeNode 12 85 9 [5,1,0,0,0,3,8,4,0,7,2] [] [] t40774 = true := by
  decide +kernel
def t40773 : CertTree := (.advance 9 11 t75686)
theorem t40773_ok : checkTreeNode 12 85 9 [5,1,0,0,8,3,0,4,0,7,2] [] [] t40773 = true := by
  dsimp only [t40773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75686_ok]
  decide +kernel
def t40772 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t40772_ok : checkTreeNode 12 85 9 [5,1,0,8,0,3,0,4,0,7,2] [] [] t40772 = true := by
  decide +kernel
def t40771 : CertTree := (.conflictDup 1 3 9 11)
theorem t40771_ok : checkTreeNode 12 85 9 [5,1,8,0,0,3,0,4,0,7,2] [] [] t40771 = true := by
  decide +kernel
def t40770 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t40770_ok : checkTreeNode 12 85 9 [5,1,0,0,0,3,0,4,0,7,2] [8] [] t40770 = true := by
  decide +kernel
def t40769 : CertTree := (.conflictDup 4 6 9 11)
theorem t40769_ok : checkTreeNode 12 85 9 [5,1,0,0,7,3,0,4,0,8,2] [] [] t40769 = true := by
  decide +kernel
def t40768 : CertTree := (.dual 10003 [(556,p 0x172d4916a41324e610728d2c518820c2),(1111,p 0x172d4916a41120e60e728d24418818c2)] [])
theorem t40768_ok : checkTreeNode 12 85 9 [5,1,0,0,7,3,0,4,8,0,2] [] [] t40768 = true := by
  decide +kernel
def t40767 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t40767_ok : checkTreeNode 12 85 9 [5,1,0,0,7,3,8,4,0,0,2] [] [] t40767 = true := by
  decide +kernel
def t40766 : CertTree := (.dual 10000 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0992730839439c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t40766_ok : checkTreeNode 12 85 9 [5,1,0,8,7,3,0,4,0,0,2] [] [] t40766 = true := by
  decide +kernel
def t40765 : CertTree := (.dual 16 [(1,p 0x175cb4a0992730839468c41862082902),(3,p 0x2e992940839c2108),(2,p 0xb92948739c2108)] [])
theorem t40765_ok : checkTreeNode 12 85 9 [5,1,8,0,7,3,0,4,0,0,2] [] [] t40765 = true := by
  decide +kernel
def t40764 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t40764_ok : checkTreeNode 12 85 9 [5,1,0,0,7,3,0,4,0,0,2] [8] [] t40764 = true := by
  decide +kernel
def t40763 : CertTree := (.advance 9 11 t75685)
theorem t40763_ok : checkTreeNode 12 85 9 [5,1,0,4,0,3,0,0,8,7,2] [] [] t40763 = true := by
  dsimp only [t40763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75685_ok]
  decide +kernel
def t40762 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t40762_ok : checkTreeNode 12 85 9 [5,1,0,4,0,3,0,8,0,7,2] [] [] t40762 = true := by
  decide +kernel
def t40761 : CertTree := (.advance 9 11 t75684)
theorem t40761_ok : checkTreeNode 12 85 9 [5,1,0,4,0,3,8,0,0,7,2] [] [] t40761 = true := by
  dsimp only [t40761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75684_ok]
  decide +kernel
def t40760 : CertTree := (.dual 11 [(1,p 0xbae990730839439c834618828c2),(3,p 0x9a239ce),(1,p 0x4a52)] [])
theorem t40760_ok : checkTreeNode 12 85 9 [5,1,0,4,8,3,0,0,0,7,2] [] [] t40760 = true := by
  decide +kernel
def t40759 : CertTree := (.conflictDup 1 3 9 11)
theorem t40759_ok : checkTreeNode 12 85 9 [5,1,8,4,0,3,0,0,0,7,2] [] [] t40759 = true := by
  decide +kernel
def t40758 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t40758_ok : checkTreeNode 12 85 9 [5,1,0,4,0,3,0,0,0,7,2] [8] [] t40758 = true := by
  decide +kernel
def t40757 : CertTree := (.branch false t75679 [(2,t75680),(4,t75681),(6,t75682),(7,t75683)])
theorem t40757_ok : checkTreeNode 12 85 9 [5,1,0,4,0,3,0,0,7,8,2] [] [] t40757 = true := by
  dsimp only [t40757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75679_ok,t75680_ok,t75681_ok,t75682_ok,t75683_ok]
  decide +kernel
def t40756 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e61e39482c518820c2)] [])
theorem t40756_ok : checkTreeNode 12 85 9 [5,1,0,4,0,3,0,8,7,0,2] [] [] t40756 = true := by
  decide +kernel
def t40755 : CertTree := (.dual 10002 [(833,p 0x172d492e4a0e25061e394824418820c2),(834,p 0x172d4926420e21061e394824418820c2)] [])
theorem t40755_ok : checkTreeNode 12 85 9 [5,1,0,4,0,3,8,0,7,0,2] [] [] t40755 = true := by
  decide +kernel
def t40754 : CertTree := (.dual 16 [(1,p 0x172d492eb92730939439c834618830c2),(2,p 0x2e5a924cf1ce60e18c4)] [])
theorem t40754_ok : checkTreeNode 12 85 9 [5,1,0,4,8,3,0,0,7,0,2] [] [] t40754 = true := by
  decide +kernel
def t40753 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t40753_ok : checkTreeNode 12 85 9 [5,1,8,4,0,3,0,0,7,0,2] [] [] t40753 = true := by
  decide +kernel
def t40752 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t40752_ok : checkTreeNode 12 85 9 [5,1,0,4,0,3,0,0,7,0,2] [8] [] t40752 = true := by
  decide +kernel
def t20040 : CertTree := (.dual 2 [(1,p 0x4cf1ce61a48e18c4)] [])
theorem t20040_ok : checkTreeNode 12 85 8 [5,1,0,0,0,3,0,0,4,7,2] [] [] t20040 = true := by
  decide +kernel
def t20039 : CertTree := (.dual 9998 [(333,p 0x2e5a922d482e59cc4cf34618830c2),(500,p 0x2e5a922d482241cc3cd24418820c2),(500,p 0x2e5a922d482241cc3cd24418818c2),(167,p 0x172d491e39cc3491c318818c2)] [])
theorem t20039_ok : checkTreeNode 12 85 8 [5,1,0,0,0,3,0,7,4,0,2] [] [] t20039 = true := by
  decide +kernel
def t20038 : CertTree := (.branch false t40782 [(2,t40783),(3,t40784),(4,t40785),(7,t40786),(9,t40787)])
theorem t20038_ok : checkTreeNode 12 85 8 [5,1,0,0,0,3,7,0,4,0,2] [] [] t20038 = true := by
  dsimp only [t20038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40782_ok,t40783_ok,t40784_ok,t40785_ok,t40786_ok,t40787_ok]
  decide +kernel
def t20037 : CertTree := (.dual 16 [(1,p 0x2e5a925d724e612728f34618828c2),(1,p 0x172d492678e730b1c318818c2),(1,p 0xb96a4933c739858e18c4)] [])
theorem t20037_ok : checkTreeNode 12 85 8 [5,1,0,0,7,3,0,0,4,0,2] [] [] t20037 = true := by
  decide +kernel
def t20036 : CertTree := (.branch false t40776 [(2,t40777),(4,t40778),(6,t40779),(7,t40780),(9,t40781)])
theorem t20036_ok : checkTreeNode 12 85 8 [5,1,0,7,0,3,0,0,4,0,2] [] [] t20036 = true := by
  dsimp only [t20036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40776_ok,t40777_ok,t40778_ok,t40779_ok,t40780_ok,t40781_ok]
  decide +kernel
def t20035 : CertTree := (.dual 10000 [(333,p 0x2e5a925d324e62268c41862082902),(334,p 0x2e5a924d120e61e68841842082102),(1000,p 0x172d492688e730d24420c2104),(1333,p 0x5a944cf1ce61a2108)] [])
theorem t20035_ok : checkTreeNode 12 85 8 [5,1,7,0,0,3,0,0,4,0,2] [] [] t20035 = true := by
  decide +kernel
def t20034 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t20034_ok : checkTreeNode 12 85 8 [5,1,0,0,0,3,0,0,4,0,2] [7] [] t20034 = true := by
  decide +kernel
def t20033 : CertTree := (.branch false t40770 [(2,t40771),(3,t40772),(4,t40773),(6,t40774),(8,t40775)])
theorem t20033_ok : checkTreeNode 12 85 8 [5,1,0,0,0,3,0,4,0,7,2] [] [] t20033 = true := by
  dsimp only [t20033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40770_ok,t40771_ok,t40772_ok,t40773_ok,t40774_ok,t40775_ok]
  decide +kernel
def t20032 : CertTree := (.dual 9998 [(333,p 0x2e5a922d482e59cc4cf34618830c2),(500,p 0x2e5a922d482241cc3cd24418820c2),(500,p 0x2e5a922d482241cc3cd24418818c2),(167,p 0x172d491e39cc3491c318818c2)] [])
theorem t20032_ok : checkTreeNode 12 85 8 [5,1,0,0,0,3,0,4,7,0,2] [] [] t20032 = true := by
  decide +kernel
def t20031 : CertTree := (.dual 10000 [(1111,p 0x2eb96940949c4a4c44f24418820c2),(1111,p 0x2e4a523491c318818c2),(556,p 0xb5282108)] [])
theorem t20031_ok : checkTreeNode 12 85 8 [5,1,0,0,0,3,7,4,0,0,2] [] [] t20031 = true := by
  decide +kernel
def t20030 : CertTree := (.branch false t40764 [(2,t40765),(3,t40766),(6,t40767),(8,t40768),(9,t40769)])
theorem t20030_ok : checkTreeNode 12 85 8 [5,1,0,0,7,3,0,4,0,0,2] [] [] t20030 = true := by
  dsimp only [t20030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40764_ok,t40765_ok,t40766_ok,t40767_ok,t40768_ok,t40769_ok]
  decide +kernel
def t20029 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t20029_ok : checkTreeNode 12 85 8 [5,1,0,7,0,3,0,4,0,0,2] [] [] t20029 = true := by
  decide +kernel
def t20028 : CertTree := (.dual 10001 [(417,p 0x2eb96941324e62268c41862082102),(833,p 0x2eb96941120e61e68841842082102),(833,p 0x2e99294111ce61a2108),(834,p 0x5294)] [])
theorem t20028_ok : checkTreeNode 12 85 8 [5,1,7,0,0,3,0,4,0,0,2] [] [] t20028 = true := by
  decide +kernel
def t20027 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t20027_ok : checkTreeNode 12 85 8 [5,1,0,0,0,3,0,4,0,0,2] [7] [] t20027 = true := by
  decide +kernel
def t20026 : CertTree := (.branch false t40758 [(2,t40759),(4,t40760),(6,t40761),(7,t40762),(8,t40763)])
theorem t20026_ok : checkTreeNode 12 85 8 [5,1,0,4,0,3,0,0,0,7,2] [] [] t20026 = true := by
  dsimp only [t20026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40758_ok,t40759_ok,t40760_ok,t40761_ok,t40762_ok,t40763_ok]
  decide +kernel
def t20025 : CertTree := (.branch false t40752 [(2,t40753),(4,t40754),(6,t40755),(7,t40756),(9,t40757)])
theorem t20025_ok : checkTreeNode 12 85 8 [5,1,0,4,0,3,0,0,7,0,2] [] [] t20025 = true := by
  dsimp only [t20025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40752_ok,t40753_ok,t40754_ok,t40755_ok,t40756_ok,t40757_ok]
  decide +kernel
def t20024 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t20024_ok : checkTreeNode 12 85 8 [5,1,0,4,0,3,0,7,0,0,2] [] [] t20024 = true := by
  decide +kernel
def t20023 : CertTree := (.dual 10002 [(1111,p 0x2ebae4a0e21061e394824418820c2),(556,p 0x2eba6420e21061e394824418820c2)] [])
theorem t20023_ok : checkTreeNode 12 85 8 [5,1,0,4,0,3,7,0,0,0,2] [] [] t20023 = true := by
  decide +kernel
def t20022 : CertTree := (.dual 10003 [(179,p 0x2ebaeb92730839441c834618830c2),(714,p 0x2ebae990730839439c834618828c2),(2143,p 0x2e9a239ce)] [])
theorem t20022_ok : checkTreeNode 12 85 8 [5,1,0,4,7,3,0,0,0,0,2] [] [] t20022 = true := by
  decide +kernel
def t20021 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t20021_ok : checkTreeNode 12 85 8 [5,1,7,4,0,3,0,0,0,0,2] [] [] t20021 = true := by
  decide +kernel
def t20020 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t20020_ok : checkTreeNode 12 85 8 [5,1,0,4,0,3,0,0,0,0,2] [7] [] t20020 = true := by
  decide +kernel
def t9137 : CertTree := (.branch false t20034 [(2,t20035),(3,t20036),(4,t20037),(6,t20038),(7,t20039),(9,t20040)])
theorem t9137_ok : checkTreeNode 12 85 7 [5,1,0,0,0,3,0,0,4,0,2] [] [] t9137 = true := by
  dsimp only [t9137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20034_ok,t20035_ok,t20036_ok,t20037_ok,t20038_ok,t20039_ok,t20040_ok]
  decide +kernel
def t9136 : CertTree := (.branch false t20027 [(2,t20028),(3,t20029),(4,t20030),(6,t20031),(8,t20032),(9,t20033)])
theorem t9136_ok : checkTreeNode 12 85 7 [5,1,0,0,0,3,0,4,0,0,2] [] [] t9136 = true := by
  dsimp only [t9136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20027_ok,t20028_ok,t20029_ok,t20030_ok,t20031_ok,t20032_ok,t20033_ok]
  decide +kernel
def t9135 : CertTree := (.branch false t20020 [(2,t20021),(4,t20022),(6,t20023),(7,t20024),(8,t20025),(9,t20026)])
theorem t9135_ok : checkTreeNode 12 85 7 [5,1,0,4,0,3,0,0,0,0,2] [] [] t9135 = true := by
  dsimp only [t9135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20020_ok,t20021_ok,t20022_ok,t20023_ok,t20024_ok,t20025_ok,t20026_ok]
  decide +kernel
def t3525 : CertTree := (.dual 2 [(1,p 0x133c73986923863105)] [])
theorem t3525_ok : checkTreeNode 12 85 6 [0,1,0,0,0,3,0,0,5,4,2] [] [] t3525 = true := by
  decide +kernel
def t3524 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839889a4883109),(1666,p 0x5)] [])
theorem t3524_ok : checkTreeNode 12 85 6 [0,1,0,0,0,3,0,5,0,4,2] [] [] t3524 = true := by
  decide +kernel
def t3523 : CertTree := (.dual 5 [(1,p 0x2ea90838841879a4883107),(2,p 0x3)] [])
theorem t3523_ok : checkTreeNode 12 85 6 [0,1,0,0,0,3,5,0,0,4,2] [] [] t3523 = true := by
  decide +kernel
def t3522 : CertTree := (.dual 9998 [(68,p 0x2ebae59cc2ce52278e310d),(206,p 0x2ebae59cc2ce52268c310d),(68,p 0x2ebae59cc28e52268c310d),(480,p 0x2eba241cc1ce51a58a3107),(342,p 0x2e99e39cc1ce51a3863107),(685,p 0x4d11ce7123863105),(2055,p 0x5)] [])
theorem t3522_ok : checkTreeNode 12 85 6 [0,1,0,0,5,3,0,0,0,4,2] [] [] t3522 = true := by
  decide +kernel
def t3521 : CertTree := (.dual 20 [(1,p 0x2eba641cc3c729058a3109),(1,p 0x2eba641cc3c72904883109),(1,p 0x2eba241cc3c72904883109),(4,p 0x5)] [])
theorem t3521_ok : checkTreeNode 12 85 6 [0,1,0,5,0,3,0,0,0,4,2] [] [] t3521 = true := by
  decide +kernel
def t3520 : CertTree := (.conflictDup 1 3 9 11)
theorem t3520_ok : checkTreeNode 12 85 6 [0,1,5,0,0,3,0,0,0,4,2] [] [] t3520 = true := by
  decide +kernel
def t3519 : CertTree := (.conflictDup 0 2 9 11)
theorem t3519_ok : checkTreeNode 12 85 6 [5,1,0,0,0,3,0,0,0,4,2] [] [] t3519 = true := by
  decide +kernel
def t3518 : CertTree := (.dual 48 [(2,p 0x5d75c939889e68a310b),(1,p 0x5d74c839879a5883109),(2,p 0x5d744839879a4883109),(3,p 0x5d14473986963863107),(1,p 0x44739c5884205),(15,p 0x3)] [])
theorem t3518_ok : checkTreeNode 12 85 6 [0,1,0,0,0,3,0,0,0,4,2] [5] [] t3518 = true := by
  decide +kernel
def t3517 : CertTree := (.dual 2 [(1,p 0x133c73986923863105)] [])
theorem t3517_ok : checkTreeNode 12 85 6 [0,1,0,0,0,3,0,0,4,5,2] [] [] t3517 = true := by
  decide +kernel
def t3516 : CertTree := (.dual 10001 [(127,p 0x5cb5245a905cb398aa678e310f),(126,p 0x5cb5245a905cb39899e68c310d),(253,p 0x5cb5245a904c839879a5883109),(633,p 0x5cb5245a9044839879a4883109),(507,p 0x2e5a923c73986923863105),(3417,p 0x3)] [])
theorem t3516_ok : checkTreeNode 12 85 6 [0,1,0,0,0,3,0,5,4,0,2] [] [] t3516 = true := by
  decide +kernel
def t3515 : CertTree := (.dual 10003 [(355,p 0x5cb524b96838b4189a278e310d),(97,p 0x5cb524b96838b41889e68c3109),(419,p 0x5cb524b92838941879a4883109),(64,p 0xb96a4884206923863107),(678,p 0x5cb5245923863105)] [])
theorem t3515_ok : checkTreeNode 12 85 6 [0,1,0,0,0,3,5,0,4,0,2] [] [] t3515 = true := by
  decide +kernel
def t3514 : CertTree := (.dual 10000 [(570,p 0x5cb524bae49cc24e51e68c310d),(302,p 0x5cb524ba239cc1ce51a3863107),(168,p 0x5cb52499e39cc1ce51a3863107),(269,p 0x5cb52499e39cc1ce5163863107),(168,p 0x2e5a924cf1ce6163863105),(134,p 0xb96a4931ce7123863105),(168,p 0xb96a4911ce7123863105)] [])
theorem t3514_ok : checkTreeNode 12 85 6 [0,1,0,0,5,3,0,0,4,0,2] [] [] t3514 = true := by
  decide +kernel
def t3513 : CertTree := (.dual 9999 [(345,p 0x5cb524ba649cc3c729068c310b),(1034,p 0x5cb524ba641cc3c72904883109),(1724,p 0x14a505)] [])
theorem t3513_ok : checkTreeNode 12 85 6 [0,1,0,5,0,3,0,0,4,0,2] [] [] t3513 = true := by
  decide +kernel
def t3512 : CertTree := (.dual 10001 [(127,p 0x5cb524bae59cc5531c830e410f),(126,p 0x5cb524bae59cc4cf18830c410d),(253,p 0x5cb524ba641cc3cd1483084109),(633,p 0x5cb524ba241cc3cd1083084109),(507,p 0xb96a4913c73986884205),(3417,p 0x3)] [])
theorem t3512_ok : checkTreeNode 12 85 6 [0,1,5,0,0,3,0,0,4,0,2] [] [] t3512 = true := by
  decide +kernel
def t3511 : CertTree := (.advance 0 2 t9137)
theorem t3511_ok : checkTreeNode 12 85 6 [5,1,0,0,0,3,0,0,4,0,2] [] [] t3511 = true := by
  dsimp only [t3511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9137_ok]
  decide +kernel
def t3510 : CertTree := (.dual 48 [(2,p 0xb96a4975c939889e68a310b),(1,p 0xb96a4974c839879a5883109),(2,p 0xb96a49744839879a4883109),(3,p 0xb96a4914473986963863107),(1,p 0x5a9444739c5884205),(15,p 0x3)] [])
theorem t3510_ok : checkTreeNode 12 85 6 [0,1,0,0,0,3,0,0,4,0,2] [5] [] t3510 = true := by
  decide +kernel
def t3509 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839889a4883109),(1666,p 0x5)] [])
theorem t3509_ok : checkTreeNode 12 85 6 [0,1,0,0,0,3,0,4,0,5,2] [] [] t3509 = true := by
  decide +kernel
def t3508 : CertTree := (.dual 10001 [(127,p 0x5cb5245a905cb398aa678e310f),(126,p 0x5cb5245a905cb39899e68c310d),(253,p 0x5cb5245a904c839879a5883109),(633,p 0x5cb5245a9044839879a4883109),(507,p 0x2e5a923c73986923863105),(3417,p 0x3)] [])
theorem t3508_ok : checkTreeNode 12 85 6 [0,1,0,0,0,3,0,4,5,0,2] [] [] t3508 = true := by
  decide +kernel
def t3507 : CertTree := (.dual 10006 [(148,p 0x5d72d2816938b498aa678e310f),(25,p 0x5d72d2816938b4988a278e310f),(378,p 0x5d72d2816938b49889e68c3109),(238,p 0x5cb4a47964883107),(345,p 0x5ca4a47924883107),(238,p 0x5ca4a46923863107),(534,p 0x172929084205),(3747,p 0x3)] [])
theorem t3507_ok : checkTreeNode 12 85 6 [0,1,0,0,0,3,5,4,0,0,2] [] [] t3507 = true := by
  decide +kernel
def t3506 : CertTree := (.dual 7 [(1,p 0x5d72d282641cc20e51a58a3107)] [])
theorem t3506_ok : checkTreeNode 12 85 6 [0,1,0,0,5,3,0,4,0,0,2] [] [] t3506 = true := by
  decide +kernel
def t3505 : CertTree := (.dual 10004 [(455,p 0x5d72d282e49cc44729068a310b),(909,p 0x5d72d282241cc3c62904883109),(454,p 0x5a941ce70a5285)] [])
theorem t3505_ok : checkTreeNode 12 85 6 [0,1,0,5,0,3,0,4,0,0,2] [] [] t3505 = true := by
  decide +kernel
def t3504 : CertTree := (.dual 10000 [(30,p 0x5d72d282e59cc5d12083104111),(149,p 0x5d72d282e59cc5d118830c410d),(29,p 0x5d72d282e59cc55118830c410d),(1151,p 0x5d72d282241cc3cd1083084109),(139,p 0x16a51120e60c5287),(139,p 0x2d4a0c5285),(3393,p 0x3)] [])
theorem t3504_ok : checkTreeNode 12 85 6 [0,1,5,0,0,3,0,4,0,0,2] [] [] t3504 = true := by
  decide +kernel
def t3503 : CertTree := (.advance 0 2 t9136)
theorem t3503_ok : checkTreeNode 12 85 6 [5,1,0,0,0,3,0,4,0,0,2] [] [] t3503 = true := by
  dsimp only [t3503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9136_ok]
  decide +kernel
def t3502 : CertTree := (.dual 48 [(2,p 0xbae5a505c939889e68a310b),(1,p 0xbae5a504c839879a5883109),(2,p 0xbae5a5044839879a4883109),(3,p 0x2e5a524473986963863107),(1,p 0x16a50739c5884205),(15,p 0x3)] [])
theorem t3502_ok : checkTreeNode 12 85 6 [0,1,0,0,0,3,0,4,0,0,2] [5] [] t3502 = true := by
  decide +kernel
def t3501 : CertTree := (.dual 20 [(1,p 0x2eba641cc3c729058a3109),(1,p 0x2eba641cc3c72904883109),(1,p 0x2eba241cc3c72904883109),(4,p 0x5)] [])
theorem t3501_ok : checkTreeNode 12 85 6 [0,1,0,4,0,3,0,0,0,5,2] [] [] t3501 = true := by
  decide +kernel
def t3500 : CertTree := (.dual 9999 [(345,p 0x5cb524ba649cc3c729068c310b),(1034,p 0x5cb524ba641cc3c72904883109),(1724,p 0x14a505)] [])
theorem t3500_ok : checkTreeNode 12 85 6 [0,1,0,4,0,3,0,0,5,0,2] [] [] t3500 = true := by
  decide +kernel
def t3499 : CertTree := (.dual 10000 [(306,p 0x5d72d282e59cc44829078c310d),(102,p 0x5d72d282641cc3c729068a3109),(816,p 0x5d72d282241cc3c62904883109),(103,p 0x5cb4a478e730d18a4083185),(408,p 0x1725290e7385),(153,p 0x14a505),(51,p 0x14a503),(3112,p 0x3)] [])
theorem t3499_ok : checkTreeNode 12 85 6 [0,1,0,4,0,3,0,5,0,0,2] [] [] t3499 = true := by
  decide +kernel
def t3498 : CertTree := (.dual 10001 [(247,p 0x5d75cb41c5a0c44829078e310f),(185,p 0x5d75cb41c4a0c44729068a310b),(741,p 0x5d75c841c420c3c62904883109),(62,p 0x5d321080a5285),(679,p 0xb929485),(61,p 0x16a505)] [])
theorem t3498_ok : checkTreeNode 12 85 6 [0,1,0,4,0,3,5,0,0,0,2] [] [] t3498 = true := by
  decide +kernel
def t3497 : CertTree := (.dual 10003 [(349,p 0x5d75d72ce616728839068c310d),(297,p 0x2ebae890730839468c310d),(78,p 0x2ebae88e73073943863107),(658,p 0x175d14473983863107),(13,p 0x175484203863107),(259,p 0x2ea908405),(13,p 0x2d4a108405),(3333,p 0x3)] [])
theorem t3497_ok : checkTreeNode 12 85 6 [0,1,0,4,5,3,0,0,0,0,2] [] [] t3497 = true := by
  decide +kernel
def t3496 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394818a30a510b),(1,p 0x2ebae990730f18a40a5189),(2,p 0x175d744839878c5209),(3,p 0x175d144739868a5207),(1,p 0x16a5111ce70a5285),(15,p 0x3)] [])
theorem t3496_ok : checkTreeNode 12 85 6 [0,1,5,4,0,3,0,0,0,0,2] [] [] t3496 = true := by
  decide +kernel
def t3495 : CertTree := (.advance 0 2 t9135)
theorem t3495_ok : checkTreeNode 12 85 6 [5,1,0,4,0,3,0,0,0,0,2] [] [] t3495 = true := by
  dsimp only [t3495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9135_ok]
  decide +kernel
def t3494 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44729068a310b),(1,p 0xbaeba641cc3c62905883109),(2,p 0xbaeba241cc3c62904883109),(3,p 0xbae8a239cc3452903863107),(1,p 0x16a5111ce70a5285),(15,p 0x3)] [])
theorem t3494_ok : checkTreeNode 12 85 6 [0,1,0,4,0,3,0,0,0,0,2] [5] [] t3494 = true := by
  decide +kernel
def t1072 : CertTree := (.dual 10003 [(1429,p 0xbaea9283913cb14830a4109),(1428,p 0x174c842078a5287)] [])
theorem t1072_ok : checkTreeNode 12 85 5 [0,1,4,0,0,0,3,0,0,0,2] [] [] t1072 = true := by
  decide +kernel
def t1070 : CertTree := (.dual 48 [(2,p 0x175d72d072689e68a310b),(1,p 0x175d725072279a5883109),(2,p 0x175d721072279a4883109),(3,p 0x175d121071e6963863107),(1,p 0x5a9421081a5884205),(15,p 0x3)] [])
theorem t1070_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,3,0,0,0,2] [4] [] t1070 = true := by
  decide +kernel
def t1069 : CertTree := (.branch false t3518 [(0,t3519),(2,t3520),(3,t3521),(4,t3522),(6,t3523),(7,t3524),(8,t3525)])
theorem t1069_ok : checkTreeNode 12 85 5 [0,1,0,0,0,3,0,0,0,4,2] [] [] t1069 = true := by
  dsimp only [t1069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3518_ok,t3519_ok,t3520_ok,t3521_ok,t3522_ok,t3523_ok,t3524_ok,t3525_ok]
  decide +kernel
def t1068 : CertTree := (.branch false t3510 [(0,t3511),(2,t3512),(3,t3513),(4,t3514),(6,t3515),(7,t3516),(9,t3517)])
theorem t1068_ok : checkTreeNode 12 85 5 [0,1,0,0,0,3,0,0,4,0,2] [] [] t1068 = true := by
  dsimp only [t1068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3510_ok,t3511_ok,t3512_ok,t3513_ok,t3514_ok,t3515_ok,t3516_ok,t3517_ok]
  decide +kernel
def t1067 : CertTree := (.branch false t3502 [(0,t3503),(2,t3504),(3,t3505),(4,t3506),(6,t3507),(8,t3508),(9,t3509)])
theorem t1067_ok : checkTreeNode 12 85 5 [0,1,0,0,0,3,0,4,0,0,2] [] [] t1067 = true := by
  dsimp only [t1067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3502_ok,t3503_ok,t3504_ok,t3505_ok,t3506_ok,t3507_ok,t3508_ok,t3509_ok]
  decide +kernel
def t1066 : CertTree := (.dual 10001 [(1786,p 0xbae992838841879a4883107),(357,p 0xbae89083884187923863107),(714,p 0x2d4a084205)] [])
theorem t1066_ok : checkTreeNode 12 85 5 [0,1,0,0,0,3,4,0,0,0,2] [] [] t1066 = true := by
  decide +kernel
def t1065 : CertTree := (.dual 10003 [(179,p 0xbaebae49cc24e51e68c310d),(357,p 0xbaebaa49cc24e51e68c310d),(893,p 0xbae9a239cc1ce51a3863107),(178,p 0x5d74cf1ce6163863107),(179,p 0x174c84203863105),(714,p 0x2d4a108405)] [])
theorem t1065_ok : checkTreeNode 12 85 5 [0,1,0,0,4,3,0,0,0,0,2] [] [] t1065 = true := by
  decide +kernel
def t1064 : CertTree := (.branch false t3494 [(0,t3495),(2,t3496),(4,t3497),(6,t3498),(7,t3499),(8,t3500),(9,t3501)])
theorem t1064_ok : checkTreeNode 12 85 5 [0,1,0,4,0,3,0,0,0,0,2] [] [] t1064 = true := by
  dsimp only [t1064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3494_ok,t3495_ok,t3496_ok,t3497_ok,t3498_ok,t3499_ok,t3500_ok,t3501_ok]
  decide +kernel
end Pure12L85
