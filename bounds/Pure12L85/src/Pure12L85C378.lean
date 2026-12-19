import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209759 : CertTree := (.conflictDup 3 5 7 9)
theorem t209759_ok : checkTreeNode 12 85 16 [1,7,0,5,13,4,6,15,3,9,2] [] [] t209759 = true := by
  decide +kernel
def t209758 : CertTree := (.conflictDup 0 3 4 7)
theorem t209758_ok : checkTreeNode 12 85 16 [1,7,15,5,13,4,6,0,3,9,2] [] [] t209758 = true := by
  decide +kernel
def t209757 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209757_ok : checkTreeNode 12 85 16 [1,7,0,5,13,4,6,0,3,9,2] [15] [] t209757 = true := by
  decide +kernel
def t209756 : CertTree := (.conflictDup 2 4 7 9)
theorem t209756_ok : checkTreeNode 12 85 16 [1,7,13,5,0,4,6,15,3,9,2] [] [] t209756 = true := by
  decide +kernel
def t209755 : CertTree := (.conflictDup 1 4 4 7)
theorem t209755_ok : checkTreeNode 12 85 16 [1,7,13,5,15,4,6,0,3,9,2] [] [] t209755 = true := by
  decide +kernel
def t209754 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t209754_ok : checkTreeNode 12 85 16 [1,7,13,5,0,4,6,0,3,9,2] [15] [] t209754 = true := by
  decide +kernel
def t206311 : CertTree := (.branch false t209757 [(2,t209758),(7,t209759)])
theorem t206311_ok : checkTreeNode 12 85 15 [1,7,0,5,13,4,6,0,3,9,2] [] [] t206311 = true := by
  dsimp only [t206311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209757_ok,t209758_ok,t209759_ok]
  decide +kernel
def t206310 : CertTree := (.branch false t209754 [(4,t209755),(7,t209756)])
theorem t206310_ok : checkTreeNode 12 85 15 [1,7,13,5,0,4,6,0,3,9,2] [] [] t206310 = true := by
  dsimp only [t206310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209754_ok,t209755_ok,t209756_ok]
  decide +kernel
def t196894 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t196894_ok : checkTreeNode 12 85 14 [1,7,0,5,0,4,6,13,3,9,2] [] [] t196894 = true := by
  decide +kernel
def t196893 : CertTree := (.advance 8 11 t206311)
theorem t196893_ok : checkTreeNode 12 85 14 [1,7,0,5,13,4,6,0,3,9,2] [] [] t196893 = true := by
  dsimp only [t196893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206311_ok]
  decide +kernel
def t196892 : CertTree := (.advance 8 11 t206310)
theorem t196892_ok : checkTreeNode 12 85 14 [1,7,13,5,0,4,6,0,3,9,2] [] [] t196892 = true := by
  dsimp only [t196892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206310_ok]
  decide +kernel
def t196891 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t196891_ok : checkTreeNode 12 85 14 [1,7,0,5,0,4,6,0,3,9,2] [13] [] t196891 = true := by
  decide +kernel
def t176909 : CertTree := (.conflictDup 3 5 8 10)
theorem t176909_ok : checkTreeNode 12 85 13 [1,6,0,10,5,4,0,8,3,12,2] [] [] t176909 = true := by
  decide +kernel
def t176908 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t176908_ok : checkTreeNode 12 85 13 [1,6,0,10,5,4,12,8,3,0,2] [] [] t176908 = true := by
  decide +kernel
def t176907 : CertTree := (.conflictDup 0 3 3 6)
theorem t176907_ok : checkTreeNode 12 85 13 [1,6,12,10,5,4,0,8,3,0,2] [] [] t176907 = true := by
  decide +kernel
def t176906 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t176906_ok : checkTreeNode 12 85 13 [1,6,0,10,5,4,0,8,3,0,2] [12] [] t176906 = true := by
  decide +kernel
def t176905 : CertTree := (.conflictDup 0 3 8 11)
theorem t176905_ok : checkTreeNode 12 85 13 [1,6,10,0,5,4,0,8,3,12,2] [] [] t176905 = true := by
  decide +kernel
def t176904 : CertTree := (.conflictDup 1 3 5 7)
theorem t176904_ok : checkTreeNode 12 85 13 [1,6,10,0,5,4,12,8,3,0,2] [] [] t176904 = true := by
  decide +kernel
def t176903 : CertTree := (.conflictDup 0 3 3 5)
theorem t176903_ok : checkTreeNode 12 85 13 [1,6,10,12,5,4,0,8,3,0,2] [] [] t176903 = true := by
  decide +kernel
def t176902 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t176902_ok : checkTreeNode 12 85 13 [1,6,10,0,5,4,0,8,3,0,2] [12] [] t176902 = true := by
  decide +kernel
def t176901 : CertTree := (.branch false t196891 [(2,t196892),(4,t196893),(7,t196894)])
theorem t176901_ok : checkTreeNode 12 85 13 [1,7,0,5,0,4,6,0,3,9,2] [] [] t176901 = true := by
  dsimp only [t176901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196891_ok,t196892_ok,t196893_ok,t196894_ok]
  decide +kernel
def t143723 : CertTree := (.branch false t176906 [(2,t176907),(6,t176908),(9,t176909)])
theorem t143723_ok : checkTreeNode 12 85 12 [1,6,0,10,5,4,0,8,3,0,2] [] [] t143723 = true := by
  dsimp only [t143723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176906_ok,t176907_ok,t176908_ok,t176909_ok]
  decide +kernel
def t143722 : CertTree := (.branch false t176902 [(3,t176903),(6,t176904),(9,t176905)])
theorem t143722_ok : checkTreeNode 12 85 12 [1,6,10,0,5,4,0,8,3,0,2] [] [] t143722 = true := by
  dsimp only [t143722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176902_ok,t176903_ok,t176904_ok,t176905_ok]
  decide +kernel
def t143721 : CertTree := (.conflictDup 7 9 9 11)
theorem t143721_ok : checkTreeNode 12 85 12 [1,6,8,0,5,4,0,10,3,11,2] [] [] t143721 = true := by
  decide +kernel
def t143720 : CertTree := (.conflictDup 0 3 5 7)
theorem t143720_ok : checkTreeNode 12 85 12 [1,6,8,0,5,4,11,10,3,0,2] [] [] t143720 = true := by
  decide +kernel
def t143719 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t143719_ok : checkTreeNode 12 85 12 [1,6,8,11,5,4,0,10,3,0,2] [] [] t143719 = true := by
  decide +kernel
def t143718 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t143718_ok : checkTreeNode 12 85 12 [1,6,8,0,5,4,0,10,3,0,2] [11] [] t143718 = true := by
  decide +kernel
def t143717 : CertTree := (.advance 8 10 t176901)
theorem t143717_ok : checkTreeNode 12 85 12 [1,7,0,5,0,4,6,0,3,9,2] [] [] t143717 = true := by
  dsimp only [t143717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176901_ok]
  decide +kernel
def t143716 : CertTree := (.conflictDup 1 3 8 11)
theorem t143716_ok : checkTreeNode 12 85 12 [1,7,9,5,0,4,6,0,3,11,2] [] [] t143716 = true := by
  decide +kernel
def t143715 : CertTree := (.conflictDup 2 4 7 9)
theorem t143715_ok : checkTreeNode 12 85 12 [1,7,9,5,0,4,6,11,3,0,2] [] [] t143715 = true := by
  decide +kernel
def t143714 : CertTree := (.conflictDup 1 4 4 7)
theorem t143714_ok : checkTreeNode 12 85 12 [1,7,9,5,11,4,6,0,3,0,2] [] [] t143714 = true := by
  decide +kernel
def t143713 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t143713_ok : checkTreeNode 12 85 12 [1,7,9,5,0,4,6,0,3,0,2] [11] [] t143713 = true := by
  decide +kernel
def t104700 : CertTree := (.conflictDup 1 3 8 10)
theorem t104700_ok : checkTreeNode 12 85 11 [1,7,6,0,5,4,0,0,3,10,2] [] [] t104700 = true := by
  decide +kernel
def t104699 : CertTree := (.conflictDup 1 3 7 9)
theorem t104699_ok : checkTreeNode 12 85 11 [1,7,6,0,5,4,0,10,3,0,2] [] [] t104699 = true := by
  decide +kernel
def t104698 : CertTree := (.conflictDup 0 3 5 7)
theorem t104698_ok : checkTreeNode 12 85 11 [1,7,6,0,5,4,10,0,3,0,2] [] [] t104698 = true := by
  decide +kernel
def t104697 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t104697_ok : checkTreeNode 12 85 11 [1,7,6,10,5,4,0,0,3,0,2] [] [] t104697 = true := by
  decide +kernel
def t104696 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t104696_ok : checkTreeNode 12 85 11 [1,7,6,0,5,4,0,0,3,0,2] [10] [] t104696 = true := by
  decide +kernel
def t104695 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t104695_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,0,8,3,10,2] [] [] t104695 = true := by
  decide +kernel
def t104694 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t104694_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,10,8,3,0,2] [] [] t104694 = true := by
  decide +kernel
def t104693 : CertTree := (.advance 7 9 t143723)
theorem t104693_ok : checkTreeNode 12 85 11 [1,6,0,10,5,4,0,8,3,0,2] [] [] t104693 = true := by
  dsimp only [t104693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143723_ok]
  decide +kernel
def t104692 : CertTree := (.advance 7 9 t143722)
theorem t104692_ok : checkTreeNode 12 85 11 [1,6,10,0,5,4,0,8,3,0,2] [] [] t104692 = true := by
  dsimp only [t104692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143722_ok]
  decide +kernel
def t104691 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t104691_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,0,8,3,0,2] [10] [] t104691 = true := by
  decide +kernel
def t104690 : CertTree := (.conflictDup 5 7 9 11)
theorem t104690_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,8,0,3,10,2] [] [] t104690 = true := by
  decide +kernel
def t104689 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t104689_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,8,10,3,0,2] [] [] t104689 = true := by
  decide +kernel
def t104688 : CertTree := (.dual 10006 [(417,p 0xb96a4972d0716830b4144a083c718838c2),(833,p 0x5cb5244a1024318818c2),(417,p 0xb96a48942018c6)] [])
theorem t104688_ok : checkTreeNode 12 85 11 [1,6,0,10,5,4,8,0,3,0,2] [] [] t104688 = true := by
  decide +kernel
def t104687 : CertTree := (.conflictDup 0 3 4 7)
theorem t104687_ok : checkTreeNode 12 85 11 [1,6,10,0,5,4,8,0,3,0,2] [] [] t104687 = true := by
  decide +kernel
def t104686 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t104686_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,8,0,3,0,2] [10] [] t104686 = true := by
  decide +kernel
def t104685 : CertTree := (.conflictDup 3 5 8 10)
theorem t104685_ok : checkTreeNode 12 85 11 [1,6,0,8,5,4,0,0,3,10,2] [] [] t104685 = true := by
  decide +kernel
def t104684 : CertTree := (.conflictDup 3 5 7 9)
theorem t104684_ok : checkTreeNode 12 85 11 [1,6,0,8,5,4,0,10,3,0,2] [] [] t104684 = true := by
  decide +kernel
def t104683 : CertTree := (.dual 10006 [(417,p 0xb96a4972d0716830b4144a083c718838c2),(833,p 0x5cb5244a1024318818c2),(417,p 0xb96a48942018c6)] [])
theorem t104683_ok : checkTreeNode 12 85 11 [1,6,0,8,5,4,10,0,3,0,2] [] [] t104683 = true := by
  decide +kernel
def t104682 : CertTree := (.conflictDup 0 3 3 6)
theorem t104682_ok : checkTreeNode 12 85 11 [1,6,10,8,5,4,0,0,3,0,2] [] [] t104682 = true := by
  decide +kernel
def t104681 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t104681_ok : checkTreeNode 12 85 11 [1,6,0,8,5,4,0,0,3,0,2] [10] [] t104681 = true := by
  decide +kernel
def t104680 : CertTree := (.conflictDup 0 3 8 11)
theorem t104680_ok : checkTreeNode 12 85 11 [1,6,8,0,5,4,0,0,3,10,2] [] [] t104680 = true := by
  decide +kernel
def t104679 : CertTree := (.branch false t143718 [(3,t143719),(6,t143720),(9,t143721)])
theorem t104679_ok : checkTreeNode 12 85 11 [1,6,8,0,5,4,0,10,3,0,2] [] [] t104679 = true := by
  dsimp only [t104679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143718_ok,t143719_ok,t143720_ok,t143721_ok]
  decide +kernel
def t104678 : CertTree := (.conflictDup 1 3 5 7)
theorem t104678_ok : checkTreeNode 12 85 11 [1,6,8,0,5,4,10,0,3,0,2] [] [] t104678 = true := by
  decide +kernel
def t104677 : CertTree := (.conflictDup 0 3 3 5)
theorem t104677_ok : checkTreeNode 12 85 11 [1,6,8,10,5,4,0,0,3,0,2] [] [] t104677 = true := by
  decide +kernel
def t104676 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t104676_ok : checkTreeNode 12 85 11 [1,6,8,0,5,4,0,0,3,0,2] [10] [] t104676 = true := by
  decide +kernel
def t104675 : CertTree := (.dual 10002 [(357,p 0x1724e622314814a3122082),(1072,p 0x1320e61e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t104675_ok : checkTreeNode 12 85 11 [1,0,7,5,0,4,0,10,3,6,2] [] [] t104675 = true := by
  decide +kernel
def t104674 : CertTree := (.dual 10 [(1,p 0x2e4a0e25061e394818a3122082),(2,p 0x421014a50a1082)] [])
theorem t104674_ok : checkTreeNode 12 85 11 [1,0,7,5,0,4,10,0,3,6,2] [] [] t104674 = true := by
  decide +kernel
def t104673 : CertTree := (.dual 10001 [(60,p 0x2e990730739439c81ce3162882),(181,p 0x2e990730739439c81ce3122082),(964,p 0xba641cc1ce5122082),(60,p 0xaa641cc1ce5122082),(181,p 0x9a241cc1ce5122082),(120,p 0x4511ce6122082),(121,p 0x4511ce60e1882)] [])
theorem t104673_ok : checkTreeNode 12 85 11 [1,0,7,5,10,4,0,0,3,6,2] [] [] t104673 = true := by
  decide +kernel
def t104672 : CertTree := (.conflictDup 0 2 8 11)
theorem t104672_ok : checkTreeNode 12 85 11 [1,10,7,5,0,4,0,0,3,6,2] [] [] t104672 = true := by
  decide +kernel
def t104671 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t104671_ok : checkTreeNode 12 85 11 [1,0,7,5,0,4,0,0,3,6,2] [10] [] t104671 = true := by
  decide +kernel
def t104670 : CertTree := (.advance 9 11 t143717)
theorem t104670_ok : checkTreeNode 12 85 11 [1,7,0,5,0,4,6,0,3,9,2] [] [] t104670 = true := by
  dsimp only [t104670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143717_ok]
  decide +kernel
def t104669 : CertTree := (.branch false t143713 [(4,t143714),(7,t143715),(9,t143716)])
theorem t104669_ok : checkTreeNode 12 85 11 [1,7,9,5,0,4,6,0,3,0,2] [] [] t104669 = true := by
  dsimp only [t104669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143713_ok,t143714_ok,t143715_ok,t143716_ok]
  decide +kernel
def t104668 : CertTree := (.conflictDup 4 6 8 10)
theorem t104668_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,0,8,3,10,2] [] [] t104668 = true := by
  decide +kernel
def t104667 : CertTree := (.conflictDup 3 6 6 8)
theorem t104667_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,10,8,3,0,2] [] [] t104667 = true := by
  decide +kernel
def t104666 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t104666_ok : checkTreeNode 12 85 11 [1,6,10,5,9,4,0,8,3,0,2] [] [] t104666 = true := by
  decide +kernel
def t104665 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104665_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,0,8,3,0,2] [10] [] t104665 = true := by
  decide +kernel
def t104664 : CertTree := (.conflictDup 5 7 9 11)
theorem t104664_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,8,0,3,10,2] [] [] t104664 = true := by
  decide +kernel
def t104663 : CertTree := (.conflictDup 4 6 7 9)
theorem t104663_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,8,10,3,0,2] [] [] t104663 = true := by
  decide +kernel
def t104662 : CertTree := (.conflictDup 1 4 4 7)
theorem t104662_ok : checkTreeNode 12 85 11 [1,6,10,5,9,4,8,0,3,0,2] [] [] t104662 = true := by
  decide +kernel
def t104661 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104661_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,8,0,3,0,2] [10] [] t104661 = true := by
  decide +kernel
def t66872 : CertTree := (.branch false t104696 [(3,t104697),(6,t104698),(7,t104699),(9,t104700)])
theorem t66872_ok : checkTreeNode 12 85 10 [1,7,6,0,5,4,0,0,3,0,2] [] [] t66872 = true := by
  dsimp only [t66872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104696_ok,t104697_ok,t104698_ok,t104699_ok,t104700_ok]
  decide +kernel
def t66871 : CertTree := (.branch false t104691 [(2,t104692),(3,t104693),(6,t104694),(9,t104695)])
theorem t66871_ok : checkTreeNode 12 85 10 [1,6,0,0,5,4,0,8,3,0,2] [] [] t66871 = true := by
  dsimp only [t66871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104691_ok,t104692_ok,t104693_ok,t104694_ok,t104695_ok]
  decide +kernel
def t66870 : CertTree := (.branch false t104686 [(2,t104687),(3,t104688),(7,t104689),(9,t104690)])
theorem t66870_ok : checkTreeNode 12 85 10 [1,6,0,0,5,4,8,0,3,0,2] [] [] t66870 = true := by
  dsimp only [t66870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104686_ok,t104687_ok,t104688_ok,t104689_ok,t104690_ok]
  decide +kernel
def t66869 : CertTree := (.branch false t104681 [(2,t104682),(6,t104683),(7,t104684),(9,t104685)])
theorem t66869_ok : checkTreeNode 12 85 10 [1,6,0,8,5,4,0,0,3,0,2] [] [] t66869 = true := by
  dsimp only [t66869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104681_ok,t104682_ok,t104683_ok,t104684_ok,t104685_ok]
  decide +kernel
def t66868 : CertTree := (.branch false t104676 [(3,t104677),(6,t104678),(7,t104679),(9,t104680)])
theorem t66868_ok : checkTreeNode 12 85 10 [1,6,8,0,5,4,0,0,3,0,2] [] [] t66868 = true := by
  dsimp only [t66868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104676_ok,t104677_ok,t104678_ok,t104679_ok,t104680_ok]
  decide +kernel
def t66867 : CertTree := (.branch false t104671 [(1,t104672),(4,t104673),(6,t104674),(7,t104675)])
theorem t66867_ok : checkTreeNode 12 85 10 [1,0,7,5,0,4,0,0,3,6,2] [] [] t66867 = true := by
  dsimp only [t66867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104671_ok,t104672_ok,t104673_ok,t104674_ok,t104675_ok]
  decide +kernel
def t66866 : CertTree := (.advance 5 7 t104670)
theorem t66866_ok : checkTreeNode 12 85 10 [1,7,0,5,0,4,6,0,3,9,2] [] [] t66866 = true := by
  dsimp only [t66866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104670_ok]
  decide +kernel
def t66865 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t66865_ok : checkTreeNode 12 85 10 [1,7,0,5,0,4,6,9,3,0,2] [] [] t66865 = true := by
  decide +kernel
def t66864 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x172d49264a0e2c418820c2),(3462,p 0x5294)] [])
theorem t66864_ok : checkTreeNode 12 85 10 [1,7,0,5,9,4,6,0,3,0,2] [] [] t66864 = true := by
  decide +kernel
def t66863 : CertTree := (.advance 5 7 t104669)
theorem t66863_ok : checkTreeNode 12 85 10 [1,7,9,5,0,4,6,0,3,0,2] [] [] t66863 = true := by
  dsimp only [t66863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104669_ok]
  decide +kernel
def t66862 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66862_ok : checkTreeNode 12 85 10 [1,7,0,5,0,4,6,0,3,0,2] [9] [] t66862 = true := by
  decide +kernel
def t66861 : CertTree := (.dual 10002 [(1667,p 0x1324e61a314824418820c2),(3333,p 0x294a)] [])
theorem t66861_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,0,9,3,8,2] [] [] t66861 = true := by
  decide +kernel
def t66860 : CertTree := (.conflictDup 5 7 8 11)
theorem t66860_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,9,0,3,8,2] [] [] t66860 = true := by
  decide +kernel
def t66859 : CertTree := (.conflictDup 4 6 8 11)
theorem t66859_ok : checkTreeNode 12 85 10 [1,6,0,5,9,4,0,0,3,8,2] [] [] t66859 = true := by
  decide +kernel
def t66858 : CertTree := (.dual 16 [(2,p 0x5d120e61e3148),(1,p 0x4cf1ce61a3148),(2,p 0x113c7398294a)] [])
theorem t66858_ok : checkTreeNode 12 85 10 [1,6,9,5,0,4,0,0,3,8,2] [] [] t66858 = true := by
  decide +kernel
def t66857 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t66857_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,0,0,3,8,2] [9] [] t66857 = true := by
  decide +kernel
def t66856 : CertTree := (.conflictDup 7 9 9 11)
theorem t66856_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,0,8,3,9,2] [] [] t66856 = true := by
  decide +kernel
def t66855 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66855_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,9,8,3,0,2] [] [] t66855 = true := by
  decide +kernel
def t66854 : CertTree := (.branch false t104665 [(2,t104666),(6,t104667),(9,t104668)])
theorem t66854_ok : checkTreeNode 12 85 10 [1,6,0,5,9,4,0,8,3,0,2] [] [] t66854 = true := by
  dsimp only [t66854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104665_ok,t104666_ok,t104667_ok,t104668_ok]
  decide +kernel
def t66853 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t66853_ok : checkTreeNode 12 85 10 [1,6,9,5,0,4,0,8,3,0,2] [] [] t66853 = true := by
  decide +kernel
def t66852 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t66852_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,0,8,3,0,2] [9] [] t66852 = true := by
  decide +kernel
def t66851 : CertTree := (.conflictDup 5 7 8 10)
theorem t66851_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,8,0,3,9,2] [] [] t66851 = true := by
  decide +kernel
def t66850 : CertTree := (.conflictDup 5 7 7 9)
theorem t66850_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,8,9,3,0,2] [] [] t66850 = true := by
  decide +kernel
def t66849 : CertTree := (.branch false t104661 [(2,t104662),(7,t104663),(9,t104664)])
theorem t66849_ok : checkTreeNode 12 85 10 [1,6,0,5,9,4,8,0,3,0,2] [] [] t66849 = true := by
  dsimp only [t66849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104661_ok,t104662_ok,t104663_ok,t104664_ok]
  decide +kernel
def t66848 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t66848_ok : checkTreeNode 12 85 10 [1,6,9,5,0,4,8,0,3,0,2] [] [] t66848 = true := by
  decide +kernel
def t66847 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66847_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,8,0,3,0,2] [9] [] t66847 = true := by
  decide +kernel
def t66846 : CertTree := (.conflictDup 4 6 8 10)
theorem t66846_ok : checkTreeNode 12 85 10 [1,6,0,5,8,4,0,0,3,9,2] [] [] t66846 = true := by
  decide +kernel
def t66845 : CertTree := (.conflictDup 4 6 7 9)
theorem t66845_ok : checkTreeNode 12 85 10 [1,6,0,5,8,4,0,9,3,0,2] [] [] t66845 = true := by
  decide +kernel
def t66844 : CertTree := (.conflictDup 3 5 5 7)
theorem t66844_ok : checkTreeNode 12 85 10 [1,6,0,5,8,4,9,0,3,0,2] [] [] t66844 = true := by
  decide +kernel
def t66843 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t66843_ok : checkTreeNode 12 85 10 [1,6,9,5,8,4,0,0,3,0,2] [] [] t66843 = true := by
  decide +kernel
def t66842 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66842_ok : checkTreeNode 12 85 10 [1,6,0,5,8,4,0,0,3,0,2] [9] [] t66842 = true := by
  decide +kernel
def t35958 : CertTree := (.advance 4 6 t66872)
theorem t35958_ok : checkTreeNode 12 85 9 [1,7,6,0,5,4,0,0,3,0,2] [] [] t35958 = true := by
  dsimp only [t35958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66872_ok]
  decide +kernel
def t35957 : CertTree := (.dual 4 [(1,p 0x4cf1ce60e728b1c318818c2),(1,p 0x131ce71618c6)] [])
theorem t35957_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,0,0,3,8,2] [] [] t35957 = true := by
  decide +kernel
def t35956 : CertTree := (.advance 4 6 t66871)
theorem t35956_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,0,8,3,0,2] [] [] t35956 = true := by
  dsimp only [t35956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66871_ok]
  decide +kernel
def t35955 : CertTree := (.advance 4 6 t66870)
theorem t35955_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,8,0,3,0,2] [] [] t35955 = true := by
  dsimp only [t35955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66870_ok]
  decide +kernel
def t35954 : CertTree := (.advance 4 6 t66869)
theorem t35954_ok : checkTreeNode 12 85 9 [1,6,0,8,5,4,0,0,3,0,2] [] [] t35954 = true := by
  dsimp only [t35954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66869_ok]
  decide +kernel
def t35953 : CertTree := (.advance 4 6 t66868)
theorem t35953_ok : checkTreeNode 12 85 9 [1,6,8,0,5,4,0,0,3,0,2] [] [] t35953 = true := by
  dsimp only [t35953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66868_ok]
  decide +kernel
def t35952 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t35952_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,0,0,3,0,2] [8] [] t35952 = true := by
  decide +kernel
def t35951 : CertTree := (.advance 8 10 t66867)
theorem t35951_ok : checkTreeNode 12 85 9 [1,0,7,5,0,4,0,0,3,6,2] [] [] t35951 = true := by
  dsimp only [t35951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66867_ok]
  decide +kernel
def t35950 : CertTree := (.conflictDup 5 7 9 11)
theorem t35950_ok : checkTreeNode 12 85 9 [1,0,7,5,0,4,6,0,3,8,2] [] [] t35950 = true := by
  decide +kernel
def t35949 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394818a3162882),(1,p 0x2e5a922d481e314814a3122082),(2,p 0x172d4916a40f18a4122082),(3,p 0xb96a48d14a40e1882),(1,p 0x5a9414a50a1082)] [])
theorem t35949_ok : checkTreeNode 12 85 9 [1,0,7,5,0,4,6,8,3,0,2] [] [] t35949 = true := by
  decide +kernel
def t35948 : CertTree := (.conflictDup 2 4 4 6)
theorem t35948_ok : checkTreeNode 12 85 9 [1,0,7,5,8,4,6,0,3,0,2] [] [] t35948 = true := by
  decide +kernel
def t35947 : CertTree := (.dual 10000 [(476,p 0x172d492a4a0e25061e3148),(476,p 0x172d49264a0e21061a3148),(1429,p 0xb96a49321071a3148)] [])
theorem t35947_ok : checkTreeNode 12 85 9 [1,8,7,5,0,4,6,0,3,0,2] [] [] t35947 = true := by
  decide +kernel
def t35946 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t35946_ok : checkTreeNode 12 85 9 [1,0,7,5,0,4,6,0,3,0,2] [8] [] t35946 = true := by
  decide +kernel
def t35945 : CertTree := (.branch false t66862 [(2,t66863),(4,t66864),(7,t66865),(9,t66866)])
theorem t35945_ok : checkTreeNode 12 85 9 [1,7,0,5,0,4,6,0,3,0,2] [] [] t35945 = true := by
  dsimp only [t35945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66862_ok,t66863_ok,t66864_ok,t66865_ok,t66866_ok]
  decide +kernel
def t35944 : CertTree := (.branch false t66857 [(2,t66858),(4,t66859),(6,t66860),(7,t66861)])
theorem t35944_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,0,0,3,8,2] [] [] t35944 = true := by
  dsimp only [t35944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66857_ok,t66858_ok,t66859_ok,t66860_ok,t66861_ok]
  decide +kernel
def t35943 : CertTree := (.branch false t66852 [(2,t66853),(4,t66854),(6,t66855),(9,t66856)])
theorem t35943_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,0,8,3,0,2] [] [] t35943 = true := by
  dsimp only [t35943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66852_ok,t66853_ok,t66854_ok,t66855_ok,t66856_ok]
  decide +kernel
def t35942 : CertTree := (.branch false t66847 [(2,t66848),(4,t66849),(7,t66850),(9,t66851)])
theorem t35942_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,8,0,3,0,2] [] [] t35942 = true := by
  dsimp only [t35942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66847_ok,t66848_ok,t66849_ok,t66850_ok,t66851_ok]
  decide +kernel
def t35941 : CertTree := (.branch false t66842 [(2,t66843),(6,t66844),(7,t66845),(9,t66846)])
theorem t35941_ok : checkTreeNode 12 85 9 [1,6,0,5,8,4,0,0,3,0,2] [] [] t35941 = true := by
  dsimp only [t35941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66842_ok,t66843_ok,t66844_ok,t66845_ok,t66846_ok]
  decide +kernel
def t35940 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t35940_ok : checkTreeNode 12 85 9 [1,6,8,5,0,4,0,0,3,0,2] [] [] t35940 = true := by
  decide +kernel
def t35939 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t35939_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,0,0,3,0,2] [8] [] t35939 = true := by
  decide +kernel
def t18253 : CertTree := (.conflictDup 4 6 9 11)
theorem t18253_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,0,0,3,7,2] [] [] t18253 = true := by
  decide +kernel
def t18252 : CertTree := (.dual 10001 [(1154,p 0x172d4916a41324e610728d1883122082),(769,p 0x5cb52439ce10840e1882)] [])
theorem t18252_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,0,7,3,0,2] [] [] t18252 = true := by
  decide +kernel
def t18251 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18251_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,7,0,3,0,2] [] [] t18251 = true := by
  decide +kernel
def t18250 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t18250_ok : checkTreeNode 12 85 8 [1,0,6,7,5,4,0,0,3,0,2] [] [] t18250 = true := by
  decide +kernel
def t18249 : CertTree := (.advance 0 2 t35958)
theorem t18249_ok : checkTreeNode 12 85 8 [1,7,6,0,5,4,0,0,3,0,2] [] [] t18249 = true := by
  dsimp only [t18249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35958_ok]
  decide +kernel
def t18248 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t18248_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,0,0,3,0,2] [7] [] t18248 = true := by
  decide +kernel
def t18247 : CertTree := (.branch false t35952 [(2,t35953),(3,t35954),(6,t35955),(7,t35956),(9,t35957)])
theorem t18247_ok : checkTreeNode 12 85 8 [1,6,0,0,5,4,0,0,3,0,2] [] [] t18247 = true := by
  dsimp only [t18247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35952_ok,t35953_ok,t35954_ok,t35955_ok,t35956_ok,t35957_ok]
  decide +kernel
def t18246 : CertTree := (.dual 10001 [(1667,p 0x2641cc34629048e1882),(833,p 0x1e39cc34629048e1882)] [])
theorem t18246_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,0,7,3,6,2] [] [] t18246 = true := by
  decide +kernel
def t18245 : CertTree := (.conflictDup 5 7 8 11)
theorem t18245_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,7,0,3,6,2] [] [] t18245 = true := by
  decide +kernel
def t18244 : CertTree := (.conflictDup 4 6 8 11)
theorem t18244_ok : checkTreeNode 12 85 8 [1,0,0,5,7,4,0,0,3,6,2] [] [] t18244 = true := by
  decide +kernel
def t18243 : CertTree := (.advance 9 11 t35951)
theorem t18243_ok : checkTreeNode 12 85 8 [1,0,7,5,0,4,0,0,3,6,2] [] [] t18243 = true := by
  dsimp only [t18243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35951_ok]
  decide +kernel
def t18242 : CertTree := (.conflictDup 0 2 9 11)
theorem t18242_ok : checkTreeNode 12 85 8 [1,7,0,5,0,4,0,0,3,6,2] [] [] t18242 = true := by
  decide +kernel
def t18241 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t18241_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,0,0,3,6,2] [7] [] t18241 = true := by
  decide +kernel
def t18240 : CertTree := (.conflictDup 5 7 8 10)
theorem t18240_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,6,0,3,7,2] [] [] t18240 = true := by
  decide +kernel
def t18239 : CertTree := (.conflictDup 5 7 7 9)
theorem t18239_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,6,7,3,0,2] [] [] t18239 = true := by
  decide +kernel
def t18238 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t18238_ok : checkTreeNode 12 85 8 [1,0,0,5,7,4,6,0,3,0,2] [] [] t18238 = true := by
  decide +kernel
def t18237 : CertTree := (.branch false t35946 [(1,t35947),(4,t35948),(7,t35949),(9,t35950)])
theorem t18237_ok : checkTreeNode 12 85 8 [1,0,7,5,0,4,6,0,3,0,2] [] [] t18237 = true := by
  dsimp only [t18237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35946_ok,t35947_ok,t35948_ok,t35949_ok,t35950_ok]
  decide +kernel
def t18236 : CertTree := (.advance 0 2 t35945)
theorem t18236_ok : checkTreeNode 12 85 8 [1,7,0,5,0,4,6,0,3,0,2] [] [] t18236 = true := by
  dsimp only [t18236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35945_ok]
  decide +kernel
def t18235 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t18235_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,6,0,3,0,2] [7] [] t18235 = true := by
  decide +kernel
def t18234 : CertTree := (.dual 10003 [(1429,p 0x5d320e61e314818a3122082),(714,p 0xf1ce60a1082)] [])
theorem t18234_ok : checkTreeNode 12 85 8 [1,0,6,5,0,4,0,0,3,7,2] [] [] t18234 = true := by
  decide +kernel
def t18233 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314814a3122082)] [])
theorem t18233_ok : checkTreeNode 12 85 8 [1,0,6,5,0,4,0,7,3,0,2] [] [] t18233 = true := by
  decide +kernel
def t18232 : CertTree := (.conflictDup 2 4 5 7)
theorem t18232_ok : checkTreeNode 12 85 8 [1,0,6,5,0,4,7,0,3,0,2] [] [] t18232 = true := by
  decide +kernel
def t18231 : CertTree := (.conflictDup 2 4 4 6)
theorem t18231_ok : checkTreeNode 12 85 8 [1,0,6,5,7,4,0,0,3,0,2] [] [] t18231 = true := by
  decide +kernel
def t18230 : CertTree := (.dual 10002 [(556,p 0x172d492e992730f18a40c51852882942),(1111,p 0x2e5a924d31ce61a2948),(555,p 0x2e5a924511ce61a2948)] [])
theorem t18230_ok : checkTreeNode 12 85 8 [1,7,6,5,0,4,0,0,3,0,2] [] [] t18230 = true := by
  decide +kernel
def t18229 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394818a3162882),(1,p 0x2e5a925d320e61e314814a3122082),(2,p 0x172d492e890730f18a4122082),(3,p 0x172d492288e730d14a40e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t18229_ok : checkTreeNode 12 85 8 [1,0,6,5,0,4,0,0,3,0,2] [7] [] t18229 = true := by
  decide +kernel
def t18228 : CertTree := (.branch false t35939 [(2,t35940),(4,t35941),(6,t35942),(7,t35943),(9,t35944)])
theorem t18228_ok : checkTreeNode 12 85 8 [1,6,0,5,0,4,0,0,3,0,2] [] [] t18228 = true := by
  dsimp only [t18228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35939_ok,t35940_ok,t35941_ok,t35942_ok,t35943_ok,t35944_ok]
  decide +kernel
def t8546 : CertTree := (.conflictDup 4 6 8 10)
theorem t8546_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,0,0,3,6,2] [] [] t8546 = true := by
  decide +kernel
def t8545 : CertTree := (.conflictDup 4 6 7 9)
theorem t8545_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,0,6,3,0,2] [] [] t8545 = true := by
  decide +kernel
def t8544 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t8544_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,6,0,3,0,2] [] [] t8544 = true := by
  decide +kernel
def t8543 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t8543_ok : checkTreeNode 12 85 7 [1,0,0,6,5,4,0,0,3,0,2] [] [] t8543 = true := by
  decide +kernel
def t8542 : CertTree := (.branch false t18248 [(1,t18249),(3,t18250),(6,t18251),(7,t18252),(9,t18253)])
theorem t8542_ok : checkTreeNode 12 85 7 [1,0,6,0,5,4,0,0,3,0,2] [] [] t8542 = true := by
  dsimp only [t8542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18248_ok,t18249_ok,t18250_ok,t18251_ok,t18252_ok,t18253_ok]
  decide +kernel
def t8541 : CertTree := (.advance 0 2 t18247)
theorem t8541_ok : checkTreeNode 12 85 7 [1,6,0,0,5,4,0,0,3,0,2] [] [] t8541 = true := by
  dsimp only [t8541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18247_ok]
  decide +kernel
def t8540 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc20e51e6962882),(1,p 0x5cb524ba641cc1ce51a5922082),(2,p 0x5cb524ba241cc1ce51a4922082),(3,p 0x2e5a924511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t8540_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,0,0,3,0,2] [6] [] t8540 = true := by
  decide +kernel
def t8539 : CertTree := (.branch false t18241 [(1,t18242),(2,t18243),(4,t18244),(6,t18245),(7,t18246)])
theorem t8539_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,0,0,3,6,2] [] [] t8539 = true := by
  dsimp only [t8539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18241_ok,t18242_ok,t18243_ok,t18244_ok,t18245_ok,t18246_ok]
  decide +kernel
def t8538 : CertTree := (.dual 10005 [(34,p 0x2e5a922d482e59cc4c929069a3082),(1208,p 0x2e5a922d482649cc3c62905922082),(134,p 0x2e5a922d482641cc3c62905922082),(201,p 0xb96a48a52039ce34629038a1082),(604,p 0x529414a50a1082)] [])
theorem t8538_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,0,6,3,0,2] [] [] t8538 = true := by
  decide +kernel
def t8537 : CertTree := (.branch false t18235 [(1,t18236),(2,t18237),(4,t18238),(7,t18239),(9,t18240)])
theorem t8537_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,6,0,3,0,2] [] [] t8537 = true := by
  dsimp only [t8537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18235_ok,t18236_ok,t18237_ok,t18238_ok,t18239_ok,t18240_ok]
  decide +kernel
def t8536 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t8536_ok : checkTreeNode 12 85 7 [1,0,0,5,6,4,0,0,3,0,2] [] [] t8536 = true := by
  decide +kernel
def t8535 : CertTree := (.branch false t18229 [(1,t18230),(4,t18231),(6,t18232),(7,t18233),(9,t18234)])
theorem t8535_ok : checkTreeNode 12 85 7 [1,0,6,5,0,4,0,0,3,0,2] [] [] t8535 = true := by
  dsimp only [t8535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18229_ok,t18230_ok,t18231_ok,t18232_ok,t18233_ok,t18234_ok]
  decide +kernel
def t8534 : CertTree := (.advance 0 2 t18228)
theorem t8534_ok : checkTreeNode 12 85 7 [1,6,0,5,0,4,0,0,3,0,2] [] [] t8534 = true := by
  dsimp only [t8534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18228_ok]
  decide +kernel
def t8533 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t8533_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,0,0,3,0,2] [6] [] t8533 = true := by
  decide +kernel
def t3210 : CertTree := (.branch false t8540 [(1,t8541),(2,t8542),(3,t8543),(6,t8544),(7,t8545),(9,t8546)])
theorem t3210_ok : checkTreeNode 12 85 6 [1,0,0,0,5,4,0,0,3,0,2] [] [] t3210 = true := by
  dsimp only [t3210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8540_ok,t8541_ok,t8542_ok,t8543_ok,t8544_ok,t8545_ok,t8546_ok]
  decide +kernel
def t3209 : CertTree := (.branch false t8533 [(1,t8534),(2,t8535),(4,t8536),(6,t8537),(7,t8538),(9,t8539)])
theorem t3209_ok : checkTreeNode 12 85 6 [1,0,0,5,0,4,0,0,3,0,2] [] [] t3209 = true := by
  dsimp only [t3209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8533_ok,t8534_ok,t8535_ok,t8536_ok,t8537_ok,t8538_ok,t8539_ok]
  decide +kernel
end Pure12L85
