import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t190918 : CertTree := (.conflictDup 5 7 8 11)
theorem t190918_ok : checkTreeNode 12 85 14 [1,7,0,5,11,10,9,3,13,2,4] [] [] t190918 = true := by
  decide +kernel
def t190917 : CertTree := (.conflictDup 0 3 4 6)
theorem t190917_ok : checkTreeNode 12 85 14 [1,7,13,5,11,10,9,3,0,2,4] [] [] t190917 = true := by
  decide +kernel
def t190916 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190916_ok : checkTreeNode 12 85 14 [1,7,0,5,11,10,9,3,0,2,4] [13] [] t190916 = true := by
  decide +kernel
def t190915 : CertTree := (.conflictDup 3 5 8 10)
theorem t190915_ok : checkTreeNode 12 85 14 [1,7,0,5,10,11,9,3,13,2,4] [] [] t190915 = true := by
  decide +kernel
def t190914 : CertTree := (.conflictDup 1 3 5 7)
theorem t190914_ok : checkTreeNode 12 85 14 [1,7,13,5,10,11,9,3,0,2,4] [] [] t190914 = true := by
  decide +kernel
def t190913 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190913_ok : checkTreeNode 12 85 14 [1,7,0,5,10,11,9,3,0,2,4] [13] [] t190913 = true := by
  decide +kernel
def t190912 : CertTree := (.conflictDup 0 3 8 11)
theorem t190912_ok : checkTreeNode 12 85 14 [1,7,11,5,10,0,9,3,13,2,4] [] [] t190912 = true := by
  decide +kernel
def t190911 : CertTree := (.conflictDup 1 4 4 6)
theorem t190911_ok : checkTreeNode 12 85 14 [1,7,11,5,10,13,9,3,0,2,4] [] [] t190911 = true := by
  decide +kernel
def t190910 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t190910_ok : checkTreeNode 12 85 14 [1,7,11,5,10,0,9,3,0,2,4] [13] [] t190910 = true := by
  decide +kernel
def t190909 : CertTree := (.conflictDup 2 4 8 10)
theorem t190909_ok : checkTreeNode 12 85 14 [1,7,10,5,11,0,9,3,13,2,4] [] [] t190909 = true := by
  decide +kernel
def t190908 : CertTree := (.conflictDup 1 4 5 7)
theorem t190908_ok : checkTreeNode 12 85 14 [1,7,10,5,11,13,9,3,0,2,4] [] [] t190908 = true := by
  decide +kernel
def t190907 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t190907_ok : checkTreeNode 12 85 14 [1,7,10,5,11,0,9,3,0,2,4] [13] [] t190907 = true := by
  decide +kernel
def t165961 : CertTree := (.conflictDup 5 7 8 11)
theorem t165961_ok : checkTreeNode 12 85 13 [1,8,0,5,0,11,7,3,12,2,4] [] [] t165961 = true := by
  decide +kernel
def t165960 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t165960_ok : checkTreeNode 12 85 13 [1,8,0,5,12,11,7,3,0,2,4] [] [] t165960 = true := by
  decide +kernel
def t165959 : CertTree := (.conflictDup 0 3 5 8)
theorem t165959_ok : checkTreeNode 12 85 13 [1,8,12,5,0,11,7,3,0,2,4] [] [] t165959 = true := by
  decide +kernel
def t165958 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t165958_ok : checkTreeNode 12 85 13 [1,8,0,5,0,11,7,3,0,2,4] [12] [] t165958 = true := by
  decide +kernel
def t165957 : CertTree := (.conflictDup 1 4 6 10)
theorem t165957_ok : checkTreeNode 12 85 13 [1,8,11,5,0,0,7,3,12,2,4] [] [] t165957 = true := by
  decide +kernel
def t165956 : CertTree := (.conflictDup 1 3 5 7)
theorem t165956_ok : checkTreeNode 12 85 13 [1,8,11,5,0,12,7,3,0,2,4] [] [] t165956 = true := by
  decide +kernel
def t165955 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t165955_ok : checkTreeNode 12 85 13 [1,8,11,5,12,0,7,3,0,2,4] [] [] t165955 = true := by
  decide +kernel
def t165954 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t165954_ok : checkTreeNode 12 85 13 [1,8,11,5,0,0,7,3,0,2,4] [12] [] t165954 = true := by
  decide +kernel
def t165953 : CertTree := (.conflictDup 4 6 7 10)
theorem t165953_ok : checkTreeNode 12 85 13 [1,8,11,5,10,7,0,3,12,2,4] [] [] t165953 = true := by
  decide +kernel
def t165952 : CertTree := (.conflictDup 3 5 6 8)
theorem t165952_ok : checkTreeNode 12 85 13 [1,8,11,5,10,7,12,3,0,2,4] [] [] t165952 = true := by
  decide +kernel
def t165951 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165951_ok : checkTreeNode 12 85 13 [1,8,11,5,10,7,0,3,0,2,4] [12] [] t165951 = true := by
  decide +kernel
def t165950 : CertTree := (.branch false t190916 [(2,t190917),(8,t190918)])
theorem t165950_ok : checkTreeNode 12 85 13 [1,7,0,5,11,10,9,3,0,2,4] [] [] t165950 = true := by
  dsimp only [t165950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190916_ok,t190917_ok,t190918_ok]
  decide +kernel
def t165949 : CertTree := (.branch false t190913 [(2,t190914),(8,t190915)])
theorem t165949_ok : checkTreeNode 12 85 13 [1,7,0,5,10,11,9,3,0,2,4] [] [] t165949 = true := by
  dsimp only [t165949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190913_ok,t190914_ok,t190915_ok]
  decide +kernel
def t165948 : CertTree := (.branch false t190910 [(5,t190911),(8,t190912)])
theorem t165948_ok : checkTreeNode 12 85 13 [1,7,11,5,10,0,9,3,0,2,4] [] [] t165948 = true := by
  dsimp only [t165948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190910_ok,t190911_ok,t190912_ok]
  decide +kernel
def t165947 : CertTree := (.branch false t190907 [(5,t190908),(8,t190909)])
theorem t165947_ok : checkTreeNode 12 85 13 [1,7,10,5,11,0,9,3,0,2,4] [] [] t165947 = true := by
  dsimp only [t165947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190907_ok,t190908_ok,t190909_ok]
  decide +kernel
def t165946 : CertTree := (.conflictDup 3 6 6 9)
theorem t165946_ok : checkTreeNode 12 85 13 [1,7,0,5,11,9,10,3,12,2,4] [] [] t165946 = true := by
  decide +kernel
def t165945 : CertTree := (.conflictDup 1 3 5 7)
theorem t165945_ok : checkTreeNode 12 85 13 [1,7,12,5,11,9,10,3,0,2,4] [] [] t165945 = true := by
  decide +kernel
def t165944 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165944_ok : checkTreeNode 12 85 13 [1,7,0,5,11,9,10,3,0,2,4] [12] [] t165944 = true := by
  decide +kernel
def t165943 : CertTree := (.conflictDup 6 8 8 10)
theorem t165943_ok : checkTreeNode 12 85 13 [1,7,0,5,10,9,11,3,12,2,4] [] [] t165943 = true := by
  decide +kernel
def t165942 : CertTree := (.conflictDup 0 3 5 7)
theorem t165942_ok : checkTreeNode 12 85 13 [1,7,12,5,10,9,11,3,0,2,4] [] [] t165942 = true := by
  decide +kernel
def t165941 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165941_ok : checkTreeNode 12 85 13 [1,7,0,5,10,9,11,3,0,2,4] [12] [] t165941 = true := by
  decide +kernel
def t165940 : CertTree := (.conflictDup 0 3 8 11)
theorem t165940_ok : checkTreeNode 12 85 13 [1,7,10,5,11,9,0,3,12,2,4] [] [] t165940 = true := by
  decide +kernel
def t165939 : CertTree := (.conflictDup 2 4 6 8)
theorem t165939_ok : checkTreeNode 12 85 13 [1,7,10,5,11,9,12,3,0,2,4] [] [] t165939 = true := by
  decide +kernel
def t165938 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165938_ok : checkTreeNode 12 85 13 [1,7,10,5,11,9,0,3,0,2,4] [12] [] t165938 = true := by
  decide +kernel
def t165937 : CertTree := (.conflictDup 3 5 8 10)
theorem t165937_ok : checkTreeNode 12 85 13 [1,7,0,5,9,11,10,3,12,2,4] [] [] t165937 = true := by
  decide +kernel
def t165936 : CertTree := (.conflictDup 1 4 5 8)
theorem t165936_ok : checkTreeNode 12 85 13 [1,7,12,5,9,11,10,3,0,2,4] [] [] t165936 = true := by
  decide +kernel
def t165935 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165935_ok : checkTreeNode 12 85 13 [1,7,0,5,9,11,10,3,0,2,4] [12] [] t165935 = true := by
  decide +kernel
def t129719 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t129719_ok : checkTreeNode 12 85 12 [1,8,0,5,0,0,7,3,11,2,4] [] [] t129719 = true := by
  decide +kernel
def t129718 : CertTree := (.branch false t165958 [(2,t165959),(4,t165960),(8,t165961)])
theorem t129718_ok : checkTreeNode 12 85 12 [1,8,0,5,0,11,7,3,0,2,4] [] [] t129718 = true := by
  dsimp only [t129718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165958_ok,t165959_ok,t165960_ok,t165961_ok]
  decide +kernel
def t129717 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t129717_ok : checkTreeNode 12 85 12 [1,8,0,5,11,0,7,3,0,2,4] [] [] t129717 = true := by
  decide +kernel
def t129716 : CertTree := (.branch false t165954 [(4,t165955),(5,t165956),(8,t165957)])
theorem t129716_ok : checkTreeNode 12 85 12 [1,8,11,5,0,0,7,3,0,2,4] [] [] t129716 = true := by
  dsimp only [t129716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165954_ok,t165955_ok,t165956_ok,t165957_ok]
  decide +kernel
def t129715 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t129715_ok : checkTreeNode 12 85 12 [1,8,0,5,0,0,7,3,0,2,4] [11] [] t129715 = true := by
  decide +kernel
def t129714 : CertTree := (.conflictDup 3 5 8 10)
theorem t129714_ok : checkTreeNode 12 85 12 [1,9,0,5,8,7,0,3,11,2,4] [] [] t129714 = true := by
  decide +kernel
def t129713 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t129713_ok : checkTreeNode 12 85 12 [1,9,0,5,8,7,11,3,0,2,4] [] [] t129713 = true := by
  decide +kernel
def t129712 : CertTree := (.conflictDup 1 3 3 6)
theorem t129712_ok : checkTreeNode 12 85 12 [1,9,11,5,8,7,0,3,0,2,4] [] [] t129712 = true := by
  decide +kernel
def t129711 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129711_ok : checkTreeNode 12 85 12 [1,9,0,5,8,7,0,3,0,2,4] [11] [] t129711 = true := by
  decide +kernel
def t129710 : CertTree := (.conflictDup 1 3 8 11)
theorem t129710_ok : checkTreeNode 12 85 12 [1,9,8,5,0,7,0,3,11,2,4] [] [] t129710 = true := by
  decide +kernel
def t129709 : CertTree := (.conflictDup 0 3 5 7)
theorem t129709_ok : checkTreeNode 12 85 12 [1,9,8,5,0,7,11,3,0,2,4] [] [] t129709 = true := by
  decide +kernel
def t129708 : CertTree := (.conflictDup 0 3 4 6)
theorem t129708_ok : checkTreeNode 12 85 12 [1,9,8,5,11,7,0,3,0,2,4] [] [] t129708 = true := by
  decide +kernel
def t129707 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129707_ok : checkTreeNode 12 85 12 [1,9,8,5,0,7,0,3,0,2,4] [11] [] t129707 = true := by
  decide +kernel
def t129706 : CertTree := (.conflictDup 5 7 8 11)
theorem t129706_ok : checkTreeNode 12 85 12 [1,8,0,5,0,7,10,3,11,2,4] [] [] t129706 = true := by
  decide +kernel
def t129705 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t129705_ok : checkTreeNode 12 85 12 [1,8,0,5,11,7,10,3,0,2,4] [] [] t129705 = true := by
  decide +kernel
def t129704 : CertTree := (.conflictDup 0 3 5 8)
theorem t129704_ok : checkTreeNode 12 85 12 [1,8,11,5,0,7,10,3,0,2,4] [] [] t129704 = true := by
  decide +kernel
def t129703 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129703_ok : checkTreeNode 12 85 12 [1,8,0,5,0,7,10,3,0,2,4] [11] [] t129703 = true := by
  decide +kernel
def t129702 : CertTree := (.conflictDup 4 6 8 11)
theorem t129702_ok : checkTreeNode 12 85 12 [1,8,0,5,10,7,0,3,11,2,4] [] [] t129702 = true := by
  decide +kernel
def t129701 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t129701_ok : checkTreeNode 12 85 12 [1,8,0,5,10,7,11,3,0,2,4] [] [] t129701 = true := by
  decide +kernel
def t129700 : CertTree := (.branch false t165951 [(6,t165952),(8,t165953)])
theorem t129700_ok : checkTreeNode 12 85 12 [1,8,11,5,10,7,0,3,0,2,4] [] [] t129700 = true := by
  dsimp only [t129700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165951_ok,t165952_ok,t165953_ok]
  decide +kernel
def t129699 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129699_ok : checkTreeNode 12 85 12 [1,8,0,5,10,7,0,3,0,2,4] [11] [] t129699 = true := by
  decide +kernel
def t129698 : CertTree := (.dual 48 [(2,p 0xb9273111ca40c51852882942),(1,p 0x2641cc3c62902946),(2,p 0x1120e61e3148),(3,p 0x111ce61a2948),(1,p 0x739c294a)] [])
theorem t129698_ok : checkTreeNode 12 85 12 [1,8,10,5,0,7,0,3,11,2,4] [] [] t129698 = true := by
  decide +kernel
def t129697 : CertTree := (.conflictDup 1 3 5 7)
theorem t129697_ok : checkTreeNode 12 85 12 [1,8,10,5,0,7,11,3,0,2,4] [] [] t129697 = true := by
  decide +kernel
def t129696 : CertTree := (.conflictDup 1 3 4 6)
theorem t129696_ok : checkTreeNode 12 85 12 [1,8,10,5,11,7,0,3,0,2,4] [] [] t129696 = true := by
  decide +kernel
def t129695 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129695_ok : checkTreeNode 12 85 12 [1,8,10,5,0,7,0,3,0,2,4] [11] [] t129695 = true := by
  decide +kernel
def t129694 : CertTree := (.conflictDup 3 6 7 11)
theorem t129694_ok : checkTreeNode 12 85 12 [1,9,0,5,7,8,0,3,11,2,4] [] [] t129694 = true := by
  decide +kernel
def t129693 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t129693_ok : checkTreeNode 12 85 12 [1,9,0,5,7,8,11,3,0,2,4] [] [] t129693 = true := by
  decide +kernel
def t129692 : CertTree := (.conflictDup 1 3 3 6)
theorem t129692_ok : checkTreeNode 12 85 12 [1,9,11,5,7,8,0,3,0,2,4] [] [] t129692 = true := by
  decide +kernel
def t129691 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129691_ok : checkTreeNode 12 85 12 [1,9,0,5,7,8,0,3,0,2,4] [11] [] t129691 = true := by
  decide +kernel
def t129690 : CertTree := (.conflictDup 4 6 8 11)
theorem t129690_ok : checkTreeNode 12 85 12 [1,8,0,5,7,10,0,3,11,2,4] [] [] t129690 = true := by
  decide +kernel
def t129689 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t129689_ok : checkTreeNode 12 85 12 [1,8,0,5,7,10,11,3,0,2,4] [] [] t129689 = true := by
  decide +kernel
def t129688 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129688_ok : checkTreeNode 12 85 12 [1,8,11,5,7,10,0,3,0,2,4] [] [] t129688 = true := by
  decide +kernel
def t129687 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129687_ok : checkTreeNode 12 85 12 [1,8,0,5,7,10,0,3,0,2,4] [11] [] t129687 = true := by
  decide +kernel
def t129686 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t129686_ok : checkTreeNode 12 85 12 [1,7,0,5,0,10,9,3,11,2,4] [] [] t129686 = true := by
  decide +kernel
def t129685 : CertTree := (.advance 6 8 t165950)
theorem t129685_ok : checkTreeNode 12 85 12 [1,7,0,5,11,10,9,3,0,2,4] [] [] t129685 = true := by
  dsimp only [t129685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165950_ok]
  decide +kernel
def t129684 : CertTree := (.conflictDup 0 3 5 7)
theorem t129684_ok : checkTreeNode 12 85 12 [1,7,11,5,0,10,9,3,0,2,4] [] [] t129684 = true := by
  decide +kernel
def t129683 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129683_ok : checkTreeNode 12 85 12 [1,7,0,5,0,10,9,3,0,2,4] [11] [] t129683 = true := by
  decide +kernel
def t129682 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t129682_ok : checkTreeNode 12 85 12 [1,7,0,5,10,0,9,3,11,2,4] [] [] t129682 = true := by
  decide +kernel
def t129681 : CertTree := (.advance 6 8 t165949)
theorem t129681_ok : checkTreeNode 12 85 12 [1,7,0,5,10,11,9,3,0,2,4] [] [] t129681 = true := by
  dsimp only [t129681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165949_ok]
  decide +kernel
def t129680 : CertTree := (.advance 6 8 t165948)
theorem t129680_ok : checkTreeNode 12 85 12 [1,7,11,5,10,0,9,3,0,2,4] [] [] t129680 = true := by
  dsimp only [t129680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165948_ok]
  decide +kernel
def t129679 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t129679_ok : checkTreeNode 12 85 12 [1,7,0,5,10,0,9,3,0,2,4] [11] [] t129679 = true := by
  decide +kernel
def t129678 : CertTree := (.conflictDup 1 3 8 11)
theorem t129678_ok : checkTreeNode 12 85 12 [1,7,10,5,0,0,9,3,11,2,4] [] [] t129678 = true := by
  decide +kernel
def t129677 : CertTree := (.conflictDup 0 4 5 8)
theorem t129677_ok : checkTreeNode 12 85 12 [1,7,10,5,0,11,9,3,0,2,4] [] [] t129677 = true := by
  decide +kernel
def t129676 : CertTree := (.advance 6 8 t165947)
theorem t129676_ok : checkTreeNode 12 85 12 [1,7,10,5,11,0,9,3,0,2,4] [] [] t129676 = true := by
  dsimp only [t129676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165947_ok]
  decide +kernel
def t129675 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t129675_ok : checkTreeNode 12 85 12 [1,7,10,5,0,0,9,3,0,2,4] [11] [] t129675 = true := by
  decide +kernel
def t129674 : CertTree := (.conflictDup 6 8 8 10)
theorem t129674_ok : checkTreeNode 12 85 12 [1,7,0,5,0,9,10,3,11,2,4] [] [] t129674 = true := by
  decide +kernel
def t129673 : CertTree := (.branch false t165944 [(2,t165945),(8,t165946)])
theorem t129673_ok : checkTreeNode 12 85 12 [1,7,0,5,11,9,10,3,0,2,4] [] [] t129673 = true := by
  dsimp only [t129673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165944_ok,t165945_ok,t165946_ok]
  decide +kernel
def t129672 : CertTree := (.conflictDup 0 3 5 7)
theorem t129672_ok : checkTreeNode 12 85 12 [1,7,11,5,0,9,10,3,0,2,4] [] [] t129672 = true := by
  decide +kernel
def t129671 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129671_ok : checkTreeNode 12 85 12 [1,7,0,5,0,9,10,3,0,2,4] [11] [] t129671 = true := by
  decide +kernel
def t129670 : CertTree := (.dual 2 [(1,p 0x839c20c6)] [])
theorem t129670_ok : checkTreeNode 12 85 12 [1,7,0,5,10,9,0,3,11,2,4] [] [] t129670 = true := by
  decide +kernel
def t129669 : CertTree := (.branch false t165941 [(2,t165942),(8,t165943)])
theorem t129669_ok : checkTreeNode 12 85 12 [1,7,0,5,10,9,11,3,0,2,4] [] [] t129669 = true := by
  dsimp only [t129669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165941_ok,t165942_ok,t165943_ok]
  decide +kernel
def t129668 : CertTree := (.conflictDup 0 3 4 6)
theorem t129668_ok : checkTreeNode 12 85 12 [1,7,11,5,10,9,0,3,0,2,4] [] [] t129668 = true := by
  decide +kernel
def t129667 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129667_ok : checkTreeNode 12 85 12 [1,7,0,5,10,9,0,3,0,2,4] [11] [] t129667 = true := by
  decide +kernel
def t129666 : CertTree := (.conflictDup 1 3 8 11)
theorem t129666_ok : checkTreeNode 12 85 12 [1,7,10,5,0,9,0,3,11,2,4] [] [] t129666 = true := by
  decide +kernel
def t129665 : CertTree := (.conflictDup 0 4 5 8)
theorem t129665_ok : checkTreeNode 12 85 12 [1,7,10,5,0,9,11,3,0,2,4] [] [] t129665 = true := by
  decide +kernel
def t129664 : CertTree := (.branch false t165938 [(6,t165939),(8,t165940)])
theorem t129664_ok : checkTreeNode 12 85 12 [1,7,10,5,11,9,0,3,0,2,4] [] [] t129664 = true := by
  dsimp only [t129664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165938_ok,t165939_ok,t165940_ok]
  decide +kernel
def t129663 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129663_ok : checkTreeNode 12 85 12 [1,7,10,5,0,9,0,3,0,2,4] [11] [] t129663 = true := by
  decide +kernel
def t129662 : CertTree := (.conflictDup 6 8 8 10)
theorem t129662_ok : checkTreeNode 12 85 12 [1,7,0,5,9,0,10,3,11,2,4] [] [] t129662 = true := by
  decide +kernel
def t129661 : CertTree := (.branch false t165935 [(2,t165936),(8,t165937)])
theorem t129661_ok : checkTreeNode 12 85 12 [1,7,0,5,9,11,10,3,0,2,4] [] [] t129661 = true := by
  dsimp only [t129661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165935_ok,t165936_ok,t165937_ok]
  decide +kernel
def t129660 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t129660_ok : checkTreeNode 12 85 12 [1,7,11,5,9,0,10,3,0,2,4] [] [] t129660 = true := by
  decide +kernel
def t129659 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t129659_ok : checkTreeNode 12 85 12 [1,7,0,5,9,0,10,3,0,2,4] [11] [] t129659 = true := by
  decide +kernel
def t129658 : CertTree := (.conflictDup 3 5 7 9)
theorem t129658_ok : checkTreeNode 12 85 12 [1,7,0,5,9,10,0,3,11,2,4] [] [] t129658 = true := by
  decide +kernel
def t129657 : CertTree := (.conflictDup 3 5 6 8)
theorem t129657_ok : checkTreeNode 12 85 12 [1,7,0,5,9,10,11,3,0,2,4] [] [] t129657 = true := by
  decide +kernel
def t129656 : CertTree := (.conflictDup 0 3 4 6)
theorem t129656_ok : checkTreeNode 12 85 12 [1,7,11,5,9,10,0,3,0,2,4] [] [] t129656 = true := by
  decide +kernel
def t129655 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129655_ok : checkTreeNode 12 85 12 [1,7,0,5,9,10,0,3,0,2,4] [11] [] t129655 = true := by
  decide +kernel
def t129654 : CertTree := (.conflictDup 0 3 8 11)
theorem t129654_ok : checkTreeNode 12 85 12 [1,7,9,5,0,0,10,3,11,2,4] [] [] t129654 = true := by
  decide +kernel
def t129653 : CertTree := (.conflictDup 1 4 5 7)
theorem t129653_ok : checkTreeNode 12 85 12 [1,7,9,5,0,11,10,3,0,2,4] [] [] t129653 = true := by
  decide +kernel
def t129652 : CertTree := (.conflictDup 1 3 3 5)
theorem t129652_ok : checkTreeNode 12 85 12 [1,7,9,5,11,0,10,3,0,2,4] [] [] t129652 = true := by
  decide +kernel
def t129651 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t129651_ok : checkTreeNode 12 85 12 [1,7,9,5,0,0,10,3,0,2,4] [11] [] t129651 = true := by
  decide +kernel
def t92092 : CertTree := (.branch false t129715 [(2,t129716),(4,t129717),(5,t129718),(8,t129719)])
theorem t92092_ok : checkTreeNode 12 85 11 [1,8,0,5,0,0,7,3,0,2,4] [] [] t92092 = true := by
  dsimp only [t92092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129715_ok,t129716_ok,t129717_ok,t129718_ok,t129719_ok]
  decide +kernel
def t92091 : CertTree := (.branch false t129711 [(2,t129712),(6,t129713),(8,t129714)])
theorem t92091_ok : checkTreeNode 12 85 11 [1,9,0,5,8,7,0,3,0,2,4] [] [] t92091 = true := by
  dsimp only [t92091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129711_ok,t129712_ok,t129713_ok,t129714_ok]
  decide +kernel
def t92090 : CertTree := (.conflictDup 5 7 8 11)
theorem t92090_ok : checkTreeNode 12 85 11 [1,0,8,5,0,7,9,3,10,2,4] [] [] t92090 = true := by
  decide +kernel
def t92089 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t92089_ok : checkTreeNode 12 85 11 [1,0,8,5,10,7,9,3,0,2,4] [] [] t92089 = true := by
  decide +kernel
def t92088 : CertTree := (.conflictDup 0 3 5 8)
theorem t92088_ok : checkTreeNode 12 85 11 [1,10,8,5,0,7,9,3,0,2,4] [] [] t92088 = true := by
  decide +kernel
def t92087 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92087_ok : checkTreeNode 12 85 11 [1,0,8,5,0,7,9,3,0,2,4] [10] [] t92087 = true := by
  decide +kernel
def t92086 : CertTree := (.branch false t129707 [(4,t129708),(6,t129709),(8,t129710)])
theorem t92086_ok : checkTreeNode 12 85 11 [1,9,8,5,0,7,0,3,0,2,4] [] [] t92086 = true := by
  dsimp only [t92086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129707_ok,t129708_ok,t129709_ok,t129710_ok]
  decide +kernel
def t92085 : CertTree := (.dual 8 [(1,p 0x1320e61a314824418820c2),(1,p 0x2239cc34629020c6)] [])
theorem t92085_ok : checkTreeNode 12 85 11 [1,8,0,5,0,7,0,3,10,2,4] [] [] t92085 = true := by
  decide +kernel
def t92084 : CertTree := (.branch false t129703 [(2,t129704),(4,t129705),(8,t129706)])
theorem t92084_ok : checkTreeNode 12 85 11 [1,8,0,5,0,7,10,3,0,2,4] [] [] t92084 = true := by
  dsimp only [t92084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129703_ok,t129704_ok,t129705_ok,t129706_ok]
  decide +kernel
def t92083 : CertTree := (.branch false t129699 [(2,t129700),(6,t129701),(8,t129702)])
theorem t92083_ok : checkTreeNode 12 85 11 [1,8,0,5,10,7,0,3,0,2,4] [] [] t92083 = true := by
  dsimp only [t92083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129699_ok,t129700_ok,t129701_ok,t129702_ok]
  decide +kernel
def t92082 : CertTree := (.branch false t129695 [(4,t129696),(6,t129697),(8,t129698)])
theorem t92082_ok : checkTreeNode 12 85 11 [1,8,10,5,0,7,0,3,0,2,4] [] [] t92082 = true := by
  dsimp only [t92082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129695_ok,t129696_ok,t129697_ok,t129698_ok]
  decide +kernel
def t92081 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t92081_ok : checkTreeNode 12 85 11 [1,8,0,5,0,7,0,3,0,2,4] [10] [] t92081 = true := by
  decide +kernel
def t92080 : CertTree := (.branch false t129691 [(2,t129692),(6,t129693),(8,t129694)])
theorem t92080_ok : checkTreeNode 12 85 11 [1,9,0,5,7,8,0,3,0,2,4] [] [] t92080 = true := by
  dsimp only [t92080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129691_ok,t129692_ok,t129693_ok,t129694_ok]
  decide +kernel
def t92079 : CertTree := (.conflictDup 3 5 8 10)
theorem t92079_ok : checkTreeNode 12 85 11 [1,8,0,5,7,0,0,3,10,2,4] [] [] t92079 = true := by
  decide +kernel
def t92078 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t92078_ok : checkTreeNode 12 85 11 [1,8,0,5,7,0,10,3,0,2,4] [] [] t92078 = true := by
  decide +kernel
def t92077 : CertTree := (.branch false t129687 [(2,t129688),(6,t129689),(8,t129690)])
theorem t92077_ok : checkTreeNode 12 85 11 [1,8,0,5,7,10,0,3,0,2,4] [] [] t92077 = true := by
  dsimp only [t92077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129687_ok,t129688_ok,t129689_ok,t129690_ok]
  decide +kernel
def t92076 : CertTree := (.dual 9999 [(667,p 0x172d282a89062873103186),(666,p 0xb9694134473143188)] [])
theorem t92076_ok : checkTreeNode 12 85 11 [1,8,10,5,7,0,0,3,0,2,4] [] [] t92076 = true := by
  decide +kernel
def t92075 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t92075_ok : checkTreeNode 12 85 11 [1,8,0,5,7,0,0,3,0,2,4] [10] [] t92075 = true := by
  decide +kernel
def t92074 : CertTree := (.conflictDup 6 8 8 10)
theorem t92074_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,9,3,10,2,4] [] [] t92074 = true := by
  decide +kernel
def t92073 : CertTree := (.branch false t129683 [(2,t129684),(4,t129685),(8,t129686)])
theorem t92073_ok : checkTreeNode 12 85 11 [1,7,0,5,0,10,9,3,0,2,4] [] [] t92073 = true := by
  dsimp only [t92073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129683_ok,t129684_ok,t129685_ok,t129686_ok]
  decide +kernel
def t92072 : CertTree := (.branch false t129679 [(2,t129680),(5,t129681),(8,t129682)])
theorem t92072_ok : checkTreeNode 12 85 11 [1,7,0,5,10,0,9,3,0,2,4] [] [] t92072 = true := by
  dsimp only [t92072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129679_ok,t129680_ok,t129681_ok,t129682_ok]
  decide +kernel
def t92071 : CertTree := (.branch false t129675 [(4,t129676),(5,t129677),(8,t129678)])
theorem t92071_ok : checkTreeNode 12 85 11 [1,7,10,5,0,0,9,3,0,2,4] [] [] t92071 = true := by
  dsimp only [t92071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129675_ok,t129676_ok,t129677_ok,t129678_ok]
  decide +kernel
def t92070 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t92070_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,9,3,0,2,4] [10] [] t92070 = true := by
  decide +kernel
def t92069 : CertTree := (.dual 8 [(1,p 0x1320e61a314824418820c2),(1,p 0x2239cc34629020c6)] [])
theorem t92069_ok : checkTreeNode 12 85 11 [1,7,0,5,0,9,0,3,10,2,4] [] [] t92069 = true := by
  decide +kernel
def t92068 : CertTree := (.branch false t129671 [(2,t129672),(4,t129673),(8,t129674)])
theorem t92068_ok : checkTreeNode 12 85 11 [1,7,0,5,0,9,10,3,0,2,4] [] [] t92068 = true := by
  dsimp only [t92068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129671_ok,t129672_ok,t129673_ok,t129674_ok]
  decide +kernel
def t92067 : CertTree := (.branch false t129667 [(2,t129668),(6,t129669),(8,t129670)])
theorem t92067_ok : checkTreeNode 12 85 11 [1,7,0,5,10,9,0,3,0,2,4] [] [] t92067 = true := by
  dsimp only [t92067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129667_ok,t129668_ok,t129669_ok,t129670_ok]
  decide +kernel
def t92066 : CertTree := (.branch false t129663 [(4,t129664),(6,t129665),(8,t129666)])
theorem t92066_ok : checkTreeNode 12 85 11 [1,7,10,5,0,9,0,3,0,2,4] [] [] t92066 = true := by
  dsimp only [t92066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129663_ok,t129664_ok,t129665_ok,t129666_ok]
  decide +kernel
def t92065 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t92065_ok : checkTreeNode 12 85 11 [1,7,0,5,0,9,0,3,0,2,4] [10] [] t92065 = true := by
  decide +kernel
def t92064 : CertTree := (.dual 6 [(1,p 0x15446314318824418820c2)] [])
theorem t92064_ok : checkTreeNode 12 85 11 [1,7,0,5,9,0,0,3,10,2,4] [] [] t92064 = true := by
  decide +kernel
def t92063 : CertTree := (.branch false t129659 [(2,t129660),(5,t129661),(8,t129662)])
theorem t92063_ok : checkTreeNode 12 85 11 [1,7,0,5,9,0,10,3,0,2,4] [] [] t92063 = true := by
  dsimp only [t92063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129659_ok,t129660_ok,t129661_ok,t129662_ok]
  decide +kernel
def t92062 : CertTree := (.branch false t129655 [(2,t129656),(6,t129657),(8,t129658)])
theorem t92062_ok : checkTreeNode 12 85 11 [1,7,0,5,9,10,0,3,0,2,4] [] [] t92062 = true := by
  dsimp only [t92062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129655_ok,t129656_ok,t129657_ok,t129658_ok]
  decide +kernel
def t92061 : CertTree := (.dual 9999 [(667,p 0x172d282a89062873103186),(666,p 0xb9694134473143188)] [])
theorem t92061_ok : checkTreeNode 12 85 11 [1,7,10,5,9,0,0,3,0,2,4] [] [] t92061 = true := by
  decide +kernel
def t92060 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t92060_ok : checkTreeNode 12 85 11 [1,7,0,5,9,0,0,3,0,2,4] [10] [] t92060 = true := by
  decide +kernel
def t92059 : CertTree := (.conflictDup 1 3 8 11)
theorem t92059_ok : checkTreeNode 12 85 11 [1,7,9,5,0,0,0,3,10,2,4] [] [] t92059 = true := by
  decide +kernel
def t92058 : CertTree := (.branch false t129651 [(4,t129652),(5,t129653),(8,t129654)])
theorem t92058_ok : checkTreeNode 12 85 11 [1,7,9,5,0,0,10,3,0,2,4] [] [] t92058 = true := by
  dsimp only [t92058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129651_ok,t129652_ok,t129653_ok,t129654_ok]
  decide +kernel
def t92057 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a)] [])
theorem t92057_ok : checkTreeNode 12 85 11 [1,7,9,5,0,10,0,3,0,2,4] [] [] t92057 = true := by
  decide +kernel
def t92056 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t92056_ok : checkTreeNode 12 85 11 [1,7,9,5,10,0,0,3,0,2,4] [] [] t92056 = true := by
  decide +kernel
def t92055 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t92055_ok : checkTreeNode 12 85 11 [1,7,9,5,0,0,0,3,0,2,4] [10] [] t92055 = true := by
  decide +kernel
def t55614 : CertTree := (.advance 6 8 t92092)
theorem t55614_ok : checkTreeNode 12 85 10 [1,8,0,5,0,0,7,3,0,2,4] [] [] t55614 = true := by
  dsimp only [t55614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92092_ok]
  decide +kernel
def t55613 : CertTree := (.conflictDup 4 6 8 11)
theorem t55613_ok : checkTreeNode 12 85 10 [1,0,0,5,8,7,0,3,9,2,4] [] [] t55613 = true := by
  decide +kernel
def t55612 : CertTree := (.dual 9997 [(476,p 0x172d2816938b49879a3082),(357,p 0x172d2816938b4985922082),(1310,p 0x38a1082)] [])
theorem t55612_ok : checkTreeNode 12 85 10 [1,0,0,5,8,7,9,3,0,2,4] [] [] t55612 = true := by
  decide +kernel
def t55611 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55611_ok : checkTreeNode 12 85 10 [1,0,9,5,8,7,0,3,0,2,4] [] [] t55611 = true := by
  decide +kernel
def t55610 : CertTree := (.advance 0 2 t92091)
theorem t55610_ok : checkTreeNode 12 85 10 [1,9,0,5,8,7,0,3,0,2,4] [] [] t55610 = true := by
  dsimp only [t55610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92091_ok]
  decide +kernel
def t55609 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t55609_ok : checkTreeNode 12 85 10 [1,0,0,5,8,7,0,3,0,2,4] [9] [] t55609 = true := by
  decide +kernel
def t55608 : CertTree := (.dual 48 [(2,p 0x1724e622394818a3162882),(1,p 0x1320e61e314814a3122082),(2,p 0x890730f18a4122082),(3,p 0x88e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55608_ok : checkTreeNode 12 85 10 [1,0,8,5,0,7,0,3,9,2,4] [] [] t55608 = true := by
  decide +kernel
def t55607 : CertTree := (.branch false t92087 [(1,t92088),(4,t92089),(8,t92090)])
theorem t55607_ok : checkTreeNode 12 85 10 [1,0,8,5,0,7,9,3,0,2,4] [] [] t55607 = true := by
  dsimp only [t55607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92087_ok,t92088_ok,t92089_ok,t92090_ok]
  decide +kernel
def t55606 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55606_ok : checkTreeNode 12 85 10 [1,0,8,5,9,7,0,3,0,2,4] [] [] t55606 = true := by
  decide +kernel
def t55605 : CertTree := (.advance 0 2 t92086)
theorem t55605_ok : checkTreeNode 12 85 10 [1,9,8,5,0,7,0,3,0,2,4] [] [] t55605 = true := by
  dsimp only [t55605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92086_ok]
  decide +kernel
def t55604 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55604_ok : checkTreeNode 12 85 10 [1,0,8,5,0,7,0,3,0,2,4] [9] [] t55604 = true := by
  decide +kernel
def t55603 : CertTree := (.branch false t92081 [(2,t92082),(4,t92083),(6,t92084),(8,t92085)])
theorem t55603_ok : checkTreeNode 12 85 10 [1,8,0,5,0,7,0,3,0,2,4] [] [] t55603 = true := by
  dsimp only [t55603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92081_ok,t92082_ok,t92083_ok,t92084_ok,t92085_ok]
  decide +kernel
def t55602 : CertTree := (.conflictDup 4 6 8 11)
theorem t55602_ok : checkTreeNode 12 85 10 [1,0,0,5,7,8,0,3,9,2,4] [] [] t55602 = true := by
  decide +kernel
def t55601 : CertTree := (.conflictDup 3 5 6 8)
theorem t55601_ok : checkTreeNode 12 85 10 [1,0,0,5,7,8,9,3,0,2,4] [] [] t55601 = true := by
  decide +kernel
def t55600 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55600_ok : checkTreeNode 12 85 10 [1,0,9,5,7,8,0,3,0,2,4] [] [] t55600 = true := by
  decide +kernel
def t55599 : CertTree := (.advance 0 2 t92080)
theorem t55599_ok : checkTreeNode 12 85 10 [1,9,0,5,7,8,0,3,0,2,4] [] [] t55599 = true := by
  dsimp only [t55599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92080_ok]
  decide +kernel
def t55598 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t55598_ok : checkTreeNode 12 85 10 [1,0,0,5,7,8,0,3,0,2,4] [9] [] t55598 = true := by
  decide +kernel
def t55597 : CertTree := (.branch false t92075 [(2,t92076),(5,t92077),(6,t92078),(8,t92079)])
theorem t55597_ok : checkTreeNode 12 85 10 [1,8,0,5,7,0,0,3,0,2,4] [] [] t55597 = true := by
  dsimp only [t55597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92075_ok,t92076_ok,t92077_ok,t92078_ok,t92079_ok]
  decide +kernel
def t55596 : CertTree := (.conflictDup 2 4 7 9)
theorem t55596_ok : checkTreeNode 12 85 10 [1,0,7,5,0,8,0,3,9,2,4] [] [] t55596 = true := by
  decide +kernel
def t55595 : CertTree := (.conflictDup 2 4 6 8)
theorem t55595_ok : checkTreeNode 12 85 10 [1,0,7,5,0,8,9,3,0,2,4] [] [] t55595 = true := by
  decide +kernel
def t55594 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55594_ok : checkTreeNode 12 85 10 [1,0,7,5,9,8,0,3,0,2,4] [] [] t55594 = true := by
  decide +kernel
def t55593 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x839c294a)] [])
theorem t55593_ok : checkTreeNode 12 85 10 [1,9,7,5,0,8,0,3,0,2,4] [] [] t55593 = true := by
  decide +kernel
def t55592 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55592_ok : checkTreeNode 12 85 10 [1,0,7,5,0,8,0,3,0,2,4] [9] [] t55592 = true := by
  decide +kernel
def t55591 : CertTree := (.dual 10002 [(1667,p 0x2679a294824418820c2),(3333,p 0x79a294a)] [])
theorem t55591_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,0,3,9,2,4] [] [] t55591 = true := by
  decide +kernel
def t55590 : CertTree := (.branch false t92070 [(2,t92071),(4,t92072),(5,t92073),(8,t92074)])
theorem t55590_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,9,3,0,2,4] [] [] t55590 = true := by
  dsimp only [t55590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92070_ok,t92071_ok,t92072_ok,t92073_ok,t92074_ok]
  decide +kernel
def t55589 : CertTree := (.branch false t92065 [(2,t92066),(4,t92067),(6,t92068),(8,t92069)])
theorem t55589_ok : checkTreeNode 12 85 10 [1,7,0,5,0,9,0,3,0,2,4] [] [] t55589 = true := by
  dsimp only [t55589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92065_ok,t92066_ok,t92067_ok,t92068_ok,t92069_ok]
  decide +kernel
def t55588 : CertTree := (.branch false t92060 [(2,t92061),(5,t92062),(6,t92063),(8,t92064)])
theorem t55588_ok : checkTreeNode 12 85 10 [1,7,0,5,9,0,0,3,0,2,4] [] [] t55588 = true := by
  dsimp only [t55588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92060_ok,t92061_ok,t92062_ok,t92063_ok,t92064_ok]
  decide +kernel
def t55587 : CertTree := (.branch false t92055 [(4,t92056),(5,t92057),(6,t92058),(8,t92059)])
theorem t55587_ok : checkTreeNode 12 85 10 [1,7,9,5,0,0,0,3,0,2,4] [] [] t55587 = true := by
  dsimp only [t55587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92055_ok,t92056_ok,t92057_ok,t92058_ok,t92059_ok]
  decide +kernel
def t55586 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t55586_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,0,3,0,2,4] [9] [] t55586 = true := by
  decide +kernel
def t29782 : CertTree := (.conflictDup 6 8 8 10)
theorem t29782_ok : checkTreeNode 12 85 9 [1,0,0,5,0,0,7,3,8,2,4] [] [] t29782 = true := by
  decide +kernel
def t29781 : CertTree := (.dual 9999 [(556,p 0xb96940b49c5a4c4482907962882),(277,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t29781_ok : checkTreeNode 12 85 9 [1,0,0,5,0,8,7,3,0,2,4] [] [] t29781 = true := by
  decide +kernel
def t29780 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29780_ok : checkTreeNode 12 85 9 [1,0,0,5,8,0,7,3,0,2,4] [] [] t29780 = true := by
  decide +kernel
def t29779 : CertTree := (.dual 10001 [(96,p 0xb96940b49caa241481ca3162882),(481,p 0xb96940b49c8a2394818a3162882),(577,p 0xb96940a49c89e314814a3122082),(961,p 0x18c60a1082)] [])
theorem t29779_ok : checkTreeNode 12 85 9 [1,0,8,5,0,0,7,3,0,2,4] [] [] t29779 = true := by
  decide +kernel
def t29778 : CertTree := (.advance 0 2 t55614)
theorem t29778_ok : checkTreeNode 12 85 9 [1,8,0,5,0,0,7,3,0,2,4] [] [] t29778 = true := by
  dsimp only [t29778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55614_ok]
  decide +kernel
def t29777 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t29777_ok : checkTreeNode 12 85 9 [1,0,0,5,0,0,7,3,0,2,4] [8] [] t29777 = true := by
  decide +kernel
def t29776 : CertTree := (.dual 10000 [(161,p 0x2e51cc4482906922082),(1291,p 0x2241cc3c62904922082),(483,p 0x2239cc34629048a1082)] [])
theorem t29776_ok : checkTreeNode 12 85 9 [1,0,0,5,0,7,0,3,8,2,4] [] [] t29776 = true := by
  decide +kernel
def t29775 : CertTree := (.dual 9999 [(556,p 0xb96940b49c5a4c4482907962882),(277,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t29775_ok : checkTreeNode 12 85 9 [1,0,0,5,0,7,8,3,0,2,4] [] [] t29775 = true := by
  decide +kernel
def t29774 : CertTree := (.branch false t55609 [(1,t55610),(2,t55611),(6,t55612),(8,t55613)])
theorem t29774_ok : checkTreeNode 12 85 9 [1,0,0,5,8,7,0,3,0,2,4] [] [] t29774 = true := by
  dsimp only [t29774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55609_ok,t55610_ok,t55611_ok,t55612_ok,t55613_ok]
  decide +kernel
def t29773 : CertTree := (.branch false t55604 [(1,t55605),(4,t55606),(6,t55607),(8,t55608)])
theorem t29773_ok : checkTreeNode 12 85 9 [1,0,8,5,0,7,0,3,0,2,4] [] [] t29773 = true := by
  dsimp only [t29773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55604_ok,t55605_ok,t55606_ok,t55607_ok,t55608_ok]
  decide +kernel
def t29772 : CertTree := (.advance 0 2 t55603)
theorem t29772_ok : checkTreeNode 12 85 9 [1,8,0,5,0,7,0,3,0,2,4] [] [] t29772 = true := by
  dsimp only [t29772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55603_ok]
  decide +kernel
def t29771 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t29771_ok : checkTreeNode 12 85 9 [1,0,0,5,0,7,0,3,0,2,4] [8] [] t29771 = true := by
  decide +kernel
def t29770 : CertTree := (.dual 48 [(2,p 0x2e99062873106962882),(1,p 0x2688e62863105922082),(2,p 0x2288e62863104922082),(3,p 0x113c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t29770_ok : checkTreeNode 12 85 9 [1,0,0,5,7,0,0,3,8,2,4] [] [] t29770 = true := by
  decide +kernel
def t29769 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29769_ok : checkTreeNode 12 85 9 [1,0,0,5,7,0,8,3,0,2,4] [] [] t29769 = true := by
  decide +kernel
def t29768 : CertTree := (.branch false t55598 [(1,t55599),(2,t55600),(6,t55601),(8,t55602)])
theorem t29768_ok : checkTreeNode 12 85 9 [1,0,0,5,7,8,0,3,0,2,4] [] [] t29768 = true := by
  dsimp only [t29768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55598_ok,t55599_ok,t55600_ok,t55601_ok,t55602_ok]
  decide +kernel
def t29767 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29767_ok : checkTreeNode 12 85 9 [1,0,8,5,7,0,0,3,0,2,4] [] [] t29767 = true := by
  decide +kernel
def t29766 : CertTree := (.advance 0 2 t55597)
theorem t29766_ok : checkTreeNode 12 85 9 [1,8,0,5,7,0,0,3,0,2,4] [] [] t29766 = true := by
  dsimp only [t29766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55597_ok]
  decide +kernel
def t29765 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t29765_ok : checkTreeNode 12 85 9 [1,0,0,5,7,0,0,3,0,2,4] [8] [] t29765 = true := by
  decide +kernel
def t29764 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t29764_ok : checkTreeNode 12 85 9 [1,0,7,5,0,0,0,3,8,2,4] [] [] t29764 = true := by
  decide +kernel
def t29763 : CertTree := (.dual 10001 [(96,p 0xb96940b49caa241481ca3162882),(481,p 0xb96940b49c8a2394818a3162882),(577,p 0xb96940a49c89e314814a3122082),(961,p 0x18c60a1082)] [])
theorem t29763_ok : checkTreeNode 12 85 9 [1,0,7,5,0,0,8,3,0,2,4] [] [] t29763 = true := by
  decide +kernel
def t29762 : CertTree := (.branch false t55592 [(1,t55593),(4,t55594),(6,t55595),(8,t55596)])
theorem t29762_ok : checkTreeNode 12 85 9 [1,0,7,5,0,8,0,3,0,2,4] [] [] t29762 = true := by
  dsimp only [t29762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55592_ok,t55593_ok,t55594_ok,t55595_ok,t55596_ok]
  decide +kernel
def t29761 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29761_ok : checkTreeNode 12 85 9 [1,0,7,5,8,0,0,3,0,2,4] [] [] t29761 = true := by
  decide +kernel
def t29760 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t29760_ok : checkTreeNode 12 85 9 [1,8,7,5,0,0,0,3,0,2,4] [] [] t29760 = true := by
  decide +kernel
def t29759 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t29759_ok : checkTreeNode 12 85 9 [1,0,7,5,0,0,0,3,0,2,4] [8] [] t29759 = true := by
  decide +kernel
def t29758 : CertTree := (.branch false t55586 [(2,t55587),(4,t55588),(5,t55589),(6,t55590),(8,t55591)])
theorem t29758_ok : checkTreeNode 12 85 9 [1,7,0,5,0,0,0,3,0,2,4] [] [] t29758 = true := by
  dsimp only [t29758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55586_ok,t55587_ok,t55588_ok,t55589_ok,t55590_ok,t55591_ok]
  decide +kernel
def t15149 : CertTree := (.dual 48 [(2,p 0x5d34472906962882),(1,p 0x4d13c62905922082),(2,p 0x4513c62904922082),(3,p 0x44f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t15149_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,0,3,7,2,4] [] [] t15149 = true := by
  decide +kernel
def t15148 : CertTree := (.branch false t29777 [(1,t29778),(2,t29779),(4,t29780),(5,t29781),(8,t29782)])
theorem t15148_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,7,3,0,2,4] [] [] t15148 = true := by
  dsimp only [t15148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29777_ok,t29778_ok,t29779_ok,t29780_ok,t29781_ok,t29782_ok]
  decide +kernel
def t15147 : CertTree := (.branch false t29771 [(1,t29772),(2,t29773),(4,t29774),(6,t29775),(8,t29776)])
theorem t15147_ok : checkTreeNode 12 85 8 [1,0,0,5,0,7,0,3,0,2,4] [] [] t15147 = true := by
  dsimp only [t15147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29771_ok,t29772_ok,t29773_ok,t29774_ok,t29775_ok,t29776_ok]
  decide +kernel
def t15146 : CertTree := (.branch false t29765 [(1,t29766),(2,t29767),(5,t29768),(6,t29769),(8,t29770)])
theorem t15146_ok : checkTreeNode 12 85 8 [1,0,0,5,7,0,0,3,0,2,4] [] [] t15146 = true := by
  dsimp only [t15146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29765_ok,t29766_ok,t29767_ok,t29768_ok,t29769_ok,t29770_ok]
  decide +kernel
def t15145 : CertTree := (.branch false t29759 [(1,t29760),(4,t29761),(5,t29762),(6,t29763),(8,t29764)])
theorem t15145_ok : checkTreeNode 12 85 8 [1,0,7,5,0,0,0,3,0,2,4] [] [] t15145 = true := by
  dsimp only [t15145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29759_ok,t29760_ok,t29761_ok,t29762_ok,t29763_ok,t29764_ok]
  decide +kernel
def t15144 : CertTree := (.advance 0 2 t29758)
theorem t15144_ok : checkTreeNode 12 85 8 [1,7,0,5,0,0,0,3,0,2,4] [] [] t15144 = true := by
  dsimp only [t15144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29758_ok]
  decide +kernel
def t15143 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t15143_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,0,3,0,2,4] [7] [] t15143 = true := by
  decide +kernel
def t7142 : CertTree := (.branch false t15143 [(1,t15144),(2,t15145),(4,t15146),(5,t15147),(6,t15148),(8,t15149)])
theorem t7142_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,0,3,0,2,4] [] [] t7142 = true := by
  dsimp only [t7142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15143_ok,t15144_ok,t15145_ok,t15146_ok,t15147_ok,t15148_ok,t15149_ok]
  decide +kernel
def t2820 : CertTree := (.advance 9 11 t7142)
theorem t2820_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,0,3,0,2,4] [] [] t2820 = true := by
  dsimp only [t2820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7142_ok]
  decide +kernel
end Pure12L85
