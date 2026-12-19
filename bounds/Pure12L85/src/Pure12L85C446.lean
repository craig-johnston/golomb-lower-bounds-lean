import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186754 : CertTree := (.conflictDup 6 8 8 11)
theorem t186754_ok : checkTreeNode 12 85 14 [1,2,0,9,5,10,6,13,8,4,7] [] [] t186754 = true := by
  decide +kernel
def t186753 : CertTree := (.conflictDup 0 3 5 7)
theorem t186753_ok : checkTreeNode 12 85 14 [1,2,13,9,5,10,6,0,8,4,7] [] [] t186753 = true := by
  decide +kernel
def t186752 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186752_ok : checkTreeNode 12 85 14 [1,2,0,9,5,10,6,0,8,4,7] [13] [] t186752 = true := by
  decide +kernel
def t157985 : CertTree := (.branch false t186752 [(2,t186753),(7,t186754)])
theorem t157985_ok : checkTreeNode 12 85 13 [1,2,0,9,5,10,6,0,8,4,7] [] [] t157985 = true := by
  dsimp only [t157985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186752_ok,t186753_ok,t186754_ok]
  decide +kernel
def t118181 : CertTree := (.advance 8 10 t157985)
theorem t118181_ok : checkTreeNode 12 85 12 [1,2,0,9,5,10,6,0,8,4,7] [] [] t118181 = true := by
  dsimp only [t118181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157985_ok]
  decide +kernel
def t80705 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t80705_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,9,6,10,4,7] [] [] t80705 = true := by
  decide +kernel
def t80704 : CertTree := (.conflictDup 3 5 6 8)
theorem t80704_ok : checkTreeNode 12 85 11 [1,2,0,10,5,8,9,6,0,4,7] [] [] t80704 = true := by
  decide +kernel
def t80703 : CertTree := (.conflictDup 0 3 4 6)
theorem t80703_ok : checkTreeNode 12 85 11 [1,2,10,0,5,8,9,6,0,4,7] [] [] t80703 = true := by
  decide +kernel
def t80702 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80702_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,9,6,0,4,7] [10] [] t80702 = true := by
  decide +kernel
def t80701 : CertTree := (.conflictDup 3 5 8 10)
theorem t80701_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,0,6,10,4,7] [] [] t80701 = true := by
  decide +kernel
def t80700 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t80700_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,10,6,0,4,7] [] [] t80700 = true := by
  decide +kernel
def t80699 : CertTree := (.conflictDup 0 3 4 6)
theorem t80699_ok : checkTreeNode 12 85 11 [1,2,10,9,5,8,0,6,0,4,7] [] [] t80699 = true := by
  decide +kernel
def t80698 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80698_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,0,6,0,4,7] [10] [] t80698 = true := by
  decide +kernel
def t80697 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t80697_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,6,10,8,4,7] [] [] t80697 = true := by
  decide +kernel
def t80696 : CertTree := (.conflictDup 3 5 5 7)
theorem t80696_ok : checkTreeNode 12 85 11 [1,2,0,10,5,9,6,0,8,4,7] [] [] t80696 = true := by
  decide +kernel
def t80695 : CertTree := (.conflictDup 1 3 8 10)
theorem t80695_ok : checkTreeNode 12 85 11 [1,2,10,0,5,9,6,0,8,4,7] [] [] t80695 = true := by
  decide +kernel
def t80694 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80694_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,6,0,8,4,7] [10] [] t80694 = true := by
  decide +kernel
def t80693 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t80693_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,6,10,8,4,7] [] [] t80693 = true := by
  decide +kernel
def t80692 : CertTree := (.advance 9 11 t118181)
theorem t80692_ok : checkTreeNode 12 85 11 [1,2,0,9,5,10,6,0,8,4,7] [] [] t80692 = true := by
  dsimp only [t80692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118181_ok]
  decide +kernel
def t80691 : CertTree := (.conflictDup 2 4 8 11)
theorem t80691_ok : checkTreeNode 12 85 11 [1,2,10,9,5,0,6,0,8,4,7] [] [] t80691 = true := by
  decide +kernel
def t80690 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80690_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,6,0,8,4,7] [10] [] t80690 = true := by
  decide +kernel
def t44967 : CertTree := (.conflictDup 6 8 8 11)
theorem t44967_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,9,6,4,7] [] [] t44967 = true := by
  decide +kernel
def t44966 : CertTree := (.conflictDup 5 7 8 11)
theorem t44966_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,8,0,6,4,7] [] [] t44966 = true := by
  decide +kernel
def t44965 : CertTree := (.dual 9 [(1,p 0x2e520e44731439882c518828c2),(1,p 0x8420318c),(1,p 0x318c)] [])
theorem t44965_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,8,0,6,4,7] [] [] t44965 = true := by
  decide +kernel
def t44964 : CertTree := (.conflictDup 1 3 9 11)
theorem t44964_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,8,0,6,4,7] [] [] t44964 = true := by
  decide +kernel
def t44963 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44963_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,0,6,4,7] [9] [] t44963 = true := by
  decide +kernel
def t44962 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44962_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,6,9,4,7] [] [] t44962 = true := by
  decide +kernel
def t44961 : CertTree := (.conflictDup 4 6 6 8)
theorem t44961_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,8,6,0,4,7] [] [] t44961 = true := by
  decide +kernel
def t44960 : CertTree := (.conflictDup 3 5 6 8)
theorem t44960_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,8,6,0,4,7] [] [] t44960 = true := by
  decide +kernel
def t44959 : CertTree := (.conflictDup 1 3 9 11)
theorem t44959_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,8,6,0,4,7] [] [] t44959 = true := by
  decide +kernel
def t44958 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44958_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,6,0,4,7] [9] [] t44958 = true := by
  decide +kernel
def t44957 : CertTree := (.conflictDup 4 6 8 10)
theorem t44957_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,0,6,9,4,7] [] [] t44957 = true := by
  decide +kernel
def t44956 : CertTree := (.branch false t80702 [(2,t80703),(3,t80704),(8,t80705)])
theorem t44956_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,9,6,0,4,7] [] [] t44956 = true := by
  dsimp only [t44956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80702_ok,t80703_ok,t80704_ok,t80705_ok]
  decide +kernel
def t44955 : CertTree := (.branch false t80698 [(2,t80699),(6,t80700),(8,t80701)])
theorem t44955_ok : checkTreeNode 12 85 10 [1,2,0,9,5,8,0,6,0,4,7] [] [] t44955 = true := by
  dsimp only [t44955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80698_ok,t80699_ok,t80700_ok,t80701_ok]
  decide +kernel
def t44954 : CertTree := (.conflictDup 1 3 9 11)
theorem t44954_ok : checkTreeNode 12 85 10 [1,2,9,0,5,8,0,6,0,4,7] [] [] t44954 = true := by
  decide +kernel
def t44953 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t44953_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,0,6,0,4,7] [9] [] t44953 = true := by
  decide +kernel
def t44952 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44952_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,6,9,8,4,7] [] [] t44952 = true := by
  decide +kernel
def t44951 : CertTree := (.branch false t80694 [(2,t80695),(3,t80696),(7,t80697)])
theorem t44951_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,6,0,8,4,7] [] [] t44951 = true := by
  dsimp only [t44951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80694_ok,t80695_ok,t80696_ok,t80697_ok]
  decide +kernel
def t44950 : CertTree := (.branch false t80690 [(2,t80691),(5,t80692),(7,t80693)])
theorem t44950_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,6,0,8,4,7] [] [] t44950 = true := by
  dsimp only [t44950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80690_ok,t80691_ok,t80692_ok,t80693_ok]
  decide +kernel
def t44949 : CertTree := (.conflictDup 1 3 9 11)
theorem t44949_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,6,0,8,4,7] [] [] t44949 = true := by
  decide +kernel
def t44948 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44948_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,6,0,8,4,7] [9] [] t44948 = true := by
  decide +kernel
def t44947 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44947_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,6,8,9,4,7] [] [] t44947 = true := by
  decide +kernel
def t44946 : CertTree := (.conflictDup 4 6 6 8)
theorem t44946_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,6,8,0,4,7] [] [] t44946 = true := by
  decide +kernel
def t44945 : CertTree := (.conflictDup 3 5 6 8)
theorem t44945_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,6,8,0,4,7] [] [] t44945 = true := by
  decide +kernel
def t44944 : CertTree := (.conflictDup 1 3 9 11)
theorem t44944_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,6,8,0,4,7] [] [] t44944 = true := by
  decide +kernel
def t44943 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44943_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,6,8,0,4,7] [9] [] t44943 = true := by
  decide +kernel
def t44942 : CertTree := (.conflictDup 4 6 8 10)
theorem t44942_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,6,0,9,4,7] [] [] t44942 = true := by
  decide +kernel
def t44941 : CertTree := (.dual 5001 [(76,p 0x5cb4a05a4e2d261492913c718838c2),(227,p 0x5cb4a05a4e29261292912c518828c2),(606,p 0x14948b1c318818c2)] [])
theorem t44941_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,6,9,0,4,7] [] [] t44941 = true := by
  decide +kernel
def t44940 : CertTree := (.conflictDup 3 5 5 7)
theorem t44940_ok : checkTreeNode 12 85 10 [1,2,0,9,5,8,6,0,0,4,7] [] [] t44940 = true := by
  decide +kernel
def t44939 : CertTree := (.conflictDup 1 3 9 11)
theorem t44939_ok : checkTreeNode 12 85 10 [1,2,9,0,5,8,6,0,0,4,7] [] [] t44939 = true := by
  decide +kernel
def t44938 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t44938_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,6,0,0,4,7] [9] [] t44938 = true := by
  decide +kernel
def t22814 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t22814_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,8,6,4,7] [] [] t22814 = true := by
  decide +kernel
def t22813 : CertTree := (.branch false t44963 [(2,t44964),(3,t44965),(5,t44966),(7,t44967)])
theorem t22813_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,8,0,6,4,7] [] [] t22813 = true := by
  dsimp only [t22813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44963_ok,t44964_ok,t44965_ok,t44966_ok,t44967_ok]
  decide +kernel
def t22812 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t22812_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,0,0,6,4,7] [] [] t22812 = true := by
  decide +kernel
def t22811 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t22811_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,0,0,6,4,7] [] [] t22811 = true := by
  decide +kernel
def t22810 : CertTree := (.conflictDup 0 3 9 11)
theorem t22810_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,0,0,6,4,7] [] [] t22810 = true := by
  decide +kernel
def t22809 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t22809_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,0,6,4,7] [8] [] t22809 = true := by
  decide +kernel
def t22808 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t22808_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,6,8,4,7] [] [] t22808 = true := by
  decide +kernel
def t22807 : CertTree := (.branch false t44958 [(2,t44959),(3,t44960),(5,t44961),(8,t44962)])
theorem t22807_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,8,6,0,4,7] [] [] t22807 = true := by
  dsimp only [t22807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44958_ok,t44959_ok,t44960_ok,t44961_ok,t44962_ok]
  decide +kernel
def t22806 : CertTree := (.branch false t44953 [(2,t44954),(3,t44955),(6,t44956),(8,t44957)])
theorem t22806_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,0,6,0,4,7] [] [] t22806 = true := by
  dsimp only [t22806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44953_ok,t44954_ok,t44955_ok,t44956_ok,t44957_ok]
  decide +kernel
def t22805 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t22805_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,0,6,0,4,7] [] [] t22805 = true := by
  decide +kernel
def t22804 : CertTree := (.conflictDup 0 3 9 11)
theorem t22804_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,0,6,0,4,7] [] [] t22804 = true := by
  decide +kernel
def t22803 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t22803_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,6,0,4,7] [8] [] t22803 = true := by
  decide +kernel
def t22802 : CertTree := (.branch false t44948 [(2,t44949),(3,t44950),(5,t44951),(7,t44952)])
theorem t22802_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,6,0,8,4,7] [] [] t22802 = true := by
  dsimp only [t22802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44948_ok,t44949_ok,t44950_ok,t44951_ok,t44952_ok]
  decide +kernel
def t22801 : CertTree := (.branch false t44943 [(2,t44944),(3,t44945),(5,t44946),(8,t44947)])
theorem t22801_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,6,8,0,4,7] [] [] t22801 = true := by
  dsimp only [t22801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44943_ok,t44944_ok,t44945_ok,t44946_ok,t44947_ok]
  decide +kernel
def t22800 : CertTree := (.branch false t44938 [(2,t44939),(3,t44940),(7,t44941),(8,t44942)])
theorem t22800_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,6,0,0,4,7] [] [] t22800 = true := by
  dsimp only [t22800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44938_ok,t44939_ok,t44940_ok,t44941_ok,t44942_ok]
  decide +kernel
def t22799 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t22799_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,6,0,0,4,7] [] [] t22799 = true := by
  decide +kernel
def t22798 : CertTree := (.conflictDup 0 3 9 11)
theorem t22798_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,6,0,0,4,7] [] [] t22798 = true := by
  decide +kernel
def t22797 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t22797_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,6,0,0,4,7] [8] [] t22797 = true := by
  decide +kernel
def t11042 : CertTree := (.branch false t22809 [(2,t22810),(3,t22811),(5,t22812),(6,t22813),(7,t22814)])
theorem t11042_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,0,6,4,7] [] [] t11042 = true := by
  dsimp only [t11042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22809_ok,t22810_ok,t22811_ok,t22812_ok,t22813_ok,t22814_ok]
  decide +kernel
def t11041 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t11041_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,7,6,4,0] [] [] t11041 = true := by
  decide +kernel
def t11040 : CertTree := (.dual 10001 [(417,p 0x5cb5a85ad25ca41c990628f2c518828c2),(416,p 0x5cb5a85ad25ca41c88e628f2c518828c2),(834,p 0x5cb5a85ad24c841c78e628b1c318818c2)] [])
theorem t11040_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,7,0,6,4,0] [] [] t11040 = true := by
  decide +kernel
def t11039 : CertTree := (.dual 10003 [(435,p 0x5cb5a85ad25d728e614729134618830c2),(145,p 0x5cb5a85ad25d524e610728f34618830c2),(1014,p 0x2e5ad42d692678e730b1c318818c2)] [])
theorem t11039_ok : checkTreeNode 12 85 8 [1,2,0,0,5,7,0,0,6,4,0] [] [] t11039 = true := by
  decide +kernel
def t11038 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25d544731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t11038_ok : checkTreeNode 12 85 8 [1,2,0,7,5,0,0,0,6,4,0] [] [] t11038 = true := by
  decide +kernel
def t11037 : CertTree := (.conflictDup 0 3 8 10)
theorem t11037_ok : checkTreeNode 12 85 8 [1,2,7,0,5,0,0,0,6,4,0] [] [] t11037 = true := by
  decide +kernel
def t11036 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae990628f34518828c2),(1,p 0xb96b50b5a4ba688e628d2c418820c2),(2,p 0xb96b50b5a4ba288e628d24418820c2),(3,p 0xb96b50b5a48a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t11036_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,0,6,4,0] [7] [] t11036 = true := by
  decide +kernel
def t11035 : CertTree := (.branch false t22803 [(2,t22804),(3,t22805),(5,t22806),(6,t22807),(8,t22808)])
theorem t11035_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,6,0,4,7] [] [] t11035 = true := by
  dsimp only [t11035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22803_ok,t22804_ok,t22805_ok,t22806_ok,t22807_ok,t22808_ok]
  decide +kernel
def t11034 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t11034_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,6,7,4,0] [] [] t11034 = true := by
  decide +kernel
def t11033 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c890628d2c518828c2),(417,p 0x5cb5a8b96940a49c890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t11033_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,7,6,0,4,0] [] [] t11033 = true := by
  decide +kernel
def t11032 : CertTree := (.dual 10002 [(702,p 0x5cb5a8b96941728e612728f34618830c2),(175,p 0x2e5ad45ca4a088e730d1c318818c2),(351,p 0x2e5ad429290e73891c318818c2)] [])
theorem t11032_ok : checkTreeNode 12 85 8 [1,2,0,0,5,7,0,6,0,4,0] [] [] t11032 = true := by
  decide +kernel
def t11031 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96941544831431882c518828c2),(417,p 0x5cb5a8b969415448314318824418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t11031_ok : checkTreeNode 12 85 8 [1,2,0,7,5,0,0,6,0,4,0] [] [] t11031 = true := by
  decide +kernel
def t11030 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941544831468a41852082102),(454,p 0x5cb5a8b96941344831468a41852082102),(455,p 0x5cb5a8b96941344831468841842082102),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t11030_ok : checkTreeNode 12 85 8 [1,2,7,0,5,0,0,6,0,4,0] [] [] t11030 = true := by
  decide +kernel
def t11029 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e990628f34518828c2),(1,p 0xb96b5172d282688e628d2c418820c2),(2,p 0xb96b5172d282288e628d24418820c2),(3,p 0x2e5ad42d292278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t11029_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,6,0,4,0] [7] [] t11029 = true := by
  decide +kernel
def t11028 : CertTree := (.branch false t22797 [(2,t22798),(3,t22799),(5,t22800),(7,t22801),(8,t22802)])
theorem t11028_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,6,0,0,4,7] [] [] t11028 = true := by
  dsimp only [t11028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22797_ok,t22798_ok,t22799_ok,t22800_ok,t22801_ok,t22802_ok]
  decide +kernel
def t11027 : CertTree := (.dual 9999 [(833,p 0x5cb5a85ad25ca41c990628f2c518828c2),(834,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t11027_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,6,0,7,4,0] [] [] t11027 = true := by
  decide +kernel
def t11026 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c890628d2c518828c2),(417,p 0x5cb5a8b96940a49c890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t11026_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,6,7,0,4,0] [] [] t11026 = true := by
  decide +kernel
def t11025 : CertTree := (.dual 13 [(1,p 0x5cb5a8bae5a0e250610828f34518828c2),(1,p 0x172d6a2e890838b1c318818c2)] [])
theorem t11025_ok : checkTreeNode 12 85 8 [1,2,0,0,5,7,6,0,0,4,0] [] [] t11025 = true := by
  decide +kernel
def t11024 : CertTree := (.dual 8 [(1,p 0x5cb5a8bae520e44731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t11024_ok : checkTreeNode 12 85 8 [1,2,0,7,5,0,6,0,0,4,0] [] [] t11024 = true := by
  decide +kernel
def t11023 : CertTree := (.dual 10000 [(526,p 0x5cb5a8bae5a0e4c831478c41852082902),(527,p 0x5cb5a8aa2420e3c63142908),(3158,p 0x5cb5a899084063182108)] [])
theorem t11023_ok : checkTreeNode 12 85 8 [1,2,7,0,5,0,6,0,0,4,0] [] [] t11023 = true := by
  decide +kernel
def t11022 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f34518828c2),(1,p 0xb96b5175c941c88e628d2c418820c2),(2,p 0xb96b5175c841c88e628d24418820c2),(3,p 0xb96b51744841c78c628b1c318818c2),(1,p 0x172d6a1084063182108),(15,p 0x5ad6)] [])
theorem t11022_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,6,0,0,4,0] [7] [] t11022 = true := by
  decide +kernel
def t11021 : CertTree := (.conflictDup 4 6 9 11)
theorem t11021_ok : checkTreeNode 12 85 8 [1,2,0,0,5,6,0,0,0,4,7] [] [] t11021 = true := by
  decide +kernel
def t11020 : CertTree := (.conflictDup 4 6 8 10)
theorem t11020_ok : checkTreeNode 12 85 8 [1,2,0,0,5,6,0,0,7,4,0] [] [] t11020 = true := by
  decide +kernel
def t11019 : CertTree := (.dual 10002 [(702,p 0x5cb5a8b96941728e612728f34618830c2),(175,p 0x2e5ad45ca4a088e730d1c318818c2),(351,p 0x2e5ad429290e73891c318818c2)] [])
theorem t11019_ok : checkTreeNode 12 85 8 [1,2,0,0,5,6,0,7,0,4,0] [] [] t11019 = true := by
  decide +kernel
def t11018 : CertTree := (.dual 13 [(1,p 0x5cb5a8bae5a0e250610828f34518828c2),(1,p 0x172d6a2e890838b1c318818c2)] [])
theorem t11018_ok : checkTreeNode 12 85 8 [1,2,0,0,5,6,7,0,0,4,0] [] [] t11018 = true := by
  decide +kernel
def t11017 : CertTree := (.dual 10002 [(161,p 0x5cb5a8baeb92730839439c834618830c2),(645,p 0x5cb5a8baeb92730839439c834518828c2),(162,p 0x5cb5a8bae990730739439c834518828c2),(806,p 0xb5ac4a52)] [])
theorem t11017_ok : checkTreeNode 12 85 8 [1,2,0,7,5,6,0,0,0,4,0] [] [] t11017 = true := by
  decide +kernel
def t11016 : CertTree := (.dual 10000 [(588,p 0x5cb5a8baeb92730839478c41852082902),(2059,p 0xb96b51544739c2108),(1471,p 0x2e5ad444739c2108)] [])
theorem t11016_ok : checkTreeNode 12 85 8 [1,2,7,0,5,6,0,0,0,4,0] [] [] t11016 = true := by
  decide +kernel
def t11015 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e610728f34518828c2),(1,p 0xb96b5175d320e60e728d2c418820c2),(2,p 0xb96b5175d120e60e728d24418820c2),(3,p 0x5cb5a8ba288e730b1c318818c2),(1,p 0x2e5ad444739c2108),(15,p 0x5ad6)] [])
theorem t11015_ok : checkTreeNode 12 85 8 [1,2,0,0,5,6,0,0,0,4,0] [7] [] t11015 = true := by
  decide +kernel
def t4506 : CertTree := (.branch false t11036 [(2,t11037),(3,t11038),(5,t11039),(6,t11040),(7,t11041),(10,t11042)])
theorem t4506_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,0,0,6,4,0] [] [] t4506 = true := by
  dsimp only [t4506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11036_ok,t11037_ok,t11038_ok,t11039_ok,t11040_ok,t11041_ok,t11042_ok]
  decide +kernel
def t4505 : CertTree := (.branch false t11029 [(2,t11030),(3,t11031),(5,t11032),(6,t11033),(8,t11034),(10,t11035)])
theorem t4505_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,0,6,0,4,0] [] [] t4505 = true := by
  dsimp only [t4505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11029_ok,t11030_ok,t11031_ok,t11032_ok,t11033_ok,t11034_ok,t11035_ok]
  decide +kernel
def t4504 : CertTree := (.branch false t11022 [(2,t11023),(3,t11024),(5,t11025),(7,t11026),(8,t11027),(10,t11028)])
theorem t4504_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,6,0,0,4,0] [] [] t4504 = true := by
  dsimp only [t4504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11022_ok,t11023_ok,t11024_ok,t11025_ok,t11026_ok,t11027_ok,t11028_ok]
  decide +kernel
def t4503 : CertTree := (.branch false t11015 [(2,t11016),(3,t11017),(6,t11018),(7,t11019),(8,t11020),(10,t11021)])
theorem t4503_ok : checkTreeNode 12 85 7 [1,2,0,0,5,6,0,0,0,4,0] [] [] t4503 = true := by
  dsimp only [t4503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11015_ok,t11016_ok,t11017_ok,t11018_ok,t11019_ok,t11020_ok,t11021_ok]
  decide +kernel
def t4502 : CertTree := (.dual 10000 [(556,p 0xb96b5175d544831439882c518828c2),(555,p 0xb96b5175d544731439882c518828c2),(556,p 0x5cb5a8aa279a318a),(555,p 0xb5ac318c)] [])
theorem t4502_ok : checkTreeNode 12 85 7 [1,2,0,6,5,0,0,0,0,4,0] [] [] t4502 = true := by
  decide +kernel
end Pure12L85
