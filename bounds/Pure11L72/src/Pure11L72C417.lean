import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228591 : CertTree := (.conflictDup 0 4 6 9)
theorem t228591_ok : checkTreeNode 11 72 17 [1,14,8,2,11,6,16,5,4,3] [] [] t228591 = true := by
  decide +kernel
def t228590 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t228590_ok : checkTreeNode 11 72 17 [1,14,8,2,11,6,0,5,4,3] [16] [] t228590 = true := by
  decide +kernel
def t226046 : CertTree := (.branch false t228590 [(6,t228591)])
theorem t226046_ok : checkTreeNode 11 72 16 [1,14,8,2,11,6,0,5,4,3] [] [] t226046 = true := by
  dsimp only [t226046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228590_ok,t228591_ok]
  decide +kernel
def t220757 : CertTree := (.conflictDup 3 6 6 8)
theorem t220757_ok : checkTreeNode 11 72 15 [1,0,8,2,11,6,14,5,4,3] [] [] t220757 = true := by
  decide +kernel
def t220756 : CertTree := (.advance 0 2 t226046)
theorem t220756_ok : checkTreeNode 11 72 15 [1,14,8,2,11,6,0,5,4,3] [] [] t220756 = true := by
  dsimp only [t220756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226046_ok]
  decide +kernel
def t220755 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t220755_ok : checkTreeNode 11 72 15 [1,0,8,2,11,6,0,5,4,3] [14] [] t220755 = true := by
  decide +kernel
def t220754 : CertTree := (.conflictDup 3 6 6 9)
theorem t220754_ok : checkTreeNode 11 72 15 [1,0,6,2,11,10,14,5,4,3] [] [] t220754 = true := by
  decide +kernel
def t220753 : CertTree := (.conflictDup 0 3 4 6)
theorem t220753_ok : checkTreeNode 11 72 15 [1,14,6,2,11,10,0,5,4,3] [] [] t220753 = true := by
  decide +kernel
def t220752 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t220752_ok : checkTreeNode 11 72 15 [1,0,6,2,11,10,0,5,4,3] [14] [] t220752 = true := by
  decide +kernel
def t208735 : CertTree := (.conflictDup 0 5 7 10)
theorem t208735_ok : checkTreeNode 11 72 14 [1,3,13,5,2,9,12,10,8,6] [] [] t208735 = true := by
  decide +kernel
def t208734 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208734_ok : checkTreeNode 11 72 14 [1,3,0,5,2,9,12,10,8,6] [13] [] t208734 = true := by
  decide +kernel
def t208733 : CertTree := (.conflictDup 2 5 6 10)
theorem t208733_ok : checkTreeNode 11 72 14 [1,0,8,2,13,6,11,5,4,3] [] [] t208733 = true := by
  decide +kernel
def t208732 : CertTree := (.conflictDup 1 4 6 10)
theorem t208732_ok : checkTreeNode 11 72 14 [1,13,8,2,0,6,11,5,4,3] [] [] t208732 = true := by
  decide +kernel
def t208731 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t208731_ok : checkTreeNode 11 72 14 [1,0,8,2,0,6,11,5,4,3] [13] [] t208731 = true := by
  decide +kernel
def t208730 : CertTree := (.branch false t220755 [(1,t220756),(6,t220757)])
theorem t208730_ok : checkTreeNode 11 72 14 [1,0,8,2,11,6,0,5,4,3] [] [] t208730 = true := by
  dsimp only [t208730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220755_ok,t220756_ok,t220757_ok]
  decide +kernel
def t208729 : CertTree := (.conflictDup 3 5 6 8)
theorem t208729_ok : checkTreeNode 11 72 14 [1,0,6,2,13,11,10,5,4,3] [] [] t208729 = true := by
  decide +kernel
def t208728 : CertTree := (.conflictDup 0 4 6 10)
theorem t208728_ok : checkTreeNode 11 72 14 [1,13,6,2,0,11,10,5,4,3] [] [] t208728 = true := by
  decide +kernel
def t208727 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t208727_ok : checkTreeNode 11 72 14 [1,0,6,2,0,11,10,5,4,3] [13] [] t208727 = true := by
  decide +kernel
def t208726 : CertTree := (.conflictDup 4 6 6 10)
theorem t208726_ok : checkTreeNode 11 72 14 [1,0,6,2,13,10,11,5,4,3] [] [] t208726 = true := by
  decide +kernel
def t208725 : CertTree := (.conflictDup 0 3 6 9)
theorem t208725_ok : checkTreeNode 11 72 14 [1,13,6,2,0,10,11,5,4,3] [] [] t208725 = true := by
  decide +kernel
def t208724 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t208724_ok : checkTreeNode 11 72 14 [1,0,6,2,0,10,11,5,4,3] [13] [] t208724 = true := by
  decide +kernel
def t208723 : CertTree := (.branch false t220752 [(1,t220753),(6,t220754)])
theorem t208723_ok : checkTreeNode 11 72 14 [1,0,6,2,11,10,0,5,4,3] [] [] t208723 = true := by
  dsimp only [t208723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220752_ok,t220753_ok,t220754_ok]
  decide +kernel
def t208722 : CertTree := (.conflictDup 3 6 6 8)
theorem t208722_ok : checkTreeNode 11 72 14 [1,8,0,2,10,6,5,13,4,3] [] [] t208722 = true := by
  decide +kernel
def t208721 : CertTree := (.conflictDup 1 3 4 7)
theorem t208721_ok : checkTreeNode 11 72 14 [1,8,13,2,10,6,5,0,4,3] [] [] t208721 = true := by
  decide +kernel
def t208720 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t208720_ok : checkTreeNode 11 72 14 [1,8,0,2,10,6,5,0,4,3] [13] [] t208720 = true := by
  decide +kernel
def t208719 : CertTree := (.conflictDup 1 4 7 10)
theorem t208719_ok : checkTreeNode 11 72 14 [1,8,10,2,0,6,5,13,4,3] [] [] t208719 = true := by
  decide +kernel
def t208718 : CertTree := (.conflictDup 0 3 4 6)
theorem t208718_ok : checkTreeNode 11 72 14 [1,8,10,2,13,6,5,0,4,3] [] [] t208718 = true := by
  decide +kernel
def t208717 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t208717_ok : checkTreeNode 11 72 14 [1,8,10,2,0,6,5,0,4,3] [13] [] t208717 = true := by
  decide +kernel
def t185918 : CertTree := (.branch false t208734 [(2,t208735)])
theorem t185918_ok : checkTreeNode 11 72 13 [1,3,0,5,2,9,12,10,8,6] [] [] t185918 = true := by
  dsimp only [t185918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208734_ok,t208735_ok]
  decide +kernel
def t185917 : CertTree := (.conflictDup 0 3 3 6)
theorem t185917_ok : checkTreeNode 11 72 13 [1,3,12,5,2,9,0,10,8,6] [] [] t185917 = true := by
  decide +kernel
def t185916 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t185916_ok : checkTreeNode 11 72 13 [1,3,0,5,2,9,0,10,8,6] [12] [] t185916 = true := by
  decide +kernel
def t185915 : CertTree := (.branch false t208731 [(1,t208732),(4,t208733)])
theorem t185915_ok : checkTreeNode 11 72 13 [1,0,8,2,0,6,11,5,4,3] [] [] t185915 = true := by
  dsimp only [t185915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208731_ok,t208732_ok,t208733_ok]
  decide +kernel
def t185914 : CertTree := (.advance 3 5 t208730)
theorem t185914_ok : checkTreeNode 11 72 13 [1,0,8,2,11,6,0,5,4,3] [] [] t185914 = true := by
  dsimp only [t185914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208730_ok]
  decide +kernel
def t185913 : CertTree := (.branch false t208727 [(1,t208728),(4,t208729)])
theorem t185913_ok : checkTreeNode 11 72 13 [1,0,6,2,0,11,10,5,4,3] [] [] t185913 = true := by
  dsimp only [t185913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208727_ok,t208728_ok,t208729_ok]
  decide +kernel
def t185912 : CertTree := (.branch false t208724 [(1,t208725),(4,t208726)])
theorem t185912_ok : checkTreeNode 11 72 13 [1,0,6,2,0,10,11,5,4,3] [] [] t185912 = true := by
  dsimp only [t185912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208724_ok,t208725_ok,t208726_ok]
  decide +kernel
def t185911 : CertTree := (.advance 3 5 t208723)
theorem t185911_ok : checkTreeNode 11 72 13 [1,0,6,2,11,10,0,5,4,3] [] [] t185911 = true := by
  dsimp only [t185911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208723_ok]
  decide +kernel
def t185910 : CertTree := (.conflictDup 3 5 7 9)
theorem t185910_ok : checkTreeNode 11 72 13 [1,8,0,2,12,6,5,10,4,3] [] [] t185910 = true := by
  decide +kernel
def t185909 : CertTree := (.conflictDup 2 4 7 9)
theorem t185909_ok : checkTreeNode 11 72 13 [1,8,12,2,0,6,5,10,4,3] [] [] t185909 = true := by
  decide +kernel
def t185908 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185908_ok : checkTreeNode 11 72 13 [1,8,0,2,0,6,5,10,4,3] [12] [] t185908 = true := by
  decide +kernel
def t185907 : CertTree := (.branch false t208720 [(2,t208721),(7,t208722)])
theorem t185907_ok : checkTreeNode 11 72 13 [1,8,0,2,10,6,5,0,4,3] [] [] t185907 = true := by
  dsimp only [t185907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208720_ok,t208721_ok,t208722_ok]
  decide +kernel
def t185906 : CertTree := (.branch false t208717 [(4,t208718),(7,t208719)])
theorem t185906_ok : checkTreeNode 11 72 13 [1,8,10,2,0,6,5,0,4,3] [] [] t185906 = true := by
  dsimp only [t185906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208717_ok,t208718_ok,t208719_ok]
  decide +kernel
def t185905 : CertTree := (.conflictDup 4 6 6 9)
theorem t185905_ok : checkTreeNode 11 72 13 [1,10,0,2,6,12,5,9,4,3] [] [] t185905 = true := by
  decide +kernel
def t185904 : CertTree := (.conflictDup 2 4 6 8)
theorem t185904_ok : checkTreeNode 11 72 13 [1,10,12,2,6,0,5,9,4,3] [] [] t185904 = true := by
  decide +kernel
def t185903 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t185903_ok : checkTreeNode 11 72 13 [1,10,0,2,6,0,5,9,4,3] [12] [] t185903 = true := by
  decide +kernel
def t185902 : CertTree := (.conflictDup 3 6 6 8)
theorem t185902_ok : checkTreeNode 11 72 13 [1,10,0,2,6,9,5,12,4,3] [] [] t185902 = true := by
  decide +kernel
def t185901 : CertTree := (.conflictDup 2 4 5 7)
theorem t185901_ok : checkTreeNode 11 72 13 [1,10,12,2,6,9,5,0,4,3] [] [] t185901 = true := by
  decide +kernel
def t185900 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t185900_ok : checkTreeNode 11 72 13 [1,10,0,2,6,9,5,0,4,3] [12] [] t185900 = true := by
  decide +kernel
def t185899 : CertTree := (.conflictDup 4 6 7 9)
theorem t185899_ok : checkTreeNode 11 72 13 [1,0,9,2,6,10,5,12,4,3] [] [] t185899 = true := by
  decide +kernel
def t185898 : CertTree := (.conflictDup 1 3 4 7)
theorem t185898_ok : checkTreeNode 11 72 13 [1,12,9,2,6,10,5,0,4,3] [] [] t185898 = true := by
  decide +kernel
def t185897 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t185897_ok : checkTreeNode 11 72 13 [1,0,9,2,6,10,5,0,4,3] [12] [] t185897 = true := by
  decide +kernel
def t185896 : CertTree := (.conflictDup 4 6 7 10)
theorem t185896_ok : checkTreeNode 11 72 13 [1,9,0,2,6,12,5,11,4,3] [] [] t185896 = true := by
  decide +kernel
def t185895 : CertTree := (.conflictDup 1 4 6 10)
theorem t185895_ok : checkTreeNode 11 72 13 [1,9,12,2,6,0,5,11,4,3] [] [] t185895 = true := by
  decide +kernel
def t185894 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t185894_ok : checkTreeNode 11 72 13 [1,9,0,2,6,0,5,11,4,3] [12] [] t185894 = true := by
  decide +kernel
def t185893 : CertTree := (.conflictDup 3 6 7 10)
theorem t185893_ok : checkTreeNode 11 72 13 [1,9,0,2,6,11,5,12,4,3] [] [] t185893 = true := by
  decide +kernel
def t185892 : CertTree := (.conflictDup 0 3 4 7)
theorem t185892_ok : checkTreeNode 11 72 13 [1,9,12,2,6,11,5,0,4,3] [] [] t185892 = true := by
  decide +kernel
def t185891 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t185891_ok : checkTreeNode 11 72 13 [1,9,0,2,6,11,5,0,4,3] [12] [] t185891 = true := by
  decide +kernel
def t185890 : CertTree := (.conflictDup 2 5 7 10)
theorem t185890_ok : checkTreeNode 11 72 13 [1,9,11,2,6,0,5,12,4,3] [] [] t185890 = true := by
  decide +kernel
def t185889 : CertTree := (.conflictDup 0 4 4 7)
theorem t185889_ok : checkTreeNode 11 72 13 [1,9,11,2,6,12,5,0,4,3] [] [] t185889 = true := by
  decide +kernel
def t185888 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t185888_ok : checkTreeNode 11 72 13 [1,9,11,2,6,0,5,0,4,3] [12] [] t185888 = true := by
  decide +kernel
def t185887 : CertTree := (.conflictDup 0 4 7 10)
theorem t185887_ok : checkTreeNode 11 72 13 [1,10,6,2,0,9,5,12,4,3] [] [] t185887 = true := by
  decide +kernel
def t185886 : CertTree := (.conflictDup 3 5 5 7)
theorem t185886_ok : checkTreeNode 11 72 13 [1,10,6,2,12,9,5,0,4,3] [] [] t185886 = true := by
  decide +kernel
def t185885 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t185885_ok : checkTreeNode 11 72 13 [1,10,6,2,0,9,5,0,4,3] [12] [] t185885 = true := by
  decide +kernel
def t185884 : CertTree := (.conflictDup 4 6 7 10)
theorem t185884_ok : checkTreeNode 11 72 13 [1,0,6,2,9,10,5,12,4,3] [] [] t185884 = true := by
  decide +kernel
def t185883 : CertTree := (.conflictDup 0 3 4 6)
theorem t185883_ok : checkTreeNode 11 72 13 [1,12,6,2,9,10,5,0,4,3] [] [] t185883 = true := by
  decide +kernel
def t185882 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t185882_ok : checkTreeNode 11 72 13 [1,0,6,2,9,10,5,0,4,3] [12] [] t185882 = true := by
  decide +kernel
def t185881 : CertTree := (.conflictDup 2 5 7 10)
theorem t185881_ok : checkTreeNode 11 72 13 [1,9,6,2,11,0,5,12,4,3] [] [] t185881 = true := by
  decide +kernel
def t185880 : CertTree := (.conflictDup 1 4 5 7)
theorem t185880_ok : checkTreeNode 11 72 13 [1,9,6,2,11,12,5,0,4,3] [] [] t185880 = true := by
  decide +kernel
def t185879 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t185879_ok : checkTreeNode 11 72 13 [1,9,6,2,11,0,5,0,4,3] [12] [] t185879 = true := by
  decide +kernel
def t154402 : CertTree := (.conflictDup 4 7 7 10)
theorem t154402_ok : checkTreeNode 11 72 12 [1,3,0,5,2,11,10,9,8,6] [] [] t154402 = true := by
  decide +kernel
def t154401 : CertTree := (.conflictDup 1 3 8 10)
theorem t154401_ok : checkTreeNode 11 72 12 [1,3,11,5,2,0,10,9,8,6] [] [] t154401 = true := by
  decide +kernel
def t154400 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154400_ok : checkTreeNode 11 72 12 [1,3,0,5,2,0,10,9,8,6] [11] [] t154400 = true := by
  decide +kernel
def t154399 : CertTree := (.conflictDup 3 6 7 9)
theorem t154399_ok : checkTreeNode 11 72 12 [1,3,0,5,2,11,9,10,8,6] [] [] t154399 = true := by
  decide +kernel
def t154398 : CertTree := (.conflictDup 1 3 8 10)
theorem t154398_ok : checkTreeNode 11 72 12 [1,3,11,5,2,0,9,10,8,6] [] [] t154398 = true := by
  decide +kernel
def t154397 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154397_ok : checkTreeNode 11 72 12 [1,3,0,5,2,0,9,10,8,6] [11] [] t154397 = true := by
  decide +kernel
def t154396 : CertTree := (.conflictDup 5 7 7 9)
theorem t154396_ok : checkTreeNode 11 72 12 [1,3,0,5,2,10,9,11,8,6] [] [] t154396 = true := by
  decide +kernel
def t154395 : CertTree := (.conflictDup 1 3 8 10)
theorem t154395_ok : checkTreeNode 11 72 12 [1,3,11,5,2,10,9,0,8,6] [] [] t154395 = true := by
  decide +kernel
def t154394 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t154394_ok : checkTreeNode 11 72 12 [1,3,0,5,2,10,9,0,8,6] [11] [] t154394 = true := by
  decide +kernel
def t154393 : CertTree := (.branch false t185916 [(2,t185917),(6,t185918)])
theorem t154393_ok : checkTreeNode 11 72 12 [1,3,0,5,2,9,0,10,8,6] [] [] t154393 = true := by
  dsimp only [t154393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185916_ok,t185917_ok,t185918_ok]
  decide +kernel
def t154392 : CertTree := (.conflictDup 4 7 7 10)
theorem t154392_ok : checkTreeNode 11 72 12 [1,3,0,5,2,11,10,8,9,6] [] [] t154392 = true := by
  decide +kernel
def t154391 : CertTree := (.conflictDup 0 3 8 10)
theorem t154391_ok : checkTreeNode 11 72 12 [1,3,11,5,2,0,10,8,9,6] [] [] t154391 = true := by
  decide +kernel
def t154390 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154390_ok : checkTreeNode 11 72 12 [1,3,0,5,2,0,10,8,9,6] [11] [] t154390 = true := by
  decide +kernel
def t154389 : CertTree := (.conflictDup 5 7 7 9)
theorem t154389_ok : checkTreeNode 11 72 12 [1,3,0,5,2,11,8,10,9,6] [] [] t154389 = true := by
  decide +kernel
def t154388 : CertTree := (.conflictDup 0 3 8 10)
theorem t154388_ok : checkTreeNode 11 72 12 [1,3,11,5,2,0,8,10,9,6] [] [] t154388 = true := by
  decide +kernel
def t154387 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154387_ok : checkTreeNode 11 72 12 [1,3,0,5,2,0,8,10,9,6] [11] [] t154387 = true := by
  decide +kernel
def t154386 : CertTree := (.conflictDup 4 7 7 10)
theorem t154386_ok : checkTreeNode 11 72 12 [1,3,0,5,2,11,10,9,6,8] [] [] t154386 = true := by
  decide +kernel
def t154385 : CertTree := (.conflictDup 1 3 8 10)
theorem t154385_ok : checkTreeNode 11 72 12 [1,3,11,5,2,0,10,9,6,8] [] [] t154385 = true := by
  decide +kernel
def t154384 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154384_ok : checkTreeNode 11 72 12 [1,3,0,5,2,0,10,9,6,8] [11] [] t154384 = true := by
  decide +kernel
def t154383 : CertTree := (.advance 7 10 t185915)
theorem t154383_ok : checkTreeNode 11 72 12 [1,0,8,2,0,6,11,5,4,3] [] [] t154383 = true := by
  dsimp only [t154383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185915_ok]
  decide +kernel
def t154382 : CertTree := (.advance 7 10 t185914)
theorem t154382_ok : checkTreeNode 11 72 12 [1,0,8,2,11,6,0,5,4,3] [] [] t154382 = true := by
  dsimp only [t154382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185914_ok]
  decide +kernel
def t154381 : CertTree := (.conflictDup 0 2 7 10)
theorem t154381_ok : checkTreeNode 11 72 12 [1,11,8,2,0,6,0,5,4,3] [] [] t154381 = true := by
  decide +kernel
def t154380 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t154380_ok : checkTreeNode 11 72 12 [1,0,8,2,0,6,0,5,4,3] [11] [] t154380 = true := by
  decide +kernel
def t154379 : CertTree := (.conflictDup 3 6 6 9)
theorem t154379_ok : checkTreeNode 11 72 12 [1,0,0,2,6,11,10,5,4,3] [] [] t154379 = true := by
  decide +kernel
def t154378 : CertTree := (.conflictDup 2 5 6 9)
theorem t154378_ok : checkTreeNode 11 72 12 [1,0,11,2,6,0,10,5,4,3] [] [] t154378 = true := by
  decide +kernel
def t154377 : CertTree := (.conflictDup 0 2 7 10)
theorem t154377_ok : checkTreeNode 11 72 12 [1,11,0,2,6,0,10,5,4,3] [] [] t154377 = true := by
  decide +kernel
def t154376 : CertTree := (.dual 10004 [(78,p 0xa92628931069a2882),(310,p 0x98e62863105922082),(620,p 0x98c62863105922082),(310,p 0x88c62863105922082),(232,p 0x68c628631048a1082),(698,p 0x18c60a1082)] [])
theorem t154376_ok : checkTreeNode 11 72 12 [1,0,0,2,6,0,10,5,4,3] [11] [] t154376 = true := by
  decide +kernel
def t154375 : CertTree := (.advance 7 10 t185913)
theorem t154375_ok : checkTreeNode 11 72 12 [1,0,6,2,0,11,10,5,4,3] [] [] t154375 = true := by
  dsimp only [t154375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185913_ok]
  decide +kernel
def t154374 : CertTree := (.conflictDup 2 5 6 9)
theorem t154374_ok : checkTreeNode 11 72 12 [1,0,6,2,11,0,10,5,4,3] [] [] t154374 = true := by
  decide +kernel
def t154373 : CertTree := (.conflictDup 0 2 7 10)
theorem t154373_ok : checkTreeNode 11 72 12 [1,11,6,2,0,0,10,5,4,3] [] [] t154373 = true := by
  decide +kernel
def t154372 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t154372_ok : checkTreeNode 11 72 12 [1,0,6,2,0,0,10,5,4,3] [11] [] t154372 = true := by
  decide +kernel
def t154371 : CertTree := (.advance 7 10 t185912)
theorem t154371_ok : checkTreeNode 11 72 12 [1,0,6,2,0,10,11,5,4,3] [] [] t154371 = true := by
  dsimp only [t154371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185912_ok]
  decide +kernel
def t154370 : CertTree := (.advance 7 10 t185911)
theorem t154370_ok : checkTreeNode 11 72 12 [1,0,6,2,11,10,0,5,4,3] [] [] t154370 = true := by
  dsimp only [t154370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185911_ok]
  decide +kernel
def t154369 : CertTree := (.conflictDup 0 2 7 10)
theorem t154369_ok : checkTreeNode 11 72 12 [1,11,6,2,0,10,0,5,4,3] [] [] t154369 = true := by
  decide +kernel
def t154368 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t154368_ok : checkTreeNode 11 72 12 [1,0,6,2,0,10,0,5,4,3] [11] [] t154368 = true := by
  decide +kernel
def t154367 : CertTree := (.branch false t185908 [(2,t185909),(4,t185910)])
theorem t154367_ok : checkTreeNode 11 72 12 [1,8,0,2,0,6,5,10,4,3] [] [] t154367 = true := by
  dsimp only [t154367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185908_ok,t185909_ok,t185910_ok]
  decide +kernel
def t154366 : CertTree := (.advance 3 5 t185907)
theorem t154366_ok : checkTreeNode 11 72 12 [1,8,0,2,10,6,5,0,4,3] [] [] t154366 = true := by
  dsimp only [t154366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185907_ok]
  decide +kernel
def t154365 : CertTree := (.advance 2 4 t185906)
theorem t154365_ok : checkTreeNode 11 72 12 [1,8,10,2,0,6,5,0,4,3] [] [] t154365 = true := by
  dsimp only [t154365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185906_ok]
  decide +kernel
def t154364 : CertTree := (.branch false t185903 [(2,t185904),(5,t185905)])
theorem t154364_ok : checkTreeNode 11 72 12 [1,10,0,2,6,0,5,9,4,3] [] [] t154364 = true := by
  dsimp only [t154364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185903_ok,t185904_ok,t185905_ok]
  decide +kernel
def t154363 : CertTree := (.conflictDup 2 5 7 10)
theorem t154363_ok : checkTreeNode 11 72 12 [1,0,10,2,6,9,5,11,4,3] [] [] t154363 = true := by
  decide +kernel
def t154362 : CertTree := (.conflictDup 0 3 3 7)
theorem t154362_ok : checkTreeNode 11 72 12 [1,11,10,2,6,9,5,0,4,3] [] [] t154362 = true := by
  decide +kernel
def t154361 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t154361_ok : checkTreeNode 11 72 12 [1,0,10,2,6,9,5,0,4,3] [11] [] t154361 = true := by
  decide +kernel
def t154360 : CertTree := (.branch false t185900 [(2,t185901),(7,t185902)])
theorem t154360_ok : checkTreeNode 11 72 12 [1,10,0,2,6,9,5,0,4,3] [] [] t154360 = true := by
  dsimp only [t154360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185900_ok,t185901_ok,t185902_ok]
  decide +kernel
def t154359 : CertTree := (.branch false t185897 [(1,t185898),(7,t185899)])
theorem t154359_ok : checkTreeNode 11 72 12 [1,0,9,2,6,10,5,0,4,3] [] [] t154359 = true := by
  dsimp only [t154359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185897_ok,t185898_ok,t185899_ok]
  decide +kernel
def t154358 : CertTree := (.branch false t185894 [(2,t185895),(5,t185896)])
theorem t154358_ok : checkTreeNode 11 72 12 [1,9,0,2,6,0,5,11,4,3] [] [] t154358 = true := by
  dsimp only [t154358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185894_ok,t185895_ok,t185896_ok]
  decide +kernel
def t154357 : CertTree := (.branch false t185891 [(2,t185892),(7,t185893)])
theorem t154357_ok : checkTreeNode 11 72 12 [1,9,0,2,6,11,5,0,4,3] [] [] t154357 = true := by
  dsimp only [t154357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185891_ok,t185892_ok,t185893_ok]
  decide +kernel
def t154356 : CertTree := (.branch false t185888 [(5,t185889),(7,t185890)])
theorem t154356_ok : checkTreeNode 11 72 12 [1,9,11,2,6,0,5,0,4,3] [] [] t154356 = true := by
  dsimp only [t154356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185888_ok,t185889_ok,t185890_ok]
  decide +kernel
def t154355 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t154355_ok : checkTreeNode 11 72 12 [1,9,0,2,6,0,5,0,4,3] [11] [] t154355 = true := by
  decide +kernel
def t154354 : CertTree := (.conflictDup 3 5 7 9)
theorem t154354_ok : checkTreeNode 11 72 12 [1,0,6,2,11,10,5,9,4,3] [] [] t154354 = true := by
  decide +kernel
def t154353 : CertTree := (.conflictDup 0 3 6 9)
theorem t154353_ok : checkTreeNode 11 72 12 [1,11,6,2,0,10,5,9,4,3] [] [] t154353 = true := by
  decide +kernel
def t154352 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t154352_ok : checkTreeNode 11 72 12 [1,0,6,2,0,10,5,9,4,3] [11] [] t154352 = true := by
  decide +kernel
def t154351 : CertTree := (.conflictDup 2 5 7 10)
theorem t154351_ok : checkTreeNode 11 72 12 [1,0,6,2,10,9,5,11,4,3] [] [] t154351 = true := by
  decide +kernel
def t154350 : CertTree := (.conflictDup 1 4 4 6)
theorem t154350_ok : checkTreeNode 11 72 12 [1,11,6,2,10,9,5,0,4,3] [] [] t154350 = true := by
  decide +kernel
def t154349 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t154349_ok : checkTreeNode 11 72 12 [1,0,6,2,10,9,5,0,4,3] [11] [] t154349 = true := by
  decide +kernel
def t154348 : CertTree := (.branch false t185885 [(4,t185886),(7,t185887)])
theorem t154348_ok : checkTreeNode 11 72 12 [1,10,6,2,0,9,5,0,4,3] [] [] t154348 = true := by
  dsimp only [t154348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185885_ok,t185886_ok,t185887_ok]
  decide +kernel
def t154347 : CertTree := (.branch false t185882 [(1,t185883),(7,t185884)])
theorem t154347_ok : checkTreeNode 11 72 12 [1,0,6,2,9,10,5,0,4,3] [] [] t154347 = true := by
  dsimp only [t154347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185882_ok,t185883_ok,t185884_ok]
  decide +kernel
def t154346 : CertTree := (.conflictDup 0 4 7 10)
theorem t154346_ok : checkTreeNode 11 72 12 [1,9,6,2,0,0,5,11,4,3] [] [] t154346 = true := by
  decide +kernel
def t154345 : CertTree := (.conflictDup 0 3 5 7)
theorem t154345_ok : checkTreeNode 11 72 12 [1,9,6,2,0,11,5,0,4,3] [] [] t154345 = true := by
  decide +kernel
def t154344 : CertTree := (.branch false t185879 [(5,t185880),(7,t185881)])
theorem t154344_ok : checkTreeNode 11 72 12 [1,9,6,2,11,0,5,0,4,3] [] [] t154344 = true := by
  dsimp only [t154344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185879_ok,t185880_ok,t185881_ok]
  decide +kernel
def t154343 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t154343_ok : checkTreeNode 11 72 12 [1,9,6,2,0,0,5,0,4,3] [11] [] t154343 = true := by
  decide +kernel
def t116712 : CertTree := (.branch false t154400 [(2,t154401),(5,t154402)])
theorem t116712_ok : checkTreeNode 11 72 11 [1,3,0,5,2,0,10,9,8,6] [] [] t116712 = true := by
  dsimp only [t116712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154400_ok,t154401_ok,t154402_ok]
  decide +kernel
def t116711 : CertTree := (.conflictDup 3 6 7 9)
theorem t116711_ok : checkTreeNode 11 72 11 [1,3,0,5,2,10,0,9,8,6] [] [] t116711 = true := by
  decide +kernel
def t116710 : CertTree := (.conflictDup 0 3 8 10)
theorem t116710_ok : checkTreeNode 11 72 11 [1,3,10,5,2,0,0,9,8,6] [] [] t116710 = true := by
  decide +kernel
def t116709 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t116709_ok : checkTreeNode 11 72 11 [1,3,0,5,2,0,0,9,8,6] [10] [] t116709 = true := by
  decide +kernel
def t116708 : CertTree := (.branch false t154397 [(2,t154398),(5,t154399)])
theorem t116708_ok : checkTreeNode 11 72 11 [1,3,0,5,2,0,9,10,8,6] [] [] t116708 = true := by
  dsimp only [t116708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154397_ok,t154398_ok,t154399_ok]
  decide +kernel
def t116707 : CertTree := (.branch false t154394 [(2,t154395),(7,t154396)])
theorem t116707_ok : checkTreeNode 11 72 11 [1,3,0,5,2,10,9,0,8,6] [] [] t116707 = true := by
  dsimp only [t116707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154394_ok,t154395_ok,t154396_ok]
  decide +kernel
def t116706 : CertTree := (.conflictDup 0 3 8 10)
theorem t116706_ok : checkTreeNode 11 72 11 [1,3,10,5,2,0,9,0,8,6] [] [] t116706 = true := by
  decide +kernel
def t116705 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t116705_ok : checkTreeNode 11 72 11 [1,3,0,5,2,0,9,0,8,6] [10] [] t116705 = true := by
  decide +kernel
def t116704 : CertTree := (.advance 4 6 t154393)
theorem t116704_ok : checkTreeNode 11 72 11 [1,3,0,5,2,9,0,10,8,6] [] [] t116704 = true := by
  dsimp only [t116704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154393_ok]
  decide +kernel
def t116703 : CertTree := (.dual 10000 [(1111,p 0x2a420e2c518828c2),(5556,p 0x4210)] [])
theorem t116703_ok : checkTreeNode 11 72 11 [1,3,0,5,2,9,10,0,8,6] [] [] t116703 = true := by
  decide +kernel
def t116702 : CertTree := (.conflictDup 0 3 8 10)
theorem t116702_ok : checkTreeNode 11 72 11 [1,3,10,5,2,9,0,0,8,6] [] [] t116702 = true := by
  decide +kernel
def t116701 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t116701_ok : checkTreeNode 11 72 11 [1,3,0,5,2,9,0,0,8,6] [10] [] t116701 = true := by
  decide +kernel
def t116700 : CertTree := (.branch false t154390 [(2,t154391),(5,t154392)])
theorem t116700_ok : checkTreeNode 11 72 11 [1,3,0,5,2,0,10,8,9,6] [] [] t116700 = true := by
  dsimp only [t116700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154390_ok,t154391_ok,t154392_ok]
  decide +kernel
def t116699 : CertTree := (.conflictDup 3 6 7 9)
theorem t116699_ok : checkTreeNode 11 72 11 [1,3,0,5,2,10,0,8,9,6] [] [] t116699 = true := by
  decide +kernel
def t116698 : CertTree := (.conflictDup 2 4 8 10)
theorem t116698_ok : checkTreeNode 11 72 11 [1,3,10,5,2,0,0,8,9,6] [] [] t116698 = true := by
  decide +kernel
def t116697 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t116697_ok : checkTreeNode 11 72 11 [1,3,0,5,2,0,0,8,9,6] [10] [] t116697 = true := by
  decide +kernel
def t116696 : CertTree := (.branch false t154387 [(2,t154388),(5,t154389)])
theorem t116696_ok : checkTreeNode 11 72 11 [1,3,0,5,2,0,8,10,9,6] [] [] t116696 = true := by
  dsimp only [t116696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154387_ok,t154388_ok,t154389_ok]
  decide +kernel
def t116695 : CertTree := (.dual 10 [(1,p 0xa928388418420a34518828c2)] [])
theorem t116695_ok : checkTreeNode 11 72 11 [1,3,0,5,2,10,8,0,9,6] [] [] t116695 = true := by
  decide +kernel
def t116694 : CertTree := (.conflictDup 2 4 8 10)
theorem t116694_ok : checkTreeNode 11 72 11 [1,3,10,5,2,0,8,0,9,6] [] [] t116694 = true := by
  decide +kernel
def t116693 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t116693_ok : checkTreeNode 11 72 11 [1,3,0,5,2,0,8,0,9,6] [10] [] t116693 = true := by
  decide +kernel
def t116692 : CertTree := (.branch false t154384 [(2,t154385),(5,t154386)])
theorem t116692_ok : checkTreeNode 11 72 11 [1,3,0,5,2,0,10,9,6,8] [] [] t116692 = true := by
  dsimp only [t116692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154384_ok,t154385_ok,t154386_ok]
  decide +kernel
def t116691 : CertTree := (.dual 12 [(1,p 0xa92730939441c834618830c2)] [])
theorem t116691_ok : checkTreeNode 11 72 11 [1,3,0,5,2,10,0,9,6,8] [] [] t116691 = true := by
  decide +kernel
def t116690 : CertTree := (.conflictDup 0 3 8 10)
theorem t116690_ok : checkTreeNode 11 72 11 [1,3,10,5,2,0,0,9,6,8] [] [] t116690 = true := by
  decide +kernel
def t116689 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t116689_ok : checkTreeNode 11 72 11 [1,3,0,5,2,0,0,9,6,8] [10] [] t116689 = true := by
  decide +kernel
def t116688 : CertTree := (.branch false t154380 [(1,t154381),(4,t154382),(6,t154383)])
theorem t116688_ok : checkTreeNode 11 72 11 [1,0,8,2,0,6,0,5,4,3] [] [] t116688 = true := by
  dsimp only [t116688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154380_ok,t154381_ok,t154382_ok,t154383_ok]
  decide +kernel
def t116687 : CertTree := (.branch false t154376 [(1,t154377),(2,t154378),(5,t154379)])
theorem t116687_ok : checkTreeNode 11 72 11 [1,0,0,2,6,0,10,5,4,3] [] [] t116687 = true := by
  dsimp only [t116687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154376_ok,t154377_ok,t154378_ok,t154379_ok]
  decide +kernel
def t116686 : CertTree := (.dual 2 [(1,p 0x839c48a1082)] [])
theorem t116686_ok : checkTreeNode 11 72 11 [1,0,0,2,6,10,0,5,4,3] [] [] t116686 = true := by
  decide +kernel
def t116685 : CertTree := (.conflictDup 2 4 7 10)
theorem t116685_ok : checkTreeNode 11 72 11 [1,0,10,2,6,0,0,5,4,3] [] [] t116685 = true := by
  decide +kernel
def t116684 : CertTree := (.dual 4 [(1,p 0x1134631420c6),(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t116684_ok : checkTreeNode 11 72 11 [1,10,0,2,6,0,0,5,4,3] [] [] t116684 = true := by
  decide +kernel
def t116683 : CertTree := (.dual 10004 [(78,p 0x2aa92628931069a2882),(310,p 0x2a98e62863105922082),(620,p 0x2a98c62863105922082),(310,p 0x2a88c62863105922082),(232,p 0x1e68c628631048a1082),(698,p 0x18c60a1082)] [])
theorem t116683_ok : checkTreeNode 11 72 11 [1,0,0,2,6,0,0,5,4,3] [10] [] t116683 = true := by
  decide +kernel
def t116682 : CertTree := (.branch false t154372 [(1,t154373),(4,t154374),(5,t154375)])
theorem t116682_ok : checkTreeNode 11 72 11 [1,0,6,2,0,0,10,5,4,3] [] [] t116682 = true := by
  dsimp only [t116682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154372_ok,t154373_ok,t154374_ok,t154375_ok]
  decide +kernel
def t116681 : CertTree := (.branch false t154368 [(1,t154369),(4,t154370),(6,t154371)])
theorem t116681_ok : checkTreeNode 11 72 11 [1,0,6,2,0,10,0,5,4,3] [] [] t116681 = true := by
  dsimp only [t116681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154368_ok,t154369_ok,t154370_ok,t154371_ok]
  decide +kernel
def t116680 : CertTree := (.conflictDup 3 5 7 10)
theorem t116680_ok : checkTreeNode 11 72 11 [1,0,6,2,10,0,0,5,4,3] [] [] t116680 = true := by
  decide +kernel
def t116679 : CertTree := (.dual 10002 [(417,p 0x5533462903146),(625,p 0x5513452902946),(833,p 0x4cd3452902946),(417,p 0x89a314a),(833,p 0x1a294a),(1250,p 0x318c)] [])
theorem t116679_ok : checkTreeNode 11 72 11 [1,10,6,2,0,0,0,5,4,3] [] [] t116679 = true := by
  decide +kernel
def t116678 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t116678_ok : checkTreeNode 11 72 11 [1,0,6,2,0,0,0,5,4,3] [10] [] t116678 = true := by
  decide +kernel
def t116677 : CertTree := (.advance 5 7 t154367)
theorem t116677_ok : checkTreeNode 11 72 11 [1,8,0,2,0,6,5,10,4,3] [] [] t116677 = true := by
  dsimp only [t116677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154367_ok]
  decide +kernel
def t116676 : CertTree := (.advance 5 7 t154366)
theorem t116676_ok : checkTreeNode 11 72 11 [1,8,0,2,10,6,5,0,4,3] [] [] t116676 = true := by
  dsimp only [t116676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154366_ok]
  decide +kernel
def t116675 : CertTree := (.advance 5 7 t154365)
theorem t116675_ok : checkTreeNode 11 72 11 [1,8,10,2,0,6,5,0,4,3] [] [] t116675 = true := by
  dsimp only [t116675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154365_ok]
  decide +kernel
def t116674 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t116674_ok : checkTreeNode 11 72 11 [1,8,0,2,0,6,5,0,4,3] [10] [] t116674 = true := by
  decide +kernel
def t116673 : CertTree := (.conflictDup 4 6 7 10)
theorem t116673_ok : checkTreeNode 11 72 11 [1,0,0,2,6,10,5,9,4,3] [] [] t116673 = true := by
  decide +kernel
def t116672 : CertTree := (.conflictDup 2 5 6 9)
theorem t116672_ok : checkTreeNode 11 72 11 [1,0,10,2,6,0,5,9,4,3] [] [] t116672 = true := by
  decide +kernel
def t116671 : CertTree := (.advance 0 2 t154364)
theorem t116671_ok : checkTreeNode 11 72 11 [1,10,0,2,6,0,5,9,4,3] [] [] t116671 = true := by
  dsimp only [t116671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154364_ok]
  decide +kernel
def t116670 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t116670_ok : checkTreeNode 11 72 11 [1,0,0,2,6,0,5,9,4,3] [10] [] t116670 = true := by
  decide +kernel
def t116669 : CertTree := (.conflictDup 3 6 7 10)
theorem t116669_ok : checkTreeNode 11 72 11 [1,0,0,2,6,9,5,10,4,3] [] [] t116669 = true := by
  decide +kernel
def t116668 : CertTree := (.branch false t154361 [(1,t154362),(7,t154363)])
theorem t116668_ok : checkTreeNode 11 72 11 [1,0,10,2,6,9,5,0,4,3] [] [] t116668 = true := by
  dsimp only [t116668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154361_ok,t154362_ok,t154363_ok]
  decide +kernel
def t116667 : CertTree := (.advance 0 2 t154360)
theorem t116667_ok : checkTreeNode 11 72 11 [1,10,0,2,6,9,5,0,4,3] [] [] t116667 = true := by
  dsimp only [t116667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154360_ok]
  decide +kernel
def t116666 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t116666_ok : checkTreeNode 11 72 11 [1,0,0,2,6,9,5,0,4,3] [10] [] t116666 = true := by
  decide +kernel
def t116665 : CertTree := (.conflictDup 2 5 7 10)
theorem t116665_ok : checkTreeNode 11 72 11 [1,0,9,2,6,0,5,10,4,3] [] [] t116665 = true := by
  decide +kernel
def t116664 : CertTree := (.advance 2 4 t154359)
theorem t116664_ok : checkTreeNode 11 72 11 [1,0,9,2,6,10,5,0,4,3] [] [] t116664 = true := by
  dsimp only [t116664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154359_ok]
  decide +kernel
def t116663 : CertTree := (.conflictDup 0 2 2 4)
theorem t116663_ok : checkTreeNode 11 72 11 [1,10,9,2,6,0,5,0,4,3] [] [] t116663 = true := by
  decide +kernel
def t116662 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t116662_ok : checkTreeNode 11 72 11 [1,0,9,2,6,0,5,0,4,3] [10] [] t116662 = true := by
  decide +kernel
def t116661 : CertTree := (.branch false t154355 [(2,t154356),(5,t154357),(7,t154358)])
theorem t116661_ok : checkTreeNode 11 72 11 [1,9,0,2,6,0,5,0,4,3] [] [] t116661 = true := by
  dsimp only [t116661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154355_ok,t154356_ok,t154357_ok,t154358_ok]
  decide +kernel
def t116660 : CertTree := (.branch false t154352 [(1,t154353),(4,t154354)])
theorem t116660_ok : checkTreeNode 11 72 11 [1,0,6,2,0,10,5,9,4,3] [] [] t116660 = true := by
  dsimp only [t116660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154352_ok,t154353_ok,t154354_ok]
  decide +kernel
def t116659 : CertTree := (.conflictDup 2 5 6 9)
theorem t116659_ok : checkTreeNode 11 72 11 [1,0,6,2,10,0,5,9,4,3] [] [] t116659 = true := by
  decide +kernel
def t116658 : CertTree := (.conflictDup 1 3 7 10)
theorem t116658_ok : checkTreeNode 11 72 11 [1,10,6,2,0,0,5,9,4,3] [] [] t116658 = true := by
  decide +kernel
def t116657 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t116657_ok : checkTreeNode 11 72 11 [1,0,6,2,0,0,5,9,4,3] [10] [] t116657 = true := by
  decide +kernel
def t116656 : CertTree := (.conflictDup 5 7 7 9)
theorem t116656_ok : checkTreeNode 11 72 11 [1,0,6,2,0,9,5,10,4,3] [] [] t116656 = true := by
  decide +kernel
def t116655 : CertTree := (.branch false t154349 [(1,t154350),(7,t154351)])
theorem t116655_ok : checkTreeNode 11 72 11 [1,0,6,2,10,9,5,0,4,3] [] [] t116655 = true := by
  dsimp only [t116655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154349_ok,t154350_ok,t154351_ok]
  decide +kernel
def t116654 : CertTree := (.advance 0 2 t154348)
theorem t116654_ok : checkTreeNode 11 72 11 [1,10,6,2,0,9,5,0,4,3] [] [] t116654 = true := by
  dsimp only [t116654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154348_ok]
  decide +kernel
def t116653 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t116653_ok : checkTreeNode 11 72 11 [1,0,6,2,0,9,5,0,4,3] [10] [] t116653 = true := by
  decide +kernel
def t116652 : CertTree := (.conflictDup 2 5 7 10)
theorem t116652_ok : checkTreeNode 11 72 11 [1,0,6,2,9,0,5,10,4,3] [] [] t116652 = true := by
  decide +kernel
def t116651 : CertTree := (.advance 3 5 t154347)
theorem t116651_ok : checkTreeNode 11 72 11 [1,0,6,2,9,10,5,0,4,3] [] [] t116651 = true := by
  dsimp only [t116651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154347_ok]
  decide +kernel
def t116650 : CertTree := (.conflictDup 0 2 3 5)
theorem t116650_ok : checkTreeNode 11 72 11 [1,10,6,2,9,0,5,0,4,3] [] [] t116650 = true := by
  decide +kernel
def t116649 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t116649_ok : checkTreeNode 11 72 11 [1,0,6,2,9,0,5,0,4,3] [10] [] t116649 = true := by
  decide +kernel
def t116648 : CertTree := (.branch false t154343 [(4,t154344),(5,t154345),(7,t154346)])
theorem t116648_ok : checkTreeNode 11 72 11 [1,9,6,2,0,0,5,0,4,3] [] [] t116648 = true := by
  dsimp only [t116648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154343_ok,t154344_ok,t154345_ok,t154346_ok]
  decide +kernel
def t78173 : CertTree := (.branch false t116709 [(2,t116710),(5,t116711),(6,t116712)])
theorem t78173_ok : checkTreeNode 11 72 10 [1,3,0,5,2,0,0,9,8,6] [] [] t78173 = true := by
  dsimp only [t78173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116709_ok,t116710_ok,t116711_ok,t116712_ok]
  decide +kernel
def t78172 : CertTree := (.branch false t116705 [(2,t116706),(5,t116707),(7,t116708)])
theorem t78172_ok : checkTreeNode 11 72 10 [1,3,0,5,2,0,9,0,8,6] [] [] t78172 = true := by
  dsimp only [t78172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116705_ok,t116706_ok,t116707_ok,t116708_ok]
  decide +kernel
def t78171 : CertTree := (.branch false t116701 [(2,t116702),(6,t116703),(7,t116704)])
theorem t78171_ok : checkTreeNode 11 72 10 [1,3,0,5,2,9,0,0,8,6] [] [] t78171 = true := by
  dsimp only [t78171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116701_ok,t116702_ok,t116703_ok,t116704_ok]
  decide +kernel
def t78170 : CertTree := (.conflictDup 2 4 8 10)
theorem t78170_ok : checkTreeNode 11 72 10 [1,3,9,5,2,0,0,0,8,6] [] [] t78170 = true := by
  decide +kernel
def t78169 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t78169_ok : checkTreeNode 11 72 10 [1,3,0,5,2,0,0,0,8,6] [9] [] t78169 = true := by
  decide +kernel
def t78168 : CertTree := (.branch false t116697 [(2,t116698),(5,t116699),(6,t116700)])
theorem t78168_ok : checkTreeNode 11 72 10 [1,3,0,5,2,0,0,8,9,6] [] [] t78168 = true := by
  dsimp only [t78168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116697_ok,t116698_ok,t116699_ok,t116700_ok]
  decide +kernel
def t78167 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314418834518828c2)] [])
theorem t78167_ok : checkTreeNode 11 72 10 [1,3,0,5,2,0,9,8,0,6] [] [] t78167 = true := by
  decide +kernel
def t78166 : CertTree := (.dual 9997 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t78166_ok : checkTreeNode 11 72 10 [1,3,0,5,2,9,0,8,0,6] [] [] t78166 = true := by
  decide +kernel
def t78165 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t78165_ok : checkTreeNode 11 72 10 [1,3,9,5,2,0,0,8,0,6] [] [] t78165 = true := by
  decide +kernel
def t78164 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t78164_ok : checkTreeNode 11 72 10 [1,3,0,5,2,0,0,8,0,6] [9] [] t78164 = true := by
  decide +kernel
def t78163 : CertTree := (.branch false t116693 [(2,t116694),(5,t116695),(7,t116696)])
theorem t78163_ok : checkTreeNode 11 72 10 [1,3,0,5,2,0,8,0,9,6] [] [] t78163 = true := by
  dsimp only [t78163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116693_ok,t116694_ok,t116695_ok,t116696_ok]
  decide +kernel
def t78162 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t78162_ok : checkTreeNode 11 72 10 [1,3,0,5,2,0,8,9,0,6] [] [] t78162 = true := by
  decide +kernel
def t78161 : CertTree := (.dual 10 [(1,p 0x5552907108308414420834518828c2),(1,p 0x264210)] [])
theorem t78161_ok : checkTreeNode 11 72 10 [1,3,0,5,2,9,8,0,0,6] [] [] t78161 = true := by
  decide +kernel
def t78160 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t78160_ok : checkTreeNode 11 72 10 [1,3,9,5,2,0,8,0,0,6] [] [] t78160 = true := by
  decide +kernel
def t78159 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t78159_ok : checkTreeNode 11 72 10 [1,3,0,5,2,0,8,0,0,6] [9] [] t78159 = true := by
  decide +kernel
def t78158 : CertTree := (.branch false t116689 [(2,t116690),(5,t116691),(6,t116692)])
theorem t78158_ok : checkTreeNode 11 72 10 [1,3,0,5,2,0,0,9,6,8] [] [] t78158 = true := by
  dsimp only [t78158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116689_ok,t116690_ok,t116691_ok,t116692_ok]
  decide +kernel
def t78157 : CertTree := (.dual 9 [(1,p 0x2a4a0e44831439882c518828c2),(1,p 0x8420318c)] [])
theorem t78157_ok : checkTreeNode 11 72 10 [1,3,0,5,2,0,9,0,6,8] [] [] t78157 = true := by
  decide +kernel
def t78156 : CertTree := (.dual 10 [(1,p 0x2a990730839439c834518828c2),(2,p 0x2239ce)] [])
theorem t78156_ok : checkTreeNode 11 72 10 [1,3,0,5,2,9,0,0,6,8] [] [] t78156 = true := by
  decide +kernel
def t78155 : CertTree := (.conflictDup 2 4 8 10)
theorem t78155_ok : checkTreeNode 11 72 10 [1,3,9,5,2,0,0,0,6,8] [] [] t78155 = true := by
  decide +kernel
def t78154 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t78154_ok : checkTreeNode 11 72 10 [1,3,0,5,2,0,0,0,6,8] [9] [] t78154 = true := by
  decide +kernel
def t78153 : CertTree := (.advance 2 4 t116688)
theorem t78153_ok : checkTreeNode 11 72 10 [1,0,8,2,0,6,0,5,4,3] [] [] t78153 = true := by
  dsimp only [t78153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116688_ok]
  decide +kernel
def t78152 : CertTree := (.branch false t116683 [(1,t116684),(2,t116685),(5,t116686),(6,t116687)])
theorem t78152_ok : checkTreeNode 11 72 10 [1,0,0,2,6,0,0,5,4,3] [] [] t78152 = true := by
  dsimp only [t78152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116683_ok,t116684_ok,t116685_ok,t116686_ok,t116687_ok]
  decide +kernel
def t78151 : CertTree := (.branch false t116678 [(1,t116679),(4,t116680),(5,t116681),(6,t116682)])
theorem t78151_ok : checkTreeNode 11 72 10 [1,0,6,2,0,0,0,5,4,3] [] [] t78151 = true := by
  dsimp only [t78151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116678_ok,t116679_ok,t116680_ok,t116681_ok,t116682_ok]
  decide +kernel
def t78150 : CertTree := (.conflictDup 3 6 7 10)
theorem t78150_ok : checkTreeNode 11 72 10 [1,0,0,2,8,6,5,9,4,3] [] [] t78150 = true := by
  decide +kernel
def t78149 : CertTree := (.conflictDup 2 4 5 7)
theorem t78149_ok : checkTreeNode 11 72 10 [1,0,9,2,8,6,5,0,4,3] [] [] t78149 = true := by
  decide +kernel
def t78148 : CertTree := (.conflictDup 0 2 3 5)
theorem t78148_ok : checkTreeNode 11 72 10 [1,9,0,2,8,6,5,0,4,3] [] [] t78148 = true := by
  decide +kernel
def t78147 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t78147_ok : checkTreeNode 11 72 10 [1,0,0,2,8,6,5,0,4,3] [9] [] t78147 = true := by
  decide +kernel
def t78146 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t78146_ok : checkTreeNode 11 72 10 [1,0,8,2,0,6,5,9,4,3] [] [] t78146 = true := by
  decide +kernel
def t78145 : CertTree := (.conflictDup 3 5 5 7)
theorem t78145_ok : checkTreeNode 11 72 10 [1,0,8,2,9,6,5,0,4,3] [] [] t78145 = true := by
  decide +kernel
def t78144 : CertTree := (.conflictDup 0 2 2 4)
theorem t78144_ok : checkTreeNode 11 72 10 [1,9,8,2,0,6,5,0,4,3] [] [] t78144 = true := by
  decide +kernel
def t78143 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t78143_ok : checkTreeNode 11 72 10 [1,0,8,2,0,6,5,0,4,3] [9] [] t78143 = true := by
  decide +kernel
def t78142 : CertTree := (.branch false t116674 [(2,t116675),(4,t116676),(7,t116677)])
theorem t78142_ok : checkTreeNode 11 72 10 [1,8,0,2,0,6,5,0,4,3] [] [] t78142 = true := by
  dsimp only [t78142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116674_ok,t116675_ok,t116676_ok,t116677_ok]
  decide +kernel
def t78141 : CertTree := (.branch false t116670 [(1,t116671),(2,t116672),(5,t116673)])
theorem t78141_ok : checkTreeNode 11 72 10 [1,0,0,2,6,0,5,9,4,3] [] [] t78141 = true := by
  dsimp only [t78141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116670_ok,t116671_ok,t116672_ok,t116673_ok]
  decide +kernel
def t78140 : CertTree := (.branch false t116666 [(1,t116667),(2,t116668),(7,t116669)])
theorem t78140_ok : checkTreeNode 11 72 10 [1,0,0,2,6,9,5,0,4,3] [] [] t78140 = true := by
  dsimp only [t78140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116666_ok,t116667_ok,t116668_ok,t116669_ok]
  decide +kernel
def t78139 : CertTree := (.branch false t116662 [(1,t116663),(5,t116664),(7,t116665)])
theorem t78139_ok : checkTreeNode 11 72 10 [1,0,9,2,6,0,5,0,4,3] [] [] t78139 = true := by
  dsimp only [t78139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116662_ok,t116663_ok,t116664_ok,t116665_ok]
  decide +kernel
def t78138 : CertTree := (.advance 0 2 t116661)
theorem t78138_ok : checkTreeNode 11 72 10 [1,9,0,2,6,0,5,0,4,3] [] [] t78138 = true := by
  dsimp only [t78138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116661_ok]
  decide +kernel
def t78137 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t78137_ok : checkTreeNode 11 72 10 [1,0,0,2,6,0,5,0,4,3] [9] [] t78137 = true := by
  decide +kernel
def t78136 : CertTree := (.branch false t116657 [(1,t116658),(4,t116659),(5,t116660)])
theorem t78136_ok : checkTreeNode 11 72 10 [1,0,6,2,0,0,5,9,4,3] [] [] t78136 = true := by
  dsimp only [t78136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116657_ok,t116658_ok,t116659_ok,t116660_ok]
  decide +kernel
def t78135 : CertTree := (.branch false t116653 [(1,t116654),(4,t116655),(7,t116656)])
theorem t78135_ok : checkTreeNode 11 72 10 [1,0,6,2,0,9,5,0,4,3] [] [] t78135 = true := by
  dsimp only [t78135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116653_ok,t116654_ok,t116655_ok,t116656_ok]
  decide +kernel
def t78134 : CertTree := (.branch false t116649 [(1,t116650),(5,t116651),(7,t116652)])
theorem t78134_ok : checkTreeNode 11 72 10 [1,0,6,2,9,0,5,0,4,3] [] [] t78134 = true := by
  dsimp only [t78134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116649_ok,t116650_ok,t116651_ok,t116652_ok]
  decide +kernel
def t78133 : CertTree := (.advance 0 2 t116648)
theorem t78133_ok : checkTreeNode 11 72 10 [1,9,6,2,0,0,5,0,4,3] [] [] t78133 = true := by
  dsimp only [t78133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116648_ok]
  decide +kernel
def t78132 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t78132_ok : checkTreeNode 11 72 10 [1,0,6,2,0,0,5,0,4,3] [9] [] t78132 = true := by
  decide +kernel
def t44813 : CertTree := (.branch false t78169 [(2,t78170),(5,t78171),(6,t78172),(7,t78173)])
theorem t44813_ok : checkTreeNode 11 72 9 [1,3,0,5,2,0,0,0,8,6] [] [] t44813 = true := by
  dsimp only [t44813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78169_ok,t78170_ok,t78171_ok,t78172_ok,t78173_ok]
  decide +kernel
def t44812 : CertTree := (.branch false t78164 [(2,t78165),(5,t78166),(6,t78167),(8,t78168)])
theorem t44812_ok : checkTreeNode 11 72 9 [1,3,0,5,2,0,0,8,0,6] [] [] t44812 = true := by
  dsimp only [t44812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78164_ok,t78165_ok,t78166_ok,t78167_ok,t78168_ok]
  decide +kernel
def t44811 : CertTree := (.branch false t78159 [(2,t78160),(5,t78161),(7,t78162),(8,t78163)])
theorem t44811_ok : checkTreeNode 11 72 9 [1,3,0,5,2,0,8,0,0,6] [] [] t44811 = true := by
  dsimp only [t44811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78159_ok,t78160_ok,t78161_ok,t78162_ok,t78163_ok]
  decide +kernel
def t44810 : CertTree := (.dual 9997 [(833,p 0xaaaa90730839441c834618830c2),(1667,p 0xaa239ce),(833,p 0x264210)] [])
theorem t44810_ok : checkTreeNode 11 72 9 [1,3,0,5,2,8,0,0,0,6] [] [] t44810 = true := by
  decide +kernel
def t44809 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t44809_ok : checkTreeNode 11 72 9 [1,3,8,5,2,0,0,0,0,6] [] [] t44809 = true := by
  decide +kernel
def t44808 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t44808_ok : checkTreeNode 11 72 9 [1,3,0,5,2,0,0,0,0,6] [8] [] t44808 = true := by
  decide +kernel
def t44807 : CertTree := (.branch false t78154 [(2,t78155),(5,t78156),(6,t78157),(7,t78158)])
theorem t44807_ok : checkTreeNode 11 72 9 [1,3,0,5,2,0,0,0,6,8] [] [] t44807 = true := by
  dsimp only [t44807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78154_ok,t78155_ok,t78156_ok,t78157_ok,t78158_ok]
  decide +kernel
def t44806 : CertTree := (.dual 9999 [(333,p 0x15294914a4154c9314418834618830c2),(667,p 0x15294914a41344831439882c518828c2),(667,p 0xa52839ce)] [])
theorem t44806_ok : checkTreeNode 11 72 9 [1,3,0,5,2,0,0,8,6,0] [] [] t44806 = true := by
  decide +kernel
def t44805 : CertTree := (.dual 10002 [(370,p 0x1529492a520e4c8314418834618830c2),(618,p 0x1529492a520e44731439882c518828c2),(61,p 0x54a5244a103463143188),(247,p 0xa94a489420318c),(432,p 0xa94a488420318c),(309,p 0x54a5244210),(617,p 0xa5284210),(679,p 0x5294)] [])
theorem t44805_ok : checkTreeNode 11 72 9 [1,3,0,5,2,0,8,0,6,0] [] [] t44805 = true := by
  decide +kernel
def t44804 : CertTree := (.dual 10002 [(370,p 0x1529492aa92730839441c834618830c2),(618,p 0x1529492aa90730739439c82c518828c2),(308,p 0x1529492639ce),(679,p 0x1529492239ce),(62,p 0x54a5244210),(617,p 0xa5284210),(679,p 0x5294)] [])
theorem t44804_ok : checkTreeNode 11 72 9 [1,3,0,5,2,8,0,0,6,0] [] [] t44804 = true := by
  decide +kernel
def t44803 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t44803_ok : checkTreeNode 11 72 9 [1,3,8,5,2,0,0,0,6,0] [] [] t44803 = true := by
  decide +kernel
def t44802 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t44802_ok : checkTreeNode 11 72 9 [1,3,0,5,2,0,0,0,6,0] [8] [] t44802 = true := by
  decide +kernel
def t44801 : CertTree := (.dual 2 [(1,p 0x2c529048a1082)] [])
theorem t44801_ok : checkTreeNode 11 72 9 [1,0,0,2,0,6,8,5,4,3] [] [] t44801 = true := by
  decide +kernel
def t44800 : CertTree := (.dual 2 [(1,p 0x839c48a1082)] [])
theorem t44800_ok : checkTreeNode 11 72 9 [1,0,0,2,8,6,0,5,4,3] [] [] t44800 = true := by
  decide +kernel
def t44799 : CertTree := (.advance 7 9 t78153)
theorem t44799_ok : checkTreeNode 11 72 9 [1,0,8,2,0,6,0,5,4,3] [] [] t44799 = true := by
  dsimp only [t44799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78153_ok]
  decide +kernel
def t44798 : CertTree := (.conflictDup 0 2 7 9)
theorem t44798_ok : checkTreeNode 11 72 9 [1,8,0,2,0,6,0,5,4,3] [] [] t44798 = true := by
  decide +kernel
def t44797 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t44797_ok : checkTreeNode 11 72 9 [1,0,0,2,0,6,0,5,4,3] [8] [] t44797 = true := by
  decide +kernel
def t44796 : CertTree := (.advance 7 9 t78152)
theorem t44796_ok : checkTreeNode 11 72 9 [1,0,0,2,6,0,0,5,4,3] [] [] t44796 = true := by
  dsimp only [t44796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78152_ok]
  decide +kernel
def t44795 : CertTree := (.advance 7 9 t78151)
theorem t44795_ok : checkTreeNode 11 72 9 [1,0,6,2,0,0,0,5,4,3] [] [] t44795 = true := by
  dsimp only [t44795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78151_ok]
  decide +kernel
def t44794 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t44794_ok : checkTreeNode 11 72 9 [1,0,0,2,0,6,5,8,4,3] [] [] t44794 = true := by
  decide +kernel
def t44793 : CertTree := (.branch false t78147 [(1,t78148),(2,t78149),(7,t78150)])
theorem t44793_ok : checkTreeNode 11 72 9 [1,0,0,2,8,6,5,0,4,3] [] [] t44793 = true := by
  dsimp only [t44793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78147_ok,t78148_ok,t78149_ok,t78150_ok]
  decide +kernel
def t44792 : CertTree := (.branch false t78143 [(1,t78144),(4,t78145),(7,t78146)])
theorem t44792_ok : checkTreeNode 11 72 9 [1,0,8,2,0,6,5,0,4,3] [] [] t44792 = true := by
  dsimp only [t44792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78143_ok,t78144_ok,t78145_ok,t78146_ok]
  decide +kernel
def t44791 : CertTree := (.advance 0 2 t78142)
theorem t44791_ok : checkTreeNode 11 72 9 [1,8,0,2,0,6,5,0,4,3] [] [] t44791 = true := by
  dsimp only [t44791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78142_ok]
  decide +kernel
def t44790 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t44790_ok : checkTreeNode 11 72 9 [1,0,0,2,0,6,5,0,4,3] [8] [] t44790 = true := by
  decide +kernel
def t44789 : CertTree := (.branch false t78137 [(1,t78138),(2,t78139),(5,t78140),(7,t78141)])
theorem t44789_ok : checkTreeNode 11 72 9 [1,0,0,2,6,0,5,0,4,3] [] [] t44789 = true := by
  dsimp only [t44789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78137_ok,t78138_ok,t78139_ok,t78140_ok,t78141_ok]
  decide +kernel
def t44788 : CertTree := (.branch false t78132 [(1,t78133),(4,t78134),(5,t78135),(7,t78136)])
theorem t44788_ok : checkTreeNode 11 72 9 [1,0,6,2,0,0,5,0,4,3] [] [] t44788 = true := by
  dsimp only [t44788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78132_ok,t78133_ok,t78134_ok,t78135_ok,t78136_ok]
  decide +kernel
def t22002 : CertTree := (.branch false t44808 [(2,t44809),(5,t44810),(6,t44811),(7,t44812),(8,t44813)])
theorem t22002_ok : checkTreeNode 11 72 8 [1,3,0,5,2,0,0,0,0,6] [] [] t22002 = true := by
  dsimp only [t22002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44808_ok,t44809_ok,t44810_ok,t44811_ok,t44812_ok,t44813_ok]
  decide +kernel
def t22001 : CertTree := (.branch false t44802 [(2,t44803),(5,t44804),(6,t44805),(7,t44806),(9,t44807)])
theorem t22001_ok : checkTreeNode 11 72 8 [1,3,0,5,2,0,0,0,6,0] [] [] t22001 = true := by
  dsimp only [t22001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44802_ok,t44803_ok,t44804_ok,t44805_ok,t44806_ok,t44807_ok]
  decide +kernel
def t22000 : CertTree := (.branch false t44797 [(1,t44798),(2,t44799),(4,t44800),(6,t44801)])
theorem t22000_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,0,5,4,3] [] [] t22000 = true := by
  dsimp only [t22000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44797_ok,t44798_ok,t44799_ok,t44800_ok,t44801_ok]
  decide +kernel
def t21999 : CertTree := (.advance 3 5 t44796)
theorem t21999_ok : checkTreeNode 11 72 8 [1,0,0,2,6,0,0,5,4,3] [] [] t21999 = true := by
  dsimp only [t21999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44796_ok]
  decide +kernel
def t21998 : CertTree := (.advance 2 4 t44795)
theorem t21998_ok : checkTreeNode 11 72 8 [1,0,6,2,0,0,0,5,4,3] [] [] t21998 = true := by
  dsimp only [t21998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44795_ok]
  decide +kernel
def t21997 : CertTree := (.branch false t44790 [(1,t44791),(2,t44792),(4,t44793),(7,t44794)])
theorem t21997_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,5,0,4,3] [] [] t21997 = true := by
  dsimp only [t21997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44790_ok,t44791_ok,t44792_ok,t44793_ok,t44794_ok]
  decide +kernel
def t21996 : CertTree := (.advance 3 5 t44789)
theorem t21996_ok : checkTreeNode 11 72 8 [1,0,0,2,6,0,5,0,4,3] [] [] t21996 = true := by
  dsimp only [t21996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44789_ok]
  decide +kernel
def t21995 : CertTree := (.advance 2 4 t44788)
theorem t21995_ok : checkTreeNode 11 72 8 [1,0,6,2,0,0,5,0,4,3] [] [] t21995 = true := by
  dsimp only [t21995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44788_ok]
  decide +kernel
def t8364 : CertTree := (.advance 3 5 t22002)
theorem t8364_ok : checkTreeNode 11 72 7 [1,3,0,5,2,0,0,0,0,6] [] [] t8364 = true := by
  dsimp only [t8364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22002_ok]
  decide +kernel
def t8363 : CertTree := (.advance 3 5 t22001)
theorem t8363_ok : checkTreeNode 11 72 7 [1,3,0,5,2,0,0,0,6,0] [] [] t8363 = true := by
  dsimp only [t8363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22001_ok]
  decide +kernel
def t8362 : CertTree := (.dual 10000 [(1111,p 0x2aa94941544831439882c518828c2),(3333,p 0x2a4a52),(2223,p 0x5294)] [])
theorem t8362_ok : checkTreeNode 11 72 7 [1,3,0,5,2,0,0,6,0,0] [] [] t8362 = true := by
  decide +kernel
def t8361 : CertTree := (.dual 10000 [(741,p 0x2aaaa520e4c831441882c518828c2),(370,p 0x2aaaa520e44731439882c518828c2),(2593,p 0x2a4a52)] [])
theorem t8361_ok : checkTreeNode 11 72 7 [1,3,0,5,2,0,6,0,0,0] [] [] t8361 = true := by
  decide +kernel
def t8360 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t8360_ok : checkTreeNode 11 72 7 [1,3,0,5,2,6,0,0,0,0] [] [] t8360 = true := by
  decide +kernel
def t8359 : CertTree := (.dual 30 [(1,p 0xaaaaaaa9062873103186),(2,p 0x5555554473143188),(2,p 0x2aaaa79e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t8359_ok : checkTreeNode 11 72 7 [1,3,6,5,2,0,0,0,0,0] [] [] t8359 = true := by
  decide +kernel
def t8358 : CertTree := (.dual 30 [(1,p 0x555555548314398834518828c2),(2,p 0x55555544731431882c418820c2),(2,p 0x2aaaa79e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t8358_ok : checkTreeNode 11 72 7 [1,3,0,5,2,0,0,0,0,0] [6] [] t8358 = true := by
  decide +kernel
def t8357 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t8357_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,6,5,4,3] [] [] t8357 = true := by
  decide +kernel
def t8356 : CertTree := (.advance 8 10 t22000)
theorem t8356_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,0,5,4,3] [] [] t8356 = true := by
  dsimp only [t8356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22000_ok]
  decide +kernel
def t8355 : CertTree := (.advance 8 10 t21999)
theorem t8355_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,0,5,4,3] [] [] t8355 = true := by
  dsimp only [t8355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21999_ok]
  decide +kernel
def t8354 : CertTree := (.advance 8 10 t21998)
theorem t8354_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,0,5,4,3] [] [] t8354 = true := by
  dsimp only [t8354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21998_ok]
  decide +kernel
def t8353 : CertTree := (.conflictDup 0 2 8 10)
theorem t8353_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,0,5,4,3] [] [] t8353 = true := by
  decide +kernel
def t8352 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t8352_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,0,5,4,3] [6] [] t8352 = true := by
  decide +kernel
def t8351 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t8351_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,5,6,4,3] [] [] t8351 = true := by
  decide +kernel
def t8350 : CertTree := (.advance 8 10 t21997)
theorem t8350_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,5,0,4,3] [] [] t8350 = true := by
  dsimp only [t8350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21997_ok]
  decide +kernel
def t8349 : CertTree := (.advance 8 10 t21996)
theorem t8349_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,5,0,4,3] [] [] t8349 = true := by
  dsimp only [t8349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21996_ok]
  decide +kernel
def t8348 : CertTree := (.advance 8 10 t21995)
theorem t8348_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,5,0,4,3] [] [] t8348 = true := by
  dsimp only [t8348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21995_ok]
  decide +kernel
def t8347 : CertTree := (.conflictDup 0 2 8 10)
theorem t8347_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,5,0,4,3] [] [] t8347 = true := by
  decide +kernel
def t8346 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t8346_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,5,0,4,3] [6] [] t8346 = true := by
  decide +kernel
def t2471 : CertTree := (.branch false t8358 [(2,t8359),(5,t8360),(6,t8361),(7,t8362),(8,t8363),(9,t8364)])
theorem t2471_ok : checkTreeNode 11 72 6 [1,3,0,5,2,0,0,0,0,0] [] [] t2471 = true := by
  dsimp only [t2471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8358_ok,t8359_ok,t8360_ok,t8361_ok,t8362_ok,t8363_ok,t8364_ok]
  decide +kernel
def t2470 : CertTree := (.dual 10000 [(1111,p 0x5555533c731468a41852082902),(4445,p 0xaa689e318c)] [])
theorem t2470_ok : checkTreeNode 11 72 6 [1,3,5,0,2,0,0,0,0,0] [] [] t2470 = true := by
  decide +kernel
def t2469 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628f34518828c2),(2,p 0xaaaaaa88e628d2c418820c2),(2,p 0xaaaa9e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t2469_ok : checkTreeNode 11 72 6 [1,3,0,0,2,0,0,0,0,0] [5] [] t2469 = true := by
  decide +kernel
def t2468 : CertTree := (.branch false t8352 [(1,t8353),(2,t8354),(4,t8355),(5,t8356),(6,t8357)])
theorem t2468_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,0,5,4,3] [] [] t2468 = true := by
  dsimp only [t2468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8352_ok,t8353_ok,t8354_ok,t8355_ok,t8356_ok,t8357_ok]
  decide +kernel
def t2467 : CertTree := (.branch false t8346 [(1,t8347),(2,t8348),(4,t8349),(5,t8350),(7,t8351)])
theorem t2467_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,5,0,4,3] [] [] t2467 = true := by
  dsimp only [t2467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8346_ok,t8347_ok,t8348_ok,t8349_ok,t8350_ok,t8351_ok]
  decide +kernel
end Pure11L72
