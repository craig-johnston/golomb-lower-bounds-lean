import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t197803 : CertTree := (.conflictDup 0 3 8 10)
theorem t197803_ok : checkTreeNode 11 72 13 [2,1,12,4,7,10,8,5,9,6] [] [] t197803 = true := by
  decide +kernel
def t197802 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t197802_ok : checkTreeNode 11 72 13 [2,1,0,4,7,10,8,5,9,6] [12] [] t197802 = true := by
  decide +kernel
def t197801 : CertTree := (.conflictDup 0 4 7 10)
theorem t197801_ok : checkTreeNode 11 72 13 [2,1,12,4,9,7,10,5,6,8] [] [] t197801 = true := by
  decide +kernel
def t197800 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t197800_ok : checkTreeNode 11 72 13 [2,1,0,4,9,7,10,5,6,8] [12] [] t197800 = true := by
  decide +kernel
def t169647 : CertTree := (.branch false t197802 [(2,t197803)])
theorem t169647_ok : checkTreeNode 11 72 12 [2,1,0,4,7,10,8,5,9,6] [] [] t169647 = true := by
  dsimp only [t169647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197802_ok,t197803_ok]
  decide +kernel
def t169646 : CertTree := (.branch false t197800 [(2,t197801)])
theorem t169646_ok : checkTreeNode 11 72 12 [2,1,0,4,9,7,10,5,6,8] [] [] t169646 = true := by
  dsimp only [t169646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197800_ok,t197801_ok]
  decide +kernel
def t169645 : CertTree := (.conflictDup 5 7 7 10)
theorem t169645_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,9,5,8,7] [] [] t169645 = true := by
  decide +kernel
def t169644 : CertTree := (.conflictDup 2 4 8 10)
theorem t169644_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,9,5,8,7] [] [] t169644 = true := by
  decide +kernel
def t169643 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169643_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,9,5,8,7] [11] [] t169643 = true := by
  decide +kernel
def t169642 : CertTree := (.conflictDup 3 6 7 10)
theorem t169642_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,8,5,9,7] [] [] t169642 = true := by
  decide +kernel
def t169641 : CertTree := (.conflictDup 1 4 8 10)
theorem t169641_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,8,5,9,7] [] [] t169641 = true := by
  decide +kernel
def t169640 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169640_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,8,5,9,7] [11] [] t169640 = true := by
  decide +kernel
def t169639 : CertTree := (.conflictDup 5 7 7 10)
theorem t169639_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,9,5,7,8] [] [] t169639 = true := by
  decide +kernel
def t169638 : CertTree := (.conflictDup 2 4 8 10)
theorem t169638_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,9,5,7,8] [] [] t169638 = true := by
  decide +kernel
def t169637 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169637_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,9,5,7,8] [11] [] t169637 = true := by
  decide +kernel
def t132928 : CertTree := (.conflictDup 4 6 7 10)
theorem t132928_ok : checkTreeNode 11 72 11 [2,1,0,4,10,8,9,5,7,6] [] [] t132928 = true := by
  decide +kernel
def t132927 : CertTree := (.conflictDup 0 3 8 10)
theorem t132927_ok : checkTreeNode 11 72 11 [2,1,10,4,0,8,9,5,7,6] [] [] t132927 = true := by
  decide +kernel
def t132926 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132926_ok : checkTreeNode 11 72 11 [2,1,0,4,0,8,9,5,7,6] [10] [] t132926 = true := by
  decide +kernel
def t132925 : CertTree := (.conflictDup 3 5 8 10)
theorem t132925_ok : checkTreeNode 11 72 11 [2,1,0,4,10,9,7,5,8,6] [] [] t132925 = true := by
  decide +kernel
def t132924 : CertTree := (.conflictDup 2 4 8 10)
theorem t132924_ok : checkTreeNode 11 72 11 [2,1,10,4,0,9,7,5,8,6] [] [] t132924 = true := by
  decide +kernel
def t132923 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132923_ok : checkTreeNode 11 72 11 [2,1,0,4,0,9,7,5,8,6] [10] [] t132923 = true := by
  decide +kernel
def t132922 : CertTree := (.conflictDup 3 6 7 10)
theorem t132922_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,7,5,10,6] [] [] t132922 = true := by
  decide +kernel
def t132921 : CertTree := (.conflictDup 1 4 5 7)
theorem t132921_ok : checkTreeNode 11 72 11 [2,1,10,4,9,8,7,5,0,6] [] [] t132921 = true := by
  decide +kernel
def t132920 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t132920_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,7,5,0,6] [10] [] t132920 = true := by
  decide +kernel
def t132919 : CertTree := (.conflictDup 5 7 8 10)
theorem t132919_ok : checkTreeNode 11 72 11 [2,1,0,4,8,7,9,5,10,6] [] [] t132919 = true := by
  decide +kernel
def t132918 : CertTree := (.conflictDup 2 4 6 8)
theorem t132918_ok : checkTreeNode 11 72 11 [2,1,10,4,8,7,9,5,0,6] [] [] t132918 = true := by
  decide +kernel
def t132917 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t132917_ok : checkTreeNode 11 72 11 [2,1,0,4,8,7,9,5,0,6] [10] [] t132917 = true := by
  decide +kernel
def t132916 : CertTree := (.conflictDup 5 7 7 10)
theorem t132916_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,10,5,8,6] [] [] t132916 = true := by
  decide +kernel
def t132915 : CertTree := (.conflictDup 2 4 8 10)
theorem t132915_ok : checkTreeNode 11 72 11 [2,1,10,4,7,9,0,5,8,6] [] [] t132915 = true := by
  decide +kernel
def t132914 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t132914_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,0,5,8,6] [10] [] t132914 = true := by
  decide +kernel
def t132913 : CertTree := (.advance 3 5 t169647)
theorem t132913_ok : checkTreeNode 11 72 11 [2,1,0,4,7,10,8,5,9,6] [] [] t132913 = true := by
  dsimp only [t132913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169647_ok]
  decide +kernel
def t132912 : CertTree := (.conflictDup 1 4 8 10)
theorem t132912_ok : checkTreeNode 11 72 11 [2,1,10,4,7,0,8,5,9,6] [] [] t132912 = true := by
  decide +kernel
def t132911 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132911_ok : checkTreeNode 11 72 11 [2,1,0,4,7,0,8,5,9,6] [10] [] t132911 = true := by
  decide +kernel
def t132910 : CertTree := (.conflictDup 4 6 8 10)
theorem t132910_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,8,5,10,6] [] [] t132910 = true := by
  decide +kernel
def t132909 : CertTree := (.conflictDup 0 3 6 8)
theorem t132909_ok : checkTreeNode 11 72 11 [2,1,10,4,7,9,8,5,0,6] [] [] t132909 = true := by
  decide +kernel
def t132908 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t132908_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,8,5,0,6] [10] [] t132908 = true := by
  decide +kernel
def t132907 : CertTree := (.conflictDup 4 6 7 9)
theorem t132907_ok : checkTreeNode 11 72 11 [2,1,0,4,7,8,9,5,10,6] [] [] t132907 = true := by
  decide +kernel
def t132906 : CertTree := (.conflictDup 2 4 6 8)
theorem t132906_ok : checkTreeNode 11 72 11 [2,1,10,4,7,8,9,5,0,6] [] [] t132906 = true := by
  decide +kernel
def t132905 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t132905_ok : checkTreeNode 11 72 11 [2,1,0,4,7,8,9,5,0,6] [10] [] t132905 = true := by
  decide +kernel
def t132904 : CertTree := (.conflictDup 4 6 7 10)
theorem t132904_ok : checkTreeNode 11 72 11 [2,1,0,4,10,8,9,5,6,7] [] [] t132904 = true := by
  decide +kernel
def t132903 : CertTree := (.conflictDup 0 3 8 10)
theorem t132903_ok : checkTreeNode 11 72 11 [2,1,10,4,0,8,9,5,6,7] [] [] t132903 = true := by
  decide +kernel
def t132902 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132902_ok : checkTreeNode 11 72 11 [2,1,0,4,0,8,9,5,6,7] [10] [] t132902 = true := by
  decide +kernel
def t132901 : CertTree := (.conflictDup 4 6 7 10)
theorem t132901_ok : checkTreeNode 11 72 11 [2,1,0,4,8,10,9,5,6,7] [] [] t132901 = true := by
  decide +kernel
def t132900 : CertTree := (.conflictDup 0 3 8 10)
theorem t132900_ok : checkTreeNode 11 72 11 [2,1,10,4,8,0,9,5,6,7] [] [] t132900 = true := by
  decide +kernel
def t132899 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132899_ok : checkTreeNode 11 72 11 [2,1,0,4,8,0,9,5,6,7] [10] [] t132899 = true := by
  decide +kernel
def t132898 : CertTree := (.conflictDup 3 6 6 9)
theorem t132898_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,10,5,6,7] [] [] t132898 = true := by
  decide +kernel
def t132897 : CertTree := (.conflictDup 0 3 8 10)
theorem t132897_ok : checkTreeNode 11 72 11 [2,1,10,4,8,9,0,5,6,7] [] [] t132897 = true := by
  decide +kernel
def t132896 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t132896_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,0,5,6,7] [10] [] t132896 = true := by
  decide +kernel
def t132895 : CertTree := (.conflictDup 3 5 8 10)
theorem t132895_ok : checkTreeNode 11 72 11 [2,1,0,4,10,9,7,5,6,8] [] [] t132895 = true := by
  decide +kernel
def t132894 : CertTree := (.conflictDup 2 4 8 10)
theorem t132894_ok : checkTreeNode 11 72 11 [2,1,10,4,0,9,7,5,6,8] [] [] t132894 = true := by
  decide +kernel
def t132893 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132893_ok : checkTreeNode 11 72 11 [2,1,0,4,0,9,7,5,6,8] [10] [] t132893 = true := by
  decide +kernel
def t132892 : CertTree := (.conflictDup 4 6 7 10)
theorem t132892_ok : checkTreeNode 11 72 11 [2,1,0,4,9,10,7,5,6,8] [] [] t132892 = true := by
  decide +kernel
def t132891 : CertTree := (.conflictDup 2 4 8 10)
theorem t132891_ok : checkTreeNode 11 72 11 [2,1,10,4,9,0,7,5,6,8] [] [] t132891 = true := by
  decide +kernel
def t132890 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132890_ok : checkTreeNode 11 72 11 [2,1,0,4,9,0,7,5,6,8] [10] [] t132890 = true := by
  decide +kernel
def t132889 : CertTree := (.advance 7 9 t169646)
theorem t132889_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,10,5,6,8] [] [] t132889 = true := by
  dsimp only [t132889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169646_ok]
  decide +kernel
def t132888 : CertTree := (.conflictDup 2 4 8 10)
theorem t132888_ok : checkTreeNode 11 72 11 [2,1,10,4,9,7,0,5,6,8] [] [] t132888 = true := by
  decide +kernel
def t132887 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t132887_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,0,5,6,8] [10] [] t132887 = true := by
  decide +kernel
def t132886 : CertTree := (.conflictDup 5 7 8 10)
theorem t132886_ok : checkTreeNode 11 72 11 [2,1,0,4,8,10,6,5,9,7] [] [] t132886 = true := by
  decide +kernel
def t132885 : CertTree := (.conflictDup 2 4 7 9)
theorem t132885_ok : checkTreeNode 11 72 11 [2,1,10,4,8,0,6,5,9,7] [] [] t132885 = true := by
  decide +kernel
def t132884 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132884_ok : checkTreeNode 11 72 11 [2,1,0,4,8,0,6,5,9,7] [10] [] t132884 = true := by
  decide +kernel
def t132883 : CertTree := (.dual 4374 [(156,p 0x34518828c2),(469,p 0x24418820c2)] [])
theorem t132883_ok : checkTreeNode 11 72 11 [2,1,0,4,9,10,6,5,7,8] [] [] t132883 = true := by
  decide +kernel
def t132882 : CertTree := (.conflictDup 1 4 8 10)
theorem t132882_ok : checkTreeNode 11 72 11 [2,1,10,4,9,0,6,5,7,8] [] [] t132882 = true := by
  decide +kernel
def t132881 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132881_ok : checkTreeNode 11 72 11 [2,1,0,4,9,0,6,5,7,8] [10] [] t132881 = true := by
  decide +kernel
def t132880 : CertTree := (.branch false t169643 [(2,t169644),(5,t169645)])
theorem t132880_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,9,5,8,7] [] [] t132880 = true := by
  dsimp only [t132880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169643_ok,t169644_ok,t169645_ok]
  decide +kernel
def t132879 : CertTree := (.branch false t169640 [(2,t169641),(5,t169642)])
theorem t132879_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,8,5,9,7] [] [] t132879 = true := by
  dsimp only [t132879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169640_ok,t169641_ok,t169642_ok]
  decide +kernel
def t132878 : CertTree := (.branch false t169637 [(2,t169638),(5,t169639)])
theorem t132878_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,9,5,7,8] [] [] t132878 = true := by
  dsimp only [t132878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169637_ok,t169638_ok,t169639_ok]
  decide +kernel
def t93230 : CertTree := (.branch false t132926 [(2,t132927),(4,t132928)])
theorem t93230_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,9,5,7,6] [] [] t93230 = true := by
  dsimp only [t93230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132926_ok,t132927_ok,t132928_ok]
  decide +kernel
def t93229 : CertTree := (.conflictDup 3 5 8 10)
theorem t93229_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,0,5,7,6] [] [] t93229 = true := by
  decide +kernel
def t93228 : CertTree := (.conflictDup 2 4 8 10)
theorem t93228_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,0,5,7,6] [] [] t93228 = true := by
  decide +kernel
def t93227 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93227_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,0,5,7,6] [9] [] t93227 = true := by
  decide +kernel
def t93226 : CertTree := (.branch false t132923 [(2,t132924),(4,t132925)])
theorem t93226_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,7,5,8,6] [] [] t93226 = true := by
  dsimp only [t93226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132923_ok,t132924_ok,t132925_ok]
  decide +kernel
def t93225 : CertTree := (.conflictDup 3 5 7 9)
theorem t93225_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,7,5,8,6] [] [] t93225 = true := by
  decide +kernel
def t93224 : CertTree := (.conflictDup 1 4 8 10)
theorem t93224_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,7,5,8,6] [] [] t93224 = true := by
  decide +kernel
def t93223 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93223_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,7,5,8,6] [9] [] t93223 = true := by
  decide +kernel
def t93222 : CertTree := (.conflictDup 5 7 8 10)
theorem t93222_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,7,5,9,6] [] [] t93222 = true := by
  decide +kernel
def t93221 : CertTree := (.branch false t132920 [(2,t132921),(8,t132922)])
theorem t93221_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,7,5,0,6] [] [] t93221 = true := by
  dsimp only [t93221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132920_ok,t132921_ok,t132922_ok]
  decide +kernel
def t93220 : CertTree := (.conflictDup 0 3 6 8)
theorem t93220_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,7,5,0,6] [] [] t93220 = true := by
  decide +kernel
def t93219 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93219_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,7,5,0,6] [9] [] t93219 = true := by
  decide +kernel
def t93218 : CertTree := (.conflictDup 6 8 8 10)
theorem t93218_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,9,5,8,6] [] [] t93218 = true := by
  decide +kernel
def t93217 : CertTree := (.conflictDup 3 5 7 9)
theorem t93217_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,0,5,8,6] [] [] t93217 = true := by
  decide +kernel
def t93216 : CertTree := (.conflictDup 1 4 8 10)
theorem t93216_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,0,5,8,6] [] [] t93216 = true := by
  decide +kernel
def t93215 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93215_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,0,5,8,6] [9] [] t93215 = true := by
  decide +kernel
def t93214 : CertTree := (.conflictDup 5 7 8 10)
theorem t93214_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,8,5,9,6] [] [] t93214 = true := by
  decide +kernel
def t93213 : CertTree := (.conflictDup 3 5 6 8)
theorem t93213_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,8,5,0,6] [] [] t93213 = true := by
  decide +kernel
def t93212 : CertTree := (.conflictDup 2 4 6 8)
theorem t93212_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,8,5,0,6] [] [] t93212 = true := by
  decide +kernel
def t93211 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93211_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,8,5,0,6] [9] [] t93211 = true := by
  decide +kernel
def t93210 : CertTree := (.conflictDup 4 6 8 10)
theorem t93210_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,0,5,9,6] [] [] t93210 = true := by
  decide +kernel
def t93209 : CertTree := (.branch false t132917 [(2,t132918),(8,t132919)])
theorem t93209_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,9,5,0,6] [] [] t93209 = true := by
  dsimp only [t93209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132917_ok,t132918_ok,t132919_ok]
  decide +kernel
def t93208 : CertTree := (.conflictDup 0 3 3 5)
theorem t93208_ok : checkTreeNode 11 72 10 [2,1,9,4,8,7,0,5,0,6] [] [] t93208 = true := by
  decide +kernel
def t93207 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93207_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,0,5,0,6] [9] [] t93207 = true := by
  decide +kernel
def t93206 : CertTree := (.conflictDup 6 8 8 10)
theorem t93206_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,9,5,8,6] [] [] t93206 = true := by
  decide +kernel
def t93205 : CertTree := (.branch false t132914 [(2,t132915),(6,t132916)])
theorem t93205_ok : checkTreeNode 11 72 10 [2,1,0,4,7,9,0,5,8,6] [] [] t93205 = true := by
  dsimp only [t93205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132914_ok,t132915_ok,t132916_ok]
  decide +kernel
def t93204 : CertTree := (.conflictDup 1 4 8 10)
theorem t93204_ok : checkTreeNode 11 72 10 [2,1,9,4,7,0,0,5,8,6] [] [] t93204 = true := by
  decide +kernel
def t93203 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93203_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,0,5,8,6] [9] [] t93203 = true := by
  decide +kernel
def t93202 : CertTree := (.branch false t132911 [(2,t132912),(5,t132913)])
theorem t93202_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,8,5,9,6] [] [] t93202 = true := by
  dsimp only [t93202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132911_ok,t132912_ok,t132913_ok]
  decide +kernel
def t93201 : CertTree := (.branch false t132908 [(2,t132909),(8,t132910)])
theorem t93201_ok : checkTreeNode 11 72 10 [2,1,0,4,7,9,8,5,0,6] [] [] t93201 = true := by
  dsimp only [t93201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132908_ok,t132909_ok,t132910_ok]
  decide +kernel
def t93200 : CertTree := (.conflictDup 2 4 6 8)
theorem t93200_ok : checkTreeNode 11 72 10 [2,1,9,4,7,0,8,5,0,6] [] [] t93200 = true := by
  decide +kernel
def t93199 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93199_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,8,5,0,6] [9] [] t93199 = true := by
  decide +kernel
def t93198 : CertTree := (.conflictDup 4 6 8 10)
theorem t93198_ok : checkTreeNode 11 72 10 [2,1,0,4,7,8,0,5,9,6] [] [] t93198 = true := by
  decide +kernel
def t93197 : CertTree := (.branch false t132905 [(2,t132906),(8,t132907)])
theorem t93197_ok : checkTreeNode 11 72 10 [2,1,0,4,7,8,9,5,0,6] [] [] t93197 = true := by
  dsimp only [t93197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132905_ok,t132906_ok,t132907_ok]
  decide +kernel
def t93196 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t93196_ok : checkTreeNode 11 72 10 [2,1,9,4,7,8,0,5,0,6] [] [] t93196 = true := by
  decide +kernel
def t93195 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93195_ok : checkTreeNode 11 72 10 [2,1,0,4,7,8,0,5,0,6] [9] [] t93195 = true := by
  decide +kernel
def t93194 : CertTree := (.branch false t132902 [(2,t132903),(4,t132904)])
theorem t93194_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,9,5,6,7] [] [] t93194 = true := by
  dsimp only [t93194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132902_ok,t132903_ok,t132904_ok]
  decide +kernel
def t93193 : CertTree := (.conflictDup 3 5 8 10)
theorem t93193_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,0,5,6,7] [] [] t93193 = true := by
  decide +kernel
def t93192 : CertTree := (.conflictDup 2 4 8 10)
theorem t93192_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,0,5,6,7] [] [] t93192 = true := by
  decide +kernel
def t93191 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93191_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,0,5,6,7] [9] [] t93191 = true := by
  decide +kernel
def t93190 : CertTree := (.branch false t132899 [(2,t132900),(5,t132901)])
theorem t93190_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,9,5,6,7] [] [] t93190 = true := by
  dsimp only [t93190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132899_ok,t132900_ok,t132901_ok]
  decide +kernel
def t93189 : CertTree := (.branch false t132896 [(2,t132897),(6,t132898)])
theorem t93189_ok : checkTreeNode 11 72 10 [2,1,0,4,8,9,0,5,6,7] [] [] t93189 = true := by
  dsimp only [t93189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132896_ok,t132897_ok,t132898_ok]
  decide +kernel
def t93188 : CertTree := (.conflictDup 2 4 8 10)
theorem t93188_ok : checkTreeNode 11 72 10 [2,1,9,4,8,0,0,5,6,7] [] [] t93188 = true := by
  decide +kernel
def t93187 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93187_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,0,5,6,7] [9] [] t93187 = true := by
  decide +kernel
def t93186 : CertTree := (.branch false t132893 [(2,t132894),(4,t132895)])
theorem t93186_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,7,5,6,8] [] [] t93186 = true := by
  dsimp only [t93186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132893_ok,t132894_ok,t132895_ok]
  decide +kernel
def t93185 : CertTree := (.branch false t132890 [(2,t132891),(5,t132892)])
theorem t93185_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,7,5,6,8] [] [] t93185 = true := by
  dsimp only [t93185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132890_ok,t132891_ok,t132892_ok]
  decide +kernel
def t93184 : CertTree := (.conflictDup 1 4 8 10)
theorem t93184_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,7,5,6,8] [] [] t93184 = true := by
  decide +kernel
def t93183 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93183_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,7,5,6,8] [9] [] t93183 = true := by
  decide +kernel
def t93182 : CertTree := (.conflictDup 6 8 8 10)
theorem t93182_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,9,5,6,8] [] [] t93182 = true := by
  decide +kernel
def t93181 : CertTree := (.branch false t132887 [(2,t132888),(6,t132889)])
theorem t93181_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,0,5,6,8] [] [] t93181 = true := by
  dsimp only [t93181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132887_ok,t132888_ok,t132889_ok]
  decide +kernel
def t93180 : CertTree := (.conflictDup 1 4 8 10)
theorem t93180_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,0,5,6,8] [] [] t93180 = true := by
  decide +kernel
def t93179 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93179_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,0,5,6,8] [9] [] t93179 = true := by
  decide +kernel
def t93178 : CertTree := (.conflictDup 4 6 8 10)
theorem t93178_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,0,5,6,9] [] [] t93178 = true := by
  decide +kernel
def t93177 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t93177_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,9,5,6,0] [] [] t93177 = true := by
  decide +kernel
def t93176 : CertTree := (.conflictDup 0 3 3 5)
theorem t93176_ok : checkTreeNode 11 72 10 [2,1,9,4,8,7,0,5,6,0] [] [] t93176 = true := by
  decide +kernel
def t93175 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t93175_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,0,5,6,0] [9] [] t93175 = true := by
  decide +kernel
def t93174 : CertTree := (.conflictDup 5 7 8 10)
theorem t93174_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,6,5,8,7] [] [] t93174 = true := by
  decide +kernel
def t93173 : CertTree := (.conflictDup 3 5 7 9)
theorem t93173_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,6,5,8,7] [] [] t93173 = true := by
  decide +kernel
def t93172 : CertTree := (.conflictDup 2 4 7 9)
theorem t93172_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,6,5,8,7] [] [] t93172 = true := by
  decide +kernel
def t93171 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93171_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,6,5,8,7] [9] [] t93171 = true := by
  decide +kernel
def t93170 : CertTree := (.conflictDup 5 7 7 9)
theorem t93170_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,6,5,9,7] [] [] t93170 = true := by
  decide +kernel
def t93169 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t93169_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,6,5,0,7] [] [] t93169 = true := by
  decide +kernel
def t93168 : CertTree := (.conflictDup 1 4 5 7)
theorem t93168_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,6,5,0,7] [] [] t93168 = true := by
  decide +kernel
def t93167 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93167_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,6,5,0,7] [9] [] t93167 = true := by
  decide +kernel
def t93166 : CertTree := (.branch false t132884 [(2,t132885),(5,t132886)])
theorem t93166_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,6,5,9,7] [] [] t93166 = true := by
  dsimp only [t93166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132884_ok,t132885_ok,t132886_ok]
  decide +kernel
def t93165 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t93165_ok : checkTreeNode 11 72 10 [2,1,0,4,8,9,6,5,0,7] [] [] t93165 = true := by
  decide +kernel
def t93164 : CertTree := (.conflictDup 0 3 3 5)
theorem t93164_ok : checkTreeNode 11 72 10 [2,1,9,4,8,0,6,5,0,7] [] [] t93164 = true := by
  decide +kernel
def t93163 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93163_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,6,5,0,7] [9] [] t93163 = true := by
  decide +kernel
def t93162 : CertTree := (.conflictDup 5 7 8 10)
theorem t93162_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,6,5,7,8] [] [] t93162 = true := by
  decide +kernel
def t93161 : CertTree := (.branch false t132881 [(2,t132882),(5,t132883)])
theorem t93161_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,6,5,7,8] [] [] t93161 = true := by
  dsimp only [t93161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132881_ok,t132882_ok,t132883_ok]
  decide +kernel
def t93160 : CertTree := (.conflictDup 0 3 7 9)
theorem t93160_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,6,5,7,8] [] [] t93160 = true := by
  decide +kernel
def t93159 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93159_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,6,5,7,8] [9] [] t93159 = true := by
  decide +kernel
def t93158 : CertTree := (.conflictDup 5 7 8 10)
theorem t93158_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,9,5,8,7] [] [] t93158 = true := by
  decide +kernel
def t93157 : CertTree := (.conflictDup 4 6 8 10)
theorem t93157_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,0,5,8,7] [] [] t93157 = true := by
  decide +kernel
def t93156 : CertTree := (.conflictDup 2 4 7 9)
theorem t93156_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,0,5,8,7] [] [] t93156 = true := by
  decide +kernel
def t93155 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93155_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,0,5,8,7] [9] [] t93155 = true := by
  decide +kernel
def t93154 : CertTree := (.conflictDup 5 7 7 9)
theorem t93154_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,8,5,9,7] [] [] t93154 = true := by
  decide +kernel
def t93153 : CertTree := (.conflictDup 3 5 6 8)
theorem t93153_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,8,5,0,7] [] [] t93153 = true := by
  decide +kernel
def t93152 : CertTree := (.conflictDup 2 4 6 8)
theorem t93152_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,8,5,0,7] [] [] t93152 = true := by
  decide +kernel
def t93151 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93151_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,8,5,0,7] [9] [] t93151 = true := by
  decide +kernel
def t93150 : CertTree := (.conflictDup 4 6 7 9)
theorem t93150_ok : checkTreeNode 11 72 10 [2,1,0,4,8,6,0,5,9,7] [] [] t93150 = true := by
  decide +kernel
def t93149 : CertTree := (.conflictDup 4 6 6 8)
theorem t93149_ok : checkTreeNode 11 72 10 [2,1,0,4,8,6,9,5,0,7] [] [] t93149 = true := by
  decide +kernel
def t93148 : CertTree := (.conflictDup 1 4 4 6)
theorem t93148_ok : checkTreeNode 11 72 10 [2,1,9,4,8,6,0,5,0,7] [] [] t93148 = true := by
  decide +kernel
def t93147 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93147_ok : checkTreeNode 11 72 10 [2,1,0,4,8,6,0,5,0,7] [9] [] t93147 = true := by
  decide +kernel
def t93146 : CertTree := (.conflictDup 5 7 8 10)
theorem t93146_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,9,5,7,8] [] [] t93146 = true := by
  decide +kernel
def t93145 : CertTree := (.conflictDup 4 6 8 10)
theorem t93145_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,0,5,7,8] [] [] t93145 = true := by
  decide +kernel
def t93144 : CertTree := (.conflictDup 0 3 7 9)
theorem t93144_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,0,5,7,8] [] [] t93144 = true := by
  decide +kernel
def t93143 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93143_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,0,5,7,8] [9] [] t93143 = true := by
  decide +kernel
def t93142 : CertTree := (.advance 3 5 t132880)
theorem t93142_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,9,5,8,7] [] [] t93142 = true := by
  dsimp only [t93142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132880_ok]
  decide +kernel
def t93141 : CertTree := (.conflictDup 4 6 8 10)
theorem t93141_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,0,5,8,7] [] [] t93141 = true := by
  decide +kernel
def t93140 : CertTree := (.conflictDup 1 5 7 10)
theorem t93140_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,0,5,8,7] [] [] t93140 = true := by
  decide +kernel
def t93139 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93139_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,0,5,8,7] [9] [] t93139 = true := by
  decide +kernel
def t93138 : CertTree := (.advance 3 5 t132879)
theorem t93138_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,8,5,9,7] [] [] t93138 = true := by
  dsimp only [t93138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132879_ok]
  decide +kernel
def t93137 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t93137_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,8,5,0,7] [] [] t93137 = true := by
  decide +kernel
def t93136 : CertTree := (.conflictDup 2 4 6 8)
theorem t93136_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,8,5,0,7] [] [] t93136 = true := by
  decide +kernel
def t93135 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93135_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,8,5,0,7] [9] [] t93135 = true := by
  decide +kernel
def t93134 : CertTree := (.conflictDup 4 6 7 9)
theorem t93134_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,0,5,9,7] [] [] t93134 = true := by
  decide +kernel
def t93133 : CertTree := (.conflictDup 4 6 6 8)
theorem t93133_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,9,5,0,7] [] [] t93133 = true := by
  decide +kernel
def t93132 : CertTree := (.conflictDup 1 4 4 6)
theorem t93132_ok : checkTreeNode 11 72 10 [2,1,9,4,6,8,0,5,0,7] [] [] t93132 = true := by
  decide +kernel
def t93131 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93131_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,0,5,0,7] [9] [] t93131 = true := by
  decide +kernel
def t93130 : CertTree := (.advance 3 5 t132878)
theorem t93130_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,9,5,7,8] [] [] t93130 = true := by
  dsimp only [t93130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132878_ok]
  decide +kernel
def t93129 : CertTree := (.conflictDup 4 6 8 10)
theorem t93129_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,0,5,7,8] [] [] t93129 = true := by
  decide +kernel
def t93128 : CertTree := (.conflictDup 1 5 7 10)
theorem t93128_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,0,5,7,8] [] [] t93128 = true := by
  decide +kernel
def t93127 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93127_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,0,5,7,8] [9] [] t93127 = true := by
  decide +kernel
def t56424 : CertTree := (.conflictDup 6 8 8 10)
theorem t56424_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,8,5,7,6] [] [] t56424 = true := by
  decide +kernel
def t56423 : CertTree := (.branch false t93227 [(2,t93228),(4,t93229),(6,t93230)])
theorem t56423_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,0,5,7,6] [] [] t56423 = true := by
  dsimp only [t56423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93227_ok,t93228_ok,t93229_ok,t93230_ok]
  decide +kernel
def t56422 : CertTree := (.conflictDup 3 5 7 9)
theorem t56422_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,0,5,7,6] [] [] t56422 = true := by
  decide +kernel
def t56421 : CertTree := (.conflictDup 1 4 8 10)
theorem t56421_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,0,5,7,6] [] [] t56421 = true := by
  decide +kernel
def t56420 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t56420_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,0,5,7,6] [8] [] t56420 = true := by
  decide +kernel
def t56419 : CertTree := (.branch false t93223 [(2,t93224),(4,t93225),(5,t93226)])
theorem t56419_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,7,5,8,6] [] [] t56419 = true := by
  dsimp only [t56419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93223_ok,t93224_ok,t93225_ok,t93226_ok]
  decide +kernel
def t56418 : CertTree := (.branch false t93219 [(2,t93220),(4,t93221),(8,t93222)])
theorem t56418_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,7,5,0,6] [] [] t56418 = true := by
  dsimp only [t56418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93219_ok,t93220_ok,t93221_ok,t93222_ok]
  decide +kernel
def t56417 : CertTree := (.conflictDup 3 5 6 8)
theorem t56417_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,7,5,0,6] [] [] t56417 = true := by
  decide +kernel
def t56416 : CertTree := (.conflictDup 2 4 6 8)
theorem t56416_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,7,5,0,6] [] [] t56416 = true := by
  decide +kernel
def t56415 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t56415_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,7,5,0,6] [8] [] t56415 = true := by
  decide +kernel
def t56414 : CertTree := (.branch false t93215 [(2,t93216),(4,t93217),(6,t93218)])
theorem t56414_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,0,5,8,6] [] [] t56414 = true := by
  dsimp only [t56414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93215_ok,t93216_ok,t93217_ok,t93218_ok]
  decide +kernel
def t56413 : CertTree := (.branch false t93211 [(2,t93212),(4,t93213),(8,t93214)])
theorem t56413_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,8,5,0,6] [] [] t56413 = true := by
  dsimp only [t56413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93211_ok,t93212_ok,t93213_ok,t93214_ok]
  decide +kernel
def t56412 : CertTree := (.branch false t93207 [(2,t93208),(6,t93209),(8,t93210)])
theorem t56412_ok : checkTreeNode 11 72 9 [2,1,0,4,8,7,0,5,0,6] [] [] t56412 = true := by
  dsimp only [t56412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93207_ok,t93208_ok,t93209_ok,t93210_ok]
  decide +kernel
def t56411 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t56411_ok : checkTreeNode 11 72 9 [2,1,8,4,0,7,0,5,0,6] [] [] t56411 = true := by
  decide +kernel
def t56410 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t56410_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,0,5,0,6] [8] [] t56410 = true := by
  decide +kernel
def t56409 : CertTree := (.branch false t93203 [(2,t93204),(5,t93205),(6,t93206)])
theorem t56409_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,0,5,8,6] [] [] t56409 = true := by
  dsimp only [t56409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93203_ok,t93204_ok,t93205_ok,t93206_ok]
  decide +kernel
def t56408 : CertTree := (.branch false t93199 [(2,t93200),(5,t93201),(8,t93202)])
theorem t56408_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,8,5,0,6] [] [] t56408 = true := by
  dsimp only [t56408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93199_ok,t93200_ok,t93201_ok,t93202_ok]
  decide +kernel
def t56407 : CertTree := (.branch false t93195 [(2,t93196),(6,t93197),(8,t93198)])
theorem t56407_ok : checkTreeNode 11 72 9 [2,1,0,4,7,8,0,5,0,6] [] [] t56407 = true := by
  dsimp only [t56407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93195_ok,t93196_ok,t93197_ok,t93198_ok]
  decide +kernel
def t56406 : CertTree := (.conflictDup 0 3 3 5)
theorem t56406_ok : checkTreeNode 11 72 9 [2,1,8,4,7,0,0,5,0,6] [] [] t56406 = true := by
  decide +kernel
def t56405 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t56405_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,0,5,0,6] [8] [] t56405 = true := by
  decide +kernel
def t56404 : CertTree := (.conflictDup 6 8 8 10)
theorem t56404_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,8,5,6,7] [] [] t56404 = true := by
  decide +kernel
def t56403 : CertTree := (.branch false t93191 [(2,t93192),(4,t93193),(6,t93194)])
theorem t56403_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,0,5,6,7] [] [] t56403 = true := by
  dsimp only [t56403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93191_ok,t93192_ok,t93193_ok,t93194_ok]
  decide +kernel
def t56402 : CertTree := (.branch false t93187 [(2,t93188),(5,t93189),(6,t93190)])
theorem t56402_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,0,5,6,7] [] [] t56402 = true := by
  dsimp only [t56402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93187_ok,t93188_ok,t93189_ok,t93190_ok]
  decide +kernel
def t56401 : CertTree := (.conflictDup 1 4 8 10)
theorem t56401_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,0,5,6,7] [] [] t56401 = true := by
  decide +kernel
def t56400 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t56400_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,0,5,6,7] [8] [] t56400 = true := by
  decide +kernel
def t56399 : CertTree := (.branch false t93183 [(2,t93184),(4,t93185),(5,t93186)])
theorem t56399_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,7,5,6,8] [] [] t56399 = true := by
  dsimp only [t56399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93183_ok,t93184_ok,t93185_ok,t93186_ok]
  decide +kernel
def t56398 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t56398_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,7,5,6,0] [] [] t56398 = true := by
  decide +kernel
def t56397 : CertTree := (.conflictDup 3 5 6 8)
theorem t56397_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,7,5,6,0] [] [] t56397 = true := by
  decide +kernel
def t56396 : CertTree := (.conflictDup 0 3 7 9)
theorem t56396_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,7,5,6,0] [] [] t56396 = true := by
  decide +kernel
def t56395 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t56395_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,7,5,6,0] [8] [] t56395 = true := by
  decide +kernel
def t56394 : CertTree := (.branch false t93179 [(2,t93180),(4,t93181),(6,t93182)])
theorem t56394_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,0,5,6,8] [] [] t56394 = true := by
  dsimp only [t56394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93179_ok,t93180_ok,t93181_ok,t93182_ok]
  decide +kernel
def t56393 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t56393_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,8,5,6,0] [] [] t56393 = true := by
  decide +kernel
def t56392 : CertTree := (.branch false t93175 [(2,t93176),(6,t93177),(9,t93178)])
theorem t56392_ok : checkTreeNode 11 72 9 [2,1,0,4,8,7,0,5,6,0] [] [] t56392 = true := by
  dsimp only [t56392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93175_ok,t93176_ok,t93177_ok,t93178_ok]
  decide +kernel
def t56391 : CertTree := (.conflictDup 0 3 7 9)
theorem t56391_ok : checkTreeNode 11 72 9 [2,1,8,4,0,7,0,5,6,0] [] [] t56391 = true := by
  decide +kernel
def t56390 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t56390_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,0,5,6,0] [8] [] t56390 = true := by
  decide +kernel
def t56389 : CertTree := (.branch false t93171 [(2,t93172),(4,t93173),(5,t93174)])
theorem t56389_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,6,5,8,7] [] [] t56389 = true := by
  dsimp only [t56389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93171_ok,t93172_ok,t93173_ok,t93174_ok]
  decide +kernel
def t56388 : CertTree := (.branch false t93167 [(2,t93168),(4,t93169),(8,t93170)])
theorem t56388_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,6,5,0,7] [] [] t56388 = true := by
  dsimp only [t56388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93167_ok,t93168_ok,t93169_ok,t93170_ok]
  decide +kernel
def t56387 : CertTree := (.branch false t93163 [(2,t93164),(5,t93165),(8,t93166)])
theorem t56387_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,6,5,0,7] [] [] t56387 = true := by
  dsimp only [t56387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93163_ok,t93164_ok,t93165_ok,t93166_ok]
  decide +kernel
def t56386 : CertTree := (.conflictDup 0 3 6 8)
theorem t56386_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,6,5,0,7] [] [] t56386 = true := by
  decide +kernel
def t56385 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t56385_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,6,5,0,7] [8] [] t56385 = true := by
  decide +kernel
def t56384 : CertTree := (.branch false t93159 [(2,t93160),(4,t93161),(5,t93162)])
theorem t56384_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,6,5,7,8] [] [] t56384 = true := by
  dsimp only [t56384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93159_ok,t93160_ok,t93161_ok,t93162_ok]
  decide +kernel
def t56383 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t56383_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,6,5,7,0] [] [] t56383 = true := by
  decide +kernel
def t56382 : CertTree := (.conflictDup 3 5 7 9)
theorem t56382_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,6,5,7,0] [] [] t56382 = true := by
  decide +kernel
def t56381 : CertTree := (.conflictDup 2 4 7 9)
theorem t56381_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,6,5,7,0] [] [] t56381 = true := by
  decide +kernel
def t56380 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t56380_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,6,5,7,0] [8] [] t56380 = true := by
  decide +kernel
def t56379 : CertTree := (.branch false t93155 [(2,t93156),(4,t93157),(6,t93158)])
theorem t56379_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,0,5,8,7] [] [] t56379 = true := by
  dsimp only [t56379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93155_ok,t93156_ok,t93157_ok,t93158_ok]
  decide +kernel
def t56378 : CertTree := (.branch false t93151 [(2,t93152),(4,t93153),(8,t93154)])
theorem t56378_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,8,5,0,7] [] [] t56378 = true := by
  dsimp only [t56378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93151_ok,t93152_ok,t93153_ok,t93154_ok]
  decide +kernel
def t56377 : CertTree := (.branch false t93147 [(2,t93148),(6,t93149),(8,t93150)])
theorem t56377_ok : checkTreeNode 11 72 9 [2,1,0,4,8,6,0,5,0,7] [] [] t56377 = true := by
  dsimp only [t56377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93147_ok,t93148_ok,t93149_ok,t93150_ok]
  decide +kernel
def t56376 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t56376_ok : checkTreeNode 11 72 9 [2,1,8,4,0,6,0,5,0,7] [] [] t56376 = true := by
  decide +kernel
def t56375 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t56375_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,0,5,0,7] [8] [] t56375 = true := by
  decide +kernel
def t56374 : CertTree := (.branch false t93143 [(2,t93144),(4,t93145),(6,t93146)])
theorem t56374_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,0,5,7,8] [] [] t56374 = true := by
  dsimp only [t56374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93143_ok,t93144_ok,t93145_ok,t93146_ok]
  decide +kernel
def t56373 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t56373_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,8,5,7,0] [] [] t56373 = true := by
  decide +kernel
def t56372 : CertTree := (.conflictDup 3 5 7 9)
theorem t56372_ok : checkTreeNode 11 72 9 [2,1,0,4,8,6,0,5,7,0] [] [] t56372 = true := by
  decide +kernel
def t56371 : CertTree := (.conflictDup 2 4 7 9)
theorem t56371_ok : checkTreeNode 11 72 9 [2,1,8,4,0,6,0,5,7,0] [] [] t56371 = true := by
  decide +kernel
def t56370 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t56370_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,0,5,7,0] [8] [] t56370 = true := by
  decide +kernel
def t56369 : CertTree := (.branch false t93139 [(2,t93140),(5,t93141),(6,t93142)])
theorem t56369_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,0,5,8,7] [] [] t56369 = true := by
  dsimp only [t56369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93139_ok,t93140_ok,t93141_ok,t93142_ok]
  decide +kernel
def t56368 : CertTree := (.branch false t93135 [(2,t93136),(5,t93137),(8,t93138)])
theorem t56368_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,8,5,0,7] [] [] t56368 = true := by
  dsimp only [t56368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93135_ok,t93136_ok,t93137_ok,t93138_ok]
  decide +kernel
def t56367 : CertTree := (.branch false t93131 [(2,t93132),(6,t93133),(8,t93134)])
theorem t56367_ok : checkTreeNode 11 72 9 [2,1,0,4,6,8,0,5,0,7] [] [] t56367 = true := by
  dsimp only [t56367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93131_ok,t93132_ok,t93133_ok,t93134_ok]
  decide +kernel
def t56366 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t56366_ok : checkTreeNode 11 72 9 [2,1,8,4,6,0,0,5,0,7] [] [] t56366 = true := by
  decide +kernel
def t56365 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t56365_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,0,5,0,7] [8] [] t56365 = true := by
  decide +kernel
def t56364 : CertTree := (.branch false t93127 [(2,t93128),(5,t93129),(6,t93130)])
theorem t56364_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,0,5,7,8] [] [] t56364 = true := by
  dsimp only [t56364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93127_ok,t93128_ok,t93129_ok,t93130_ok]
  decide +kernel
def t56363 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t56363_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,8,5,7,0] [] [] t56363 = true := by
  decide +kernel
def t56362 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730839441c834618830c2)] [])
theorem t56362_ok : checkTreeNode 11 72 9 [2,1,0,4,6,8,0,5,7,0] [] [] t56362 = true := by
  decide +kernel
def t56361 : CertTree := (.conflictDup 2 4 7 9)
theorem t56361_ok : checkTreeNode 11 72 9 [2,1,8,4,6,0,0,5,7,0] [] [] t56361 = true := by
  decide +kernel
def t56360 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t56360_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,0,5,7,0] [8] [] t56360 = true := by
  decide +kernel
def t29063 : CertTree := (.branch false t56420 [(2,t56421),(4,t56422),(5,t56423),(6,t56424)])
theorem t29063_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,0,5,7,6] [] [] t29063 = true := by
  dsimp only [t29063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56420_ok,t56421_ok,t56422_ok,t56423_ok,t56424_ok]
  decide +kernel
def t29062 : CertTree := (.branch false t56415 [(2,t56416),(4,t56417),(5,t56418),(8,t56419)])
theorem t29062_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,7,5,0,6] [] [] t29062 = true := by
  dsimp only [t29062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56415_ok,t56416_ok,t56417_ok,t56418_ok,t56419_ok]
  decide +kernel
def t29061 : CertTree := (.branch false t56410 [(2,t56411),(4,t56412),(6,t56413),(8,t56414)])
theorem t29061_ok : checkTreeNode 11 72 8 [2,1,0,4,0,7,0,5,0,6] [] [] t29061 = true := by
  dsimp only [t29061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56410_ok,t56411_ok,t56412_ok,t56413_ok,t56414_ok]
  decide +kernel
def t29060 : CertTree := (.branch false t56405 [(2,t56406),(5,t56407),(6,t56408),(8,t56409)])
theorem t29060_ok : checkTreeNode 11 72 8 [2,1,0,4,7,0,0,5,0,6] [] [] t29060 = true := by
  dsimp only [t29060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56405_ok,t56406_ok,t56407_ok,t56408_ok,t56409_ok]
  decide +kernel
def t29059 : CertTree := (.dual 10001 [(1667,p 0x2a52504513462902946),(833,p 0x152928227962948)] [])
theorem t29059_ok : checkTreeNode 11 72 8 [2,1,7,4,0,0,0,5,0,6] [] [] t29059 = true := by
  decide +kernel
def t29058 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t29058_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,0,5,0,6] [7] [] t29058 = true := by
  decide +kernel
def t29057 : CertTree := (.branch false t56400 [(2,t56401),(4,t56402),(5,t56403),(6,t56404)])
theorem t29057_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,0,5,6,7] [] [] t29057 = true := by
  dsimp only [t29057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56400_ok,t56401_ok,t56402_ok,t56403_ok,t56404_ok]
  decide +kernel
def t29056 : CertTree := (.branch false t56395 [(2,t56396),(4,t56397),(5,t56398),(9,t56399)])
theorem t29056_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,7,5,6,0] [] [] t29056 = true := by
  dsimp only [t29056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56395_ok,t56396_ok,t56397_ok,t56398_ok,t56399_ok]
  decide +kernel
def t29055 : CertTree := (.branch false t56390 [(2,t56391),(4,t56392),(6,t56393),(9,t56394)])
theorem t29055_ok : checkTreeNode 11 72 8 [2,1,0,4,0,7,0,5,6,0] [] [] t29055 = true := by
  dsimp only [t29055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56390_ok,t56391_ok,t56392_ok,t56393_ok,t56394_ok]
  decide +kernel
def t29054 : CertTree := (.conflictDup 3 5 7 9)
theorem t29054_ok : checkTreeNode 11 72 8 [2,1,0,4,7,0,0,5,6,0] [] [] t29054 = true := by
  decide +kernel
def t29053 : CertTree := (.conflictDup 2 4 7 9)
theorem t29053_ok : checkTreeNode 11 72 8 [2,1,7,4,0,0,0,5,6,0] [] [] t29053 = true := by
  decide +kernel
def t29052 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t29052_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,0,5,6,0] [7] [] t29052 = true := by
  decide +kernel
def t29051 : CertTree := (.branch false t56385 [(2,t56386),(4,t56387),(5,t56388),(8,t56389)])
theorem t29051_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,6,5,0,7] [] [] t29051 = true := by
  dsimp only [t29051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56385_ok,t56386_ok,t56387_ok,t56388_ok,t56389_ok]
  decide +kernel
def t29050 : CertTree := (.branch false t56380 [(2,t56381),(4,t56382),(5,t56383),(9,t56384)])
theorem t29050_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,6,5,7,0] [] [] t29050 = true := by
  dsimp only [t29050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56380_ok,t56381_ok,t56382_ok,t56383_ok,t56384_ok]
  decide +kernel
def t29049 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29049_ok : checkTreeNode 11 72 8 [2,1,0,4,0,7,6,5,0,0] [] [] t29049 = true := by
  decide +kernel
def t29048 : CertTree := (.conflictDup 3 5 6 8)
theorem t29048_ok : checkTreeNode 11 72 8 [2,1,0,4,7,0,6,5,0,0] [] [] t29048 = true := by
  decide +kernel
def t29047 : CertTree := (.conflictDup 2 4 6 8)
theorem t29047_ok : checkTreeNode 11 72 8 [2,1,7,4,0,0,6,5,0,0] [] [] t29047 = true := by
  decide +kernel
def t29046 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t29046_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,6,5,0,0] [7] [] t29046 = true := by
  decide +kernel
def t29045 : CertTree := (.branch false t56375 [(2,t56376),(4,t56377),(6,t56378),(8,t56379)])
theorem t29045_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,0,5,0,7] [] [] t29045 = true := by
  dsimp only [t29045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56375_ok,t56376_ok,t56377_ok,t56378_ok,t56379_ok]
  decide +kernel
def t29044 : CertTree := (.branch false t56370 [(2,t56371),(4,t56372),(6,t56373),(9,t56374)])
theorem t29044_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,0,5,7,0] [] [] t29044 = true := by
  dsimp only [t29044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56370_ok,t56371_ok,t56372_ok,t56373_ok,t56374_ok]
  decide +kernel
def t29043 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29043_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,7,5,0,0] [] [] t29043 = true := by
  decide +kernel
def t29042 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839441c834618830c2),(4167,p 0x2a4a52)] [])
theorem t29042_ok : checkTreeNode 11 72 8 [2,1,0,4,7,6,0,5,0,0] [] [] t29042 = true := by
  decide +kernel
def t29041 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t29041_ok : checkTreeNode 11 72 8 [2,1,7,4,0,6,0,5,0,0] [] [] t29041 = true := by
  decide +kernel
def t29040 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t29040_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,0,5,0,0] [7] [] t29040 = true := by
  decide +kernel
def t29039 : CertTree := (.branch false t56365 [(2,t56366),(5,t56367),(6,t56368),(8,t56369)])
theorem t29039_ok : checkTreeNode 11 72 8 [2,1,0,4,6,0,0,5,0,7] [] [] t29039 = true := by
  dsimp only [t29039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56365_ok,t56366_ok,t56367_ok,t56368_ok,t56369_ok]
  decide +kernel
def t29038 : CertTree := (.branch false t56360 [(2,t56361),(5,t56362),(6,t56363),(9,t56364)])
theorem t29038_ok : checkTreeNode 11 72 8 [2,1,0,4,6,0,0,5,7,0] [] [] t29038 = true := by
  dsimp only [t29038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56360_ok,t56361_ok,t56362_ok,t56363_ok,t56364_ok]
  decide +kernel
def t29037 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t29037_ok : checkTreeNode 11 72 8 [2,1,0,4,6,0,7,5,0,0] [] [] t29037 = true := by
  decide +kernel
def t29036 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839441c834618830c2),(4167,p 0x2a4a52)] [])
theorem t29036_ok : checkTreeNode 11 72 8 [2,1,0,4,6,7,0,5,0,0] [] [] t29036 = true := by
  decide +kernel
def t29035 : CertTree := (.conflictDup 0 3 3 5)
theorem t29035_ok : checkTreeNode 11 72 8 [2,1,7,4,6,0,0,5,0,0] [] [] t29035 = true := by
  decide +kernel
def t29034 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t29034_ok : checkTreeNode 11 72 8 [2,1,0,4,6,0,0,5,0,0] [7] [] t29034 = true := by
  decide +kernel
def t12115 : CertTree := (.branch false t29058 [(2,t29059),(4,t29060),(5,t29061),(6,t29062),(8,t29063)])
theorem t12115_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,0,5,0,6] [] [] t12115 = true := by
  dsimp only [t12115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29058_ok,t29059_ok,t29060_ok,t29061_ok,t29062_ok,t29063_ok]
  decide +kernel
def t12114 : CertTree := (.branch false t29052 [(2,t29053),(4,t29054),(5,t29055),(6,t29056),(9,t29057)])
theorem t12114_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,0,5,6,0] [] [] t12114 = true := by
  dsimp only [t12114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29052_ok,t29053_ok,t29054_ok,t29055_ok,t29056_ok,t29057_ok]
  decide +kernel
def t12113 : CertTree := (.branch false t29046 [(2,t29047),(4,t29048),(5,t29049),(8,t29050),(9,t29051)])
theorem t12113_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,6,5,0,0] [] [] t12113 = true := by
  dsimp only [t12113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29046_ok,t29047_ok,t29048_ok,t29049_ok,t29050_ok,t29051_ok]
  decide +kernel
def t12112 : CertTree := (.branch false t29040 [(2,t29041),(4,t29042),(6,t29043),(8,t29044),(9,t29045)])
theorem t12112_ok : checkTreeNode 11 72 7 [2,1,0,4,0,6,0,5,0,0] [] [] t12112 = true := by
  dsimp only [t12112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29040_ok,t29041_ok,t29042_ok,t29043_ok,t29044_ok,t29045_ok]
  decide +kernel
def t12111 : CertTree := (.branch false t29034 [(2,t29035),(5,t29036),(6,t29037),(8,t29038),(9,t29039)])
theorem t12111_ok : checkTreeNode 11 72 7 [2,1,0,4,6,0,0,5,0,0] [] [] t12111 = true := by
  dsimp only [t12111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29034_ok,t29035_ok,t29036_ok,t29037_ok,t29038_ok,t29039_ok]
  decide +kernel
def t12110 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t12110_ok : checkTreeNode 11 72 7 [2,1,6,4,0,0,0,5,0,0] [] [] t12110 = true := by
  decide +kernel
def t12109 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t12109_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,0,5,0,0] [6] [] t12109 = true := by
  decide +kernel
def t3811 : CertTree := (.dual 10000 [(1111,p 0x5555533c731468a41852082902),(4445,p 0xaa689e318c)] [])
theorem t3811_ok : checkTreeNode 11 72 6 [2,1,5,0,4,0,0,0,0,0] [] [] t3811 = true := by
  decide +kernel
def t3810 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628f34518828c2),(2,p 0xaaaaaa88e628d2c418820c2),(2,p 0xaaaa9e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t3810_ok : checkTreeNode 11 72 6 [2,1,0,0,4,0,0,0,0,0] [5] [] t3810 = true := by
  decide +kernel
def t3807 : CertTree := (.branch false t12109 [(2,t12110),(4,t12111),(5,t12112),(6,t12113),(8,t12114),(9,t12115)])
theorem t3807_ok : checkTreeNode 11 72 6 [2,1,0,4,0,0,0,5,0,0] [] [] t3807 = true := by
  dsimp only [t3807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12109_ok,t12110_ok,t12111_ok,t12112_ok,t12113_ok,t12114_ok,t12115_ok]
  decide +kernel
end Pure11L72
