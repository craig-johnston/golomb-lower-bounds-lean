import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229950 : CertTree := (.conflictDup 3 7 7 10)
theorem t229950_ok : checkTreeNode 11 72 18 [1,3,12,9,5,6,7,17,2,8] [] [] t229950 = true := by
  decide +kernel
def t229949 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229949_ok : checkTreeNode 11 72 18 [1,3,12,9,5,6,7,0,2,8] [17] [] t229949 = true := by
  decide +kernel
def t228866 : CertTree := (.branch false t229949 [(7,t229950)])
theorem t228866_ok : checkTreeNode 11 72 17 [1,3,12,9,5,6,7,0,2,8] [] [] t228866 = true := by
  dsimp only [t228866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229949_ok,t229950_ok]
  decide +kernel
def t226489 : CertTree := (.advance 0 3 t228866)
theorem t226489_ok : checkTreeNode 11 72 16 [1,3,12,9,5,6,7,0,2,8] [] [] t226489 = true := by
  dsimp only [t226489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228866_ok]
  decide +kernel
def t226488 : CertTree := (.conflictDup 2 4 7 10)
theorem t226488_ok : checkTreeNode 11 72 16 [1,3,15,6,5,8,10,12,2,7] [] [] t226488 = true := by
  decide +kernel
def t226487 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t226487_ok : checkTreeNode 11 72 16 [1,3,0,6,5,8,10,12,2,7] [15] [] t226487 = true := by
  decide +kernel
def t221828 : CertTree := (.conflictDup 0 4 6 10)
theorem t221828_ok : checkTreeNode 11 72 15 [1,3,12,14,5,6,13,8,2,7] [] [] t221828 = true := by
  decide +kernel
def t221827 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t221827_ok : checkTreeNode 11 72 15 [1,3,12,0,5,6,13,8,2,7] [14] [] t221827 = true := by
  decide +kernel
def t221826 : CertTree := (.conflictDup 3 6 6 9)
theorem t221826_ok : checkTreeNode 11 72 15 [1,3,12,13,5,6,14,8,2,7] [] [] t221826 = true := by
  decide +kernel
def t221825 : CertTree := (.dual 1 [] [])
theorem t221825_ok : checkTreeNode 11 72 15 [1,3,12,13,5,6,0,8,2,7] [14] [] t221825 = true := by
  decide +kernel
def t221824 : CertTree := (.conflictDup 0 4 6 10)
theorem t221824_ok : checkTreeNode 11 72 15 [1,3,12,14,5,6,13,7,2,8] [] [] t221824 = true := by
  decide +kernel
def t221823 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t221823_ok : checkTreeNode 11 72 15 [1,3,12,0,5,6,13,7,2,8] [14] [] t221823 = true := by
  decide +kernel
def t221822 : CertTree := (.conflictDup 0 4 5 9)
theorem t221822_ok : checkTreeNode 11 72 15 [1,3,12,13,5,6,14,7,2,8] [] [] t221822 = true := by
  decide +kernel
def t221821 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221821_ok : checkTreeNode 11 72 15 [1,3,12,13,5,6,0,7,2,8] [14] [] t221821 = true := by
  decide +kernel
def t221820 : CertTree := (.advance 1 3 t226489)
theorem t221820_ok : checkTreeNode 11 72 15 [1,3,12,9,5,6,7,0,2,8] [] [] t221820 = true := by
  dsimp only [t221820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226489_ok]
  decide +kernel
def t221819 : CertTree := (.conflictDup 1 3 7 10)
theorem t221819_ok : checkTreeNode 11 72 15 [1,3,14,6,5,13,12,8,2,7] [] [] t221819 = true := by
  decide +kernel
def t221818 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221818_ok : checkTreeNode 11 72 15 [1,3,0,6,5,13,12,8,2,7] [14] [] t221818 = true := by
  decide +kernel
def t221817 : CertTree := (.branch false t226487 [(2,t226488)])
theorem t221817_ok : checkTreeNode 11 72 15 [1,3,0,6,5,8,10,12,2,7] [] [] t221817 = true := by
  dsimp only [t221817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226487_ok,t226488_ok]
  decide +kernel
def t221816 : CertTree := (.conflictDup 1 3 7 10)
theorem t221816_ok : checkTreeNode 11 72 15 [1,3,14,6,5,13,12,7,2,8] [] [] t221816 = true := by
  decide +kernel
def t221815 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221815_ok : checkTreeNode 11 72 15 [1,3,0,6,5,13,12,7,2,8] [14] [] t221815 = true := by
  decide +kernel
def t221814 : CertTree := (.conflictDup 1 3 6 9)
theorem t221814_ok : checkTreeNode 11 72 15 [1,3,14,6,5,13,8,7,2,10] [] [] t221814 = true := by
  decide +kernel
def t221813 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221813_ok : checkTreeNode 11 72 15 [1,3,0,6,5,13,8,7,2,10] [14] [] t221813 = true := by
  decide +kernel
def t221812 : CertTree := (.conflictDup 1 4 7 10)
theorem t221812_ok : checkTreeNode 11 72 15 [1,3,14,6,5,7,9,13,2,8] [] [] t221812 = true := by
  decide +kernel
def t221811 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221811_ok : checkTreeNode 11 72 15 [1,3,0,6,5,7,9,13,2,8] [14] [] t221811 = true := by
  decide +kernel
def t210945 : CertTree := (.conflictDup 4 6 7 9)
theorem t210945_ok : checkTreeNode 11 72 14 [1,3,8,0,5,10,6,13,2,7] [] [] t210945 = true := by
  decide +kernel
def t210944 : CertTree := (.conflictDup 2 4 4 7)
theorem t210944_ok : checkTreeNode 11 72 14 [1,3,8,13,5,10,6,0,2,7] [] [] t210944 = true := by
  decide +kernel
def t210943 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t210943_ok : checkTreeNode 11 72 14 [1,3,8,0,5,10,6,0,2,7] [13] [] t210943 = true := by
  decide +kernel
def t210942 : CertTree := (.conflictDup 0 4 7 10)
theorem t210942_ok : checkTreeNode 11 72 14 [1,3,8,10,5,0,6,13,2,7] [] [] t210942 = true := by
  decide +kernel
def t210941 : CertTree := (.conflictDup 2 4 4 6)
theorem t210941_ok : checkTreeNode 11 72 14 [1,3,8,10,5,13,6,0,2,7] [] [] t210941 = true := by
  decide +kernel
def t210940 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t210940_ok : checkTreeNode 11 72 14 [1,3,8,10,5,0,6,0,2,7] [13] [] t210940 = true := by
  decide +kernel
def t210939 : CertTree := (.conflictDup 5 7 7 10)
theorem t210939_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,6,9,2,8] [] [] t210939 = true := by
  decide +kernel
def t210938 : CertTree := (.conflictDup 2 5 6 10)
theorem t210938_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,6,9,2,8] [] [] t210938 = true := by
  decide +kernel
def t210937 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210937_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,6,9,2,8] [13] [] t210937 = true := by
  decide +kernel
def t210936 : CertTree := (.conflictDup 5 7 7 10)
theorem t210936_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,6,8,2,9] [] [] t210936 = true := by
  decide +kernel
def t210935 : CertTree := (.conflictDup 2 5 6 10)
theorem t210935_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,6,8,2,9] [] [] t210935 = true := by
  decide +kernel
def t210934 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210934_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,6,8,2,9] [13] [] t210934 = true := by
  decide +kernel
def t210933 : CertTree := (.conflictDup 3 5 5 7)
theorem t210933_ok : checkTreeNode 11 72 14 [1,3,0,13,5,6,12,8,2,7] [] [] t210933 = true := by
  decide +kernel
def t210932 : CertTree := (.conflictDup 0 3 7 10)
theorem t210932_ok : checkTreeNode 11 72 14 [1,3,13,0,5,6,12,8,2,7] [] [] t210932 = true := by
  decide +kernel
def t210931 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t210931_ok : checkTreeNode 11 72 14 [1,3,0,0,5,6,12,8,2,7] [13] [] t210931 = true := by
  decide +kernel
def t210930 : CertTree := (.branch false t221827 [(3,t221828)])
theorem t210930_ok : checkTreeNode 11 72 14 [1,3,12,0,5,6,13,8,2,7] [] [] t210930 = true := by
  dsimp only [t210930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221827_ok,t221828_ok]
  decide +kernel
def t210929 : CertTree := (.branch false t221825 [(6,t221826)])
theorem t210929_ok : checkTreeNode 11 72 14 [1,3,12,13,5,6,0,8,2,7] [] [] t210929 = true := by
  dsimp only [t210929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221825_ok,t221826_ok]
  decide +kernel
def t210928 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t210928_ok : checkTreeNode 11 72 14 [1,3,12,0,5,6,0,8,2,7] [13] [] t210928 = true := by
  decide +kernel
def t210927 : CertTree := (.conflictDup 3 5 5 7)
theorem t210927_ok : checkTreeNode 11 72 14 [1,3,0,13,5,6,12,7,2,8] [] [] t210927 = true := by
  decide +kernel
def t210926 : CertTree := (.conflictDup 0 3 7 10)
theorem t210926_ok : checkTreeNode 11 72 14 [1,3,13,0,5,6,12,7,2,8] [] [] t210926 = true := by
  decide +kernel
def t210925 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t210925_ok : checkTreeNode 11 72 14 [1,3,0,0,5,6,12,7,2,8] [13] [] t210925 = true := by
  decide +kernel
def t210924 : CertTree := (.branch false t221823 [(3,t221824)])
theorem t210924_ok : checkTreeNode 11 72 14 [1,3,12,0,5,6,13,7,2,8] [] [] t210924 = true := by
  dsimp only [t210924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221823_ok,t221824_ok]
  decide +kernel
def t210923 : CertTree := (.branch false t221821 [(6,t221822)])
theorem t210923_ok : checkTreeNode 11 72 14 [1,3,12,13,5,6,0,7,2,8] [] [] t210923 = true := by
  dsimp only [t210923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221821_ok,t221822_ok]
  decide +kernel
def t210922 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t210922_ok : checkTreeNode 11 72 14 [1,3,12,0,5,6,0,7,2,8] [13] [] t210922 = true := by
  decide +kernel
def t210921 : CertTree := (.advance 3 5 t221820)
theorem t210921_ok : checkTreeNode 11 72 14 [1,3,12,9,5,6,7,0,2,8] [] [] t210921 = true := by
  dsimp only [t210921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221820_ok]
  decide +kernel
def t210920 : CertTree := (.conflictDup 5 7 7 9)
theorem t210920_ok : checkTreeNode 11 72 14 [1,3,0,7,5,6,9,13,2,8] [] [] t210920 = true := by
  decide +kernel
def t210919 : CertTree := (.conflictDup 2 4 4 7)
theorem t210919_ok : checkTreeNode 11 72 14 [1,3,13,7,5,6,9,0,2,8] [] [] t210919 = true := by
  decide +kernel
def t210918 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210918_ok : checkTreeNode 11 72 14 [1,3,0,7,5,6,9,0,2,8] [13] [] t210918 = true := by
  decide +kernel
def t210917 : CertTree := (.branch false t221818 [(2,t221819)])
theorem t210917_ok : checkTreeNode 11 72 14 [1,3,0,6,5,13,12,8,2,7] [] [] t210917 = true := by
  dsimp only [t210917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221818_ok,t221819_ok]
  decide +kernel
def t210916 : CertTree := (.conflictDup 0 3 7 10)
theorem t210916_ok : checkTreeNode 11 72 14 [1,3,13,6,5,0,12,8,2,7] [] [] t210916 = true := by
  decide +kernel
def t210915 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t210915_ok : checkTreeNode 11 72 14 [1,3,0,6,5,0,12,8,2,7] [13] [] t210915 = true := by
  decide +kernel
def t210914 : CertTree := (.conflictDup 4 6 6 8)
theorem t210914_ok : checkTreeNode 11 72 14 [1,3,0,6,5,13,8,10,2,7] [] [] t210914 = true := by
  decide +kernel
def t210913 : CertTree := (.conflictDup 2 4 7 10)
theorem t210913_ok : checkTreeNode 11 72 14 [1,3,13,6,5,0,8,10,2,7] [] [] t210913 = true := by
  decide +kernel
def t210912 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t210912_ok : checkTreeNode 11 72 14 [1,3,0,6,5,0,8,10,2,7] [13] [] t210912 = true := by
  decide +kernel
def t210911 : CertTree := (.advance 7 9 t221817)
theorem t210911_ok : checkTreeNode 11 72 14 [1,3,0,6,5,8,10,12,2,7] [] [] t210911 = true := by
  dsimp only [t210911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221817_ok]
  decide +kernel
def t210910 : CertTree := (.branch false t221815 [(2,t221816)])
theorem t210910_ok : checkTreeNode 11 72 14 [1,3,0,6,5,13,12,7,2,8] [] [] t210910 = true := by
  dsimp only [t210910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221815_ok,t221816_ok]
  decide +kernel
def t210909 : CertTree := (.conflictDup 0 3 7 10)
theorem t210909_ok : checkTreeNode 11 72 14 [1,3,13,6,5,0,12,7,2,8] [] [] t210909 = true := by
  decide +kernel
def t210908 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210908_ok : checkTreeNode 11 72 14 [1,3,0,6,5,0,12,7,2,8] [13] [] t210908 = true := by
  decide +kernel
def t210907 : CertTree := (.branch false t221813 [(2,t221814)])
theorem t210907_ok : checkTreeNode 11 72 14 [1,3,0,6,5,13,8,7,2,10] [] [] t210907 = true := by
  dsimp only [t210907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221813_ok,t221814_ok]
  decide +kernel
def t210906 : CertTree := (.conflictDup 2 4 7 10)
theorem t210906_ok : checkTreeNode 11 72 14 [1,3,13,6,5,0,8,7,2,10] [] [] t210906 = true := by
  decide +kernel
def t210905 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210905_ok : checkTreeNode 11 72 14 [1,3,0,6,5,0,8,7,2,10] [13] [] t210905 = true := by
  decide +kernel
def t210904 : CertTree := (.branch false t221811 [(2,t221812)])
theorem t210904_ok : checkTreeNode 11 72 14 [1,3,0,6,5,7,9,13,2,8] [] [] t210904 = true := by
  dsimp only [t210904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221811_ok,t221812_ok]
  decide +kernel
def t210903 : CertTree := (.conflictDup 1 3 5 7)
theorem t210903_ok : checkTreeNode 11 72 14 [1,3,13,6,5,7,9,0,2,8] [] [] t210903 = true := by
  decide +kernel
def t210902 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210902_ok : checkTreeNode 11 72 14 [1,3,0,6,5,7,9,0,2,8] [13] [] t210902 = true := by
  decide +kernel
def t189733 : CertTree := (.branch false t210943 [(3,t210944),(7,t210945)])
theorem t189733_ok : checkTreeNode 11 72 13 [1,3,8,0,5,10,6,0,2,7] [] [] t189733 = true := by
  dsimp only [t189733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210943_ok,t210944_ok,t210945_ok]
  decide +kernel
def t189732 : CertTree := (.branch false t210940 [(5,t210941),(7,t210942)])
theorem t189732_ok : checkTreeNode 11 72 13 [1,3,8,10,5,0,6,0,2,7] [] [] t189732 = true := by
  dsimp only [t189732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210940_ok,t210941_ok,t210942_ok]
  decide +kernel
def t189731 : CertTree := (.branch false t210937 [(2,t210938),(5,t210939)])
theorem t189731_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,6,9,2,8] [] [] t189731 = true := by
  dsimp only [t189731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210937_ok,t210938_ok,t210939_ok]
  decide +kernel
def t189730 : CertTree := (.branch false t210934 [(2,t210935),(5,t210936)])
theorem t189730_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,6,8,2,9] [] [] t189730 = true := by
  dsimp only [t189730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210934_ok,t210935_ok,t210936_ok]
  decide +kernel
def t189729 : CertTree := (.branch false t210931 [(2,t210932),(3,t210933)])
theorem t189729_ok : checkTreeNode 11 72 13 [1,3,0,0,5,6,12,8,2,7] [] [] t189729 = true := by
  dsimp only [t189729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210931_ok,t210932_ok,t210933_ok]
  decide +kernel
def t189728 : CertTree := (.conflictDup 3 5 7 10)
theorem t189728_ok : checkTreeNode 11 72 13 [1,3,0,12,5,6,0,8,2,7] [] [] t189728 = true := by
  decide +kernel
def t189727 : CertTree := (.branch false t210928 [(3,t210929),(6,t210930)])
theorem t189727_ok : checkTreeNode 11 72 13 [1,3,12,0,5,6,0,8,2,7] [] [] t189727 = true := by
  dsimp only [t189727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210928_ok,t210929_ok,t210930_ok]
  decide +kernel
def t189726 : CertTree := (.dual 10005 [(556,p 0x1528e614728f34618830c2),(555,p 0xf1ce60e728d1c318818c2),(556,p 0x78e730b1c318818c2)] [])
theorem t189726_ok : checkTreeNode 11 72 13 [1,3,0,0,5,6,0,8,2,7] [12] [] t189726 = true := by
  decide +kernel
def t189725 : CertTree := (.conflictDup 3 6 7 10)
theorem t189725_ok : checkTreeNode 11 72 13 [1,3,0,10,5,6,8,12,2,7] [] [] t189725 = true := by
  decide +kernel
def t189724 : CertTree := (.conflictDup 1 3 3 5)
theorem t189724_ok : checkTreeNode 11 72 13 [1,3,12,10,5,6,8,0,2,7] [] [] t189724 = true := by
  decide +kernel
def t189723 : CertTree := (.dual 5 [(1,p 0x2a420e1c318818c2),(1,p 0x21080e18c4)] [])
theorem t189723_ok : checkTreeNode 11 72 13 [1,3,0,10,5,6,8,0,2,7] [12] [] t189723 = true := by
  decide +kernel
def t189722 : CertTree := (.conflictDup 4 7 7 10)
theorem t189722_ok : checkTreeNode 11 72 13 [1,3,0,8,5,6,10,12,2,7] [] [] t189722 = true := by
  decide +kernel
def t189721 : CertTree := (.conflictDup 0 3 5 7)
theorem t189721_ok : checkTreeNode 11 72 13 [1,3,12,8,5,6,10,0,2,7] [] [] t189721 = true := by
  decide +kernel
def t189720 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t189720_ok : checkTreeNode 11 72 13 [1,3,0,8,5,6,10,0,2,7] [12] [] t189720 = true := by
  decide +kernel
def t189719 : CertTree := (.branch false t210925 [(2,t210926),(3,t210927)])
theorem t189719_ok : checkTreeNode 11 72 13 [1,3,0,0,5,6,12,7,2,8] [] [] t189719 = true := by
  dsimp only [t189719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210925_ok,t210926_ok,t210927_ok]
  decide +kernel
def t189718 : CertTree := (.conflictDup 3 5 7 10)
theorem t189718_ok : checkTreeNode 11 72 13 [1,3,0,12,5,6,0,7,2,8] [] [] t189718 = true := by
  decide +kernel
def t189717 : CertTree := (.branch false t210922 [(3,t210923),(6,t210924)])
theorem t189717_ok : checkTreeNode 11 72 13 [1,3,12,0,5,6,0,7,2,8] [] [] t189717 = true := by
  dsimp only [t189717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210922_ok,t210923_ok,t210924_ok]
  decide +kernel
def t189716 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t189716_ok : checkTreeNode 11 72 13 [1,3,0,0,5,6,0,7,2,8] [12] [] t189716 = true := by
  decide +kernel
def t189715 : CertTree := (.conflictDup 3 5 7 9)
theorem t189715_ok : checkTreeNode 11 72 13 [1,3,0,9,5,6,7,12,2,8] [] [] t189715 = true := by
  decide +kernel
def t189714 : CertTree := (.advance 5 7 t210921)
theorem t189714_ok : checkTreeNode 11 72 13 [1,3,12,9,5,6,7,0,2,8] [] [] t189714 = true := by
  dsimp only [t189714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210921_ok]
  decide +kernel
def t189713 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189713_ok : checkTreeNode 11 72 13 [1,3,0,9,5,6,7,0,2,8] [12] [] t189713 = true := by
  decide +kernel
def t189712 : CertTree := (.branch false t210918 [(2,t210919),(7,t210920)])
theorem t189712_ok : checkTreeNode 11 72 13 [1,3,0,7,5,6,9,0,2,8] [] [] t189712 = true := by
  dsimp only [t189712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210918_ok,t210919_ok,t210920_ok]
  decide +kernel
def t189711 : CertTree := (.branch false t210915 [(2,t210916),(5,t210917)])
theorem t189711_ok : checkTreeNode 11 72 13 [1,3,0,6,5,0,12,8,2,7] [] [] t189711 = true := by
  dsimp only [t189711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210915_ok,t210916_ok,t210917_ok]
  decide +kernel
def t189710 : CertTree := (.conflictDup 4 6 7 10)
theorem t189710_ok : checkTreeNode 11 72 13 [1,3,0,6,5,12,0,8,2,7] [] [] t189710 = true := by
  decide +kernel
def t189709 : CertTree := (.dual 4 [(1,p 0x133c63143188)] [])
theorem t189709_ok : checkTreeNode 11 72 13 [1,3,12,6,5,0,0,8,2,7] [] [] t189709 = true := by
  decide +kernel
def t189708 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t189708_ok : checkTreeNode 11 72 13 [1,3,0,6,5,0,0,8,2,7] [12] [] t189708 = true := by
  decide +kernel
def t189707 : CertTree := (.branch false t210912 [(2,t210913),(5,t210914)])
theorem t189707_ok : checkTreeNode 11 72 13 [1,3,0,6,5,0,8,10,2,7] [] [] t189707 = true := by
  dsimp only [t189707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210912_ok,t210913_ok,t210914_ok]
  decide +kernel
def t189706 : CertTree := (.conflictDup 3 6 7 10)
theorem t189706_ok : checkTreeNode 11 72 13 [1,3,0,6,5,10,8,12,2,7] [] [] t189706 = true := by
  decide +kernel
def t189705 : CertTree := (.conflictDup 2 4 5 7)
theorem t189705_ok : checkTreeNode 11 72 13 [1,3,12,6,5,10,8,0,2,7] [] [] t189705 = true := by
  decide +kernel
def t189704 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t189704_ok : checkTreeNode 11 72 13 [1,3,0,6,5,10,8,0,2,7] [12] [] t189704 = true := by
  decide +kernel
def t189703 : CertTree := (.advance 4 6 t210911)
theorem t189703_ok : checkTreeNode 11 72 13 [1,3,0,6,5,8,10,12,2,7] [] [] t189703 = true := by
  dsimp only [t189703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210911_ok]
  decide +kernel
def t189702 : CertTree := (.conflictDup 2 4 5 7)
theorem t189702_ok : checkTreeNode 11 72 13 [1,3,12,6,5,8,10,0,2,7] [] [] t189702 = true := by
  decide +kernel
def t189701 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t189701_ok : checkTreeNode 11 72 13 [1,3,0,6,5,8,10,0,2,7] [12] [] t189701 = true := by
  decide +kernel
def t189700 : CertTree := (.branch false t210908 [(2,t210909),(5,t210910)])
theorem t189700_ok : checkTreeNode 11 72 13 [1,3,0,6,5,0,12,7,2,8] [] [] t189700 = true := by
  dsimp only [t189700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210908_ok,t210909_ok,t210910_ok]
  decide +kernel
def t189699 : CertTree := (.conflictDup 4 6 7 10)
theorem t189699_ok : checkTreeNode 11 72 13 [1,3,0,6,5,12,0,7,2,8] [] [] t189699 = true := by
  decide +kernel
def t189698 : CertTree := (.dual 3 [(1,p 0x133463143188)] [])
theorem t189698_ok : checkTreeNode 11 72 13 [1,3,12,6,5,0,0,7,2,8] [] [] t189698 = true := by
  decide +kernel
def t189697 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t189697_ok : checkTreeNode 11 72 13 [1,3,0,6,5,0,0,7,2,8] [12] [] t189697 = true := by
  decide +kernel
def t189696 : CertTree := (.branch false t210905 [(2,t210906),(5,t210907)])
theorem t189696_ok : checkTreeNode 11 72 13 [1,3,0,6,5,0,8,7,2,10] [] [] t189696 = true := by
  dsimp only [t189696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210905_ok,t210906_ok,t210907_ok]
  decide +kernel
def t189695 : CertTree := (.conflictDup 4 6 7 9)
theorem t189695_ok : checkTreeNode 11 72 13 [1,3,0,6,5,9,7,12,2,8] [] [] t189695 = true := by
  decide +kernel
def t189694 : CertTree := (.conflictDup 0 3 5 7)
theorem t189694_ok : checkTreeNode 11 72 13 [1,3,12,6,5,9,7,0,2,8] [] [] t189694 = true := by
  decide +kernel
def t189693 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189693_ok : checkTreeNode 11 72 13 [1,3,0,6,5,9,7,0,2,8] [12] [] t189693 = true := by
  decide +kernel
def t189692 : CertTree := (.branch false t210902 [(2,t210903),(7,t210904)])
theorem t189692_ok : checkTreeNode 11 72 13 [1,3,0,6,5,7,9,0,2,8] [] [] t189692 = true := by
  dsimp only [t189692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210902_ok,t210903_ok,t210904_ok]
  decide +kernel
def t159722 : CertTree := (.conflictDup 5 7 7 10)
theorem t159722_ok : checkTreeNode 11 72 12 [1,3,0,0,5,11,6,8,2,7] [] [] t159722 = true := by
  decide +kernel
def t159721 : CertTree := (.conflictDup 3 5 6 9)
theorem t159721_ok : checkTreeNode 11 72 12 [1,3,0,11,5,0,6,8,2,7] [] [] t159721 = true := by
  decide +kernel
def t159720 : CertTree := (.conflictDup 1 3 6 8)
theorem t159720_ok : checkTreeNode 11 72 12 [1,3,11,0,5,0,6,8,2,7] [] [] t159720 = true := by
  decide +kernel
def t159719 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t159719_ok : checkTreeNode 11 72 12 [1,3,0,0,5,0,6,8,2,7] [11] [] t159719 = true := by
  decide +kernel
def t159718 : CertTree := (.conflictDup 4 6 7 9)
theorem t159718_ok : checkTreeNode 11 72 12 [1,3,0,10,5,8,6,11,2,7] [] [] t159718 = true := by
  decide +kernel
def t159717 : CertTree := (.conflictDup 1 3 5 7)
theorem t159717_ok : checkTreeNode 11 72 12 [1,3,11,10,5,8,6,0,2,7] [] [] t159717 = true := by
  decide +kernel
def t159716 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159716_ok : checkTreeNode 11 72 12 [1,3,0,10,5,8,6,0,2,7] [11] [] t159716 = true := by
  decide +kernel
def t159715 : CertTree := (.conflictDup 4 6 6 8)
theorem t159715_ok : checkTreeNode 11 72 12 [1,3,0,8,5,11,6,10,2,7] [] [] t159715 = true := by
  decide +kernel
def t159714 : CertTree := (.conflictDup 2 4 7 10)
theorem t159714_ok : checkTreeNode 11 72 12 [1,3,11,8,5,0,6,10,2,7] [] [] t159714 = true := by
  decide +kernel
def t159713 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159713_ok : checkTreeNode 11 72 12 [1,3,0,8,5,0,6,10,2,7] [11] [] t159713 = true := by
  decide +kernel
def t159712 : CertTree := (.conflictDup 3 5 7 9)
theorem t159712_ok : checkTreeNode 11 72 12 [1,3,0,8,5,10,6,11,2,7] [] [] t159712 = true := by
  decide +kernel
def t159711 : CertTree := (.conflictDup 0 3 4 6)
theorem t159711_ok : checkTreeNode 11 72 12 [1,3,11,8,5,10,6,0,2,7] [] [] t159711 = true := by
  decide +kernel
def t159710 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t159710_ok : checkTreeNode 11 72 12 [1,3,0,8,5,10,6,0,2,7] [11] [] t159710 = true := by
  decide +kernel
def t159709 : CertTree := (.advance 0 3 t189733)
theorem t159709_ok : checkTreeNode 11 72 12 [1,3,8,0,5,10,6,0,2,7] [] [] t159709 = true := by
  dsimp only [t159709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189733_ok]
  decide +kernel
def t159708 : CertTree := (.advance 0 3 t189732)
theorem t159708_ok : checkTreeNode 11 72 12 [1,3,8,10,5,0,6,0,2,7] [] [] t159708 = true := by
  dsimp only [t159708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189732_ok]
  decide +kernel
def t159707 : CertTree := (.conflictDup 3 6 7 10)
theorem t159707_ok : checkTreeNode 11 72 12 [1,3,0,9,5,7,6,11,2,8] [] [] t159707 = true := by
  decide +kernel
def t159706 : CertTree := (.conflictDup 1 3 3 5)
theorem t159706_ok : checkTreeNode 11 72 12 [1,3,11,9,5,7,6,0,2,8] [] [] t159706 = true := by
  decide +kernel
def t159705 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159705_ok : checkTreeNode 11 72 12 [1,3,0,9,5,7,6,0,2,8] [11] [] t159705 = true := by
  decide +kernel
def t159704 : CertTree := (.advance 3 5 t189731)
theorem t159704_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,6,9,2,8] [] [] t159704 = true := by
  dsimp only [t159704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189731_ok]
  decide +kernel
def t159703 : CertTree := (.conflictDup 3 6 7 10)
theorem t159703_ok : checkTreeNode 11 72 12 [1,3,0,7,5,9,6,11,2,8] [] [] t159703 = true := by
  decide +kernel
def t159702 : CertTree := (.conflictDup 0 3 5 7)
theorem t159702_ok : checkTreeNode 11 72 12 [1,3,11,7,5,9,6,0,2,8] [] [] t159702 = true := by
  decide +kernel
def t159701 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159701_ok : checkTreeNode 11 72 12 [1,3,0,7,5,9,6,0,2,8] [11] [] t159701 = true := by
  decide +kernel
def t159700 : CertTree := (.advance 3 5 t189730)
theorem t159700_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,6,8,2,9] [] [] t159700 = true := by
  dsimp only [t159700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189730_ok]
  decide +kernel
def t159699 : CertTree := (.branch false t189726 [(2,t189727),(3,t189728),(6,t189729)])
theorem t159699_ok : checkTreeNode 11 72 12 [1,3,0,0,5,6,0,8,2,7] [] [] t159699 = true := by
  dsimp only [t159699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189726_ok,t189727_ok,t189728_ok,t189729_ok]
  decide +kernel
def t159698 : CertTree := (.branch false t189723 [(2,t189724),(7,t189725)])
theorem t159698_ok : checkTreeNode 11 72 12 [1,3,0,10,5,6,8,0,2,7] [] [] t159698 = true := by
  dsimp only [t159698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189723_ok,t189724_ok,t189725_ok]
  decide +kernel
def t159697 : CertTree := (.branch false t189720 [(2,t189721),(7,t189722)])
theorem t159697_ok : checkTreeNode 11 72 12 [1,3,0,8,5,6,10,0,2,7] [] [] t159697 = true := by
  dsimp only [t159697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189720_ok,t189721_ok,t189722_ok]
  decide +kernel
def t159696 : CertTree := (.branch false t189716 [(2,t189717),(3,t189718),(6,t189719)])
theorem t159696_ok : checkTreeNode 11 72 12 [1,3,0,0,5,6,0,7,2,8] [] [] t159696 = true := by
  dsimp only [t159696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189716_ok,t189717_ok,t189718_ok,t189719_ok]
  decide +kernel
def t159695 : CertTree := (.branch false t189713 [(2,t189714),(7,t189715)])
theorem t159695_ok : checkTreeNode 11 72 12 [1,3,0,9,5,6,7,0,2,8] [] [] t159695 = true := by
  dsimp only [t159695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189713_ok,t189714_ok,t189715_ok]
  decide +kernel
def t159694 : CertTree := (.advance 3 5 t189712)
theorem t159694_ok : checkTreeNode 11 72 12 [1,3,0,7,5,6,9,0,2,8] [] [] t159694 = true := by
  dsimp only [t159694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189712_ok]
  decide +kernel
def t159693 : CertTree := (.branch false t189708 [(2,t189709),(5,t189710),(6,t189711)])
theorem t159693_ok : checkTreeNode 11 72 12 [1,3,0,6,5,0,0,8,2,7] [] [] t159693 = true := by
  dsimp only [t159693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189708_ok,t189709_ok,t189710_ok,t189711_ok]
  decide +kernel
def t159692 : CertTree := (.advance 7 9 t189707)
theorem t159692_ok : checkTreeNode 11 72 12 [1,3,0,6,5,0,8,10,2,7] [] [] t159692 = true := by
  dsimp only [t159692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189707_ok]
  decide +kernel
def t159691 : CertTree := (.branch false t189704 [(2,t189705),(7,t189706)])
theorem t159691_ok : checkTreeNode 11 72 12 [1,3,0,6,5,10,8,0,2,7] [] [] t159691 = true := by
  dsimp only [t159691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189704_ok,t189705_ok,t189706_ok]
  decide +kernel
def t159690 : CertTree := (.branch false t189701 [(2,t189702),(7,t189703)])
theorem t159690_ok : checkTreeNode 11 72 12 [1,3,0,6,5,8,10,0,2,7] [] [] t159690 = true := by
  dsimp only [t159690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189701_ok,t189702_ok,t189703_ok]
  decide +kernel
def t159689 : CertTree := (.branch false t189697 [(2,t189698),(5,t189699),(6,t189700)])
theorem t159689_ok : checkTreeNode 11 72 12 [1,3,0,6,5,0,0,7,2,8] [] [] t159689 = true := by
  dsimp only [t159689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189697_ok,t189698_ok,t189699_ok,t189700_ok]
  decide +kernel
def t159688 : CertTree := (.advance 8 10 t189696)
theorem t159688_ok : checkTreeNode 11 72 12 [1,3,0,6,5,0,8,7,2,10] [] [] t159688 = true := by
  dsimp only [t159688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189696_ok]
  decide +kernel
def t159687 : CertTree := (.branch false t189693 [(2,t189694),(7,t189695)])
theorem t159687_ok : checkTreeNode 11 72 12 [1,3,0,6,5,9,7,0,2,8] [] [] t159687 = true := by
  dsimp only [t159687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189693_ok,t189694_ok,t189695_ok]
  decide +kernel
def t159686 : CertTree := (.advance 4 6 t189692)
theorem t159686_ok : checkTreeNode 11 72 12 [1,3,0,6,5,7,9,0,2,8] [] [] t159686 = true := by
  dsimp only [t159686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189692_ok]
  decide +kernel
def t123329 : CertTree := (.branch false t159719 [(2,t159720),(3,t159721),(5,t159722)])
theorem t123329_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,6,8,2,7] [] [] t123329 = true := by
  dsimp only [t123329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159719_ok,t159720_ok,t159721_ok,t159722_ok]
  decide +kernel
def t123328 : CertTree := (.conflictDup 4 7 7 10)
theorem t123328_ok : checkTreeNode 11 72 11 [1,3,0,0,5,8,6,10,2,7] [] [] t123328 = true := by
  decide +kernel
def t123327 : CertTree := (.branch false t159716 [(2,t159717),(7,t159718)])
theorem t123327_ok : checkTreeNode 11 72 11 [1,3,0,10,5,8,6,0,2,7] [] [] t123327 = true := by
  dsimp only [t123327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159716_ok,t159717_ok,t159718_ok]
  decide +kernel
def t123326 : CertTree := (.conflictDup 0 3 5 7)
theorem t123326_ok : checkTreeNode 11 72 11 [1,3,10,0,5,8,6,0,2,7] [] [] t123326 = true := by
  decide +kernel
def t123325 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t123325_ok : checkTreeNode 11 72 11 [1,3,0,0,5,8,6,0,2,7] [10] [] t123325 = true := by
  decide +kernel
def t123324 : CertTree := (.branch false t159713 [(2,t159714),(5,t159715)])
theorem t123324_ok : checkTreeNode 11 72 11 [1,3,0,8,5,0,6,10,2,7] [] [] t123324 = true := by
  dsimp only [t123324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159713_ok,t159714_ok,t159715_ok]
  decide +kernel
def t123323 : CertTree := (.branch false t159710 [(2,t159711),(7,t159712)])
theorem t123323_ok : checkTreeNode 11 72 11 [1,3,0,8,5,10,6,0,2,7] [] [] t123323 = true := by
  dsimp only [t123323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159710_ok,t159711_ok,t159712_ok]
  decide +kernel
def t123322 : CertTree := (.conflictDup 1 3 3 5)
theorem t123322_ok : checkTreeNode 11 72 11 [1,3,10,8,5,0,6,0,2,7] [] [] t123322 = true := by
  decide +kernel
def t123321 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t123321_ok : checkTreeNode 11 72 11 [1,3,0,8,5,0,6,0,2,7] [10] [] t123321 = true := by
  decide +kernel
def t123320 : CertTree := (.conflictDup 0 3 7 9)
theorem t123320_ok : checkTreeNode 11 72 11 [1,3,8,0,5,0,6,10,2,7] [] [] t123320 = true := by
  decide +kernel
def t123319 : CertTree := (.advance 1 3 t159709)
theorem t123319_ok : checkTreeNode 11 72 11 [1,3,8,0,5,10,6,0,2,7] [] [] t123319 = true := by
  dsimp only [t123319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159709_ok]
  decide +kernel
def t123318 : CertTree := (.advance 1 3 t159708)
theorem t123318_ok : checkTreeNode 11 72 11 [1,3,8,10,5,0,6,0,2,7] [] [] t123318 = true := by
  dsimp only [t123318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159708_ok]
  decide +kernel
def t123317 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t123317_ok : checkTreeNode 11 72 11 [1,3,8,0,5,0,6,0,2,7] [10] [] t123317 = true := by
  decide +kernel
def t123316 : CertTree := (.branch false t159705 [(2,t159706),(7,t159707)])
theorem t123316_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,6,0,2,8] [] [] t123316 = true := by
  dsimp only [t123316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159705_ok,t159706_ok,t159707_ok]
  decide +kernel
def t123315 : CertTree := (.advance 7 9 t159704)
theorem t123315_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,6,9,2,8] [] [] t123315 = true := by
  dsimp only [t123315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159704_ok]
  decide +kernel
def t123314 : CertTree := (.branch false t159701 [(2,t159702),(7,t159703)])
theorem t123314_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,6,0,2,8] [] [] t123314 = true := by
  dsimp only [t123314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159701_ok,t159702_ok,t159703_ok]
  decide +kernel
def t123313 : CertTree := (.advance 8 10 t159700)
theorem t123313_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,6,8,2,9] [] [] t123313 = true := by
  dsimp only [t123313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159700_ok]
  decide +kernel
def t123312 : CertTree := (.conflictDup 3 5 7 9)
theorem t123312_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,6,10,2,9] [] [] t123312 = true := by
  decide +kernel
def t123311 : CertTree := (.conflictDup 0 3 5 7)
theorem t123311_ok : checkTreeNode 11 72 11 [1,3,10,7,5,8,6,0,2,9] [] [] t123311 = true := by
  decide +kernel
def t123310 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t123310_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,6,0,2,9] [10] [] t123310 = true := by
  decide +kernel
def t123309 : CertTree := (.advance 4 6 t159699)
theorem t123309_ok : checkTreeNode 11 72 11 [1,3,0,0,5,6,0,8,2,7] [] [] t123309 = true := by
  dsimp only [t123309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159699_ok]
  decide +kernel
def t123308 : CertTree := (.conflictDup 4 7 7 10)
theorem t123308_ok : checkTreeNode 11 72 11 [1,3,0,0,5,6,8,10,2,7] [] [] t123308 = true := by
  decide +kernel
def t123307 : CertTree := (.advance 4 6 t159698)
theorem t123307_ok : checkTreeNode 11 72 11 [1,3,0,10,5,6,8,0,2,7] [] [] t123307 = true := by
  dsimp only [t123307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159698_ok]
  decide +kernel
def t123306 : CertTree := (.conflictDup 0 3 5 7)
theorem t123306_ok : checkTreeNode 11 72 11 [1,3,10,0,5,6,8,0,2,7] [] [] t123306 = true := by
  decide +kernel
def t123305 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t123305_ok : checkTreeNode 11 72 11 [1,3,0,0,5,6,8,0,2,7] [10] [] t123305 = true := by
  decide +kernel
def t123304 : CertTree := (.conflictDup 3 6 7 10)
theorem t123304_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,0,10,2,7] [] [] t123304 = true := by
  decide +kernel
def t123303 : CertTree := (.advance 4 6 t159697)
theorem t123303_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,10,0,2,7] [] [] t123303 = true := by
  dsimp only [t123303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159697_ok]
  decide +kernel
def t123302 : CertTree := (.conflictDup 1 3 3 5)
theorem t123302_ok : checkTreeNode 11 72 11 [1,3,10,8,5,6,0,0,2,7] [] [] t123302 = true := by
  decide +kernel
def t123301 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t123301_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,0,0,2,7] [10] [] t123301 = true := by
  decide +kernel
def t123300 : CertTree := (.advance 4 6 t159696)
theorem t123300_ok : checkTreeNode 11 72 11 [1,3,0,0,5,6,0,7,2,8] [] [] t123300 = true := by
  dsimp only [t123300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159696_ok]
  decide +kernel
def t123299 : CertTree := (.conflictDup 3 6 7 10)
theorem t123299_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,0,7,2,10] [] [] t123299 = true := by
  decide +kernel
def t123298 : CertTree := (.conflictDup 3 6 6 9)
theorem t123298_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,10,7,2,0] [] [] t123298 = true := by
  decide +kernel
def t123297 : CertTree := (.conflictDup 1 3 3 5)
theorem t123297_ok : checkTreeNode 11 72 11 [1,3,10,8,5,6,0,7,2,0] [] [] t123297 = true := by
  decide +kernel
def t123296 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123296_ok : checkTreeNode 11 72 11 [1,3,0,8,5,6,0,7,2,0] [10] [] t123296 = true := by
  decide +kernel
def t123295 : CertTree := (.advance 4 6 t159695)
theorem t123295_ok : checkTreeNode 11 72 11 [1,3,0,9,5,6,7,0,2,8] [] [] t123295 = true := by
  dsimp only [t123295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159695_ok]
  decide +kernel
def t123294 : CertTree := (.advance 4 6 t159694)
theorem t123294_ok : checkTreeNode 11 72 11 [1,3,0,7,5,6,9,0,2,8] [] [] t123294 = true := by
  dsimp only [t123294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159694_ok]
  decide +kernel
def t123293 : CertTree := (.advance 3 5 t159693)
theorem t123293_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,0,8,2,7] [] [] t123293 = true := by
  dsimp only [t123293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159693_ok]
  decide +kernel
def t123292 : CertTree := (.advance 3 5 t159692)
theorem t123292_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,8,10,2,7] [] [] t123292 = true := by
  dsimp only [t123292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159692_ok]
  decide +kernel
def t123291 : CertTree := (.advance 3 5 t159691)
theorem t123291_ok : checkTreeNode 11 72 11 [1,3,0,6,5,10,8,0,2,7] [] [] t123291 = true := by
  dsimp only [t123291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159691_ok]
  decide +kernel
def t123290 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t123290_ok : checkTreeNode 11 72 11 [1,3,10,6,5,0,8,0,2,7] [] [] t123290 = true := by
  decide +kernel
def t123289 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t123289_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,8,0,2,7] [10] [] t123289 = true := by
  decide +kernel
def t123288 : CertTree := (.conflictDup 3 6 7 10)
theorem t123288_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,0,10,2,7] [] [] t123288 = true := by
  decide +kernel
def t123287 : CertTree := (.advance 3 5 t159690)
theorem t123287_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,10,0,2,7] [] [] t123287 = true := by
  dsimp only [t123287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159690_ok]
  decide +kernel
def t123286 : CertTree := (.conflictDup 1 3 4 6)
theorem t123286_ok : checkTreeNode 11 72 11 [1,3,10,6,5,8,0,0,2,7] [] [] t123286 = true := by
  decide +kernel
def t123285 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t123285_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,0,0,2,7] [10] [] t123285 = true := by
  decide +kernel
def t123284 : CertTree := (.advance 3 5 t159689)
theorem t123284_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,0,7,2,8] [] [] t123284 = true := by
  dsimp only [t123284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159689_ok]
  decide +kernel
def t123283 : CertTree := (.advance 3 5 t159688)
theorem t123283_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,8,7,2,10] [] [] t123283 = true := by
  dsimp only [t123283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159688_ok]
  decide +kernel
def t123282 : CertTree := (.conflictDup 4 6 6 8)
theorem t123282_ok : checkTreeNode 11 72 11 [1,3,0,6,5,10,8,7,2,0] [] [] t123282 = true := by
  decide +kernel
def t123281 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca9062873103186),(2,p 0xa94a48a520528e4473143188),(2,p 0x2a529229481e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t123281_ok : checkTreeNode 11 72 11 [1,3,10,6,5,0,8,7,2,0] [] [] t123281 = true := by
  decide +kernel
def t123280 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t123280_ok : checkTreeNode 11 72 11 [1,3,0,6,5,0,8,7,2,0] [10] [] t123280 = true := by
  decide +kernel
def t123279 : CertTree := (.conflictDup 3 6 7 10)
theorem t123279_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,0,7,2,10] [] [] t123279 = true := by
  decide +kernel
def t123278 : CertTree := (.conflictDup 3 6 6 9)
theorem t123278_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,10,7,2,0] [] [] t123278 = true := by
  decide +kernel
def t123277 : CertTree := (.conflictDup 1 3 4 6)
theorem t123277_ok : checkTreeNode 11 72 11 [1,3,10,6,5,8,0,7,2,0] [] [] t123277 = true := by
  decide +kernel
def t123276 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123276_ok : checkTreeNode 11 72 11 [1,3,0,6,5,8,0,7,2,0] [10] [] t123276 = true := by
  decide +kernel
def t123275 : CertTree := (.advance 3 5 t159687)
theorem t123275_ok : checkTreeNode 11 72 11 [1,3,0,6,5,9,7,0,2,8] [] [] t123275 = true := by
  dsimp only [t123275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159687_ok]
  decide +kernel
def t123274 : CertTree := (.advance 3 5 t159686)
theorem t123274_ok : checkTreeNode 11 72 11 [1,3,0,6,5,7,9,0,2,8] [] [] t123274 = true := by
  dsimp only [t123274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159686_ok]
  decide +kernel
def t84664 : CertTree := (.advance 7 9 t123329)
theorem t84664_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,6,8,2,7] [] [] t84664 = true := by
  dsimp only [t84664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123329_ok]
  decide +kernel
def t84663 : CertTree := (.branch false t123325 [(2,t123326),(3,t123327),(7,t123328)])
theorem t84663_ok : checkTreeNode 11 72 10 [1,3,0,0,5,8,6,0,2,7] [] [] t84663 = true := by
  dsimp only [t84663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123325_ok,t123326_ok,t123327_ok,t123328_ok]
  decide +kernel
def t84662 : CertTree := (.branch false t123321 [(2,t123322),(5,t123323),(7,t123324)])
theorem t84662_ok : checkTreeNode 11 72 10 [1,3,0,8,5,0,6,0,2,7] [] [] t84662 = true := by
  dsimp only [t84662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123321_ok,t123322_ok,t123323_ok,t123324_ok]
  decide +kernel
def t84661 : CertTree := (.branch false t123317 [(3,t123318),(5,t123319),(7,t123320)])
theorem t84661_ok : checkTreeNode 11 72 10 [1,3,8,0,5,0,6,0,2,7] [] [] t84661 = true := by
  dsimp only [t84661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123317_ok,t123318_ok,t123319_ok,t123320_ok]
  decide +kernel
def t84660 : CertTree := (.dual 5 [(1,p 0xb24318818c2),(1,p 0x1618c6)] [])
theorem t84660_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,6,9,2,8] [] [] t84660 = true := by
  decide +kernel
def t84659 : CertTree := (.advance 8 10 t123316)
theorem t84659_ok : checkTreeNode 11 72 10 [1,3,0,9,5,7,6,0,2,8] [] [] t84659 = true := by
  dsimp only [t84659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123316_ok]
  decide +kernel
def t84658 : CertTree := (.conflictDup 0 3 5 7)
theorem t84658_ok : checkTreeNode 11 72 10 [1,3,9,0,5,7,6,0,2,8] [] [] t84658 = true := by
  decide +kernel
def t84657 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t84657_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,6,0,2,8] [9] [] t84657 = true := by
  decide +kernel
def t84656 : CertTree := (.advance 8 10 t123315)
theorem t84656_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,6,9,2,8] [] [] t84656 = true := by
  dsimp only [t84656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123315_ok]
  decide +kernel
def t84655 : CertTree := (.advance 8 10 t123314)
theorem t84655_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,6,0,2,8] [] [] t84655 = true := by
  dsimp only [t84655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123314_ok]
  decide +kernel
def t84654 : CertTree := (.conflictDup 1 3 3 5)
theorem t84654_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,6,0,2,8] [] [] t84654 = true := by
  decide +kernel
def t84653 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t84653_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,6,0,2,8] [9] [] t84653 = true := by
  decide +kernel
def t84652 : CertTree := (.advance 7 9 t123313)
theorem t84652_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,6,8,2,9] [] [] t84652 = true := by
  dsimp only [t84652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123313_ok]
  decide +kernel
def t84651 : CertTree := (.conflictDup 4 6 6 8)
theorem t84651_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,6,8,2,0] [] [] t84651 = true := by
  decide +kernel
def t84650 : CertTree := (.conflictDup 2 4 6 9)
theorem t84650_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,6,8,2,0] [] [] t84650 = true := by
  decide +kernel
def t84649 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t84649_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,6,8,2,0] [9] [] t84649 = true := by
  decide +kernel
def t84648 : CertTree := (.branch false t123310 [(2,t123311),(7,t123312)])
theorem t84648_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,6,0,2,9] [] [] t84648 = true := by
  dsimp only [t84648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123310_ok,t123311_ok,t123312_ok]
  decide +kernel
def t84647 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84647_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,6,9,2,0] [] [] t84647 = true := by
  decide +kernel
def t84646 : CertTree := (.conflictDup 1 4 4 7)
theorem t84646_ok : checkTreeNode 11 72 10 [1,3,9,7,5,8,6,0,2,0] [] [] t84646 = true := by
  decide +kernel
def t84645 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84645_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,6,0,2,0] [9] [] t84645 = true := by
  decide +kernel
def t84644 : CertTree := (.advance 7 9 t123309)
theorem t84644_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,0,8,2,7] [] [] t84644 = true := by
  dsimp only [t84644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123309_ok]
  decide +kernel
def t84643 : CertTree := (.branch false t123305 [(2,t123306),(3,t123307),(7,t123308)])
theorem t84643_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,8,0,2,7] [] [] t84643 = true := by
  dsimp only [t84643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123305_ok,t123306_ok,t123307_ok,t123308_ok]
  decide +kernel
def t84642 : CertTree := (.branch false t123301 [(2,t123302),(6,t123303),(7,t123304)])
theorem t84642_ok : checkTreeNode 11 72 10 [1,3,0,8,5,6,0,0,2,7] [] [] t84642 = true := by
  dsimp only [t84642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123301_ok,t123302_ok,t123303_ok,t123304_ok]
  decide +kernel
def t84641 : CertTree := (.advance 8 10 t123300)
theorem t84641_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,0,7,2,8] [] [] t84641 = true := by
  dsimp only [t84641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123300_ok]
  decide +kernel
def t84640 : CertTree := (.branch false t123296 [(2,t123297),(6,t123298),(9,t123299)])
theorem t84640_ok : checkTreeNode 11 72 10 [1,3,0,8,5,6,0,7,2,0] [] [] t84640 = true := by
  dsimp only [t84640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123296_ok,t123297_ok,t123298_ok,t123299_ok]
  decide +kernel
def t84639 : CertTree := (.conflictDup 4 6 7 9)
theorem t84639_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,7,9,2,8] [] [] t84639 = true := by
  decide +kernel
def t84638 : CertTree := (.advance 8 10 t123295)
theorem t84638_ok : checkTreeNode 11 72 10 [1,3,0,9,5,6,7,0,2,8] [] [] t84638 = true := by
  dsimp only [t84638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123295_ok]
  decide +kernel
def t84637 : CertTree := (.conflictDup 0 3 5 7)
theorem t84637_ok : checkTreeNode 11 72 10 [1,3,9,0,5,6,7,0,2,8] [] [] t84637 = true := by
  decide +kernel
def t84636 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t84636_ok : checkTreeNode 11 72 10 [1,3,0,0,5,6,7,0,2,8] [9] [] t84636 = true := by
  decide +kernel
def t84635 : CertTree := (.conflictDup 4 6 7 9)
theorem t84635_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,0,9,2,8] [] [] t84635 = true := by
  decide +kernel
def t84634 : CertTree := (.advance 8 10 t123294)
theorem t84634_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,9,0,2,8] [] [] t84634 = true := by
  dsimp only [t84634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123294_ok]
  decide +kernel
def t84633 : CertTree := (.conflictDup 1 3 3 5)
theorem t84633_ok : checkTreeNode 11 72 10 [1,3,9,7,5,6,0,0,2,8] [] [] t84633 = true := by
  decide +kernel
def t84632 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t84632_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,0,0,2,8] [9] [] t84632 = true := by
  decide +kernel
def t84631 : CertTree := (.conflictDup 4 6 8 10)
theorem t84631_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,0,8,2,9] [] [] t84631 = true := by
  decide +kernel
def t84630 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84630_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,9,8,2,0] [] [] t84630 = true := by
  decide +kernel
def t84629 : CertTree := (.conflictDup 1 3 3 5)
theorem t84629_ok : checkTreeNode 11 72 10 [1,3,9,7,5,6,0,8,2,0] [] [] t84629 = true := by
  decide +kernel
def t84628 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t84628_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,0,8,2,0] [9] [] t84628 = true := by
  decide +kernel
def t84627 : CertTree := (.conflictDup 4 6 8 10)
theorem t84627_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,8,0,2,9] [] [] t84627 = true := by
  decide +kernel
def t84626 : CertTree := (.conflictDup 4 6 7 9)
theorem t84626_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,8,9,2,0] [] [] t84626 = true := by
  decide +kernel
def t84625 : CertTree := (.conflictDup 1 4 4 7)
theorem t84625_ok : checkTreeNode 11 72 10 [1,3,9,7,5,6,8,0,2,0] [] [] t84625 = true := by
  decide +kernel
def t84624 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84624_ok : checkTreeNode 11 72 10 [1,3,0,7,5,6,8,0,2,0] [9] [] t84624 = true := by
  decide +kernel
def t84623 : CertTree := (.advance 7 9 t123293)
theorem t84623_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,0,8,2,7] [] [] t84623 = true := by
  dsimp only [t84623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123293_ok]
  decide +kernel
def t84622 : CertTree := (.branch false t123289 [(2,t123290),(5,t123291),(7,t123292)])
theorem t84622_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,8,0,2,7] [] [] t84622 = true := by
  dsimp only [t84622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123289_ok,t123290_ok,t123291_ok,t123292_ok]
  decide +kernel
def t84621 : CertTree := (.branch false t123285 [(2,t123286),(6,t123287),(7,t123288)])
theorem t84621_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,0,0,2,7] [] [] t84621 = true := by
  dsimp only [t84621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123285_ok,t123286_ok,t123287_ok,t123288_ok]
  decide +kernel
def t84620 : CertTree := (.advance 8 10 t123284)
theorem t84620_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,0,7,2,8] [] [] t84620 = true := by
  dsimp only [t84620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123284_ok]
  decide +kernel
def t84619 : CertTree := (.branch false t123280 [(2,t123281),(5,t123282),(9,t123283)])
theorem t84619_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,8,7,2,0] [] [] t84619 = true := by
  dsimp only [t84619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123280_ok,t123281_ok,t123282_ok,t123283_ok]
  decide +kernel
def t84618 : CertTree := (.branch false t123276 [(2,t123277),(6,t123278),(9,t123279)])
theorem t84618_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,0,7,2,0] [] [] t84618 = true := by
  dsimp only [t84618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123276_ok,t123277_ok,t123278_ok,t123279_ok]
  decide +kernel
def t84617 : CertTree := (.conflictDup 3 5 7 9)
theorem t84617_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,7,9,2,8] [] [] t84617 = true := by
  decide +kernel
def t84616 : CertTree := (.advance 8 10 t123275)
theorem t84616_ok : checkTreeNode 11 72 10 [1,3,0,6,5,9,7,0,2,8] [] [] t84616 = true := by
  dsimp only [t84616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123275_ok]
  decide +kernel
def t84615 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t84615_ok : checkTreeNode 11 72 10 [1,3,9,6,5,0,7,0,2,8] [] [] t84615 = true := by
  decide +kernel
def t84614 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t84614_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,7,0,2,8] [9] [] t84614 = true := by
  decide +kernel
def t84613 : CertTree := (.conflictDup 3 5 8 10)
theorem t84613_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,7,8,2,9] [] [] t84613 = true := by
  decide +kernel
def t84612 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84612_ok : checkTreeNode 11 72 10 [1,3,0,6,5,9,7,8,2,0] [] [] t84612 = true := by
  decide +kernel
def t84611 : CertTree := (.conflictDup 2 4 6 8)
theorem t84611_ok : checkTreeNode 11 72 10 [1,3,9,6,5,0,7,8,2,0] [] [] t84611 = true := by
  decide +kernel
def t84610 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t84610_ok : checkTreeNode 11 72 10 [1,3,0,6,5,0,7,8,2,0] [9] [] t84610 = true := by
  decide +kernel
def t84609 : CertTree := (.conflictDup 3 5 8 10)
theorem t84609_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,7,0,2,9] [] [] t84609 = true := by
  decide +kernel
def t84608 : CertTree := (.conflictDup 3 5 7 9)
theorem t84608_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,7,9,2,0] [] [] t84608 = true := by
  decide +kernel
def t84607 : CertTree := (.conflictDup 2 4 5 7)
theorem t84607_ok : checkTreeNode 11 72 10 [1,3,9,6,5,8,7,0,2,0] [] [] t84607 = true := by
  decide +kernel
def t84606 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84606_ok : checkTreeNode 11 72 10 [1,3,0,6,5,8,7,0,2,0] [9] [] t84606 = true := by
  decide +kernel
def t84605 : CertTree := (.conflictDup 3 5 7 9)
theorem t84605_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,0,9,2,8] [] [] t84605 = true := by
  decide +kernel
def t84604 : CertTree := (.advance 8 10 t123274)
theorem t84604_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,9,0,2,8] [] [] t84604 = true := by
  dsimp only [t84604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123274_ok]
  decide +kernel
def t84603 : CertTree := (.conflictDup 1 3 4 6)
theorem t84603_ok : checkTreeNode 11 72 10 [1,3,9,6,5,7,0,0,2,8] [] [] t84603 = true := by
  decide +kernel
def t84602 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t84602_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,0,0,2,8] [9] [] t84602 = true := by
  decide +kernel
def t84601 : CertTree := (.conflictDup 3 5 8 10)
theorem t84601_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,0,8,2,9] [] [] t84601 = true := by
  decide +kernel
def t84600 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84600_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,9,8,2,0] [] [] t84600 = true := by
  decide +kernel
def t84599 : CertTree := (.conflictDup 1 3 4 6)
theorem t84599_ok : checkTreeNode 11 72 10 [1,3,9,6,5,7,0,8,2,0] [] [] t84599 = true := by
  decide +kernel
def t84598 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t84598_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,0,8,2,0] [9] [] t84598 = true := by
  decide +kernel
def t84597 : CertTree := (.conflictDup 3 5 8 10)
theorem t84597_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,8,0,2,9] [] [] t84597 = true := by
  decide +kernel
def t84596 : CertTree := (.conflictDup 3 5 7 9)
theorem t84596_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,8,9,2,0] [] [] t84596 = true := by
  decide +kernel
def t84595 : CertTree := (.conflictDup 2 4 5 7)
theorem t84595_ok : checkTreeNode 11 72 10 [1,3,9,6,5,7,8,0,2,0] [] [] t84595 = true := by
  decide +kernel
def t84594 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84594_ok : checkTreeNode 11 72 10 [1,3,0,6,5,7,8,0,2,0] [9] [] t84594 = true := by
  decide +kernel
def t50609 : CertTree := (.advance 8 10 t84664)
theorem t50609_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,6,8,2,7] [] [] t50609 = true := by
  dsimp only [t50609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84664_ok]
  decide +kernel
def t50608 : CertTree := (.advance 8 10 t84663)
theorem t50608_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,6,0,2,7] [] [] t50608 = true := by
  dsimp only [t50608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84663_ok]
  decide +kernel
def t50607 : CertTree := (.advance 8 10 t84662)
theorem t50607_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,6,0,2,7] [] [] t50607 = true := by
  dsimp only [t50607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84662_ok]
  decide +kernel
def t50606 : CertTree := (.advance 8 10 t84661)
theorem t50606_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,6,0,2,7] [] [] t50606 = true := by
  dsimp only [t50606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84661_ok]
  decide +kernel
def t50605 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t50605_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,6,0,2,7] [8] [] t50605 = true := by
  decide +kernel
def t50604 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t50604_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,6,7,2,8] [] [] t50604 = true := by
  decide +kernel
def t50603 : CertTree := (.conflictDup 4 6 6 8)
theorem t50603_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,6,7,2,0] [] [] t50603 = true := by
  decide +kernel
def t50602 : CertTree := (.conflictDup 3 5 6 8)
theorem t50602_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,6,7,2,0] [] [] t50602 = true := by
  decide +kernel
def t50601 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c931468c41852082902),(3,p 0x54a52452903463142908),(3,p 0x5294)] [])
theorem t50601_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,6,7,2,0] [] [] t50601 = true := by
  decide +kernel
def t50600 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t50600_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,6,7,2,0] [8] [] t50600 = true := by
  decide +kernel
def t50599 : CertTree := (.branch false t84657 [(2,t84658),(3,t84659),(7,t84660)])
theorem t50599_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,6,0,2,8] [] [] t50599 = true := by
  dsimp only [t50599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84657_ok,t84658_ok,t84659_ok,t84660_ok]
  decide +kernel
def t50598 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t50598_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,6,8,2,0] [] [] t50598 = true := by
  decide +kernel
def t50597 : CertTree := (.conflictDup 3 5 5 7)
theorem t50597_ok : checkTreeNode 11 72 9 [1,3,0,8,5,7,6,0,2,0] [] [] t50597 = true := by
  decide +kernel
def t50596 : CertTree := (.conflictDup 0 3 4 6)
theorem t50596_ok : checkTreeNode 11 72 9 [1,3,8,0,5,7,6,0,2,0] [] [] t50596 = true := by
  decide +kernel
def t50595 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t50595_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,6,0,2,0] [8] [] t50595 = true := by
  decide +kernel
def t50594 : CertTree := (.branch false t84653 [(2,t84654),(5,t84655),(7,t84656)])
theorem t50594_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,6,0,2,8] [] [] t50594 = true := by
  dsimp only [t50594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84653_ok,t84654_ok,t84655_ok,t84656_ok]
  decide +kernel
def t50593 : CertTree := (.branch false t84649 [(2,t84650),(5,t84651),(9,t84652)])
theorem t50593_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,6,8,2,0] [] [] t50593 = true := by
  dsimp only [t50593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84649_ok,t84650_ok,t84651_ok,t84652_ok]
  decide +kernel
def t50592 : CertTree := (.branch false t84645 [(2,t84646),(7,t84647),(9,t84648)])
theorem t50592_ok : checkTreeNode 11 72 9 [1,3,0,7,5,8,6,0,2,0] [] [] t50592 = true := by
  dsimp only [t50592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84645_ok,t84646_ok,t84647_ok,t84648_ok]
  decide +kernel
def t50591 : CertTree := (.conflictDup 0 3 3 5)
theorem t50591_ok : checkTreeNode 11 72 9 [1,3,8,7,5,0,6,0,2,0] [] [] t50591 = true := by
  decide +kernel
def t50590 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t50590_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,6,0,2,0] [8] [] t50590 = true := by
  decide +kernel
def t50589 : CertTree := (.conflictDup 1 3 8 10)
theorem t50589_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,6,0,2,8] [] [] t50589 = true := by
  decide +kernel
def t50588 : CertTree := (.conflictDup 1 3 7 9)
theorem t50588_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,6,8,2,0] [] [] t50588 = true := by
  decide +kernel
def t50587 : CertTree := (.dual 10004 [(417,p 0xa94a495290712830941478e41862083102),(1666,p 0xa94a4894202108),(2500,p 0xa94a4884202108)] [])
theorem t50587_ok : checkTreeNode 11 72 9 [1,3,7,0,5,8,6,0,2,0] [] [] t50587 = true := by
  decide +kernel
def t50586 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c98e62873103986),(1153,p 0x1529492a4a0e4463143188),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t50586_ok : checkTreeNode 11 72 9 [1,3,7,8,5,0,6,0,2,0] [] [] t50586 = true := by
  decide +kernel
def t50585 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t50585_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,6,0,2,0] [8] [] t50585 = true := by
  decide +kernel
def t50584 : CertTree := (.advance 8 10 t84644)
theorem t50584_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,0,8,2,7] [] [] t50584 = true := by
  dsimp only [t50584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84644_ok]
  decide +kernel
def t50583 : CertTree := (.advance 8 10 t84643)
theorem t50583_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,8,0,2,7] [] [] t50583 = true := by
  dsimp only [t50583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84643_ok]
  decide +kernel
def t50582 : CertTree := (.advance 8 10 t84642)
theorem t50582_ok : checkTreeNode 11 72 9 [1,3,0,8,5,6,0,0,2,7] [] [] t50582 = true := by
  dsimp only [t50582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84642_ok]
  decide +kernel
def t50581 : CertTree := (.conflictDup 1 3 4 6)
theorem t50581_ok : checkTreeNode 11 72 9 [1,3,8,0,5,6,0,0,2,7] [] [] t50581 = true := by
  decide +kernel
def t50580 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t50580_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,0,0,2,7] [8] [] t50580 = true := by
  decide +kernel
def t50579 : CertTree := (.advance 7 9 t84641)
theorem t50579_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,0,7,2,8] [] [] t50579 = true := by
  dsimp only [t50579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84641_ok]
  decide +kernel
def t50578 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t50578_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,8,7,2,0] [] [] t50578 = true := by
  decide +kernel
def t50577 : CertTree := (.advance 7 9 t84640)
theorem t50577_ok : checkTreeNode 11 72 9 [1,3,0,8,5,6,0,7,2,0] [] [] t50577 = true := by
  dsimp only [t50577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84640_ok]
  decide +kernel
def t50576 : CertTree := (.conflictDup 1 3 4 6)
theorem t50576_ok : checkTreeNode 11 72 9 [1,3,8,0,5,6,0,7,2,0] [] [] t50576 = true := by
  decide +kernel
def t50575 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t50575_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,0,7,2,0] [8] [] t50575 = true := by
  decide +kernel
def t50574 : CertTree := (.branch false t84636 [(2,t84637),(3,t84638),(7,t84639)])
theorem t50574_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,7,0,2,8] [] [] t50574 = true := by
  dsimp only [t50574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84636_ok,t84637_ok,t84638_ok,t84639_ok]
  decide +kernel
def t50573 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t50573_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,7,8,2,0] [] [] t50573 = true := by
  decide +kernel
def t50572 : CertTree := (.conflictDup 3 5 5 7)
theorem t50572_ok : checkTreeNode 11 72 9 [1,3,0,8,5,6,7,0,2,0] [] [] t50572 = true := by
  decide +kernel
def t50571 : CertTree := (.conflictDup 1 3 4 6)
theorem t50571_ok : checkTreeNode 11 72 9 [1,3,8,0,5,6,7,0,2,0] [] [] t50571 = true := by
  decide +kernel
def t50570 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t50570_ok : checkTreeNode 11 72 9 [1,3,0,0,5,6,7,0,2,0] [8] [] t50570 = true := by
  decide +kernel
def t50569 : CertTree := (.branch false t84632 [(2,t84633),(6,t84634),(7,t84635)])
theorem t50569_ok : checkTreeNode 11 72 9 [1,3,0,7,5,6,0,0,2,8] [] [] t50569 = true := by
  dsimp only [t50569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84632_ok,t84633_ok,t84634_ok,t84635_ok]
  decide +kernel
def t50568 : CertTree := (.branch false t84628 [(2,t84629),(6,t84630),(9,t84631)])
theorem t50568_ok : checkTreeNode 11 72 9 [1,3,0,7,5,6,0,8,2,0] [] [] t50568 = true := by
  dsimp only [t50568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84628_ok,t84629_ok,t84630_ok,t84631_ok]
  decide +kernel
def t50567 : CertTree := (.branch false t84624 [(2,t84625),(7,t84626),(9,t84627)])
theorem t50567_ok : checkTreeNode 11 72 9 [1,3,0,7,5,6,8,0,2,0] [] [] t50567 = true := by
  dsimp only [t50567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84624_ok,t84625_ok,t84626_ok,t84627_ok]
  decide +kernel
def t50566 : CertTree := (.conflictDup 1 3 4 6)
theorem t50566_ok : checkTreeNode 11 72 9 [1,3,8,7,5,6,0,0,2,0] [] [] t50566 = true := by
  decide +kernel
def t50565 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t50565_ok : checkTreeNode 11 72 9 [1,3,0,7,5,6,0,0,2,0] [8] [] t50565 = true := by
  decide +kernel
def t50564 : CertTree := (.advance 8 10 t84623)
theorem t50564_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,0,8,2,7] [] [] t50564 = true := by
  dsimp only [t50564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84623_ok]
  decide +kernel
def t50563 : CertTree := (.advance 8 10 t84622)
theorem t50563_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,8,0,2,7] [] [] t50563 = true := by
  dsimp only [t50563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84622_ok]
  decide +kernel
def t50562 : CertTree := (.advance 8 10 t84621)
theorem t50562_ok : checkTreeNode 11 72 9 [1,3,0,6,5,8,0,0,2,7] [] [] t50562 = true := by
  dsimp only [t50562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84621_ok]
  decide +kernel
def t50561 : CertTree := (.conflictDup 1 3 3 5)
theorem t50561_ok : checkTreeNode 11 72 9 [1,3,8,6,5,0,0,0,2,7] [] [] t50561 = true := by
  decide +kernel
def t50560 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t50560_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,0,0,2,7] [8] [] t50560 = true := by
  decide +kernel
def t50559 : CertTree := (.advance 7 9 t84620)
theorem t50559_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,0,7,2,8] [] [] t50559 = true := by
  dsimp only [t50559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84620_ok]
  decide +kernel
def t50558 : CertTree := (.advance 7 9 t84619)
theorem t50558_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,8,7,2,0] [] [] t50558 = true := by
  dsimp only [t50558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84619_ok]
  decide +kernel
def t50557 : CertTree := (.advance 7 9 t84618)
theorem t50557_ok : checkTreeNode 11 72 9 [1,3,0,6,5,8,0,7,2,0] [] [] t50557 = true := by
  dsimp only [t50557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84618_ok]
  decide +kernel
def t50556 : CertTree := (.conflictDup 1 3 3 5)
theorem t50556_ok : checkTreeNode 11 72 9 [1,3,8,6,5,0,0,7,2,0] [] [] t50556 = true := by
  decide +kernel
def t50555 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t50555_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,0,7,2,0] [8] [] t50555 = true := by
  decide +kernel
def t50554 : CertTree := (.branch false t84614 [(2,t84615),(5,t84616),(7,t84617)])
theorem t50554_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,7,0,2,8] [] [] t50554 = true := by
  dsimp only [t50554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84614_ok,t84615_ok,t84616_ok,t84617_ok]
  decide +kernel
def t50553 : CertTree := (.branch false t84610 [(2,t84611),(5,t84612),(9,t84613)])
theorem t50553_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,7,8,2,0] [] [] t50553 = true := by
  dsimp only [t50553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84610_ok,t84611_ok,t84612_ok,t84613_ok]
  decide +kernel
def t50552 : CertTree := (.branch false t84606 [(2,t84607),(7,t84608),(9,t84609)])
theorem t50552_ok : checkTreeNode 11 72 9 [1,3,0,6,5,8,7,0,2,0] [] [] t50552 = true := by
  dsimp only [t50552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84606_ok,t84607_ok,t84608_ok,t84609_ok]
  decide +kernel
def t50551 : CertTree := (.conflictDup 1 3 3 5)
theorem t50551_ok : checkTreeNode 11 72 9 [1,3,8,6,5,0,7,0,2,0] [] [] t50551 = true := by
  decide +kernel
def t50550 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t50550_ok : checkTreeNode 11 72 9 [1,3,0,6,5,0,7,0,2,0] [8] [] t50550 = true := by
  decide +kernel
def t50549 : CertTree := (.branch false t84602 [(2,t84603),(6,t84604),(7,t84605)])
theorem t50549_ok : checkTreeNode 11 72 9 [1,3,0,6,5,7,0,0,2,8] [] [] t50549 = true := by
  dsimp only [t50549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84602_ok,t84603_ok,t84604_ok,t84605_ok]
  decide +kernel
def t50548 : CertTree := (.branch false t84598 [(2,t84599),(6,t84600),(9,t84601)])
theorem t50548_ok : checkTreeNode 11 72 9 [1,3,0,6,5,7,0,8,2,0] [] [] t50548 = true := by
  dsimp only [t50548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84598_ok,t84599_ok,t84600_ok,t84601_ok]
  decide +kernel
def t50547 : CertTree := (.branch false t84594 [(2,t84595),(7,t84596),(9,t84597)])
theorem t50547_ok : checkTreeNode 11 72 9 [1,3,0,6,5,7,8,0,2,0] [] [] t50547 = true := by
  dsimp only [t50547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84594_ok,t84595_ok,t84596_ok,t84597_ok]
  decide +kernel
def t50546 : CertTree := (.conflictDup 0 3 4 6)
theorem t50546_ok : checkTreeNode 11 72 9 [1,3,8,6,5,7,0,0,2,0] [] [] t50546 = true := by
  decide +kernel
def t50545 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t50545_ok : checkTreeNode 11 72 9 [1,3,0,6,5,7,0,0,2,0] [8] [] t50545 = true := by
  decide +kernel
def t25922 : CertTree := (.branch false t50605 [(2,t50606),(3,t50607),(5,t50608),(7,t50609)])
theorem t25922_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,6,0,2,7] [] [] t25922 = true := by
  dsimp only [t25922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50605_ok,t50606_ok,t50607_ok,t50608_ok,t50609_ok]
  decide +kernel
def t25921 : CertTree := (.branch false t50600 [(2,t50601),(3,t50602),(5,t50603),(9,t50604)])
theorem t25921_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,6,7,2,0] [] [] t25921 = true := by
  dsimp only [t25921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50600_ok,t50601_ok,t50602_ok,t50603_ok,t50604_ok]
  decide +kernel
def t25920 : CertTree := (.branch false t50595 [(2,t50596),(3,t50597),(7,t50598),(9,t50599)])
theorem t25920_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,6,0,2,0] [] [] t25920 = true := by
  dsimp only [t25920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50595_ok,t50596_ok,t50597_ok,t50598_ok,t50599_ok]
  decide +kernel
def t25919 : CertTree := (.branch false t50590 [(2,t50591),(5,t50592),(7,t50593),(9,t50594)])
theorem t25919_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,6,0,2,0] [] [] t25919 = true := by
  dsimp only [t25919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50590_ok,t50591_ok,t50592_ok,t50593_ok,t50594_ok]
  decide +kernel
def t25918 : CertTree := (.branch false t50585 [(3,t50586),(5,t50587),(7,t50588),(9,t50589)])
theorem t25918_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,6,0,2,0] [] [] t25918 = true := by
  dsimp only [t25918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50585_ok,t50586_ok,t50587_ok,t50588_ok,t50589_ok]
  decide +kernel
def t25917 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t25917_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,6,0,2,0] [7] [] t25917 = true := by
  decide +kernel
def t25916 : CertTree := (.branch false t50580 [(2,t50581),(3,t50582),(6,t50583),(7,t50584)])
theorem t25916_ok : checkTreeNode 11 72 8 [1,3,0,0,5,6,0,0,2,7] [] [] t25916 = true := by
  dsimp only [t25916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50580_ok,t50581_ok,t50582_ok,t50583_ok,t50584_ok]
  decide +kernel
def t25915 : CertTree := (.branch false t50575 [(2,t50576),(3,t50577),(6,t50578),(9,t50579)])
theorem t25915_ok : checkTreeNode 11 72 8 [1,3,0,0,5,6,0,7,2,0] [] [] t25915 = true := by
  dsimp only [t25915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50575_ok,t50576_ok,t50577_ok,t50578_ok,t50579_ok]
  decide +kernel
def t25914 : CertTree := (.branch false t50570 [(2,t50571),(3,t50572),(7,t50573),(9,t50574)])
theorem t25914_ok : checkTreeNode 11 72 8 [1,3,0,0,5,6,7,0,2,0] [] [] t25914 = true := by
  dsimp only [t25914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50570_ok,t50571_ok,t50572_ok,t50573_ok,t50574_ok]
  decide +kernel
def t25913 : CertTree := (.branch false t50565 [(2,t50566),(6,t50567),(7,t50568),(9,t50569)])
theorem t25913_ok : checkTreeNode 11 72 8 [1,3,0,7,5,6,0,0,2,0] [] [] t25913 = true := by
  dsimp only [t25913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50565_ok,t50566_ok,t50567_ok,t50568_ok,t50569_ok]
  decide +kernel
def t25912 : CertTree := (.conflictDup 0 3 4 6)
theorem t25912_ok : checkTreeNode 11 72 8 [1,3,7,0,5,6,0,0,2,0] [] [] t25912 = true := by
  decide +kernel
def t25911 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t25911_ok : checkTreeNode 11 72 8 [1,3,0,0,5,6,0,0,2,0] [7] [] t25911 = true := by
  decide +kernel
def t25910 : CertTree := (.branch false t50560 [(2,t50561),(5,t50562),(6,t50563),(7,t50564)])
theorem t25910_ok : checkTreeNode 11 72 8 [1,3,0,6,5,0,0,0,2,7] [] [] t25910 = true := by
  dsimp only [t25910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50560_ok,t50561_ok,t50562_ok,t50563_ok,t50564_ok]
  decide +kernel
def t25909 : CertTree := (.branch false t50555 [(2,t50556),(5,t50557),(6,t50558),(9,t50559)])
theorem t25909_ok : checkTreeNode 11 72 8 [1,3,0,6,5,0,0,7,2,0] [] [] t25909 = true := by
  dsimp only [t25909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50555_ok,t50556_ok,t50557_ok,t50558_ok,t50559_ok]
  decide +kernel
def t25908 : CertTree := (.branch false t50550 [(2,t50551),(5,t50552),(7,t50553),(9,t50554)])
theorem t25908_ok : checkTreeNode 11 72 8 [1,3,0,6,5,0,7,0,2,0] [] [] t25908 = true := by
  dsimp only [t25908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50550_ok,t50551_ok,t50552_ok,t50553_ok,t50554_ok]
  decide +kernel
def t25907 : CertTree := (.branch false t50545 [(2,t50546),(6,t50547),(7,t50548),(9,t50549)])
theorem t25907_ok : checkTreeNode 11 72 8 [1,3,0,6,5,7,0,0,2,0] [] [] t25907 = true := by
  dsimp only [t25907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50545_ok,t50546_ok,t50547_ok,t50548_ok,t50549_ok]
  decide +kernel
def t25906 : CertTree := (.conflictDup 0 3 3 5)
theorem t25906_ok : checkTreeNode 11 72 8 [1,3,7,6,5,0,0,0,2,0] [] [] t25906 = true := by
  decide +kernel
def t25905 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t25905_ok : checkTreeNode 11 72 8 [1,3,0,6,5,0,0,0,2,0] [7] [] t25905 = true := by
  decide +kernel
def t10516 : CertTree := (.branch false t25917 [(2,t25918),(3,t25919),(5,t25920),(7,t25921),(9,t25922)])
theorem t10516_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,6,0,2,0] [] [] t10516 = true := by
  dsimp only [t10516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25917_ok,t25918_ok,t25919_ok,t25920_ok,t25921_ok,t25922_ok]
  decide +kernel
def t10515 : CertTree := (.branch false t25911 [(2,t25912),(3,t25913),(6,t25914),(7,t25915),(9,t25916)])
theorem t10515_ok : checkTreeNode 11 72 7 [1,3,0,0,5,6,0,0,2,0] [] [] t10515 = true := by
  dsimp only [t10515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25911_ok,t25912_ok,t25913_ok,t25914_ok,t25915_ok,t25916_ok]
  decide +kernel
def t10514 : CertTree := (.branch false t25905 [(2,t25906),(5,t25907),(6,t25908),(7,t25909),(9,t25910)])
theorem t10514_ok : checkTreeNode 11 72 7 [1,3,0,6,5,0,0,0,2,0] [] [] t10514 = true := by
  dsimp only [t10514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25905_ok,t25906_ok,t25907_ok,t25908_ok,t25909_ok,t25910_ok]
  decide +kernel
end Pure11L72
