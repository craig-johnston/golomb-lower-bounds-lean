import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225859 : CertTree := (.conflictDup 0 3 7 10)
theorem t225859_ok : checkTreeNode 11 72 16 [1,2,15,5,7,9,11,8,6,4] [13] [] t225859 = true := by
  decide +kernel
def t225858 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225858_ok : checkTreeNode 11 72 16 [1,2,0,5,7,9,11,8,6,4] [15,13] [] t225858 = true := by
  decide +kernel
def t220418 : CertTree := (.conflictDup 0 4 7 10)
theorem t220418_ok : checkTreeNode 11 72 15 [1,2,14,5,8,7,9,12,6,4] [11] [] t220418 = true := by
  decide +kernel
def t220417 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220417_ok : checkTreeNode 11 72 15 [1,2,0,5,8,7,9,12,6,4] [14,11] [] t220417 = true := by
  decide +kernel
def t220416 : CertTree := (.branch false t225858 [(2,t225859)])
theorem t220416_ok : checkTreeNode 11 72 15 [1,2,0,5,7,9,11,8,6,4] [13] [] t220416 = true := by
  dsimp only [t220416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225858_ok,t225859_ok]
  decide +kernel
def t207887 : CertTree := (.conflictDup 2 4 7 9)
theorem t207887_ok : checkTreeNode 11 72 14 [1,2,13,5,9,7,8,12,6,4] [11] [] t207887 = true := by
  decide +kernel
def t207886 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207886_ok : checkTreeNode 11 72 14 [1,2,0,5,9,7,8,12,6,4] [13,11] [] t207886 = true := by
  decide +kernel
def t207885 : CertTree := (.branch false t220417 [(2,t220418)])
theorem t207885_ok : checkTreeNode 11 72 14 [1,2,0,5,8,7,9,12,6,4] [11] [] t207885 = true := by
  dsimp only [t207885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220417_ok,t220418_ok]
  decide +kernel
def t207884 : CertTree := (.conflictDup 2 4 7 10)
theorem t207884_ok : checkTreeNode 11 72 14 [1,2,13,5,7,9,11,8,6,4] [] [] t207884 = true := by
  decide +kernel
def t207883 : CertTree := (.advance 7 9 t220416)
theorem t207883_ok : checkTreeNode 11 72 14 [1,2,0,5,7,9,11,8,6,4] [13] [] t207883 = true := by
  dsimp only [t207883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220416_ok]
  decide +kernel
def t184038 : CertTree := (.conflictDup 3 6 7 10)
theorem t184038_ok : checkTreeNode 11 72 13 [1,2,0,5,9,8,7,12,6,4] [11] [] t184038 = true := by
  decide +kernel
def t184037 : CertTree := (.conflictDup 0 3 5 7)
theorem t184037_ok : checkTreeNode 11 72 13 [1,2,12,5,9,8,7,0,6,4] [11] [] t184037 = true := by
  decide +kernel
def t184036 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184036_ok : checkTreeNode 11 72 13 [1,2,0,5,9,8,7,0,6,4] [12,11] [] t184036 = true := by
  decide +kernel
def t184035 : CertTree := (.conflictDup 5 7 7 10)
theorem t184035_ok : checkTreeNode 11 72 13 [1,2,0,5,8,12,7,9,6,4] [11] [] t184035 = true := by
  decide +kernel
def t184034 : CertTree := (.conflictDup 1 4 7 10)
theorem t184034_ok : checkTreeNode 11 72 13 [1,2,12,5,8,0,7,9,6,4] [11] [] t184034 = true := by
  decide +kernel
def t184033 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184033_ok : checkTreeNode 11 72 13 [1,2,0,5,8,0,7,9,6,4] [12,11] [] t184033 = true := by
  decide +kernel
def t184032 : CertTree := (.conflictDup 3 6 7 10)
theorem t184032_ok : checkTreeNode 11 72 13 [1,2,0,5,8,9,7,12,6,4] [11] [] t184032 = true := by
  decide +kernel
def t184031 : CertTree := (.conflictDup 2 4 4 6)
theorem t184031_ok : checkTreeNode 11 72 13 [1,2,12,5,8,9,7,0,6,4] [11] [] t184031 = true := by
  decide +kernel
def t184030 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184030_ok : checkTreeNode 11 72 13 [1,2,0,5,8,9,7,0,6,4] [12,11] [] t184030 = true := by
  decide +kernel
def t184029 : CertTree := (.branch false t207886 [(2,t207887)])
theorem t184029_ok : checkTreeNode 11 72 13 [1,2,0,5,9,7,8,12,6,4] [11] [] t184029 = true := by
  dsimp only [t184029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207886_ok,t207887_ok]
  decide +kernel
def t184028 : CertTree := (.conflictDup 0 3 5 7)
theorem t184028_ok : checkTreeNode 11 72 13 [1,2,12,5,9,7,8,0,6,4] [11] [] t184028 = true := by
  decide +kernel
def t184027 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184027_ok : checkTreeNode 11 72 13 [1,2,0,5,9,7,8,0,6,4] [12,11] [] t184027 = true := by
  decide +kernel
def t184026 : CertTree := (.advance 3 5 t207885)
theorem t184026_ok : checkTreeNode 11 72 13 [1,2,0,5,8,7,9,12,6,4] [11] [] t184026 = true := by
  dsimp only [t184026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207885_ok]
  decide +kernel
def t184025 : CertTree := (.conflictDup 0 3 4 6)
theorem t184025_ok : checkTreeNode 11 72 13 [1,2,12,5,8,7,9,0,6,4] [11] [] t184025 = true := by
  decide +kernel
def t184024 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184024_ok : checkTreeNode 11 72 13 [1,2,0,5,8,7,9,0,6,4] [12,11] [] t184024 = true := by
  decide +kernel
def t184023 : CertTree := (.branch false t207883 [(2,t207884)])
theorem t184023_ok : checkTreeNode 11 72 13 [1,2,0,5,7,9,11,8,6,4] [] [] t184023 = true := by
  dsimp only [t184023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207883_ok,t207884_ok]
  decide +kernel
def t151958 : CertTree := (.conflictDup 3 6 6 10)
theorem t151958_ok : checkTreeNode 11 72 12 [1,2,0,5,9,11,8,7,6,4] [] [] t151958 = true := by
  decide +kernel
def t151957 : CertTree := (.conflictDup 1 3 7 9)
theorem t151957_ok : checkTreeNode 11 72 12 [1,2,11,5,9,0,8,7,6,4] [] [] t151957 = true := by
  decide +kernel
def t151956 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t151956_ok : checkTreeNode 11 72 12 [1,2,0,5,9,0,8,7,6,4] [11] [] t151956 = true := by
  decide +kernel
def t151955 : CertTree := (.conflictDup 3 6 6 10)
theorem t151955_ok : checkTreeNode 11 72 12 [1,2,0,5,11,9,7,8,6,4] [] [] t151955 = true := by
  decide +kernel
def t151954 : CertTree := (.conflictDup 1 4 7 10)
theorem t151954_ok : checkTreeNode 11 72 12 [1,2,11,5,0,9,7,8,6,4] [] [] t151954 = true := by
  decide +kernel
def t151953 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t151953_ok : checkTreeNode 11 72 12 [1,2,0,5,0,9,7,8,6,4] [11] [] t151953 = true := by
  decide +kernel
def t151952 : CertTree := (.conflictDup 4 6 7 9)
theorem t151952_ok : checkTreeNode 11 72 12 [1,2,0,5,9,8,7,11,6,4] [] [] t151952 = true := by
  decide +kernel
def t151951 : CertTree := (.conflictDup 0 3 3 5)
theorem t151951_ok : checkTreeNode 11 72 12 [1,2,11,5,9,8,7,0,6,4] [] [] t151951 = true := by
  decide +kernel
def t151950 : CertTree := (.branch false t184036 [(2,t184037),(7,t184038)])
theorem t151950_ok : checkTreeNode 11 72 12 [1,2,0,5,9,8,7,0,6,4] [11] [] t151950 = true := by
  dsimp only [t151950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184036_ok,t184037_ok,t184038_ok]
  decide +kernel
def t151949 : CertTree := (.conflictDup 4 6 7 10)
theorem t151949_ok : checkTreeNode 11 72 12 [1,2,0,5,8,11,7,9,6,4] [] [] t151949 = true := by
  decide +kernel
def t151948 : CertTree := (.conflictDup 0 4 7 10)
theorem t151948_ok : checkTreeNode 11 72 12 [1,2,11,5,8,0,7,9,6,4] [] [] t151948 = true := by
  decide +kernel
def t151947 : CertTree := (.branch false t184033 [(2,t184034),(5,t184035)])
theorem t151947_ok : checkTreeNode 11 72 12 [1,2,0,5,8,0,7,9,6,4] [11] [] t151947 = true := by
  dsimp only [t151947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184033_ok,t184034_ok,t184035_ok]
  decide +kernel
def t151946 : CertTree := (.conflictDup 4 6 7 9)
theorem t151946_ok : checkTreeNode 11 72 12 [1,2,0,5,8,9,7,11,6,4] [] [] t151946 = true := by
  decide +kernel
def t151945 : CertTree := (.conflictDup 2 4 5 7)
theorem t151945_ok : checkTreeNode 11 72 12 [1,2,11,5,8,9,7,0,6,4] [] [] t151945 = true := by
  decide +kernel
def t151944 : CertTree := (.branch false t184030 [(2,t184031),(7,t184032)])
theorem t151944_ok : checkTreeNode 11 72 12 [1,2,0,5,8,9,7,0,6,4] [11] [] t151944 = true := by
  dsimp only [t151944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184030_ok,t184031_ok,t184032_ok]
  decide +kernel
def t151943 : CertTree := (.conflictDup 4 6 7 10)
theorem t151943_ok : checkTreeNode 11 72 12 [1,2,0,5,11,7,9,8,6,4] [] [] t151943 = true := by
  decide +kernel
def t151942 : CertTree := (.conflictDup 1 4 7 10)
theorem t151942_ok : checkTreeNode 11 72 12 [1,2,11,5,0,7,9,8,6,4] [] [] t151942 = true := by
  decide +kernel
def t151941 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t151941_ok : checkTreeNode 11 72 12 [1,2,0,5,0,7,9,8,6,4] [11] [] t151941 = true := by
  decide +kernel
def t151940 : CertTree := (.conflictDup 3 6 7 10)
theorem t151940_ok : checkTreeNode 11 72 12 [1,2,0,5,9,7,8,11,6,4] [] [] t151940 = true := by
  decide +kernel
def t151939 : CertTree := (.conflictDup 2 4 4 6)
theorem t151939_ok : checkTreeNode 11 72 12 [1,2,11,5,9,7,8,0,6,4] [] [] t151939 = true := by
  decide +kernel
def t151938 : CertTree := (.branch false t184027 [(2,t184028),(7,t184029)])
theorem t151938_ok : checkTreeNode 11 72 12 [1,2,0,5,9,7,8,0,6,4] [11] [] t151938 = true := by
  dsimp only [t151938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184027_ok,t184028_ok,t184029_ok]
  decide +kernel
def t151937 : CertTree := (.conflictDup 3 6 6 8)
theorem t151937_ok : checkTreeNode 11 72 12 [1,2,0,5,8,7,9,11,6,4] [] [] t151937 = true := by
  decide +kernel
def t151936 : CertTree := (.conflictDup 2 4 5 7)
theorem t151936_ok : checkTreeNode 11 72 12 [1,2,11,5,8,7,9,0,6,4] [] [] t151936 = true := by
  decide +kernel
def t151935 : CertTree := (.branch false t184024 [(2,t184025),(7,t184026)])
theorem t151935_ok : checkTreeNode 11 72 12 [1,2,0,5,8,7,9,0,6,4] [11] [] t151935 = true := by
  dsimp only [t151935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184024_ok,t184025_ok,t184026_ok]
  decide +kernel
def t151934 : CertTree := (.conflictDup 4 6 7 10)
theorem t151934_ok : checkTreeNode 11 72 12 [1,2,0,5,7,11,9,8,6,4] [] [] t151934 = true := by
  decide +kernel
def t151933 : CertTree := (.conflictDup 1 4 7 10)
theorem t151933_ok : checkTreeNode 11 72 12 [1,2,11,5,7,0,9,8,6,4] [] [] t151933 = true := by
  decide +kernel
def t151932 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t151932_ok : checkTreeNode 11 72 12 [1,2,0,5,7,0,9,8,6,4] [11] [] t151932 = true := by
  decide +kernel
def t151931 : CertTree := (.advance 3 5 t184023)
theorem t151931_ok : checkTreeNode 11 72 12 [1,2,0,5,7,9,11,8,6,4] [] [] t151931 = true := by
  dsimp only [t151931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184023_ok]
  decide +kernel
def t151930 : CertTree := (.conflictDup 1 4 7 10)
theorem t151930_ok : checkTreeNode 11 72 12 [1,2,11,5,7,9,0,8,6,4] [] [] t151930 = true := by
  decide +kernel
def t151929 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t151929_ok : checkTreeNode 11 72 12 [1,2,0,5,7,9,0,8,6,4] [11] [] t151929 = true := by
  decide +kernel
def t151928 : CertTree := (.conflictDup 5 7 7 10)
theorem t151928_ok : checkTreeNode 11 72 12 [1,2,0,5,7,11,8,9,6,4] [] [] t151928 = true := by
  decide +kernel
def t151927 : CertTree := (.conflictDup 0 4 7 10)
theorem t151927_ok : checkTreeNode 11 72 12 [1,2,11,5,7,0,8,9,6,4] [] [] t151927 = true := by
  decide +kernel
def t151926 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t151926_ok : checkTreeNode 11 72 12 [1,2,0,5,7,0,8,9,6,4] [11] [] t151926 = true := by
  decide +kernel
def t151925 : CertTree := (.conflictDup 3 6 7 10)
theorem t151925_ok : checkTreeNode 11 72 12 [1,2,0,5,7,9,8,11,6,4] [] [] t151925 = true := by
  decide +kernel
def t151924 : CertTree := (.conflictDup 2 4 4 6)
theorem t151924_ok : checkTreeNode 11 72 12 [1,2,11,5,7,9,8,0,6,4] [] [] t151924 = true := by
  decide +kernel
def t151923 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t151923_ok : checkTreeNode 11 72 12 [1,2,0,5,7,9,8,0,6,4] [11] [] t151923 = true := by
  decide +kernel
def t151922 : CertTree := (.conflictDup 5 7 7 9)
theorem t151922_ok : checkTreeNode 11 72 12 [1,2,0,5,7,8,9,11,6,4] [] [] t151922 = true := by
  decide +kernel
def t151921 : CertTree := (.dual 10000 [(909,p 0x2a420e),(6364,p 0x4210)] [])
theorem t151921_ok : checkTreeNode 11 72 12 [1,2,11,5,7,8,9,0,6,4] [] [] t151921 = true := by
  decide +kernel
def t151920 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t151920_ok : checkTreeNode 11 72 12 [1,2,0,5,7,8,9,0,6,4] [11] [] t151920 = true := by
  decide +kernel
def t151919 : CertTree := (.conflictDup 1 4 7 10)
theorem t151919_ok : checkTreeNode 11 72 12 [1,2,11,5,10,9,7,6,8,4] [] [] t151919 = true := by
  decide +kernel
def t151918 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t151918_ok : checkTreeNode 11 72 12 [1,2,0,5,10,9,7,6,8,4] [11] [] t151918 = true := by
  decide +kernel
def t151917 : CertTree := (.conflictDup 1 3 8 10)
theorem t151917_ok : checkTreeNode 11 72 12 [1,2,11,5,7,10,8,6,9,4] [] [] t151917 = true := by
  decide +kernel
def t151916 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t151916_ok : checkTreeNode 11 72 12 [1,2,0,5,7,10,8,6,9,4] [11] [] t151916 = true := by
  decide +kernel
def t151915 : CertTree := (.conflictDup 1 3 8 10)
theorem t151915_ok : checkTreeNode 11 72 12 [1,2,11,5,7,8,6,10,9,4] [] [] t151915 = true := by
  decide +kernel
def t151914 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t151914_ok : checkTreeNode 11 72 12 [1,2,0,5,7,8,6,10,9,4] [11] [] t151914 = true := by
  decide +kernel
def t113747 : CertTree := (.branch false t151956 [(2,t151957),(5,t151958)])
theorem t113747_ok : checkTreeNode 11 72 11 [1,2,0,5,9,0,8,7,6,4] [] [] t113747 = true := by
  dsimp only [t113747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151956_ok,t151957_ok,t151958_ok]
  decide +kernel
def t113746 : CertTree := (.branch false t151953 [(2,t151954),(4,t151955)])
theorem t113746_ok : checkTreeNode 11 72 11 [1,2,0,5,0,9,7,8,6,4] [] [] t113746 = true := by
  dsimp only [t113746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151953_ok,t151954_ok,t151955_ok]
  decide +kernel
def t113745 : CertTree := (.branch false t151950 [(2,t151951),(7,t151952)])
theorem t113745_ok : checkTreeNode 11 72 11 [1,2,0,5,9,8,7,0,6,4] [] [] t113745 = true := by
  dsimp only [t113745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151950_ok,t151951_ok,t151952_ok]
  decide +kernel
def t113744 : CertTree := (.branch false t151947 [(2,t151948),(5,t151949)])
theorem t113744_ok : checkTreeNode 11 72 11 [1,2,0,5,8,0,7,9,6,4] [] [] t113744 = true := by
  dsimp only [t113744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151947_ok,t151948_ok,t151949_ok]
  decide +kernel
def t113743 : CertTree := (.branch false t151944 [(2,t151945),(7,t151946)])
theorem t113743_ok : checkTreeNode 11 72 11 [1,2,0,5,8,9,7,0,6,4] [] [] t113743 = true := by
  dsimp only [t113743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151944_ok,t151945_ok,t151946_ok]
  decide +kernel
def t113742 : CertTree := (.branch false t151941 [(2,t151942),(4,t151943)])
theorem t113742_ok : checkTreeNode 11 72 11 [1,2,0,5,0,7,9,8,6,4] [] [] t113742 = true := by
  dsimp only [t113742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151941_ok,t151942_ok,t151943_ok]
  decide +kernel
def t113741 : CertTree := (.branch false t151938 [(2,t151939),(7,t151940)])
theorem t113741_ok : checkTreeNode 11 72 11 [1,2,0,5,9,7,8,0,6,4] [] [] t113741 = true := by
  dsimp only [t113741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151938_ok,t151939_ok,t151940_ok]
  decide +kernel
def t113740 : CertTree := (.branch false t151935 [(2,t151936),(7,t151937)])
theorem t113740_ok : checkTreeNode 11 72 11 [1,2,0,5,8,7,9,0,6,4] [] [] t113740 = true := by
  dsimp only [t113740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151935_ok,t151936_ok,t151937_ok]
  decide +kernel
def t113739 : CertTree := (.branch false t151932 [(2,t151933),(5,t151934)])
theorem t113739_ok : checkTreeNode 11 72 11 [1,2,0,5,7,0,9,8,6,4] [] [] t113739 = true := by
  dsimp only [t113739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151932_ok,t151933_ok,t151934_ok]
  decide +kernel
def t113738 : CertTree := (.branch false t151929 [(2,t151930),(6,t151931)])
theorem t113738_ok : checkTreeNode 11 72 11 [1,2,0,5,7,9,0,8,6,4] [] [] t113738 = true := by
  dsimp only [t113738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151929_ok,t151930_ok,t151931_ok]
  decide +kernel
def t113737 : CertTree := (.branch false t151926 [(2,t151927),(5,t151928)])
theorem t113737_ok : checkTreeNode 11 72 11 [1,2,0,5,7,0,8,9,6,4] [] [] t113737 = true := by
  dsimp only [t113737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151926_ok,t151927_ok,t151928_ok]
  decide +kernel
def t113736 : CertTree := (.branch false t151923 [(2,t151924),(7,t151925)])
theorem t113736_ok : checkTreeNode 11 72 11 [1,2,0,5,7,9,8,0,6,4] [] [] t113736 = true := by
  dsimp only [t113736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151923_ok,t151924_ok,t151925_ok]
  decide +kernel
def t113735 : CertTree := (.branch false t151920 [(2,t151921),(7,t151922)])
theorem t113735_ok : checkTreeNode 11 72 11 [1,2,0,5,7,8,9,0,6,4] [] [] t113735 = true := by
  dsimp only [t113735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151920_ok,t151921_ok,t151922_ok]
  decide +kernel
def t113734 : CertTree := (.branch false t151918 [(2,t151919)])
theorem t113734_ok : checkTreeNode 11 72 11 [1,2,0,5,10,9,7,6,8,4] [] [] t113734 = true := by
  dsimp only [t113734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151918_ok,t151919_ok]
  decide +kernel
def t113733 : CertTree := (.conflictDup 1 3 8 10)
theorem t113733_ok : checkTreeNode 11 72 11 [1,2,10,5,0,9,7,6,8,4] [] [] t113733 = true := by
  decide +kernel
def t113732 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113732_ok : checkTreeNode 11 72 11 [1,2,0,5,0,9,7,6,8,4] [10] [] t113732 = true := by
  decide +kernel
def t113731 : CertTree := (.conflictDup 3 5 8 10)
theorem t113731_ok : checkTreeNode 11 72 11 [1,2,0,5,9,8,7,6,10,4] [] [] t113731 = true := by
  decide +kernel
def t113730 : CertTree := (.conflictDup 0 3 6 8)
theorem t113730_ok : checkTreeNode 11 72 11 [1,2,10,5,9,8,7,6,0,4] [] [] t113730 = true := by
  decide +kernel
def t113729 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113729_ok : checkTreeNode 11 72 11 [1,2,0,5,9,8,7,6,0,4] [10] [] t113729 = true := by
  decide +kernel
def t113728 : CertTree := (.conflictDup 3 5 6 8)
theorem t113728_ok : checkTreeNode 11 72 11 [1,2,0,5,10,7,9,6,8,4] [] [] t113728 = true := by
  decide +kernel
def t113727 : CertTree := (.conflictDup 1 3 8 10)
theorem t113727_ok : checkTreeNode 11 72 11 [1,2,10,5,0,7,9,6,8,4] [] [] t113727 = true := by
  decide +kernel
def t113726 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t113726_ok : checkTreeNode 11 72 11 [1,2,0,5,0,7,9,6,8,4] [10] [] t113726 = true := by
  decide +kernel
def t113725 : CertTree := (.branch false t151916 [(2,t151917)])
theorem t113725_ok : checkTreeNode 11 72 11 [1,2,0,5,7,10,8,6,9,4] [] [] t113725 = true := by
  dsimp only [t113725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151916_ok,t151917_ok]
  decide +kernel
def t113724 : CertTree := (.conflictDup 0 3 8 10)
theorem t113724_ok : checkTreeNode 11 72 11 [1,2,10,5,7,0,8,6,9,4] [] [] t113724 = true := by
  decide +kernel
def t113723 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t113723_ok : checkTreeNode 11 72 11 [1,2,0,5,7,0,8,6,9,4] [10] [] t113723 = true := by
  decide +kernel
def t113722 : CertTree := (.conflictDup 6 8 8 10)
theorem t113722_ok : checkTreeNode 11 72 11 [1,2,0,5,7,9,8,6,10,4] [] [] t113722 = true := by
  decide +kernel
def t113721 : CertTree := (.conflictDup 1 4 5 7)
theorem t113721_ok : checkTreeNode 11 72 11 [1,2,10,5,7,9,8,6,0,4] [] [] t113721 = true := by
  decide +kernel
def t113720 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113720_ok : checkTreeNode 11 72 11 [1,2,0,5,7,9,8,6,0,4] [10] [] t113720 = true := by
  decide +kernel
def t113719 : CertTree := (.conflictDup 3 5 6 8)
theorem t113719_ok : checkTreeNode 11 72 11 [1,2,0,5,10,8,6,9,7,4] [] [] t113719 = true := by
  decide +kernel
def t113718 : CertTree := (.conflictDup 2 4 6 8)
theorem t113718_ok : checkTreeNode 11 72 11 [1,2,10,5,0,8,6,9,7,4] [] [] t113718 = true := by
  decide +kernel
def t113717 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t113717_ok : checkTreeNode 11 72 11 [1,2,0,5,0,8,6,9,7,4] [10] [] t113717 = true := by
  decide +kernel
def t113716 : CertTree := (.conflictDup 5 7 7 9)
theorem t113716_ok : checkTreeNode 11 72 11 [1,2,0,5,8,10,6,9,7,4] [] [] t113716 = true := by
  decide +kernel
def t113715 : CertTree := (.conflictDup 0 5 6 10)
theorem t113715_ok : checkTreeNode 11 72 11 [1,2,10,5,8,0,6,9,7,4] [] [] t113715 = true := by
  decide +kernel
def t113714 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t113714_ok : checkTreeNode 11 72 11 [1,2,0,5,8,0,6,9,7,4] [10] [] t113714 = true := by
  decide +kernel
def t113713 : CertTree := (.conflictDup 4 6 7 9)
theorem t113713_ok : checkTreeNode 11 72 11 [1,2,0,5,8,9,6,10,7,4] [] [] t113713 = true := by
  decide +kernel
def t113712 : CertTree := (.conflictDup 2 4 5 7)
theorem t113712_ok : checkTreeNode 11 72 11 [1,2,10,5,8,9,6,0,7,4] [] [] t113712 = true := by
  decide +kernel
def t113711 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t113711_ok : checkTreeNode 11 72 11 [1,2,0,5,8,9,6,0,7,4] [10] [] t113711 = true := by
  decide +kernel
def t113710 : CertTree := (.conflictDup 4 6 7 10)
theorem t113710_ok : checkTreeNode 11 72 11 [1,2,0,5,9,10,6,7,8,4] [] [] t113710 = true := by
  decide +kernel
def t113709 : CertTree := (.conflictDup 1 3 8 10)
theorem t113709_ok : checkTreeNode 11 72 11 [1,2,10,5,9,0,6,7,8,4] [] [] t113709 = true := by
  decide +kernel
def t113708 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t113708_ok : checkTreeNode 11 72 11 [1,2,0,5,9,0,6,7,8,4] [10] [] t113708 = true := by
  decide +kernel
def t113707 : CertTree := (.conflictDup 4 6 7 9)
theorem t113707_ok : checkTreeNode 11 72 11 [1,2,0,5,10,7,6,9,8,4] [] [] t113707 = true := by
  decide +kernel
def t113706 : CertTree := (.conflictDup 1 3 8 10)
theorem t113706_ok : checkTreeNode 11 72 11 [1,2,10,5,0,7,6,9,8,4] [] [] t113706 = true := by
  decide +kernel
def t113705 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t113705_ok : checkTreeNode 11 72 11 [1,2,0,5,0,7,6,9,8,4] [10] [] t113705 = true := by
  decide +kernel
def t113704 : CertTree := (.conflictDup 4 7 7 10)
theorem t113704_ok : checkTreeNode 11 72 11 [1,2,0,5,9,7,6,10,8,4] [] [] t113704 = true := by
  decide +kernel
def t113703 : CertTree := (.conflictDup 1 3 8 10)
theorem t113703_ok : checkTreeNode 11 72 11 [1,2,10,5,9,7,6,0,8,4] [] [] t113703 = true := by
  decide +kernel
def t113702 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t113702_ok : checkTreeNode 11 72 11 [1,2,0,5,9,7,6,0,8,4] [10] [] t113702 = true := by
  decide +kernel
def t113701 : CertTree := (.conflictDup 4 6 7 9)
theorem t113701_ok : checkTreeNode 11 72 11 [1,2,0,5,7,10,6,8,9,4] [] [] t113701 = true := by
  decide +kernel
def t113700 : CertTree := (.conflictDup 0 3 8 10)
theorem t113700_ok : checkTreeNode 11 72 11 [1,2,10,5,7,0,6,8,9,4] [] [] t113700 = true := by
  decide +kernel
def t113699 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t113699_ok : checkTreeNode 11 72 11 [1,2,0,5,7,0,6,8,9,4] [10] [] t113699 = true := by
  decide +kernel
def t113698 : CertTree := (.conflictDup 6 8 8 10)
theorem t113698_ok : checkTreeNode 11 72 11 [1,2,0,5,7,9,6,8,10,4] [] [] t113698 = true := by
  decide +kernel
def t113697 : CertTree := (.conflictDup 2 4 5 7)
theorem t113697_ok : checkTreeNode 11 72 11 [1,2,10,5,7,9,6,8,0,4] [] [] t113697 = true := by
  decide +kernel
def t113696 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113696_ok : checkTreeNode 11 72 11 [1,2,0,5,7,9,6,8,0,4] [10] [] t113696 = true := by
  decide +kernel
def t113695 : CertTree := (.branch false t151914 [(2,t151915)])
theorem t113695_ok : checkTreeNode 11 72 11 [1,2,0,5,7,8,6,10,9,4] [] [] t113695 = true := by
  dsimp only [t113695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151914_ok,t151915_ok]
  decide +kernel
def t113694 : CertTree := (.conflictDup 0 3 8 10)
theorem t113694_ok : checkTreeNode 11 72 11 [1,2,10,5,7,8,6,0,9,4] [] [] t113694 = true := by
  decide +kernel
def t113693 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t113693_ok : checkTreeNode 11 72 11 [1,2,0,5,7,8,6,0,9,4] [10] [] t113693 = true := by
  decide +kernel
def t74795 : CertTree := (.conflictDup 5 7 7 10)
theorem t74795_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,8,7,6,4] [] [] t74795 = true := by
  decide +kernel
def t74794 : CertTree := (.advance 8 10 t113747)
theorem t74794_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,8,7,6,4] [] [] t74794 = true := by
  dsimp only [t74794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113747_ok]
  decide +kernel
def t74793 : CertTree := (.conflictDup 0 4 7 10)
theorem t74793_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,8,7,6,4] [] [] t74793 = true := by
  decide +kernel
def t74792 : CertTree := (.dual 10001 [(263,p 0xaa2394834518828c2),(1053,p 0x89e31482c418820c2),(789,p 0x1a294a)] [])
theorem t74792_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,8,7,6,4] [9] [] t74792 = true := by
  decide +kernel
def t74791 : CertTree := (.conflictDup 5 7 7 10)
theorem t74791_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,9,7,6,4] [] [] t74791 = true := by
  decide +kernel
def t74790 : CertTree := (.conflictDup 4 6 7 10)
theorem t74790_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,0,7,6,4] [] [] t74790 = true := by
  decide +kernel
def t74789 : CertTree := (.conflictDup 0 4 7 10)
theorem t74789_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,0,7,6,4] [] [] t74789 = true := by
  decide +kernel
def t74788 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t74788_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,0,7,6,4] [9] [] t74788 = true := by
  decide +kernel
def t74787 : CertTree := (.advance 8 10 t113746)
theorem t74787_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,7,8,6,4] [] [] t74787 = true := by
  dsimp only [t74787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113746_ok]
  decide +kernel
def t74786 : CertTree := (.conflictDup 3 5 7 9)
theorem t74786_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,7,8,6,4] [] [] t74786 = true := by
  decide +kernel
def t74785 : CertTree := (.conflictDup 2 4 7 9)
theorem t74785_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,7,8,6,4] [] [] t74785 = true := by
  decide +kernel
def t74784 : CertTree := (.dual 9998 [(667,p 0x99e39482c518820c2),(666,p 0x89e39482c418820c2)] [])
theorem t74784_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,7,8,6,4] [9] [] t74784 = true := by
  decide +kernel
def t74783 : CertTree := (.conflictDup 5 7 7 9)
theorem t74783_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,7,9,6,4] [] [] t74783 = true := by
  decide +kernel
def t74782 : CertTree := (.advance 8 10 t113745)
theorem t74782_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,7,0,6,4] [] [] t74782 = true := by
  dsimp only [t74782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113745_ok]
  decide +kernel
def t74781 : CertTree := (.dual 5 [(1,p 0x132107162948),(1,p 0x2108162948),(1,p 0x8420294a)] [])
theorem t74781_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,7,0,6,4] [] [] t74781 = true := by
  decide +kernel
def t74780 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t74780_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,7,0,6,4] [9] [] t74780 = true := by
  decide +kernel
def t74779 : CertTree := (.advance 8 10 t113744)
theorem t74779_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,7,9,6,4] [] [] t74779 = true := by
  dsimp only [t74779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113744_ok]
  decide +kernel
def t74778 : CertTree := (.advance 8 10 t113743)
theorem t74778_ok : checkTreeNode 11 72 10 [1,2,0,5,8,9,7,0,6,4] [] [] t74778 = true := by
  dsimp only [t74778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113743_ok]
  decide +kernel
def t74777 : CertTree := (.dual 9 [(1,p 0x2a520e4473143988),(2,p 0x8420318c)] [])
theorem t74777_ok : checkTreeNode 11 72 10 [1,2,9,5,8,0,7,0,6,4] [] [] t74777 = true := by
  decide +kernel
def t74776 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t74776_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,7,0,6,4] [9] [] t74776 = true := by
  decide +kernel
def t74775 : CertTree := (.advance 8 10 t113742)
theorem t74775_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,9,8,6,4] [] [] t74775 = true := by
  dsimp only [t74775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113742_ok]
  decide +kernel
def t74774 : CertTree := (.conflictDup 3 5 7 9)
theorem t74774_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,0,8,6,4] [] [] t74774 = true := by
  decide +kernel
def t74773 : CertTree := (.conflictDup 2 4 7 9)
theorem t74773_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,0,8,6,4] [] [] t74773 = true := by
  decide +kernel
def t74772 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t74772_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,0,8,6,4] [9] [] t74772 = true := by
  decide +kernel
def t74771 : CertTree := (.conflictDup 5 7 7 9)
theorem t74771_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,8,9,6,4] [] [] t74771 = true := by
  decide +kernel
def t74770 : CertTree := (.advance 8 10 t113741)
theorem t74770_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,8,0,6,4] [] [] t74770 = true := by
  dsimp only [t74770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113741_ok]
  decide +kernel
def t74769 : CertTree := (.dual 5 [(1,p 0x132107162948),(1,p 0x2108162948),(1,p 0x8420294a)] [])
theorem t74769_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,8,0,6,4] [] [] t74769 = true := by
  decide +kernel
def t74768 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t74768_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,8,0,6,4] [9] [] t74768 = true := by
  decide +kernel
def t74767 : CertTree := (.conflictDup 4 6 7 9)
theorem t74767_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,0,9,6,4] [] [] t74767 = true := by
  decide +kernel
def t74766 : CertTree := (.advance 8 10 t113740)
theorem t74766_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,9,0,6,4] [] [] t74766 = true := by
  dsimp only [t74766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113740_ok]
  decide +kernel
def t74765 : CertTree := (.dual 9998 [(769,p 0x2a990730739439c8),(769,p 0xaa239cc),(2308,p 0x2239ce)] [])
theorem t74765_ok : checkTreeNode 11 72 10 [1,2,9,5,8,7,0,0,6,4] [] [] t74765 = true := by
  decide +kernel
def t74764 : CertTree := (.dual 9998 [(769,p 0x2a990730739439c82c418820c2),(769,p 0xaa239cc24418820c2),(2308,p 0x2239ce)] [])
theorem t74764_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,0,0,6,4] [9] [] t74764 = true := by
  decide +kernel
def t74763 : CertTree := (.advance 8 10 t113739)
theorem t74763_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,9,8,6,4] [] [] t74763 = true := by
  dsimp only [t74763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113739_ok]
  decide +kernel
def t74762 : CertTree := (.advance 8 10 t113738)
theorem t74762_ok : checkTreeNode 11 72 10 [1,2,0,5,7,9,0,8,6,4] [] [] t74762 = true := by
  dsimp only [t74762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113738_ok]
  decide +kernel
def t74761 : CertTree := (.conflictDup 2 4 7 9)
theorem t74761_ok : checkTreeNode 11 72 10 [1,2,9,5,7,0,0,8,6,4] [] [] t74761 = true := by
  decide +kernel
def t74760 : CertTree := (.dual 16 [(1,p 0x1544731431882c518828c2),(1,p 0x113c631431882c418820c2),(6,p 0x1e318c)] [])
theorem t74760_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,0,8,6,4] [9] [] t74760 = true := by
  decide +kernel
def t74759 : CertTree := (.advance 8 10 t113737)
theorem t74759_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,8,9,6,4] [] [] t74759 = true := by
  dsimp only [t74759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113737_ok]
  decide +kernel
def t74758 : CertTree := (.advance 8 10 t113736)
theorem t74758_ok : checkTreeNode 11 72 10 [1,2,0,5,7,9,8,0,6,4] [] [] t74758 = true := by
  dsimp only [t74758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113736_ok]
  decide +kernel
def t74757 : CertTree := (.conflictDup 0 3 3 5)
theorem t74757_ok : checkTreeNode 11 72 10 [1,2,9,5,7,0,8,0,6,4] [] [] t74757 = true := by
  decide +kernel
def t74756 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t74756_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,8,0,6,4] [9] [] t74756 = true := by
  decide +kernel
def t74755 : CertTree := (.conflictDup 4 6 7 9)
theorem t74755_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,0,9,6,4] [] [] t74755 = true := by
  decide +kernel
def t74754 : CertTree := (.advance 8 10 t113735)
theorem t74754_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,9,0,6,4] [] [] t74754 = true := by
  dsimp only [t74754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113735_ok]
  decide +kernel
def t74753 : CertTree := (.conflictDup 0 3 3 5)
theorem t74753_ok : checkTreeNode 11 72 10 [1,2,9,5,7,8,0,0,6,4] [] [] t74753 = true := by
  decide +kernel
def t74752 : CertTree := (.dual 9998 [(769,p 0x2a990730739439c82c418820c2),(769,p 0xaa239cc24418820c2),(2308,p 0x2239ce)] [])
theorem t74752_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,0,0,6,4] [9] [] t74752 = true := by
  decide +kernel
def t74751 : CertTree := (.conflictDup 5 7 7 10)
theorem t74751_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,8,6,7,4] [] [] t74751 = true := by
  decide +kernel
def t74750 : CertTree := (.conflictDup 3 5 6 8)
theorem t74750_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,8,6,7,4] [] [] t74750 = true := by
  decide +kernel
def t74749 : CertTree := (.conflictDup 1 3 8 10)
theorem t74749_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,8,6,7,4] [] [] t74749 = true := by
  decide +kernel
def t74748 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74748_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,8,6,7,4] [9] [] t74748 = true := by
  decide +kernel
def t74747 : CertTree := (.conflictDup 5 7 7 10)
theorem t74747_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,9,6,7,4] [] [] t74747 = true := by
  decide +kernel
def t74746 : CertTree := (.conflictDup 4 6 7 10)
theorem t74746_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,0,6,7,4] [] [] t74746 = true := by
  decide +kernel
def t74745 : CertTree := (.conflictDup 1 3 8 10)
theorem t74745_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,0,6,7,4] [] [] t74745 = true := by
  decide +kernel
def t74744 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t74744_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,0,6,7,4] [9] [] t74744 = true := by
  decide +kernel
def t74743 : CertTree := (.branch false t113732 [(2,t113733),(4,t113734)])
theorem t74743_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,7,6,8,4] [] [] t74743 = true := by
  dsimp only [t74743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113732_ok,t113733_ok,t113734_ok]
  decide +kernel
def t74742 : CertTree := (.conflictDup 3 5 7 9)
theorem t74742_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,7,6,8,4] [] [] t74742 = true := by
  decide +kernel
def t74741 : CertTree := (.conflictDup 0 3 8 10)
theorem t74741_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,7,6,8,4] [] [] t74741 = true := by
  decide +kernel
def t74740 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74740_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,7,6,8,4] [9] [] t74740 = true := by
  decide +kernel
def t74739 : CertTree := (.conflictDup 6 8 8 10)
theorem t74739_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,7,6,9,4] [] [] t74739 = true := by
  decide +kernel
def t74738 : CertTree := (.branch false t113729 [(2,t113730),(8,t113731)])
theorem t74738_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,7,6,0,4] [] [] t74738 = true := by
  dsimp only [t74738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113729_ok,t113730_ok,t113731_ok]
  decide +kernel
def t74737 : CertTree := (.dual 3 [(1,p 0x1525281a2948)] [])
theorem t74737_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,7,6,0,4] [] [] t74737 = true := by
  decide +kernel
def t74736 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t74736_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,7,6,0,4] [9] [] t74736 = true := by
  decide +kernel
def t74735 : CertTree := (.branch false t113726 [(2,t113727),(4,t113728)])
theorem t74735_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,9,6,8,4] [] [] t74735 = true := by
  dsimp only [t74735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113726_ok,t113727_ok,t113728_ok]
  decide +kernel
def t74734 : CertTree := (.conflictDup 3 5 7 9)
theorem t74734_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,0,6,8,4] [] [] t74734 = true := by
  decide +kernel
def t74733 : CertTree := (.conflictDup 0 3 8 10)
theorem t74733_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,0,6,8,4] [] [] t74733 = true := by
  decide +kernel
def t74732 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t74732_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,0,6,8,4] [9] [] t74732 = true := by
  decide +kernel
def t74731 : CertTree := (.conflictDup 5 7 7 9)
theorem t74731_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,8,6,9,4] [] [] t74731 = true := by
  decide +kernel
def t74730 : CertTree := (.conflictDup 3 5 6 8)
theorem t74730_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,8,6,0,4] [] [] t74730 = true := by
  decide +kernel
def t74729 : CertTree := (.conflictDup 2 4 6 8)
theorem t74729_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,8,6,0,4] [] [] t74729 = true := by
  decide +kernel
def t74728 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t74728_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,8,6,0,4] [9] [] t74728 = true := by
  decide +kernel
def t74727 : CertTree := (.conflictDup 3 5 8 10)
theorem t74727_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,0,6,9,4] [] [] t74727 = true := by
  decide +kernel
def t74726 : CertTree := (.conflictDup 4 6 6 8)
theorem t74726_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,9,6,0,4] [] [] t74726 = true := by
  decide +kernel
def t74725 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t74725_ok : checkTreeNode 11 72 10 [1,2,9,5,8,7,0,6,0,4] [] [] t74725 = true := by
  decide +kernel
def t74724 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t74724_ok : checkTreeNode 11 72 10 [1,2,0,5,8,7,0,6,0,4] [9] [] t74724 = true := by
  decide +kernel
def t74723 : CertTree := (.branch false t113723 [(2,t113724),(5,t113725)])
theorem t74723_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,8,6,9,4] [] [] t74723 = true := by
  dsimp only [t74723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113723_ok,t113724_ok,t113725_ok]
  decide +kernel
def t74722 : CertTree := (.branch false t113720 [(2,t113721),(8,t113722)])
theorem t74722_ok : checkTreeNode 11 72 10 [1,2,0,5,7,9,8,6,0,4] [] [] t74722 = true := by
  dsimp only [t74722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113720_ok,t113721_ok,t113722_ok]
  decide +kernel
def t74721 : CertTree := (.conflictDup 2 4 6 8)
theorem t74721_ok : checkTreeNode 11 72 10 [1,2,9,5,7,0,8,6,0,4] [] [] t74721 = true := by
  decide +kernel
def t74720 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t74720_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,8,6,0,4] [9] [] t74720 = true := by
  decide +kernel
def t74719 : CertTree := (.conflictDup 4 6 7 9)
theorem t74719_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,0,6,9,4] [] [] t74719 = true := by
  decide +kernel
def t74718 : CertTree := (.conflictDup 4 6 6 8)
theorem t74718_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,9,6,0,4] [] [] t74718 = true := by
  decide +kernel
def t74717 : CertTree := (.conflictDup 0 3 3 5)
theorem t74717_ok : checkTreeNode 11 72 10 [1,2,9,5,7,8,0,6,0,4] [] [] t74717 = true := by
  decide +kernel
def t74716 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t74716_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,0,6,0,4] [9] [] t74716 = true := by
  decide +kernel
def t74715 : CertTree := (.conflictDup 5 7 7 9)
theorem t74715_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,6,8,7,4] [] [] t74715 = true := by
  decide +kernel
def t74714 : CertTree := (.conflictDup 3 5 6 8)
theorem t74714_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,6,8,7,4] [] [] t74714 = true := by
  decide +kernel
def t74713 : CertTree := (.conflictDup 1 3 8 10)
theorem t74713_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,6,8,7,4] [] [] t74713 = true := by
  decide +kernel
def t74712 : CertTree := (.dual 9998 [(667,p 0x99e39482c518820c2),(666,p 0x89e39482c418820c2)] [])
theorem t74712_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,6,8,7,4] [9] [] t74712 = true := by
  decide +kernel
def t74711 : CertTree := (.branch false t113717 [(2,t113718),(4,t113719)])
theorem t74711_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,6,9,7,4] [] [] t74711 = true := by
  dsimp only [t74711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113717_ok,t113718_ok,t113719_ok]
  decide +kernel
def t74710 : CertTree := (.conflictDup 3 5 5 7)
theorem t74710_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,6,0,7,4] [] [] t74710 = true := by
  decide +kernel
def t74709 : CertTree := (.conflictDup 1 3 8 10)
theorem t74709_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,6,0,7,4] [] [] t74709 = true := by
  decide +kernel
def t74708 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t74708_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,6,0,7,4] [9] [] t74708 = true := by
  decide +kernel
def t74707 : CertTree := (.branch false t113714 [(2,t113715),(5,t113716)])
theorem t74707_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,6,9,7,4] [] [] t74707 = true := by
  dsimp only [t74707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113714_ok,t113715_ok,t113716_ok]
  decide +kernel
def t74706 : CertTree := (.branch false t113711 [(2,t113712),(7,t113713)])
theorem t74706_ok : checkTreeNode 11 72 10 [1,2,0,5,8,9,6,0,7,4] [] [] t74706 = true := by
  dsimp only [t74706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113711_ok,t113712_ok,t113713_ok]
  decide +kernel
def t74705 : CertTree := (.conflictDup 1 3 8 10)
theorem t74705_ok : checkTreeNode 11 72 10 [1,2,9,5,8,0,6,0,7,4] [] [] t74705 = true := by
  decide +kernel
def t74704 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t74704_ok : checkTreeNode 11 72 10 [1,2,0,5,8,0,6,0,7,4] [9] [] t74704 = true := by
  decide +kernel
def t74703 : CertTree := (.conflictDup 5 7 7 9)
theorem t74703_ok : checkTreeNode 11 72 10 [1,2,0,5,0,9,6,7,8,4] [] [] t74703 = true := by
  decide +kernel
def t74702 : CertTree := (.branch false t113708 [(2,t113709),(5,t113710)])
theorem t74702_ok : checkTreeNode 11 72 10 [1,2,0,5,9,0,6,7,8,4] [] [] t74702 = true := by
  dsimp only [t74702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113708_ok,t113709_ok,t113710_ok]
  decide +kernel
def t74701 : CertTree := (.conflictDup 0 3 8 10)
theorem t74701_ok : checkTreeNode 11 72 10 [1,2,9,5,0,0,6,7,8,4] [] [] t74701 = true := by
  decide +kernel
def t74700 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74700_ok : checkTreeNode 11 72 10 [1,2,0,5,0,0,6,7,8,4] [9] [] t74700 = true := by
  decide +kernel
def t74699 : CertTree := (.conflictDup 6 8 8 10)
theorem t74699_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,6,7,9,4] [] [] t74699 = true := by
  decide +kernel
def t74698 : CertTree := (.conflictDup 3 5 5 7)
theorem t74698_ok : checkTreeNode 11 72 10 [1,2,0,5,9,8,6,7,0,4] [] [] t74698 = true := by
  decide +kernel
def t74697 : CertTree := (.conflictDup 2 4 5 7)
theorem t74697_ok : checkTreeNode 11 72 10 [1,2,9,5,0,8,6,7,0,4] [] [] t74697 = true := by
  decide +kernel
def t74696 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t74696_ok : checkTreeNode 11 72 10 [1,2,0,5,0,8,6,7,0,4] [9] [] t74696 = true := by
  decide +kernel
def t74695 : CertTree := (.branch false t113705 [(2,t113706),(4,t113707)])
theorem t74695_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,6,9,8,4] [] [] t74695 = true := by
  dsimp only [t74695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113705_ok,t113706_ok,t113707_ok]
  decide +kernel
def t74694 : CertTree := (.branch false t113702 [(2,t113703),(7,t113704)])
theorem t74694_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,6,0,8,4] [] [] t74694 = true := by
  dsimp only [t74694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113702_ok,t113703_ok,t113704_ok]
  decide +kernel
def t74693 : CertTree := (.conflictDup 0 3 8 10)
theorem t74693_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,6,0,8,4] [] [] t74693 = true := by
  decide +kernel
def t74692 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t74692_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,6,0,8,4] [9] [] t74692 = true := by
  decide +kernel
def t74691 : CertTree := (.conflictDup 5 7 8 10)
theorem t74691_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,6,8,9,4] [] [] t74691 = true := by
  decide +kernel
def t74690 : CertTree := (.conflictDup 3 5 6 8)
theorem t74690_ok : checkTreeNode 11 72 10 [1,2,0,5,9,7,6,8,0,4] [] [] t74690 = true := by
  decide +kernel
def t74689 : CertTree := (.conflictDup 2 4 6 8)
theorem t74689_ok : checkTreeNode 11 72 10 [1,2,9,5,0,7,6,8,0,4] [] [] t74689 = true := by
  decide +kernel
def t74688 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t74688_ok : checkTreeNode 11 72 10 [1,2,0,5,0,7,6,8,0,4] [9] [] t74688 = true := by
  decide +kernel
def t74687 : CertTree := (.branch false t113699 [(2,t113700),(5,t113701)])
theorem t74687_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,6,8,9,4] [] [] t74687 = true := by
  dsimp only [t74687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113699_ok,t113700_ok,t113701_ok]
  decide +kernel
def t74686 : CertTree := (.branch false t113696 [(2,t113697),(8,t113698)])
theorem t74686_ok : checkTreeNode 11 72 10 [1,2,0,5,7,9,6,8,0,4] [] [] t74686 = true := by
  dsimp only [t74686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113696_ok,t113697_ok,t113698_ok]
  decide +kernel
def t74685 : CertTree := (.conflictDup 2 4 6 8)
theorem t74685_ok : checkTreeNode 11 72 10 [1,2,9,5,7,0,6,8,0,4] [] [] t74685 = true := by
  decide +kernel
def t74684 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t74684_ok : checkTreeNode 11 72 10 [1,2,0,5,7,0,6,8,0,4] [9] [] t74684 = true := by
  decide +kernel
def t74683 : CertTree := (.branch false t113693 [(2,t113694),(7,t113695)])
theorem t74683_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,6,0,9,4] [] [] t74683 = true := by
  dsimp only [t74683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113693_ok,t113694_ok,t113695_ok]
  decide +kernel
def t74682 : CertTree := (.conflictDup 4 6 6 8)
theorem t74682_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,6,9,0,4] [] [] t74682 = true := by
  decide +kernel
def t74681 : CertTree := (.conflictDup 2 4 5 7)
theorem t74681_ok : checkTreeNode 11 72 10 [1,2,9,5,7,8,6,0,0,4] [] [] t74681 = true := by
  decide +kernel
def t74680 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t74680_ok : checkTreeNode 11 72 10 [1,2,0,5,7,8,6,0,0,4] [9] [] t74680 = true := by
  decide +kernel
def t42098 : CertTree := (.branch false t74792 [(2,t74793),(4,t74794),(5,t74795)])
theorem t42098_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,8,7,6,4] [] [] t42098 = true := by
  dsimp only [t42098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74792_ok,t74793_ok,t74794_ok,t74795_ok]
  decide +kernel
def t42097 : CertTree := (.branch false t74788 [(2,t74789),(4,t74790),(6,t74791)])
theorem t42097_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,0,7,6,4] [] [] t42097 = true := by
  dsimp only [t42097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74788_ok,t74789_ok,t74790_ok,t74791_ok]
  decide +kernel
def t42096 : CertTree := (.conflictDup 3 5 7 9)
theorem t42096_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,0,7,6,4] [] [] t42096 = true := by
  decide +kernel
def t42095 : CertTree := (.conflictDup 1 3 8 10)
theorem t42095_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,0,7,6,4] [] [] t42095 = true := by
  decide +kernel
def t42094 : CertTree := (.dual 7 [(1,p 0x2a89e31482c418820c2)] [])
theorem t42094_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,0,7,6,4] [8] [] t42094 = true := by
  decide +kernel
def t42093 : CertTree := (.branch false t74784 [(2,t74785),(4,t74786),(5,t74787)])
theorem t42093_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,7,8,6,4] [] [] t42093 = true := by
  dsimp only [t42093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74784_ok,t74785_ok,t74786_ok,t74787_ok]
  decide +kernel
def t42092 : CertTree := (.branch false t74780 [(2,t74781),(4,t74782),(7,t74783)])
theorem t42092_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,7,0,6,4] [] [] t42092 = true := by
  dsimp only [t42092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74780_ok,t74781_ok,t74782_ok,t74783_ok]
  decide +kernel
def t42091 : CertTree := (.branch false t74776 [(2,t74777),(5,t74778),(7,t74779)])
theorem t42091_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,7,0,6,4] [] [] t42091 = true := by
  dsimp only [t42091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74776_ok,t74777_ok,t74778_ok,t74779_ok]
  decide +kernel
def t42090 : CertTree := (.conflictDup 1 3 8 10)
theorem t42090_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,7,0,6,4] [] [] t42090 = true := by
  decide +kernel
def t42089 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t42089_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,7,0,6,4] [8] [] t42089 = true := by
  decide +kernel
def t42088 : CertTree := (.branch false t74772 [(2,t74773),(4,t74774),(6,t74775)])
theorem t42088_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,0,8,6,4] [] [] t42088 = true := by
  dsimp only [t42088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74772_ok,t74773_ok,t74774_ok,t74775_ok]
  decide +kernel
def t42087 : CertTree := (.branch false t74768 [(2,t74769),(4,t74770),(7,t74771)])
theorem t42087_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,8,0,6,4] [] [] t42087 = true := by
  dsimp only [t42087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74768_ok,t74769_ok,t74770_ok,t74771_ok]
  decide +kernel
def t42086 : CertTree := (.branch false t74764 [(2,t74765),(6,t74766),(7,t74767)])
theorem t42086_ok : checkTreeNode 11 72 9 [1,2,0,5,8,7,0,0,6,4] [] [] t42086 = true := by
  dsimp only [t42086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74764_ok,t74765_ok,t74766_ok,t74767_ok]
  decide +kernel
def t42085 : CertTree := (.conflictDup 1 3 8 10)
theorem t42085_ok : checkTreeNode 11 72 9 [1,2,8,5,0,7,0,0,6,4] [] [] t42085 = true := by
  decide +kernel
def t42084 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t42084_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,0,0,6,4] [8] [] t42084 = true := by
  decide +kernel
def t42083 : CertTree := (.branch false t74760 [(2,t74761),(5,t74762),(6,t74763)])
theorem t42083_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,0,8,6,4] [] [] t42083 = true := by
  dsimp only [t42083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74760_ok,t74761_ok,t74762_ok,t74763_ok]
  decide +kernel
def t42082 : CertTree := (.branch false t74756 [(2,t74757),(5,t74758),(7,t74759)])
theorem t42082_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,8,0,6,4] [] [] t42082 = true := by
  dsimp only [t42082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74756_ok,t74757_ok,t74758_ok,t74759_ok]
  decide +kernel
def t42081 : CertTree := (.branch false t74752 [(2,t74753),(6,t74754),(7,t74755)])
theorem t42081_ok : checkTreeNode 11 72 9 [1,2,0,5,7,8,0,0,6,4] [] [] t42081 = true := by
  dsimp only [t42081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74752_ok,t74753_ok,t74754_ok,t74755_ok]
  decide +kernel
def t42080 : CertTree := (.conflictDup 1 3 8 10)
theorem t42080_ok : checkTreeNode 11 72 9 [1,2,8,5,7,0,0,0,6,4] [] [] t42080 = true := by
  decide +kernel
def t42079 : CertTree := (.dual 10001 [(667,p 0x55544731439882c518828c2),(666,p 0x5513c6314318824418820c2),(2667,p 0x89e318c)] [])
theorem t42079_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,0,0,6,4] [8] [] t42079 = true := by
  decide +kernel
def t42078 : CertTree := (.branch false t74748 [(2,t74749),(4,t74750),(5,t74751)])
theorem t42078_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,8,6,7,4] [] [] t42078 = true := by
  dsimp only [t42078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74748_ok,t74749_ok,t74750_ok,t74751_ok]
  decide +kernel
def t42077 : CertTree := (.branch false t74744 [(2,t74745),(4,t74746),(6,t74747)])
theorem t42077_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,0,6,7,4] [] [] t42077 = true := by
  dsimp only [t42077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74744_ok,t74745_ok,t74746_ok,t74747_ok]
  decide +kernel
def t42076 : CertTree := (.conflictDup 3 5 7 9)
theorem t42076_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,0,6,7,4] [] [] t42076 = true := by
  decide +kernel
def t42075 : CertTree := (.conflictDup 0 3 8 10)
theorem t42075_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,0,6,7,4] [] [] t42075 = true := by
  decide +kernel
def t42074 : CertTree := (.dual 7 [(1,p 0x2a89e31482c418820c2)] [])
theorem t42074_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,0,6,7,4] [8] [] t42074 = true := by
  decide +kernel
def t42073 : CertTree := (.branch false t74740 [(2,t74741),(4,t74742),(5,t74743)])
theorem t42073_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,7,6,8,4] [] [] t42073 = true := by
  dsimp only [t42073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74740_ok,t74741_ok,t74742_ok,t74743_ok]
  decide +kernel
def t42072 : CertTree := (.branch false t74736 [(2,t74737),(4,t74738),(8,t74739)])
theorem t42072_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,7,6,0,4] [] [] t42072 = true := by
  dsimp only [t42072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74736_ok,t74737_ok,t74738_ok,t74739_ok]
  decide +kernel
def t42071 : CertTree := (.conflictDup 3 5 6 8)
theorem t42071_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,7,6,0,4] [] [] t42071 = true := by
  decide +kernel
def t42070 : CertTree := (.conflictDup 2 4 6 8)
theorem t42070_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,7,6,0,4] [] [] t42070 = true := by
  decide +kernel
def t42069 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t42069_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,7,6,0,4] [8] [] t42069 = true := by
  decide +kernel
def t42068 : CertTree := (.branch false t74732 [(2,t74733),(4,t74734),(6,t74735)])
theorem t42068_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,0,6,8,4] [] [] t42068 = true := by
  dsimp only [t42068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74732_ok,t74733_ok,t74734_ok,t74735_ok]
  decide +kernel
def t42067 : CertTree := (.branch false t74728 [(2,t74729),(4,t74730),(8,t74731)])
theorem t42067_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,8,6,0,4] [] [] t42067 = true := by
  dsimp only [t42067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74728_ok,t74729_ok,t74730_ok,t74731_ok]
  decide +kernel
def t42066 : CertTree := (.branch false t74724 [(2,t74725),(6,t74726),(8,t74727)])
theorem t42066_ok : checkTreeNode 11 72 9 [1,2,0,5,8,7,0,6,0,4] [] [] t42066 = true := by
  dsimp only [t42066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74724_ok,t74725_ok,t74726_ok,t74727_ok]
  decide +kernel
def t42065 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t42065_ok : checkTreeNode 11 72 9 [1,2,8,5,0,7,0,6,0,4] [] [] t42065 = true := by
  decide +kernel
def t42064 : CertTree := (.dual 7 [(1,p 0xa94941520e61e31482c418820c2)] [])
theorem t42064_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,0,6,0,4] [8] [] t42064 = true := by
  decide +kernel
def t42063 : CertTree := (.conflictDup 3 5 8 10)
theorem t42063_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,0,6,8,4] [] [] t42063 = true := by
  decide +kernel
def t42062 : CertTree := (.branch false t74720 [(2,t74721),(5,t74722),(8,t74723)])
theorem t42062_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,8,6,0,4] [] [] t42062 = true := by
  dsimp only [t42062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74720_ok,t74721_ok,t74722_ok,t74723_ok]
  decide +kernel
def t42061 : CertTree := (.branch false t74716 [(2,t74717),(6,t74718),(8,t74719)])
theorem t42061_ok : checkTreeNode 11 72 9 [1,2,0,5,7,8,0,6,0,4] [] [] t42061 = true := by
  dsimp only [t42061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74716_ok,t74717_ok,t74718_ok,t74719_ok]
  decide +kernel
def t42060 : CertTree := (.dual 10001 [(667,p 0x1529282a89062873103186),(333,p 0x1529282a78e62863103186),(1000,p 0x54a4a089a318a)] [])
theorem t42060_ok : checkTreeNode 11 72 9 [1,2,8,5,7,0,0,6,0,4] [] [] t42060 = true := by
  decide +kernel
def t42059 : CertTree := (.dual 7 [(1,p 0xa94941544731431882c418820c2)] [])
theorem t42059_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,0,6,0,4] [8] [] t42059 = true := by
  decide +kernel
def t42058 : CertTree := (.branch false t74712 [(2,t74713),(4,t74714),(5,t74715)])
theorem t42058_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,6,8,7,4] [] [] t42058 = true := by
  dsimp only [t42058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74712_ok,t74713_ok,t74714_ok,t74715_ok]
  decide +kernel
def t42057 : CertTree := (.branch false t74708 [(2,t74709),(4,t74710),(7,t74711)])
theorem t42057_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,6,0,7,4] [] [] t42057 = true := by
  dsimp only [t42057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74708_ok,t74709_ok,t74710_ok,t74711_ok]
  decide +kernel
def t42056 : CertTree := (.branch false t74704 [(2,t74705),(5,t74706),(7,t74707)])
theorem t42056_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,6,0,7,4] [] [] t42056 = true := by
  dsimp only [t42056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74704_ok,t74705_ok,t74706_ok,t74707_ok]
  decide +kernel
def t42055 : CertTree := (.conflictDup 0 3 8 10)
theorem t42055_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,6,0,7,4] [] [] t42055 = true := by
  decide +kernel
def t42054 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t42054_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,6,0,7,4] [8] [] t42054 = true := by
  decide +kernel
def t42053 : CertTree := (.branch false t74700 [(2,t74701),(4,t74702),(5,t74703)])
theorem t42053_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,6,7,8,4] [] [] t42053 = true := by
  dsimp only [t42053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74700_ok,t74701_ok,t74702_ok,t74703_ok]
  decide +kernel
def t42052 : CertTree := (.branch false t74696 [(2,t74697),(4,t74698),(8,t74699)])
theorem t42052_ok : checkTreeNode 11 72 9 [1,2,0,5,0,8,6,7,0,4] [] [] t42052 = true := by
  dsimp only [t42052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74696_ok,t74697_ok,t74698_ok,t74699_ok]
  decide +kernel
def t42051 : CertTree := (.conflictDup 3 5 6 8)
theorem t42051_ok : checkTreeNode 11 72 9 [1,2,0,5,8,0,6,7,0,4] [] [] t42051 = true := by
  decide +kernel
def t42050 : CertTree := (.conflictDup 2 4 6 8)
theorem t42050_ok : checkTreeNode 11 72 9 [1,2,8,5,0,0,6,7,0,4] [] [] t42050 = true := by
  decide +kernel
def t42049 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t42049_ok : checkTreeNode 11 72 9 [1,2,0,5,0,0,6,7,0,4] [8] [] t42049 = true := by
  decide +kernel
def t42048 : CertTree := (.branch false t74692 [(2,t74693),(4,t74694),(7,t74695)])
theorem t42048_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,6,0,8,4] [] [] t42048 = true := by
  dsimp only [t42048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74692_ok,t74693_ok,t74694_ok,t74695_ok]
  decide +kernel
def t42047 : CertTree := (.branch false t74688 [(2,t74689),(4,t74690),(8,t74691)])
theorem t42047_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,6,8,0,4] [] [] t42047 = true := by
  dsimp only [t42047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74688_ok,t74689_ok,t74690_ok,t74691_ok]
  decide +kernel
def t42046 : CertTree := (.conflictDup 3 5 5 7)
theorem t42046_ok : checkTreeNode 11 72 9 [1,2,0,5,8,7,6,0,0,4] [] [] t42046 = true := by
  decide +kernel
def t42045 : CertTree := (.conflictDup 2 4 5 7)
theorem t42045_ok : checkTreeNode 11 72 9 [1,2,8,5,0,7,6,0,0,4] [] [] t42045 = true := by
  decide +kernel
def t42044 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t42044_ok : checkTreeNode 11 72 9 [1,2,0,5,0,7,6,0,0,4] [8] [] t42044 = true := by
  decide +kernel
def t42043 : CertTree := (.conflictDup 3 5 8 10)
theorem t42043_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,6,0,8,4] [] [] t42043 = true := by
  decide +kernel
def t42042 : CertTree := (.branch false t74684 [(2,t74685),(5,t74686),(8,t74687)])
theorem t42042_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,6,8,0,4] [] [] t42042 = true := by
  dsimp only [t42042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74684_ok,t74685_ok,t74686_ok,t74687_ok]
  decide +kernel
def t42041 : CertTree := (.branch false t74680 [(2,t74681),(7,t74682),(8,t74683)])
theorem t42041_ok : checkTreeNode 11 72 9 [1,2,0,5,7,8,6,0,0,4] [] [] t42041 = true := by
  dsimp only [t42041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74680_ok,t74681_ok,t74682_ok,t74683_ok]
  decide +kernel
def t42040 : CertTree := (.dual 10001 [(333,p 0xaaa520e4473143988),(1000,p 0xaaa520e4473143188),(334,p 0xaa2420e3c73143188)] [])
theorem t42040_ok : checkTreeNode 11 72 9 [1,2,8,5,7,0,6,0,0,4] [] [] t42040 = true := by
  decide +kernel
def t42039 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t42039_ok : checkTreeNode 11 72 9 [1,2,0,5,7,0,6,0,0,4] [8] [] t42039 = true := by
  decide +kernel
def t20075 : CertTree := (.branch false t42094 [(2,t42095),(4,t42096),(5,t42097),(6,t42098)])
theorem t20075_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,0,7,6,4] [] [] t20075 = true := by
  dsimp only [t20075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42094_ok,t42095_ok,t42096_ok,t42097_ok,t42098_ok]
  decide +kernel
def t20074 : CertTree := (.branch false t42089 [(2,t42090),(4,t42091),(5,t42092),(7,t42093)])
theorem t20074_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,7,0,6,4] [] [] t20074 = true := by
  dsimp only [t20074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42089_ok,t42090_ok,t42091_ok,t42092_ok,t42093_ok]
  decide +kernel
def t20073 : CertTree := (.branch false t42084 [(2,t42085),(4,t42086),(6,t42087),(7,t42088)])
theorem t20073_ok : checkTreeNode 11 72 8 [1,2,0,5,0,7,0,0,6,4] [] [] t20073 = true := by
  dsimp only [t20073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42084_ok,t42085_ok,t42086_ok,t42087_ok,t42088_ok]
  decide +kernel
def t20072 : CertTree := (.branch false t42079 [(2,t42080),(5,t42081),(6,t42082),(7,t42083)])
theorem t20072_ok : checkTreeNode 11 72 8 [1,2,0,5,7,0,0,0,6,4] [] [] t20072 = true := by
  dsimp only [t20072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42079_ok,t42080_ok,t42081_ok,t42082_ok,t42083_ok]
  decide +kernel
def t20071 : CertTree := (.conflictDup 0 3 8 10)
theorem t20071_ok : checkTreeNode 11 72 8 [1,2,7,5,0,0,0,0,6,4] [] [] t20071 = true := by
  decide +kernel
def t20070 : CertTree := (.dual 10002 [(1667,p 0xaa279a314824418820c2),(3333,p 0x2279a294a)] [])
theorem t20070_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,0,0,6,4] [7] [] t20070 = true := by
  decide +kernel
def t20069 : CertTree := (.branch false t42074 [(2,t42075),(4,t42076),(5,t42077),(6,t42078)])
theorem t20069_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,0,6,7,4] [] [] t20069 = true := by
  dsimp only [t20069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42074_ok,t42075_ok,t42076_ok,t42077_ok,t42078_ok]
  decide +kernel
def t20068 : CertTree := (.branch false t42069 [(2,t42070),(4,t42071),(5,t42072),(8,t42073)])
theorem t20068_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,7,6,0,4] [] [] t20068 = true := by
  dsimp only [t20068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42069_ok,t42070_ok,t42071_ok,t42072_ok,t42073_ok]
  decide +kernel
def t20067 : CertTree := (.branch false t42064 [(2,t42065),(4,t42066),(6,t42067),(8,t42068)])
theorem t20067_ok : checkTreeNode 11 72 8 [1,2,0,5,0,7,0,6,0,4] [] [] t20067 = true := by
  dsimp only [t20067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42064_ok,t42065_ok,t42066_ok,t42067_ok,t42068_ok]
  decide +kernel
def t20066 : CertTree := (.branch false t42059 [(2,t42060),(5,t42061),(6,t42062),(8,t42063)])
theorem t20066_ok : checkTreeNode 11 72 8 [1,2,0,5,7,0,0,6,0,4] [] [] t20066 = true := by
  dsimp only [t20066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42059_ok,t42060_ok,t42061_ok,t42062_ok,t42063_ok]
  decide +kernel
def t20065 : CertTree := (.dual 10000 [(833,p 0xa94941144d18a40c51852882942),(1667,p 0x152928228962948)] [])
theorem t20065_ok : checkTreeNode 11 72 8 [1,2,7,5,0,0,0,6,0,4] [] [] t20065 = true := by
  decide +kernel
def t20064 : CertTree := (.dual 7 [(1,p 0x1529282a89e31482c418820c2)] [])
theorem t20064_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,0,6,0,4] [7] [] t20064 = true := by
  decide +kernel
def t20063 : CertTree := (.branch false t42054 [(2,t42055),(4,t42056),(5,t42057),(7,t42058)])
theorem t20063_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,6,0,7,4] [] [] t20063 = true := by
  dsimp only [t20063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42054_ok,t42055_ok,t42056_ok,t42057_ok,t42058_ok]
  decide +kernel
def t20062 : CertTree := (.branch false t42049 [(2,t42050),(4,t42051),(5,t42052),(8,t42053)])
theorem t20062_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,6,7,0,4] [] [] t20062 = true := by
  dsimp only [t20062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42049_ok,t42050_ok,t42051_ok,t42052_ok,t42053_ok]
  decide +kernel
def t20061 : CertTree := (.branch false t42044 [(2,t42045),(4,t42046),(7,t42047),(8,t42048)])
theorem t20061_ok : checkTreeNode 11 72 8 [1,2,0,5,0,7,6,0,0,4] [] [] t20061 = true := by
  dsimp only [t20061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42044_ok,t42045_ok,t42046_ok,t42047_ok,t42048_ok]
  decide +kernel
def t20060 : CertTree := (.branch false t42039 [(2,t42040),(5,t42041),(7,t42042),(8,t42043)])
theorem t20060_ok : checkTreeNode 11 72 8 [1,2,0,5,7,0,6,0,0,4] [] [] t20060 = true := by
  dsimp only [t20060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42039_ok,t42040_ok,t42041_ok,t42042_ok,t42043_ok]
  decide +kernel
def t20059 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t20059_ok : checkTreeNode 11 72 8 [1,2,7,5,0,0,6,0,0,4] [] [] t20059 = true := by
  decide +kernel
def t20058 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t20058_ok : checkTreeNode 11 72 8 [1,2,0,5,0,0,6,0,0,4] [7] [] t20058 = true := by
  decide +kernel
def t7178 : CertTree := (.dual 9999 [(833,p 0x2aaaa990628f2c518828c2),(834,p 0x2aa9e78c628b1c318818c2)] [])
theorem t7178_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,0,0,0,4] [6] [] t7178 = true := by
  decide +kernel
def t7177 : CertTree := (.branch false t20070 [(2,t20071),(4,t20072),(5,t20073),(6,t20074),(7,t20075)])
theorem t7177_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,0,0,6,4] [] [] t7177 = true := by
  dsimp only [t7177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20070_ok,t20071_ok,t20072_ok,t20073_ok,t20074_ok,t20075_ok]
  decide +kernel
def t7176 : CertTree := (.branch false t20064 [(2,t20065),(4,t20066),(5,t20067),(6,t20068),(8,t20069)])
theorem t7176_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,0,6,0,4] [] [] t7176 = true := by
  dsimp only [t7176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20064_ok,t20065_ok,t20066_ok,t20067_ok,t20068_ok,t20069_ok]
  decide +kernel
def t7175 : CertTree := (.branch false t20058 [(2,t20059),(4,t20060),(5,t20061),(7,t20062),(8,t20063)])
theorem t7175_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,6,0,0,4] [] [] t7175 = true := by
  dsimp only [t7175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20058_ok,t20059_ok,t20060_ok,t20061_ok,t20062_ok,t20063_ok]
  decide +kernel
end Pure11L72
