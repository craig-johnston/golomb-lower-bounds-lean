import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200947 : CertTree := (.conflictDup 4 7 7 10)
theorem t200947_ok : checkTreeNode 12 85 14 [2,3,0,1,11,9,7,13,8,6,4] [] [] t200947 = true := by
  decide +kernel
def t200946 : CertTree := (.conflictDup 0 3 8 11)
theorem t200946_ok : checkTreeNode 12 85 14 [2,3,13,1,11,9,7,0,8,6,4] [] [] t200946 = true := by
  decide +kernel
def t200945 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200945_ok : checkTreeNode 12 85 14 [2,3,0,1,11,9,7,0,8,6,4] [13] [] t200945 = true := by
  decide +kernel
def t185023 : CertTree := (.branch false t200945 [(2,t200946),(7,t200947)])
theorem t185023_ok : checkTreeNode 12 85 13 [2,3,0,1,11,9,7,0,8,6,4] [] [] t185023 = true := by
  dsimp only [t185023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200945_ok,t200946_ok,t200947_ok]
  decide +kernel
def t185022 : CertTree := (.conflictDup 3 6 8 11)
theorem t185022_ok : checkTreeNode 12 85 13 [2,3,0,1,12,8,7,9,11,6,4] [] [] t185022 = true := by
  decide +kernel
def t185021 : CertTree := (.conflictDup 0 3 8 10)
theorem t185021_ok : checkTreeNode 12 85 13 [2,3,12,1,0,8,7,9,11,6,4] [] [] t185021 = true := by
  decide +kernel
def t185020 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185020_ok : checkTreeNode 12 85 13 [2,3,0,1,0,8,7,9,11,6,4] [12] [] t185020 = true := by
  decide +kernel
def t185019 : CertTree := (.conflictDup 3 7 7 11)
theorem t185019_ok : checkTreeNode 12 85 13 [2,3,0,1,12,7,9,11,8,6,4] [] [] t185019 = true := by
  decide +kernel
def t185018 : CertTree := (.conflictDup 0 4 8 11)
theorem t185018_ok : checkTreeNode 12 85 13 [2,3,12,1,0,7,9,11,8,6,4] [] [] t185018 = true := by
  decide +kernel
def t185017 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185017_ok : checkTreeNode 12 85 13 [2,3,0,1,0,7,9,11,8,6,4] [12] [] t185017 = true := by
  decide +kernel
def t155947 : CertTree := (.conflictDup 5 7 8 10)
theorem t155947_ok : checkTreeNode 12 85 12 [2,3,0,1,0,9,8,7,11,6,4] [] [] t155947 = true := by
  decide +kernel
def t155946 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t155946_ok : checkTreeNode 12 85 12 [2,3,0,1,11,9,8,7,0,6,4] [] [] t155946 = true := by
  decide +kernel
def t155945 : CertTree := (.conflictDup 1 4 6 8)
theorem t155945_ok : checkTreeNode 12 85 12 [2,3,11,1,0,9,8,7,0,6,4] [] [] t155945 = true := by
  decide +kernel
def t155944 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155944_ok : checkTreeNode 12 85 12 [2,3,0,1,0,9,8,7,0,6,4] [11] [] t155944 = true := by
  decide +kernel
def t155943 : CertTree := (.conflictDup 5 7 8 11)
theorem t155943_ok : checkTreeNode 12 85 12 [2,3,0,1,0,8,11,7,9,6,4] [] [] t155943 = true := by
  decide +kernel
def t155942 : CertTree := (.conflictDup 4 6 8 11)
theorem t155942_ok : checkTreeNode 12 85 12 [2,3,0,1,11,8,0,7,9,6,4] [] [] t155942 = true := by
  decide +kernel
def t155941 : CertTree := (.conflictDup 1 4 8 10)
theorem t155941_ok : checkTreeNode 12 85 12 [2,3,11,1,0,8,0,7,9,6,4] [] [] t155941 = true := by
  decide +kernel
def t155940 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t155940_ok : checkTreeNode 12 85 12 [2,3,0,1,0,8,0,7,9,6,4] [11] [] t155940 = true := by
  decide +kernel
def t155939 : CertTree := (.conflictDup 5 7 8 10)
theorem t155939_ok : checkTreeNode 12 85 12 [2,3,0,1,0,8,9,7,11,6,4] [] [] t155939 = true := by
  decide +kernel
def t155938 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t155938_ok : checkTreeNode 12 85 12 [2,3,0,1,11,8,9,7,0,6,4] [] [] t155938 = true := by
  decide +kernel
def t155937 : CertTree := (.conflictDup 0 3 6 8)
theorem t155937_ok : checkTreeNode 12 85 12 [2,3,11,1,0,8,9,7,0,6,4] [] [] t155937 = true := by
  decide +kernel
def t155936 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155936_ok : checkTreeNode 12 85 12 [2,3,0,1,0,8,9,7,0,6,4] [11] [] t155936 = true := by
  decide +kernel
def t155935 : CertTree := (.conflictDup 6 8 8 11)
theorem t155935_ok : checkTreeNode 12 85 12 [2,3,0,1,0,9,7,11,8,6,4] [] [] t155935 = true := by
  decide +kernel
def t155934 : CertTree := (.advance 3 5 t185023)
theorem t155934_ok : checkTreeNode 12 85 12 [2,3,0,1,11,9,7,0,8,6,4] [] [] t155934 = true := by
  dsimp only [t155934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185023_ok]
  decide +kernel
def t155933 : CertTree := (.conflictDup 1 3 8 10)
theorem t155933_ok : checkTreeNode 12 85 12 [2,3,11,1,0,9,7,0,8,6,4] [] [] t155933 = true := by
  decide +kernel
def t155932 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155932_ok : checkTreeNode 12 85 12 [2,3,0,1,0,9,7,0,8,6,4] [11] [] t155932 = true := by
  decide +kernel
def t155931 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t155931_ok : checkTreeNode 12 85 12 [2,3,0,1,0,9,7,8,11,6,4] [] [] t155931 = true := by
  decide +kernel
def t155930 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t155930_ok : checkTreeNode 12 85 12 [2,3,0,1,11,9,7,8,0,6,4] [] [] t155930 = true := by
  decide +kernel
def t155929 : CertTree := (.conflictDup 1 4 6 8)
theorem t155929_ok : checkTreeNode 12 85 12 [2,3,11,1,0,9,7,8,0,6,4] [] [] t155929 = true := by
  decide +kernel
def t155928 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155928_ok : checkTreeNode 12 85 12 [2,3,0,1,0,9,7,8,0,6,4] [11] [] t155928 = true := by
  decide +kernel
def t155927 : CertTree := (.branch false t185020 [(2,t185021),(4,t185022)])
theorem t155927_ok : checkTreeNode 12 85 12 [2,3,0,1,0,8,7,9,11,6,4] [] [] t155927 = true := by
  dsimp only [t155927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185020_ok,t185021_ok,t185022_ok]
  decide +kernel
def t155926 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t155926_ok : checkTreeNode 12 85 12 [2,3,0,1,11,8,7,9,0,6,4] [] [] t155926 = true := by
  decide +kernel
def t155925 : CertTree := (.conflictDup 0 3 6 8)
theorem t155925_ok : checkTreeNode 12 85 12 [2,3,11,1,0,8,7,9,0,6,4] [] [] t155925 = true := by
  decide +kernel
def t155924 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155924_ok : checkTreeNode 12 85 12 [2,3,0,1,0,8,7,9,0,6,4] [11] [] t155924 = true := by
  decide +kernel
def t155923 : CertTree := (.conflictDup 5 7 8 11)
theorem t155923_ok : checkTreeNode 12 85 12 [2,3,0,1,0,7,11,9,8,6,4] [] [] t155923 = true := by
  decide +kernel
def t155922 : CertTree := (.conflictDup 4 6 8 11)
theorem t155922_ok : checkTreeNode 12 85 12 [2,3,0,1,11,7,0,9,8,6,4] [] [] t155922 = true := by
  decide +kernel
def t155921 : CertTree := (.conflictDup 1 3 8 10)
theorem t155921_ok : checkTreeNode 12 85 12 [2,3,11,1,0,7,0,9,8,6,4] [] [] t155921 = true := by
  decide +kernel
def t155920 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t155920_ok : checkTreeNode 12 85 12 [2,3,0,1,0,7,0,9,8,6,4] [11] [] t155920 = true := by
  decide +kernel
def t155919 : CertTree := (.branch false t185017 [(2,t185018),(4,t185019)])
theorem t155919_ok : checkTreeNode 12 85 12 [2,3,0,1,0,7,9,11,8,6,4] [] [] t155919 = true := by
  dsimp only [t155919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185017_ok,t185018_ok,t185019_ok]
  decide +kernel
def t155918 : CertTree := (.conflictDup 4 6 8 11)
theorem t155918_ok : checkTreeNode 12 85 12 [2,3,0,1,11,7,9,0,8,6,4] [] [] t155918 = true := by
  decide +kernel
def t155917 : CertTree := (.conflictDup 1 3 8 10)
theorem t155917_ok : checkTreeNode 12 85 12 [2,3,11,1,0,7,9,0,8,6,4] [] [] t155917 = true := by
  decide +kernel
def t155916 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155916_ok : checkTreeNode 12 85 12 [2,3,0,1,0,7,9,0,8,6,4] [11] [] t155916 = true := by
  decide +kernel
def t155915 : CertTree := (.conflictDup 6 8 8 11)
theorem t155915_ok : checkTreeNode 12 85 12 [2,3,0,1,0,7,11,8,9,6,4] [] [] t155915 = true := by
  decide +kernel
def t155914 : CertTree := (.conflictDup 3 6 8 11)
theorem t155914_ok : checkTreeNode 12 85 12 [2,3,0,1,11,7,0,8,9,6,4] [] [] t155914 = true := by
  decide +kernel
def t155913 : CertTree := (.conflictDup 1 4 8 10)
theorem t155913_ok : checkTreeNode 12 85 12 [2,3,11,1,0,7,0,8,9,6,4] [] [] t155913 = true := by
  decide +kernel
def t155912 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t155912_ok : checkTreeNode 12 85 12 [2,3,0,1,0,7,0,8,9,6,4] [11] [] t155912 = true := by
  decide +kernel
def t155911 : CertTree := (.conflictDup 6 8 8 10)
theorem t155911_ok : checkTreeNode 12 85 12 [2,3,0,1,0,7,9,8,11,6,4] [] [] t155911 = true := by
  decide +kernel
def t155910 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t155910_ok : checkTreeNode 12 85 12 [2,3,0,1,11,7,9,8,0,6,4] [] [] t155910 = true := by
  decide +kernel
def t155909 : CertTree := (.conflictDup 0 4 6 8)
theorem t155909_ok : checkTreeNode 12 85 12 [2,3,11,1,0,7,9,8,0,6,4] [] [] t155909 = true := by
  decide +kernel
def t155908 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155908_ok : checkTreeNode 12 85 12 [2,3,0,1,0,7,9,8,0,6,4] [11] [] t155908 = true := by
  decide +kernel
def t155907 : CertTree := (.conflictDup 6 8 8 10)
theorem t155907_ok : checkTreeNode 12 85 12 [2,3,0,1,0,7,8,9,11,6,4] [] [] t155907 = true := by
  decide +kernel
def t155906 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t155906_ok : checkTreeNode 12 85 12 [2,3,0,1,11,7,8,9,0,6,4] [] [] t155906 = true := by
  decide +kernel
def t155905 : CertTree := (.conflictDup 0 4 6 8)
theorem t155905_ok : checkTreeNode 12 85 12 [2,3,11,1,0,7,8,9,0,6,4] [] [] t155905 = true := by
  decide +kernel
def t155904 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155904_ok : checkTreeNode 12 85 12 [2,3,0,1,0,7,8,9,0,6,4] [11] [] t155904 = true := by
  decide +kernel
def t116675 : CertTree := (.dual 9999 [(714,p 0x44831468a41852082902),(1429,p 0x3c63142908),(714,p 0x63182108)] [])
theorem t116675_ok : checkTreeNode 12 85 11 [2,3,9,0,1,0,6,10,8,7,4] [] [] t116675 = true := by
  decide +kernel
def t116674 : CertTree := (.conflictDup 4 6 9 11)
theorem t116674_ok : checkTreeNode 12 85 11 [2,3,9,0,1,10,6,0,8,7,4] [] [] t116674 = true := by
  decide +kernel
def t116673 : CertTree := (.conflictDup 3 5 9 11)
theorem t116673_ok : checkTreeNode 12 85 11 [2,3,9,10,1,0,6,0,8,7,4] [] [] t116673 = true := by
  decide +kernel
def t116672 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116672_ok : checkTreeNode 12 85 11 [2,3,9,0,1,0,6,0,8,7,4] [10] [] t116672 = true := by
  decide +kernel
def t116049 : CertTree := (.branch false t155944 [(2,t155945),(4,t155946),(8,t155947)])
theorem t116049_ok : checkTreeNode 12 85 11 [2,3,0,1,0,9,8,7,0,6,4] [] [] t116049 = true := by
  dsimp only [t116049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155944_ok,t155945_ok,t155946_ok,t155947_ok]
  decide +kernel
def t116048 : CertTree := (.branch false t155940 [(2,t155941),(4,t155942),(6,t155943)])
theorem t116048_ok : checkTreeNode 12 85 11 [2,3,0,1,0,8,0,7,9,6,4] [] [] t116048 = true := by
  dsimp only [t116048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155940_ok,t155941_ok,t155942_ok,t155943_ok]
  decide +kernel
def t116047 : CertTree := (.branch false t155936 [(2,t155937),(4,t155938),(8,t155939)])
theorem t116047_ok : checkTreeNode 12 85 11 [2,3,0,1,0,8,9,7,0,6,4] [] [] t116047 = true := by
  dsimp only [t116047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155936_ok,t155937_ok,t155938_ok,t155939_ok]
  decide +kernel
def t116046 : CertTree := (.branch false t155932 [(2,t155933),(4,t155934),(7,t155935)])
theorem t116046_ok : checkTreeNode 12 85 11 [2,3,0,1,0,9,7,0,8,6,4] [] [] t116046 = true := by
  dsimp only [t116046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155932_ok,t155933_ok,t155934_ok,t155935_ok]
  decide +kernel
def t116045 : CertTree := (.branch false t155928 [(2,t155929),(4,t155930),(8,t155931)])
theorem t116045_ok : checkTreeNode 12 85 11 [2,3,0,1,0,9,7,8,0,6,4] [] [] t116045 = true := by
  dsimp only [t116045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155928_ok,t155929_ok,t155930_ok,t155931_ok]
  decide +kernel
def t116044 : CertTree := (.branch false t155924 [(2,t155925),(4,t155926),(8,t155927)])
theorem t116044_ok : checkTreeNode 12 85 11 [2,3,0,1,0,8,7,9,0,6,4] [] [] t116044 = true := by
  dsimp only [t116044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155924_ok,t155925_ok,t155926_ok,t155927_ok]
  decide +kernel
def t116043 : CertTree := (.branch false t155920 [(2,t155921),(4,t155922),(6,t155923)])
theorem t116043_ok : checkTreeNode 12 85 11 [2,3,0,1,0,7,0,9,8,6,4] [] [] t116043 = true := by
  dsimp only [t116043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155920_ok,t155921_ok,t155922_ok,t155923_ok]
  decide +kernel
def t116042 : CertTree := (.branch false t155916 [(2,t155917),(4,t155918),(7,t155919)])
theorem t116042_ok : checkTreeNode 12 85 11 [2,3,0,1,0,7,9,0,8,6,4] [] [] t116042 = true := by
  dsimp only [t116042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155916_ok,t155917_ok,t155918_ok,t155919_ok]
  decide +kernel
def t116041 : CertTree := (.branch false t155912 [(2,t155913),(4,t155914),(6,t155915)])
theorem t116041_ok : checkTreeNode 12 85 11 [2,3,0,1,0,7,0,8,9,6,4] [] [] t116041 = true := by
  dsimp only [t116041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155912_ok,t155913_ok,t155914_ok,t155915_ok]
  decide +kernel
def t116040 : CertTree := (.branch false t155908 [(2,t155909),(4,t155910),(8,t155911)])
theorem t116040_ok : checkTreeNode 12 85 11 [2,3,0,1,0,7,9,8,0,6,4] [] [] t116040 = true := by
  dsimp only [t116040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155908_ok,t155909_ok,t155910_ok,t155911_ok]
  decide +kernel
def t116039 : CertTree := (.branch false t155904 [(2,t155905),(4,t155906),(8,t155907)])
theorem t116039_ok : checkTreeNode 12 85 11 [2,3,0,1,0,7,8,9,0,6,4] [] [] t116039 = true := by
  dsimp only [t116039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155904_ok,t155905_ok,t155906_ok,t155907_ok]
  decide +kernel
def t77531 : CertTree := (.conflictDup 6 8 8 10)
theorem t77531_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,6,9,8,7,4] [] [] t77531 = true := by
  decide +kernel
def t77530 : CertTree := (.conflictDup 5 7 8 10)
theorem t77530_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,6,0,8,7,4] [] [] t77530 = true := by
  decide +kernel
def t77529 : CertTree := (.dual 10000 [(1111,p 0x2e520e44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t77529_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,6,0,8,7,4] [] [] t77529 = true := by
  decide +kernel
def t77528 : CertTree := (.branch false t116672 [(3,t116673),(5,t116674),(7,t116675)])
theorem t77528_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,6,0,8,7,4] [] [] t77528 = true := by
  dsimp only [t77528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116672_ok,t116673_ok,t116674_ok,t116675_ok]
  decide +kernel
def t77527 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77527_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,6,0,8,7,4] [9] [] t77527 = true := by
  decide +kernel
def t77526 : CertTree := (.dual 10 [(1,p 0x992628f2c518828c2)] [])
theorem t77526_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,6,8,9,7,4] [] [] t77526 = true := by
  decide +kernel
def t77525 : CertTree := (.dual 9999 [(588,p 0x5cb4a05a4e252612929134618828c2),(1177,p 0xa92940b1c318818c2)] [])
theorem t77525_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,6,8,0,7,4] [] [] t77525 = true := by
  decide +kernel
def t77524 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t77524_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,6,8,0,7,4] [] [] t77524 = true := by
  decide +kernel
def t77523 : CertTree := (.conflictDup 0 3 6 8)
theorem t77523_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,6,8,0,7,4] [] [] t77523 = true := by
  decide +kernel
def t77522 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t77522_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,6,8,0,7,4] [9] [] t77522 = true := by
  decide +kernel
def t77521 : CertTree := (.conflictDup 6 8 8 10)
theorem t77521_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,6,9,7,8,4] [] [] t77521 = true := by
  decide +kernel
def t77520 : CertTree := (.conflictDup 5 7 8 10)
theorem t77520_ok : checkTreeNode 12 85 10 [2,3,0,0,1,9,6,0,7,8,4] [] [] t77520 = true := by
  decide +kernel
def t77519 : CertTree := (.dual 9999 [(333,p 0x2e5a0e4c8314398834518828c2),(667,p 0x2e520e44831439882c518828c2),(333,p 0x10840f1cc50e18c4)] [])
theorem t77519_ok : checkTreeNode 12 85 10 [2,3,0,9,1,0,6,0,7,8,4] [] [] t77519 = true := by
  decide +kernel
def t77518 : CertTree := (.conflictDup 1 3 9 11)
theorem t77518_ok : checkTreeNode 12 85 10 [2,3,9,0,1,0,6,0,7,8,4] [] [] t77518 = true := by
  decide +kernel
def t77517 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77517_ok : checkTreeNode 12 85 10 [2,3,0,0,1,0,6,0,7,8,4] [9] [] t77517 = true := by
  decide +kernel
def t76959 : CertTree := (.conflictDup 6 8 8 11)
theorem t76959_ok : checkTreeNode 12 85 10 [2,3,0,1,0,0,8,9,7,6,4] [] [] t76959 = true := by
  decide +kernel
def t76958 : CertTree := (.conflictDup 5 7 8 11)
theorem t76958_ok : checkTreeNode 12 85 10 [2,3,0,1,0,9,8,0,7,6,4] [] [] t76958 = true := by
  decide +kernel
def t76957 : CertTree := (.conflictDup 3 5 9 11)
theorem t76957_ok : checkTreeNode 12 85 10 [2,3,0,1,9,0,8,0,7,6,4] [] [] t76957 = true := by
  decide +kernel
def t76956 : CertTree := (.conflictDup 2 4 9 11)
theorem t76956_ok : checkTreeNode 12 85 10 [2,3,9,1,0,0,8,0,7,6,4] [] [] t76956 = true := by
  decide +kernel
def t76955 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t76955_ok : checkTreeNode 12 85 10 [2,3,0,1,0,0,8,0,7,6,4] [9] [] t76955 = true := by
  decide +kernel
def t76954 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t76954_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,0,9,7,6,4] [] [] t76954 = true := by
  decide +kernel
def t76953 : CertTree := (.conflictDup 5 7 8 11)
theorem t76953_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,9,0,7,6,4] [] [] t76953 = true := by
  decide +kernel
def t76952 : CertTree := (.conflictDup 3 5 9 11)
theorem t76952_ok : checkTreeNode 12 85 10 [2,3,0,1,9,8,0,0,7,6,4] [] [] t76952 = true := by
  decide +kernel
def t76951 : CertTree := (.conflictDup 2 4 9 11)
theorem t76951_ok : checkTreeNode 12 85 10 [2,3,9,1,0,8,0,0,7,6,4] [] [] t76951 = true := by
  decide +kernel
def t76950 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76950_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,0,0,7,6,4] [9] [] t76950 = true := by
  decide +kernel
def t76949 : CertTree := (.conflictDup 6 8 8 10)
theorem t76949_ok : checkTreeNode 12 85 10 [2,3,0,1,0,0,8,7,9,6,4] [] [] t76949 = true := by
  decide +kernel
def t76948 : CertTree := (.advance 9 11 t116049)
theorem t76948_ok : checkTreeNode 12 85 10 [2,3,0,1,0,9,8,7,0,6,4] [] [] t76948 = true := by
  dsimp only [t76948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116049_ok]
  decide +kernel
def t76947 : CertTree := (.conflictDup 3 5 9 11)
theorem t76947_ok : checkTreeNode 12 85 10 [2,3,0,1,9,0,8,7,0,6,4] [] [] t76947 = true := by
  decide +kernel
def t76946 : CertTree := (.conflictDup 2 4 9 11)
theorem t76946_ok : checkTreeNode 12 85 10 [2,3,9,1,0,0,8,7,0,6,4] [] [] t76946 = true := by
  decide +kernel
def t76945 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76945_ok : checkTreeNode 12 85 10 [2,3,0,1,0,0,8,7,0,6,4] [9] [] t76945 = true := by
  decide +kernel
def t76944 : CertTree := (.advance 9 11 t116048)
theorem t76944_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,0,7,9,6,4] [] [] t76944 = true := by
  dsimp only [t76944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116048_ok]
  decide +kernel
def t76943 : CertTree := (.advance 9 11 t116047)
theorem t76943_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,9,7,0,6,4] [] [] t76943 = true := by
  dsimp only [t76943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116047_ok]
  decide +kernel
def t76942 : CertTree := (.conflictDup 3 5 9 11)
theorem t76942_ok : checkTreeNode 12 85 10 [2,3,0,1,9,8,0,7,0,6,4] [] [] t76942 = true := by
  decide +kernel
def t76941 : CertTree := (.conflictDup 2 4 9 11)
theorem t76941_ok : checkTreeNode 12 85 10 [2,3,9,1,0,8,0,7,0,6,4] [] [] t76941 = true := by
  decide +kernel
def t76940 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76940_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,0,7,0,6,4] [9] [] t76940 = true := by
  decide +kernel
def t76939 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t76939_ok : checkTreeNode 12 85 10 [2,3,0,1,0,0,7,9,8,6,4] [] [] t76939 = true := by
  decide +kernel
def t76938 : CertTree := (.advance 9 11 t116046)
theorem t76938_ok : checkTreeNode 12 85 10 [2,3,0,1,0,9,7,0,8,6,4] [] [] t76938 = true := by
  dsimp only [t76938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116046_ok]
  decide +kernel
def t76937 : CertTree := (.conflictDup 3 5 9 11)
theorem t76937_ok : checkTreeNode 12 85 10 [2,3,0,1,9,0,7,0,8,6,4] [] [] t76937 = true := by
  decide +kernel
def t76936 : CertTree := (.conflictDup 2 4 9 11)
theorem t76936_ok : checkTreeNode 12 85 10 [2,3,9,1,0,0,7,0,8,6,4] [] [] t76936 = true := by
  decide +kernel
def t76935 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t76935_ok : checkTreeNode 12 85 10 [2,3,0,1,0,0,7,0,8,6,4] [9] [] t76935 = true := by
  decide +kernel
def t76934 : CertTree := (.conflictDup 6 8 8 10)
theorem t76934_ok : checkTreeNode 12 85 10 [2,3,0,1,0,0,7,8,9,6,4] [] [] t76934 = true := by
  decide +kernel
def t76933 : CertTree := (.advance 9 11 t116045)
theorem t76933_ok : checkTreeNode 12 85 10 [2,3,0,1,0,9,7,8,0,6,4] [] [] t76933 = true := by
  dsimp only [t76933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116045_ok]
  decide +kernel
def t76932 : CertTree := (.conflictDup 3 5 9 11)
theorem t76932_ok : checkTreeNode 12 85 10 [2,3,0,1,9,0,7,8,0,6,4] [] [] t76932 = true := by
  decide +kernel
def t76931 : CertTree := (.conflictDup 2 4 9 11)
theorem t76931_ok : checkTreeNode 12 85 10 [2,3,9,1,0,0,7,8,0,6,4] [] [] t76931 = true := by
  decide +kernel
def t76930 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76930_ok : checkTreeNode 12 85 10 [2,3,0,1,0,0,7,8,0,6,4] [9] [] t76930 = true := by
  decide +kernel
def t76929 : CertTree := (.conflictDup 5 7 8 10)
theorem t76929_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,7,0,9,6,4] [] [] t76929 = true := by
  decide +kernel
def t76928 : CertTree := (.advance 9 11 t116044)
theorem t76928_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,7,9,0,6,4] [] [] t76928 = true := by
  dsimp only [t76928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116044_ok]
  decide +kernel
def t76927 : CertTree := (.conflictDup 3 5 9 11)
theorem t76927_ok : checkTreeNode 12 85 10 [2,3,0,1,9,8,7,0,0,6,4] [] [] t76927 = true := by
  decide +kernel
def t76926 : CertTree := (.conflictDup 2 4 9 11)
theorem t76926_ok : checkTreeNode 12 85 10 [2,3,9,1,0,8,7,0,0,6,4] [] [] t76926 = true := by
  decide +kernel
def t76925 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t76925_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,7,0,0,6,4] [9] [] t76925 = true := by
  decide +kernel
def t76924 : CertTree := (.advance 9 11 t116043)
theorem t76924_ok : checkTreeNode 12 85 10 [2,3,0,1,0,7,0,9,8,6,4] [] [] t76924 = true := by
  dsimp only [t76924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116043_ok]
  decide +kernel
def t76923 : CertTree := (.advance 9 11 t116042)
theorem t76923_ok : checkTreeNode 12 85 10 [2,3,0,1,0,7,9,0,8,6,4] [] [] t76923 = true := by
  dsimp only [t76923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116042_ok]
  decide +kernel
def t76922 : CertTree := (.conflictDup 3 5 9 11)
theorem t76922_ok : checkTreeNode 12 85 10 [2,3,0,1,9,7,0,0,8,6,4] [] [] t76922 = true := by
  decide +kernel
def t76921 : CertTree := (.conflictDup 2 4 9 11)
theorem t76921_ok : checkTreeNode 12 85 10 [2,3,9,1,0,7,0,0,8,6,4] [] [] t76921 = true := by
  decide +kernel
def t76920 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76920_ok : checkTreeNode 12 85 10 [2,3,0,1,0,7,0,0,8,6,4] [9] [] t76920 = true := by
  decide +kernel
def t76919 : CertTree := (.advance 9 11 t116041)
theorem t76919_ok : checkTreeNode 12 85 10 [2,3,0,1,0,7,0,8,9,6,4] [] [] t76919 = true := by
  dsimp only [t76919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116041_ok]
  decide +kernel
def t76918 : CertTree := (.advance 9 11 t116040)
theorem t76918_ok : checkTreeNode 12 85 10 [2,3,0,1,0,7,9,8,0,6,4] [] [] t76918 = true := by
  dsimp only [t76918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116040_ok]
  decide +kernel
def t76917 : CertTree := (.conflictDup 3 5 9 11)
theorem t76917_ok : checkTreeNode 12 85 10 [2,3,0,1,9,7,0,8,0,6,4] [] [] t76917 = true := by
  decide +kernel
def t76916 : CertTree := (.conflictDup 2 4 9 11)
theorem t76916_ok : checkTreeNode 12 85 10 [2,3,9,1,0,7,0,8,0,6,4] [] [] t76916 = true := by
  decide +kernel
def t76915 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76915_ok : checkTreeNode 12 85 10 [2,3,0,1,0,7,0,8,0,6,4] [9] [] t76915 = true := by
  decide +kernel
def t76914 : CertTree := (.conflictDup 5 7 8 10)
theorem t76914_ok : checkTreeNode 12 85 10 [2,3,0,1,0,7,8,0,9,6,4] [] [] t76914 = true := by
  decide +kernel
def t76913 : CertTree := (.advance 9 11 t116039)
theorem t76913_ok : checkTreeNode 12 85 10 [2,3,0,1,0,7,8,9,0,6,4] [] [] t76913 = true := by
  dsimp only [t76913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116039_ok]
  decide +kernel
def t76912 : CertTree := (.conflictDup 3 5 9 11)
theorem t76912_ok : checkTreeNode 12 85 10 [2,3,0,1,9,7,8,0,0,6,4] [] [] t76912 = true := by
  decide +kernel
def t76911 : CertTree := (.conflictDup 2 4 9 11)
theorem t76911_ok : checkTreeNode 12 85 10 [2,3,9,1,0,7,8,0,0,6,4] [] [] t76911 = true := by
  decide +kernel
def t76910 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t76910_ok : checkTreeNode 12 85 10 [2,3,0,1,0,7,8,0,0,6,4] [9] [] t76910 = true := by
  decide +kernel
def t41999 : CertTree := (.branch false t77527 [(2,t77528),(3,t77529),(5,t77530),(7,t77531)])
theorem t41999_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,6,0,8,7,4] [] [] t41999 = true := by
  dsimp only [t41999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77527_ok,t77528_ok,t77529_ok,t77530_ok,t77531_ok]
  decide +kernel
def t41998 : CertTree := (.branch false t77522 [(2,t77523),(3,t77524),(5,t77525),(8,t77526)])
theorem t41998_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,6,8,0,7,4] [] [] t41998 = true := by
  dsimp only [t41998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77522_ok,t77523_ok,t77524_ok,t77525_ok,t77526_ok]
  decide +kernel
def t41997 : CertTree := (.dual 10008 [(455,p 0xbae5a0e2d061682933c718838c2),(909,p 0x2e890838b1c318818c2)] [])
theorem t41997_ok : checkTreeNode 12 85 9 [2,3,0,0,1,8,6,0,0,7,4] [] [] t41997 = true := by
  decide +kernel
def t41996 : CertTree := (.dual 20 [(2,p 0xbae520e44831439882c518828c2),(1,p 0x2e890838f1cc50e18c4),(1,p 0x4a52)] [])
theorem t41996_ok : checkTreeNode 12 85 9 [2,3,0,8,1,0,6,0,0,7,4] [] [] t41996 = true := by
  decide +kernel
def t41995 : CertTree := (.conflictDup 1 3 9 11)
theorem t41995_ok : checkTreeNode 12 85 9 [2,3,8,0,1,0,6,0,0,7,4] [] [] t41995 = true := by
  decide +kernel
def t41994 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t41994_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,6,0,0,7,4] [8] [] t41994 = true := by
  decide +kernel
def t41993 : CertTree := (.branch false t77517 [(2,t77518),(3,t77519),(5,t77520),(7,t77521)])
theorem t41993_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,6,0,7,8,4] [] [] t41993 = true := by
  dsimp only [t41993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77517_ok,t77518_ok,t77519_ok,t77520_ok,t77521_ok]
  decide +kernel
def t41992 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t41992_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,6,8,7,0,4] [] [] t41992 = true := by
  decide +kernel
def t41991 : CertTree := (.dual 10006 [(455,p 0x172d492e5a0e2d061282913c718830c2),(909,p 0x5cb524990838b1c318818c2),(454,p 0xb96a48842058e18c4)] [])
theorem t41991_ok : checkTreeNode 12 85 9 [2,3,0,0,1,8,6,0,7,0,4] [] [] t41991 = true := by
  decide +kernel
def t41990 : CertTree := (.dual 10002 [(123,p 0x172d492e5a0e4c931441883c718838c2),(741,p 0x172d492e5a0e4c8314398834518828c2),(83,p 0x172d4926420e3c731439882c518828c2)] [])
theorem t41990_ok : checkTreeNode 12 85 9 [2,3,0,8,1,0,6,0,7,0,4] [] [] t41990 = true := by
  decide +kernel
def t41989 : CertTree := (.dual 9999 [(571,p 0x172d492e520e44831468a41852082902),(286,p 0x172d492a4a0e3c731468a41852082902),(1143,p 0x172d4926420e3c73142908)] [])
theorem t41989_ok : checkTreeNode 12 85 9 [2,3,8,0,1,0,6,0,7,0,4] [] [] t41989 = true := by
  decide +kernel
def t41988 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t41988_ok : checkTreeNode 12 85 9 [2,3,0,0,1,0,6,0,7,0,4] [8] [] t41988 = true := by
  decide +kernel
def t41987 : CertTree := (.conflictDup 0 3 9 11)
theorem t41987_ok : checkTreeNode 12 85 9 [2,3,7,0,1,0,6,0,0,8,4] [] [] t41987 = true := by
  decide +kernel
def t41986 : CertTree := (.dual 10000 [(455,p 0x172d492e520e44831468a41852082902),(454,p 0x172d492a4a0e44831468a41852082902),(909,p 0x172d4926420e3c73142908)] [])
theorem t41986_ok : checkTreeNode 12 85 9 [2,3,7,0,1,0,6,0,8,0,4] [] [] t41986 = true := by
  decide +kernel
def t41985 : CertTree := (.dual 10000 [(270,p 0x175cb4a0524e4c831468a41852082902),(811,p 0x175cb4a04a4e44831468a41852082902),(270,p 0xba64a503c63142108),(1352,p 0x5c94a4318c)] [])
theorem t41985_ok : checkTreeNode 12 85 9 [2,3,7,0,1,0,6,8,0,0,4] [] [] t41985 = true := by
  decide +kernel
def t41984 : CertTree := (.dual 10006 [(385,p 0x175d72d0712830941488e41872083902),(3461,p 0x174c84202108)] [])
theorem t41984_ok : checkTreeNode 12 85 9 [2,3,7,0,1,8,6,0,0,0,4] [] [] t41984 = true := by
  decide +kernel
def t41983 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t41983_ok : checkTreeNode 12 85 9 [2,3,7,8,1,0,6,0,0,0,4] [] [] t41983 = true := by
  decide +kernel
def t41982 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t41982_ok : checkTreeNode 12 85 9 [2,3,7,0,1,0,6,0,0,0,4] [8] [] t41982 = true := by
  decide +kernel
def t41622 : CertTree := (.dual 25 [(1,p 0x2e99e39482c418820c2),(3,p 0x2679a314824418820c2),(3,p 0x1e6962948)] [])
theorem t41622_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,0,8,7,6,4] [] [] t41622 = true := by
  decide +kernel
def t41621 : CertTree := (.branch false t76955 [(2,t76956),(4,t76957),(5,t76958),(7,t76959)])
theorem t41621_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,8,0,7,6,4] [] [] t41621 = true := by
  dsimp only [t41621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76955_ok,t76956_ok,t76957_ok,t76958_ok,t76959_ok]
  decide +kernel
def t41620 : CertTree := (.branch false t76950 [(2,t76951),(4,t76952),(6,t76953),(7,t76954)])
theorem t41620_ok : checkTreeNode 12 85 9 [2,3,0,1,0,8,0,0,7,6,4] [] [] t41620 = true := by
  dsimp only [t41620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76950_ok,t76951_ok,t76952_ok,t76953_ok,t76954_ok]
  decide +kernel
def t41619 : CertTree := (.dual 8 [(1,p 0x5d344731439882c518820c2),(1,p 0x89e318c)] [])
theorem t41619_ok : checkTreeNode 12 85 9 [2,3,0,1,8,0,0,0,7,6,4] [] [] t41619 = true := by
  decide +kernel
def t41618 : CertTree := (.conflictDup 0 3 8 10)
theorem t41618_ok : checkTreeNode 12 85 9 [2,3,8,1,0,0,0,0,7,6,4] [] [] t41618 = true := by
  decide +kernel
def t41617 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t41617_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,0,0,7,6,4] [8] [] t41617 = true := by
  decide +kernel
def t41616 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t41616_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,0,7,8,6,4] [] [] t41616 = true := by
  decide +kernel
def t41615 : CertTree := (.branch false t76945 [(2,t76946),(4,t76947),(5,t76948),(8,t76949)])
theorem t41615_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,8,7,0,6,4] [] [] t41615 = true := by
  dsimp only [t41615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76945_ok,t76946_ok,t76947_ok,t76948_ok,t76949_ok]
  decide +kernel
def t41614 : CertTree := (.branch false t76940 [(2,t76941),(4,t76942),(6,t76943),(8,t76944)])
theorem t41614_ok : checkTreeNode 12 85 9 [2,3,0,1,0,8,0,7,0,6,4] [] [] t41614 = true := by
  dsimp only [t41614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76940_ok,t76941_ok,t76942_ok,t76943_ok,t76944_ok]
  decide +kernel
def t41613 : CertTree := (.dual 8 [(1,p 0xb96941344731439882c518820c2),(1,p 0x25291e318c)] [])
theorem t41613_ok : checkTreeNode 12 85 9 [2,3,0,1,8,0,0,7,0,6,4] [] [] t41613 = true := by
  decide +kernel
def t41612 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t41612_ok : checkTreeNode 12 85 9 [2,3,8,1,0,0,0,7,0,6,4] [] [] t41612 = true := by
  decide +kernel
def t41611 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41611_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,0,7,0,6,4] [8] [] t41611 = true := by
  decide +kernel
def t41610 : CertTree := (.branch false t76935 [(2,t76936),(4,t76937),(5,t76938),(7,t76939)])
theorem t41610_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,7,0,8,6,4] [] [] t41610 = true := by
  dsimp only [t41610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76935_ok,t76936_ok,t76937_ok,t76938_ok,t76939_ok]
  decide +kernel
def t41609 : CertTree := (.branch false t76930 [(2,t76931),(4,t76932),(5,t76933),(8,t76934)])
theorem t41609_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,7,8,0,6,4] [] [] t41609 = true := by
  dsimp only [t41609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76930_ok,t76931_ok,t76932_ok,t76933_ok,t76934_ok]
  decide +kernel
def t41608 : CertTree := (.branch false t76925 [(2,t76926),(4,t76927),(7,t76928),(8,t76929)])
theorem t41608_ok : checkTreeNode 12 85 9 [2,3,0,1,0,8,7,0,0,6,4] [] [] t41608 = true := by
  dsimp only [t41608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76925_ok,t76926_ok,t76927_ok,t76928_ok,t76929_ok]
  decide +kernel
def t41607 : CertTree := (.dual 8 [(1,p 0xbae4a0e44731439882c518820c2),(1,p 0x4c8420318c)] [])
theorem t41607_ok : checkTreeNode 12 85 9 [2,3,0,1,8,0,7,0,0,6,4] [] [] t41607 = true := by
  decide +kernel
def t41606 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t41606_ok : checkTreeNode 12 85 9 [2,3,8,1,0,0,7,0,0,6,4] [] [] t41606 = true := by
  decide +kernel
def t41605 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t41605_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,7,0,0,6,4] [8] [] t41605 = true := by
  decide +kernel
def t41604 : CertTree := (.branch false t76920 [(2,t76921),(4,t76922),(6,t76923),(7,t76924)])
theorem t41604_ok : checkTreeNode 12 85 9 [2,3,0,1,0,7,0,0,8,6,4] [] [] t41604 = true := by
  dsimp only [t41604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76920_ok,t76921_ok,t76922_ok,t76923_ok,t76924_ok]
  decide +kernel
def t41603 : CertTree := (.branch false t76915 [(2,t76916),(4,t76917),(6,t76918),(8,t76919)])
theorem t41603_ok : checkTreeNode 12 85 9 [2,3,0,1,0,7,0,8,0,6,4] [] [] t41603 = true := by
  dsimp only [t41603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76915_ok,t76916_ok,t76917_ok,t76918_ok,t76919_ok]
  decide +kernel
def t41602 : CertTree := (.branch false t76910 [(2,t76911),(4,t76912),(7,t76913),(8,t76914)])
theorem t41602_ok : checkTreeNode 12 85 9 [2,3,0,1,0,7,8,0,0,6,4] [] [] t41602 = true := by
  dsimp only [t41602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76910_ok,t76911_ok,t76912_ok,t76913_ok,t76914_ok]
  decide +kernel
def t41601 : CertTree := (.dual 8 [(1,p 0xbae990730739439c82c518820c2),(1,p 0x9a239ce)] [])
theorem t41601_ok : checkTreeNode 12 85 9 [2,3,0,1,8,7,0,0,0,6,4] [] [] t41601 = true := by
  decide +kernel
def t41600 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t41600_ok : checkTreeNode 12 85 9 [2,3,8,1,0,7,0,0,0,6,4] [] [] t41600 = true := by
  decide +kernel
def t41599 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t41599_ok : checkTreeNode 12 85 9 [2,3,0,1,0,7,0,0,0,6,4] [8] [] t41599 = true := by
  decide +kernel
def t20889 : CertTree := (.branch false t41994 [(2,t41995),(3,t41996),(5,t41997),(7,t41998),(8,t41999)])
theorem t20889_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,6,0,0,7,4] [] [] t20889 = true := by
  dsimp only [t20889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41994_ok,t41995_ok,t41996_ok,t41997_ok,t41998_ok,t41999_ok]
  decide +kernel
def t20888 : CertTree := (.branch false t41988 [(2,t41989),(3,t41990),(5,t41991),(7,t41992),(9,t41993)])
theorem t20888_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,6,0,7,0,4] [] [] t20888 = true := by
  dsimp only [t20888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41988_ok,t41989_ok,t41990_ok,t41991_ok,t41992_ok,t41993_ok]
  decide +kernel
def t20887 : CertTree := (.dual 10003 [(455,p 0x2eb96940b49c992628f34518828c2),(454,p 0x2eb96940a49c890628d2c518828c2),(455,p 0x175494a078e628b1c318818c2)] [])
theorem t20887_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,6,7,0,0,4] [] [] t20887 = true := by
  decide +kernel
def t20886 : CertTree := (.dual 10003 [(388,p 0x2ebae5a0e2d061682933c718838c2),(33,p 0x2ebae5a0e25061282913c718838c2),(129,p 0x175d1210710830b1c318818c2),(971,p 0xbae890838b1c318818c2),(129,p 0xba6890838b1c318818c2)] [])
theorem t20886_ok : checkTreeNode 12 85 8 [2,3,0,0,1,7,6,0,0,0,4] [] [] t20886 = true := by
  decide +kernel
def t20885 : CertTree := (.dual 9 [(1,p 0x2ebae520e44831439882c518828c2),(1,p 0x5c94a4318c)] [])
theorem t20885_ok : checkTreeNode 12 85 8 [2,3,0,7,1,0,6,0,0,0,4] [] [] t20885 = true := by
  decide +kernel
def t20884 : CertTree := (.branch false t41982 [(3,t41983),(5,t41984),(7,t41985),(8,t41986),(9,t41987)])
theorem t20884_ok : checkTreeNode 12 85 8 [2,3,7,0,1,0,6,0,0,0,4] [] [] t20884 = true := by
  dsimp only [t20884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41982_ok,t41983_ok,t41984_ok,t41985_ok,t41986_ok,t41987_ok]
  decide +kernel
def t20883 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t20883_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,6,0,0,0,4] [7] [] t20883 = true := by
  decide +kernel
def t20568 : CertTree := (.branch false t41617 [(2,t41618),(4,t41619),(5,t41620),(6,t41621),(7,t41622)])
theorem t20568_ok : checkTreeNode 12 85 8 [2,3,0,1,0,0,0,0,7,6,4] [] [] t20568 = true := by
  dsimp only [t20568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41617_ok,t41618_ok,t41619_ok,t41620_ok,t41621_ok,t41622_ok]
  decide +kernel
def t20567 : CertTree := (.branch false t41611 [(2,t41612),(4,t41613),(5,t41614),(6,t41615),(8,t41616)])
theorem t20567_ok : checkTreeNode 12 85 8 [2,3,0,1,0,0,0,7,0,6,4] [] [] t20567 = true := by
  dsimp only [t20567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41611_ok,t41612_ok,t41613_ok,t41614_ok,t41615_ok,t41616_ok]
  decide +kernel
def t20566 : CertTree := (.branch false t41605 [(2,t41606),(4,t41607),(5,t41608),(7,t41609),(8,t41610)])
theorem t20566_ok : checkTreeNode 12 85 8 [2,3,0,1,0,0,7,0,0,6,4] [] [] t20566 = true := by
  dsimp only [t20566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41605_ok,t41606_ok,t41607_ok,t41608_ok,t41609_ok,t41610_ok]
  decide +kernel
def t20565 : CertTree := (.branch false t41599 [(2,t41600),(4,t41601),(6,t41602),(7,t41603),(8,t41604)])
theorem t20565_ok : checkTreeNode 12 85 8 [2,3,0,1,0,7,0,0,0,6,4] [] [] t20565 = true := by
  dsimp only [t20565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41599_ok,t41600_ok,t41601_ok,t41602_ok,t41603_ok,t41604_ok]
  decide +kernel
def t20564 : CertTree := (.dual 10000 [(741,p 0x175d544831439882c518828c2),(370,p 0x175d344731439882c518828c2),(741,p 0xaa279a318a)] [])
theorem t20564_ok : checkTreeNode 12 85 8 [2,3,0,1,7,0,0,0,0,6,4] [] [] t20564 = true := by
  decide +kernel
def t20563 : CertTree := (.conflictDup 1 3 9 11)
theorem t20563_ok : checkTreeNode 12 85 8 [2,3,7,1,0,0,0,0,0,6,4] [] [] t20563 = true := by
  decide +kernel
def t20562 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t20562_ok : checkTreeNode 12 85 8 [2,3,0,1,0,0,0,0,0,6,4] [7] [] t20562 = true := by
  decide +kernel
def t9834 : CertTree := (.branch false t20883 [(2,t20884),(3,t20885),(5,t20886),(7,t20887),(8,t20888),(9,t20889)])
theorem t9834_ok : checkTreeNode 12 85 7 [2,3,0,0,1,0,6,0,0,0,4] [] [] t9834 = true := by
  dsimp only [t9834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20883_ok,t20884_ok,t20885_ok,t20886_ok,t20887_ok,t20888_ok,t20889_ok]
  decide +kernel
def t9833 : CertTree := (.dual 16 [(1,p 0x5d75d724e612728f34618830c2),(1,p 0x5d74d11ce60e728d1c318818c2),(1,p 0x174c842018c6),(2,p 0x5294)] [])
theorem t9833_ok : checkTreeNode 12 85 7 [2,3,0,0,1,6,0,0,0,0,4] [] [] t9833 = true := by
  decide +kernel
def t9832 : CertTree := (.dual 10000 [(179,p 0x5d75d74c8314418834618828c2),(892,p 0x5d75d344731439882c518828c2),(1608,p 0xba689e318c)] [])
theorem t9832_ok : checkTreeNode 12 85 7 [2,3,0,6,1,0,0,0,0,0,4] [] [] t9832 = true := by
  decide +kernel
def t9831 : CertTree := (.dual 20 [(2,p 0x5d75d344831468a41852082902),(2,p 0x5d344f3463142108),(1,p 0x2e9a279a318a),(1,p 0x2e9a239ce),(2,p 0x94a439ce)] [])
theorem t9831_ok : checkTreeNode 12 85 7 [2,3,6,0,1,0,0,0,0,0,4] [] [] t9831 = true := by
  decide +kernel
def t9830 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t9830_ok : checkTreeNode 12 85 7 [2,3,0,0,1,0,0,0,0,0,4] [6] [] t9830 = true := by
  decide +kernel
def t9534 : CertTree := (.branch false t20562 [(2,t20563),(4,t20564),(5,t20565),(6,t20566),(7,t20567),(8,t20568)])
theorem t9534_ok : checkTreeNode 12 85 7 [2,3,0,1,0,0,0,0,0,6,4] [] [] t9534 = true := by
  dsimp only [t9534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20562_ok,t20563_ok,t20564_ok,t20565_ok,t20566_ok,t20567_ok,t20568_ok]
  decide +kernel
end Pure12L85
