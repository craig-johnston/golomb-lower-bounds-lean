import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225734 : CertTree := (.conflictDup 2 4 7 10)
theorem t225734_ok : checkTreeNode 11 72 15 [6,5,14,3,1,12,10,8,7,2] [] [] t225734 = true := by
  decide +kernel
def t225733 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225733_ok : checkTreeNode 11 72 15 [6,5,0,3,1,12,10,8,7,2] [14] [] t225733 = true := by
  decide +kernel
def t225732 : CertTree := (.conflictDup 2 4 7 10)
theorem t225732_ok : checkTreeNode 11 72 15 [5,6,14,3,1,12,10,8,7,2] [] [] t225732 = true := by
  decide +kernel
def t225731 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225731_ok : checkTreeNode 11 72 15 [5,6,0,3,1,12,10,8,7,2] [14] [] t225731 = true := by
  decide +kernel
def t225730 : CertTree := (.conflictDup 2 4 7 9)
theorem t225730_ok : checkTreeNode 11 72 15 [5,6,14,3,1,12,8,10,7,2] [] [] t225730 = true := by
  decide +kernel
def t225729 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225729_ok : checkTreeNode 11 72 15 [5,6,0,3,1,12,8,10,7,2] [14] [] t225729 = true := by
  decide +kernel
def t220155 : CertTree := (.branch false t225733 [(2,t225734)])
theorem t220155_ok : checkTreeNode 11 72 14 [6,5,0,3,1,12,10,8,7,2] [] [] t220155 = true := by
  dsimp only [t220155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225733_ok,t225734_ok]
  decide +kernel
def t220154 : CertTree := (.branch false t225731 [(2,t225732)])
theorem t220154_ok : checkTreeNode 11 72 14 [5,6,0,3,1,12,10,8,7,2] [] [] t220154 = true := by
  dsimp only [t220154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225731_ok,t225732_ok]
  decide +kernel
def t220153 : CertTree := (.branch false t225729 [(2,t225730)])
theorem t220153_ok : checkTreeNode 11 72 14 [5,6,0,3,1,12,8,10,7,2] [] [] t220153 = true := by
  dsimp only [t220153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225729_ok,t225730_ok]
  decide +kernel
def t207342 : CertTree := (.advance 4 6 t220155)
theorem t207342_ok : checkTreeNode 11 72 13 [6,5,0,3,1,12,10,8,7,2] [] [] t207342 = true := by
  dsimp only [t207342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220155_ok]
  decide +kernel
def t207341 : CertTree := (.conflictDup 1 3 7 10)
theorem t207341_ok : checkTreeNode 11 72 13 [6,5,12,3,1,0,10,8,7,2] [] [] t207341 = true := by
  decide +kernel
def t207340 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207340_ok : checkTreeNode 11 72 13 [6,5,0,3,1,0,10,8,7,2] [12] [] t207340 = true := by
  decide +kernel
def t207339 : CertTree := (.advance 4 6 t220154)
theorem t207339_ok : checkTreeNode 11 72 13 [5,6,0,3,1,12,10,8,7,2] [] [] t207339 = true := by
  dsimp only [t207339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220154_ok]
  decide +kernel
def t207338 : CertTree := (.conflictDup 2 4 7 9)
theorem t207338_ok : checkTreeNode 11 72 13 [5,6,12,3,1,0,10,8,7,2] [] [] t207338 = true := by
  decide +kernel
def t207337 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207337_ok : checkTreeNode 11 72 13 [5,6,0,3,1,0,10,8,7,2] [12] [] t207337 = true := by
  decide +kernel
def t207336 : CertTree := (.advance 4 6 t220153)
theorem t207336_ok : checkTreeNode 11 72 13 [5,6,0,3,1,12,8,10,7,2] [] [] t207336 = true := by
  dsimp only [t207336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220153_ok]
  decide +kernel
def t207335 : CertTree := (.conflictDup 0 5 6 10)
theorem t207335_ok : checkTreeNode 11 72 13 [5,6,12,3,1,0,8,10,7,2] [] [] t207335 = true := by
  decide +kernel
def t207334 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207334_ok : checkTreeNode 11 72 13 [5,6,0,3,1,0,8,10,7,2] [12] [] t207334 = true := by
  decide +kernel
def t207333 : CertTree := (.conflictDup 3 6 6 8)
theorem t207333_ok : checkTreeNode 11 72 13 [5,6,0,3,1,12,9,7,8,2] [] [] t207333 = true := by
  decide +kernel
def t207332 : CertTree := (.conflictDup 2 4 7 9)
theorem t207332_ok : checkTreeNode 11 72 13 [5,6,12,3,1,0,9,7,8,2] [] [] t207332 = true := by
  decide +kernel
def t207331 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207331_ok : checkTreeNode 11 72 13 [5,6,0,3,1,0,9,7,8,2] [12] [] t207331 = true := by
  decide +kernel
def t182895 : CertTree := (.branch false t207340 [(2,t207341),(5,t207342)])
theorem t182895_ok : checkTreeNode 11 72 12 [6,5,0,3,1,0,10,8,7,2] [] [] t182895 = true := by
  dsimp only [t182895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207340_ok,t207341_ok,t207342_ok]
  decide +kernel
def t182894 : CertTree := (.conflictDup 3 6 7 10)
theorem t182894_ok : checkTreeNode 11 72 12 [5,9,0,3,1,11,10,7,6,2] [] [] t182894 = true := by
  decide +kernel
def t182893 : CertTree := (.conflictDup 2 5 7 10)
theorem t182893_ok : checkTreeNode 11 72 12 [5,9,11,3,1,0,10,7,6,2] [] [] t182893 = true := by
  decide +kernel
def t182892 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182892_ok : checkTreeNode 11 72 12 [5,9,0,3,1,0,10,7,6,2] [11] [] t182892 = true := by
  decide +kernel
def t182891 : CertTree := (.conflictDup 3 6 7 9)
theorem t182891_ok : checkTreeNode 11 72 12 [5,7,0,3,1,11,10,9,6,2] [] [] t182891 = true := by
  decide +kernel
def t182890 : CertTree := (.conflictDup 2 5 7 9)
theorem t182890_ok : checkTreeNode 11 72 12 [5,7,11,3,1,0,10,9,6,2] [] [] t182890 = true := by
  decide +kernel
def t182889 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182889_ok : checkTreeNode 11 72 12 [5,7,0,3,1,0,10,9,6,2] [11] [] t182889 = true := by
  decide +kernel
def t182888 : CertTree := (.conflictDup 0 2 4 6)
theorem t182888_ok : checkTreeNode 11 72 12 [5,7,0,3,1,11,9,10,6,2] [] [] t182888 = true := by
  decide +kernel
def t182887 : CertTree := (.conflictDup 1 3 7 10)
theorem t182887_ok : checkTreeNode 11 72 12 [5,7,11,3,1,0,9,10,6,2] [] [] t182887 = true := by
  decide +kernel
def t182886 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182886_ok : checkTreeNode 11 72 12 [5,7,0,3,1,0,9,10,6,2] [11] [] t182886 = true := by
  decide +kernel
def t182885 : CertTree := (.branch false t207337 [(2,t207338),(5,t207339)])
theorem t182885_ok : checkTreeNode 11 72 12 [5,6,0,3,1,0,10,8,7,2] [] [] t182885 = true := by
  dsimp only [t182885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207337_ok,t207338_ok,t207339_ok]
  decide +kernel
def t182884 : CertTree := (.branch false t207334 [(2,t207335),(5,t207336)])
theorem t182884_ok : checkTreeNode 11 72 12 [5,6,0,3,1,0,8,10,7,2] [] [] t182884 = true := by
  dsimp only [t182884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207334_ok,t207335_ok,t207336_ok]
  decide +kernel
def t182883 : CertTree := (.branch false t207331 [(2,t207332),(5,t207333)])
theorem t182883_ok : checkTreeNode 11 72 12 [5,6,0,3,1,0,9,7,8,2] [] [] t182883 = true := by
  dsimp only [t182883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207331_ok,t207332_ok,t207333_ok]
  decide +kernel
def t149959 : CertTree := (.advance 0 2 t182895)
theorem t149959_ok : checkTreeNode 11 72 11 [6,5,0,3,1,0,10,8,7,2] [] [] t149959 = true := by
  dsimp only [t149959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182895_ok]
  decide +kernel
def t149958 : CertTree := (.conflictDup 0 2 4 6)
theorem t149958_ok : checkTreeNode 11 72 11 [6,5,0,3,1,10,0,8,7,2] [] [] t149958 = true := by
  decide +kernel
def t149957 : CertTree := (.conflictDup 1 3 7 9)
theorem t149957_ok : checkTreeNode 11 72 11 [6,5,10,3,1,0,0,8,7,2] [] [] t149957 = true := by
  decide +kernel
def t149956 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149956_ok : checkTreeNode 11 72 11 [6,5,0,3,1,0,0,8,7,2] [10] [] t149956 = true := by
  decide +kernel
def t149955 : CertTree := (.dual 30 [(1,p 0x6962882),(2,p 0x5922082),(2,p 0x38e1882),(1,p 0xa1082)] [])
theorem t149955_ok : checkTreeNode 11 72 11 [5,0,0,3,1,10,9,7,6,2] [] [] t149955 = true := by
  decide +kernel
def t149954 : CertTree := (.conflictDup 2 4 7 9)
theorem t149954_ok : checkTreeNode 11 72 11 [5,0,10,3,1,0,9,7,6,2] [] [] t149954 = true := by
  decide +kernel
def t149953 : CertTree := (.conflictDup 0 2 7 10)
theorem t149953_ok : checkTreeNode 11 72 11 [5,10,0,3,1,0,9,7,6,2] [] [] t149953 = true := by
  decide +kernel
def t149952 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t149952_ok : checkTreeNode 11 72 11 [5,0,0,3,1,0,9,7,6,2] [10] [] t149952 = true := by
  decide +kernel
def t149951 : CertTree := (.branch false t182892 [(2,t182893),(5,t182894)])
theorem t149951_ok : checkTreeNode 11 72 11 [5,9,0,3,1,0,10,7,6,2] [] [] t149951 = true := by
  dsimp only [t149951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182892_ok,t182893_ok,t182894_ok]
  decide +kernel
def t149950 : CertTree := (.conflictDup 0 2 3 6)
theorem t149950_ok : checkTreeNode 11 72 11 [5,9,0,3,1,10,0,7,6,2] [] [] t149950 = true := by
  decide +kernel
def t149949 : CertTree := (.conflictDup 2 4 7 9)
theorem t149949_ok : checkTreeNode 11 72 11 [5,9,10,3,1,0,0,7,6,2] [] [] t149949 = true := by
  decide +kernel
def t149948 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149948_ok : checkTreeNode 11 72 11 [5,9,0,3,1,0,0,7,6,2] [10] [] t149948 = true := by
  decide +kernel
def t149947 : CertTree := (.branch false t182889 [(2,t182890),(5,t182891)])
theorem t149947_ok : checkTreeNode 11 72 11 [5,7,0,3,1,0,10,9,6,2] [] [] t149947 = true := by
  dsimp only [t149947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182889_ok,t182890_ok,t182891_ok]
  decide +kernel
def t149946 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t149946_ok : checkTreeNode 11 72 11 [5,7,0,3,1,10,0,9,6,2] [] [] t149946 = true := by
  decide +kernel
def t149945 : CertTree := (.conflictDup 1 3 7 10)
theorem t149945_ok : checkTreeNode 11 72 11 [5,7,10,3,1,0,0,9,6,2] [] [] t149945 = true := by
  decide +kernel
def t149944 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149944_ok : checkTreeNode 11 72 11 [5,7,0,3,1,0,0,9,6,2] [10] [] t149944 = true := by
  decide +kernel
def t149943 : CertTree := (.branch false t182886 [(2,t182887),(5,t182888)])
theorem t149943_ok : checkTreeNode 11 72 11 [5,7,0,3,1,0,9,10,6,2] [] [] t149943 = true := by
  dsimp only [t149943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182886_ok,t182887_ok,t182888_ok]
  decide +kernel
def t149942 : CertTree := (.dual 33 [(1,p 0x15290714830a41452083c618830c2),(2,p 0x152907108308414420834518828c2)] [])
theorem t149942_ok : checkTreeNode 11 72 11 [5,7,0,3,1,10,9,0,6,2] [] [] t149942 = true := by
  decide +kernel
def t149941 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t149941_ok : checkTreeNode 11 72 11 [5,7,10,3,1,0,9,0,6,2] [] [] t149941 = true := by
  decide +kernel
def t149940 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t149940_ok : checkTreeNode 11 72 11 [5,7,0,3,1,0,9,0,6,2] [10] [] t149940 = true := by
  decide +kernel
def t149939 : CertTree := (.advance 0 2 t182885)
theorem t149939_ok : checkTreeNode 11 72 11 [5,6,0,3,1,0,10,8,7,2] [] [] t149939 = true := by
  dsimp only [t149939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182885_ok]
  decide +kernel
def t149938 : CertTree := (.conflictDup 0 2 4 6)
theorem t149938_ok : checkTreeNode 11 72 11 [5,6,0,3,1,10,0,8,7,2] [] [] t149938 = true := by
  decide +kernel
def t149937 : CertTree := (.dual 7 [(1,p 0x2a78e62873103186)] [])
theorem t149937_ok : checkTreeNode 11 72 11 [5,6,10,3,1,0,0,8,7,2] [] [] t149937 = true := by
  decide +kernel
def t149936 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149936_ok : checkTreeNode 11 72 11 [5,6,0,3,1,0,0,8,7,2] [10] [] t149936 = true := by
  decide +kernel
def t149935 : CertTree := (.advance 0 2 t182884)
theorem t149935_ok : checkTreeNode 11 72 11 [5,6,0,3,1,0,8,10,7,2] [] [] t149935 = true := by
  dsimp only [t149935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182884_ok]
  decide +kernel
def t149934 : CertTree := (.conflictDup 0 2 4 6)
theorem t149934_ok : checkTreeNode 11 72 11 [5,6,0,3,1,10,8,0,7,2] [] [] t149934 = true := by
  decide +kernel
def t149933 : CertTree := (.dual 10000 [(833,p 0x2a520e4483143988),(834,p 0x1521071e398a)] [])
theorem t149933_ok : checkTreeNode 11 72 11 [5,6,10,3,1,0,8,0,7,2] [] [] t149933 = true := by
  decide +kernel
def t149932 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t149932_ok : checkTreeNode 11 72 11 [5,6,0,3,1,0,8,0,7,2] [10] [] t149932 = true := by
  decide +kernel
def t149931 : CertTree := (.advance 0 2 t182883)
theorem t149931_ok : checkTreeNode 11 72 11 [5,6,0,3,1,0,9,7,8,2] [] [] t149931 = true := by
  dsimp only [t149931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182883_ok]
  decide +kernel
def t110726 : CertTree := (.conflictDup 0 2 7 9)
theorem t110726_ok : checkTreeNode 11 72 10 [6,8,0,3,1,0,0,9,5,2] [] [] t110726 = true := by
  decide +kernel
def t110725 : CertTree := (.dual 9999 [(139,p 0x2a520e54a31451883c618828c2),(833,p 0x2a520e448314398834518828c2)] [])
theorem t110725_ok : checkTreeNode 11 72 10 [6,8,0,3,1,0,9,0,5,2] [] [] t110725 = true := by
  decide +kernel
def t110724 : CertTree := (.dual 9998 [(833,p 0x2aa92730939439c834618828c2),(834,p 0x4c739c18c6)] [])
theorem t110724_ok : checkTreeNode 11 72 10 [6,8,0,3,1,9,0,0,5,2] [] [] t110724 = true := by
  decide +kernel
def t110723 : CertTree := (.dual 10002 [(952,p 0xaaa78e62873103186),(477,p 0x5553c73143188),(476,p 0x2a79a318a)] [])
theorem t110723_ok : checkTreeNode 11 72 10 [6,8,9,3,1,0,0,0,5,2] [] [] t110723 = true := by
  decide +kernel
def t110722 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110722_ok : checkTreeNode 11 72 10 [6,8,0,3,1,0,0,0,5,2] [9] [] t110722 = true := by
  decide +kernel
def t110721 : CertTree := (.branch false t149956 [(2,t149957),(5,t149958),(6,t149959)])
theorem t110721_ok : checkTreeNode 11 72 10 [6,5,0,3,1,0,0,8,7,2] [] [] t110721 = true := by
  dsimp only [t110721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149956_ok,t149957_ok,t149958_ok,t149959_ok]
  decide +kernel
def t110720 : CertTree := (.branch false t149952 [(1,t149953),(2,t149954),(5,t149955)])
theorem t110720_ok : checkTreeNode 11 72 10 [5,0,0,3,1,0,9,7,6,2] [] [] t110720 = true := by
  dsimp only [t110720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149952_ok,t149953_ok,t149954_ok,t149955_ok]
  decide +kernel
def t110719 : CertTree := (.conflictDup 3 6 7 9)
theorem t110719_ok : checkTreeNode 11 72 10 [5,0,0,3,1,9,0,7,6,2] [] [] t110719 = true := by
  decide +kernel
def t110718 : CertTree := (.conflictDup 2 5 7 9)
theorem t110718_ok : checkTreeNode 11 72 10 [5,0,9,3,1,0,0,7,6,2] [] [] t110718 = true := by
  decide +kernel
def t110717 : CertTree := (.branch false t149948 [(2,t149949),(5,t149950),(6,t149951)])
theorem t110717_ok : checkTreeNode 11 72 10 [5,9,0,3,1,0,0,7,6,2] [] [] t110717 = true := by
  dsimp only [t110717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149948_ok,t149949_ok,t149950_ok,t149951_ok]
  decide +kernel
def t110716 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t110716_ok : checkTreeNode 11 72 10 [5,0,0,3,1,0,0,7,6,2] [9] [] t110716 = true := by
  decide +kernel
def t110715 : CertTree := (.branch false t149944 [(2,t149945),(5,t149946),(6,t149947)])
theorem t110715_ok : checkTreeNode 11 72 10 [5,7,0,3,1,0,0,9,6,2] [] [] t110715 = true := by
  dsimp only [t110715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149944_ok,t149945_ok,t149946_ok,t149947_ok]
  decide +kernel
def t110714 : CertTree := (.branch false t149940 [(2,t149941),(5,t149942),(7,t149943)])
theorem t110714_ok : checkTreeNode 11 72 10 [5,7,0,3,1,0,9,0,6,2] [] [] t110714 = true := by
  dsimp only [t110714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149940_ok,t149941_ok,t149942_ok,t149943_ok]
  decide +kernel
def t110713 : CertTree := (.dual 11 [(1,p 0x2aa90730739439c834618828c2),(3,p 0x2239ce),(1,p 0x4210)] [])
theorem t110713_ok : checkTreeNode 11 72 10 [5,7,0,3,1,9,0,0,6,2] [] [] t110713 = true := by
  decide +kernel
def t110712 : CertTree := (.conflictDup 0 2 2 4)
theorem t110712_ok : checkTreeNode 11 72 10 [5,7,9,3,1,0,0,0,6,2] [] [] t110712 = true := by
  decide +kernel
def t110711 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110711_ok : checkTreeNode 11 72 10 [5,7,0,3,1,0,0,0,6,2] [9] [] t110711 = true := by
  decide +kernel
def t110710 : CertTree := (.branch false t149936 [(2,t149937),(5,t149938),(6,t149939)])
theorem t110710_ok : checkTreeNode 11 72 10 [5,6,0,3,1,0,0,8,7,2] [] [] t110710 = true := by
  dsimp only [t110710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149936_ok,t149937_ok,t149938_ok,t149939_ok]
  decide +kernel
def t110709 : CertTree := (.branch false t149932 [(2,t149933),(5,t149934),(7,t149935)])
theorem t110709_ok : checkTreeNode 11 72 10 [5,6,0,3,1,0,8,0,7,2] [] [] t110709 = true := by
  dsimp only [t110709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149932_ok,t149933_ok,t149934_ok,t149935_ok]
  decide +kernel
def t110708 : CertTree := (.advance 8 10 t149931)
theorem t110708_ok : checkTreeNode 11 72 10 [5,6,0,3,1,0,9,7,8,2] [] [] t110708 = true := by
  dsimp only [t110708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149931_ok]
  decide +kernel
def t110707 : CertTree := (.conflictDup 4 6 8 10)
theorem t110707_ok : checkTreeNode 11 72 10 [5,6,0,3,1,9,0,7,8,2] [] [] t110707 = true := by
  decide +kernel
def t110706 : CertTree := (.conflictDup 1 3 7 9)
theorem t110706_ok : checkTreeNode 11 72 10 [5,6,9,3,1,0,0,7,8,2] [] [] t110706 = true := by
  decide +kernel
def t110705 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110705_ok : checkTreeNode 11 72 10 [5,6,0,3,1,0,0,7,8,2] [9] [] t110705 = true := by
  decide +kernel
def t71021 : CertTree := (.dual 10000 [(3333,p 0x2268c628631058a1082),(3334,p 0x739c1084)] [])
theorem t71021_ok : checkTreeNode 11 72 9 [6,0,0,3,1,0,0,8,5,2] [] [] t71021 = true := by
  decide +kernel
def t71020 : CertTree := (.dual 10008 [(152,p 0x54a41ca94628a31079a2882),(909,p 0x54a41c88e62873106962082),(1363,p 0x84201084)] [])
theorem t71020_ok : checkTreeNode 11 72 9 [6,0,0,3,1,0,8,0,5,2] [] [] t71020 = true := by
  decide +kernel
def t71019 : CertTree := (.dual 137 [(7,p 0x55528e614728a39079a3082),(2,p 0x5511ce60e728739069a2882),(8,p 0x54739c58a1082)] [])
theorem t71019_ok : checkTreeNode 11 72 9 [6,0,0,3,1,8,0,0,5,2] [] [] t71019 = true := by
  decide +kernel
def t71018 : CertTree := (.dual 9999 [(1333,p 0x5553c7314398818c3162082),(667,p 0x153c63181084)] [])
theorem t71018_ok : checkTreeNode 11 72 9 [6,0,8,3,1,0,0,0,5,2] [] [] t71018 = true := by
  decide +kernel
def t71017 : CertTree := (.branch false t110722 [(2,t110723),(5,t110724),(6,t110725),(7,t110726)])
theorem t71017_ok : checkTreeNode 11 72 9 [6,8,0,3,1,0,0,0,5,2] [] [] t71017 = true := by
  dsimp only [t71017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110722_ok,t110723_ok,t110724_ok,t110725_ok,t110726_ok]
  decide +kernel
def t71016 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t71016_ok : checkTreeNode 11 72 9 [6,0,0,3,1,0,0,0,5,2] [8] [] t71016 = true := by
  decide +kernel
def t71015 : CertTree := (.advance 8 10 t110721)
theorem t71015_ok : checkTreeNode 11 72 9 [6,5,0,3,1,0,0,8,7,2] [] [] t71015 = true := by
  dsimp only [t71015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110721_ok]
  decide +kernel
def t71014 : CertTree := (.dual 10 [(1,p 0x2a520e448314418834518828c2),(1,p 0x4210)] [])
theorem t71014_ok : checkTreeNode 11 72 9 [6,5,0,3,1,0,8,0,7,2] [] [] t71014 = true := by
  decide +kernel
def t71013 : CertTree := (.conflictDup 4 6 8 10)
theorem t71013_ok : checkTreeNode 11 72 9 [6,5,0,3,1,8,0,0,7,2] [] [] t71013 = true := by
  decide +kernel
def t71012 : CertTree := (.conflictDup 0 2 2 4)
theorem t71012_ok : checkTreeNode 11 72 9 [6,5,8,3,1,0,0,0,7,2] [] [] t71012 = true := by
  decide +kernel
def t71011 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71011_ok : checkTreeNode 11 72 9 [6,5,0,3,1,0,0,0,7,2] [8] [] t71011 = true := by
  decide +kernel
def t71010 : CertTree := (.branch false t110716 [(1,t110717),(2,t110718),(5,t110719),(6,t110720)])
theorem t71010_ok : checkTreeNode 11 72 9 [5,0,0,3,1,0,0,7,6,2] [] [] t71010 = true := by
  dsimp only [t71010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110716_ok,t110717_ok,t110718_ok,t110719_ok,t110720_ok]
  decide +kernel
def t71009 : CertTree := (.branch false t110711 [(2,t110712),(5,t110713),(6,t110714),(7,t110715)])
theorem t71009_ok : checkTreeNode 11 72 9 [5,7,0,3,1,0,0,0,6,2] [] [] t71009 = true := by
  dsimp only [t71009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110711_ok,t110712_ok,t110713_ok,t110714_ok,t110715_ok]
  decide +kernel
def t71008 : CertTree := (.dual 9998 [(690,p 0x99062883106962882),(344,p 0x88e62873105962882),(1725,p 0x1084)] [])
theorem t71008_ok : checkTreeNode 11 72 9 [5,0,0,3,1,0,8,6,7,2] [] [] t71008 = true := by
  decide +kernel
def t71007 : CertTree := (.conflictDup 4 6 8 10)
theorem t71007_ok : checkTreeNode 11 72 9 [5,0,0,3,1,8,0,6,7,2] [] [] t71007 = true := by
  decide +kernel
def t71006 : CertTree := (.dual 2 [(1,p 0x3cd18c50a1082),(1,p 0x39ce)] [])
theorem t71006_ok : checkTreeNode 11 72 9 [5,0,8,3,1,0,0,6,7,2] [] [] t71006 = true := by
  decide +kernel
def t71005 : CertTree := (.conflictDup 0 2 7 9)
theorem t71005_ok : checkTreeNode 11 72 9 [5,8,0,3,1,0,0,6,7,2] [] [] t71005 = true := by
  decide +kernel
def t71004 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t71004_ok : checkTreeNode 11 72 9 [5,0,0,3,1,0,0,6,7,2] [8] [] t71004 = true := by
  decide +kernel
def t71003 : CertTree := (.advance 8 10 t110710)
theorem t71003_ok : checkTreeNode 11 72 9 [5,6,0,3,1,0,0,8,7,2] [] [] t71003 = true := by
  dsimp only [t71003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110710_ok]
  decide +kernel
def t71002 : CertTree := (.advance 8 10 t110709)
theorem t71002_ok : checkTreeNode 11 72 9 [5,6,0,3,1,0,8,0,7,2] [] [] t71002 = true := by
  dsimp only [t71002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110709_ok]
  decide +kernel
def t71001 : CertTree := (.conflictDup 4 6 8 10)
theorem t71001_ok : checkTreeNode 11 72 9 [5,6,0,3,1,8,0,0,7,2] [] [] t71001 = true := by
  decide +kernel
def t71000 : CertTree := (.conflictDup 0 2 2 4)
theorem t71000_ok : checkTreeNode 11 72 9 [5,6,8,3,1,0,0,0,7,2] [] [] t71000 = true := by
  decide +kernel
def t70999 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t70999_ok : checkTreeNode 11 72 9 [5,6,0,3,1,0,0,0,7,2] [8] [] t70999 = true := by
  decide +kernel
def t70998 : CertTree := (.branch false t110705 [(2,t110706),(5,t110707),(6,t110708)])
theorem t70998_ok : checkTreeNode 11 72 9 [5,6,0,3,1,0,0,7,8,2] [] [] t70998 = true := by
  dsimp only [t70998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110705_ok,t110706_ok,t110707_ok,t110708_ok]
  decide +kernel
def t70997 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t70997_ok : checkTreeNode 11 72 9 [5,6,0,3,1,0,8,7,0,2] [] [] t70997 = true := by
  decide +kernel
def t70996 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730a39441c834618830c2),(1429,p 0xa4a418c6)] [])
theorem t70996_ok : checkTreeNode 11 72 9 [5,6,0,3,1,8,0,7,0,2] [] [] t70996 = true := by
  decide +kernel
def t70995 : CertTree := (.conflictDup 0 2 2 4)
theorem t70995_ok : checkTreeNode 11 72 9 [5,6,8,3,1,0,0,7,0,2] [] [] t70995 = true := by
  decide +kernel
def t70994 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t70994_ok : checkTreeNode 11 72 9 [5,6,0,3,1,0,0,7,0,2] [8] [] t70994 = true := by
  decide +kernel
def t39062 : CertTree := (.branch false t71016 [(1,t71017),(2,t71018),(5,t71019),(6,t71020),(7,t71021)])
theorem t39062_ok : checkTreeNode 11 72 8 [6,0,0,3,1,0,0,0,5,2] [] [] t39062 = true := by
  dsimp only [t39062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71016_ok,t71017_ok,t71018_ok,t71019_ok,t71020_ok,t71021_ok]
  decide +kernel
def t39061 : CertTree := (.branch false t71011 [(2,t71012),(5,t71013),(6,t71014),(7,t71015)])
theorem t39061_ok : checkTreeNode 11 72 8 [6,5,0,3,1,0,0,0,7,2] [] [] t39061 = true := by
  dsimp only [t39061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71011_ok,t71012_ok,t71013_ok,t71014_ok,t71015_ok]
  decide +kernel
def t39060 : CertTree := (.dual 10 [(1,p 0xa949415448314418834518828c2)] [])
theorem t39060_ok : checkTreeNode 11 72 8 [6,5,0,3,1,0,0,7,0,2] [] [] t39060 = true := by
  decide +kernel
def t39059 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t39059_ok : checkTreeNode 11 72 8 [6,5,0,3,1,0,7,0,0,2] [] [] t39059 = true := by
  decide +kernel
def t39058 : CertTree := (.conflictDup 0 2 3 6)
theorem t39058_ok : checkTreeNode 11 72 8 [6,5,0,3,1,7,0,0,0,2] [] [] t39058 = true := by
  decide +kernel
def t39057 : CertTree := (.conflictDup 0 2 2 5)
theorem t39057_ok : checkTreeNode 11 72 8 [6,5,7,3,1,0,0,0,0,2] [] [] t39057 = true := by
  decide +kernel
def t39056 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t39056_ok : checkTreeNode 11 72 8 [6,5,0,3,1,0,0,0,0,2] [7] [] t39056 = true := by
  decide +kernel
def t39055 : CertTree := (.advance 8 10 t71010)
theorem t39055_ok : checkTreeNode 11 72 8 [5,0,0,3,1,0,0,7,6,2] [] [] t39055 = true := by
  dsimp only [t39055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71010_ok]
  decide +kernel
def t39054 : CertTree := (.dual 10 [(1,p 0x54a41c89062883106962882),(1,p 0x84201084),(1,p 0x1084)] [])
theorem t39054_ok : checkTreeNode 11 72 8 [5,0,0,3,1,0,7,0,6,2] [] [] t39054 = true := by
  decide +kernel
def t39053 : CertTree := (.conflictDup 4 6 8 10)
theorem t39053_ok : checkTreeNode 11 72 8 [5,0,0,3,1,7,0,0,6,2] [] [] t39053 = true := by
  decide +kernel
def t39052 : CertTree := (.dual 9999 [(1176,p 0x5553c7314398818c3162882),(589,p 0xa9e68c62863101084),(1176,p 0x2239ce)] [])
theorem t39052_ok : checkTreeNode 11 72 8 [5,0,7,3,1,0,0,0,6,2] [] [] t39052 = true := by
  decide +kernel
def t39051 : CertTree := (.advance 8 10 t71009)
theorem t39051_ok : checkTreeNode 11 72 8 [5,7,0,3,1,0,0,0,6,2] [] [] t39051 = true := by
  dsimp only [t39051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71009_ok]
  decide +kernel
def t39050 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t39050_ok : checkTreeNode 11 72 8 [5,0,0,3,1,0,0,0,6,2] [7] [] t39050 = true := by
  decide +kernel
def t39049 : CertTree := (.branch false t71004 [(1,t71005),(2,t71006),(5,t71007),(6,t71008)])
theorem t39049_ok : checkTreeNode 11 72 8 [5,0,0,3,1,0,0,6,7,2] [] [] t39049 = true := by
  dsimp only [t39049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71004_ok,t71005_ok,t71006_ok,t71007_ok,t71008_ok]
  decide +kernel
def t39048 : CertTree := (.dual 9 [(1,p 0xa94940a49c89062883105962882),(1,p 0xa4a41084)] [])
theorem t39048_ok : checkTreeNode 11 72 8 [5,0,0,3,1,0,7,6,0,2] [] [] t39048 = true := by
  decide +kernel
def t39047 : CertTree := (.dual 9998 [(714,p 0xa94941528e614728839069a3082),(1429,p 0xa4a438a1082)] [])
theorem t39047_ok : checkTreeNode 11 72 8 [5,0,0,3,1,7,0,6,0,2] [] [] t39047 = true := by
  decide +kernel
def t39046 : CertTree := (.dual 10001 [(667,p 0xa949415448314398818c3162882),(333,p 0xa9494153c7314318818c3162882),(1000,p 0x2a525044d18c50a1082)] [])
theorem t39046_ok : checkTreeNode 11 72 8 [5,0,7,3,1,0,0,6,0,2] [] [] t39046 = true := by
  decide +kernel
def t39045 : CertTree := (.dual 10 [(1,p 0xa949415448314418834518828c2)] [])
theorem t39045_ok : checkTreeNode 11 72 8 [5,7,0,3,1,0,0,6,0,2] [] [] t39045 = true := by
  decide +kernel
def t39044 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t39044_ok : checkTreeNode 11 72 8 [5,0,0,3,1,0,0,6,0,2] [7] [] t39044 = true := by
  decide +kernel
def t39043 : CertTree := (.branch false t70999 [(2,t71000),(5,t71001),(6,t71002),(7,t71003)])
theorem t39043_ok : checkTreeNode 11 72 8 [5,6,0,3,1,0,0,0,7,2] [] [] t39043 = true := by
  dsimp only [t39043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70999_ok,t71000_ok,t71001_ok,t71002_ok,t71003_ok]
  decide +kernel
def t39042 : CertTree := (.branch false t70994 [(2,t70995),(5,t70996),(6,t70997),(8,t70998)])
theorem t39042_ok : checkTreeNode 11 72 8 [5,6,0,3,1,0,0,7,0,2] [] [] t39042 = true := by
  dsimp only [t39042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70994_ok,t70995_ok,t70996_ok,t70997_ok,t70998_ok]
  decide +kernel
def t39041 : CertTree := (.dual 10 [(1,p 0xaaa520e448314418834518828c2),(1,p 0x264210)] [])
theorem t39041_ok : checkTreeNode 11 72 8 [5,6,0,3,1,0,7,0,0,2] [] [] t39041 = true := by
  decide +kernel
def t39040 : CertTree := (.conflictDup 0 2 3 6)
theorem t39040_ok : checkTreeNode 11 72 8 [5,6,0,3,1,7,0,0,0,2] [] [] t39040 = true := by
  decide +kernel
def t39039 : CertTree := (.conflictDup 0 2 2 5)
theorem t39039_ok : checkTreeNode 11 72 8 [5,6,7,3,1,0,0,0,0,2] [] [] t39039 = true := by
  decide +kernel
def t39038 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t39038_ok : checkTreeNode 11 72 8 [5,6,0,3,1,0,0,0,0,2] [7] [] t39038 = true := by
  decide +kernel
def t18825 : CertTree := (.dual 50 [(2,p 0x55524c512620d34b),(1,p 0x5511cc50e620d2cb),(2,p 0x54f1cc50e620b2cb),(8,p 0x143),(17,p 0x3)] [])
theorem t18825_ok : checkTreeNode 11 72 7 [0,0,0,3,1,0,0,6,5,2] [] [] t18825 = true := by
  decide +kernel
def t18824 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e620b2c9),(666,p 0xa9483911cc50e620b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t18824_ok : checkTreeNode 11 72 7 [0,0,0,3,1,0,6,0,5,2] [] [] t18824 = true := by
  decide +kernel
def t18823 : CertTree := (.conflictDup 4 6 8 10)
theorem t18823_ok : checkTreeNode 11 72 7 [0,0,0,3,1,6,0,0,5,2] [] [] t18823 = true := by
  decide +kernel
def t18822 : CertTree := (.dual 9999 [(833,p 0xaaa98e628631031862c9),(417,p 0xaa688c62863103186249),(208,p 0x2a89e318a249),(209,p 0x1e318c1c3),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t18822_ok : checkTreeNode 11 72 7 [0,0,6,3,1,0,0,0,5,2] [] [] t18822 = true := by
  decide +kernel
def t18821 : CertTree := (.dual 10 [(1,p 0xaaa890628831068a310b),(1,p 0x108403)] [])
theorem t18821_ok : checkTreeNode 11 72 7 [0,6,0,3,1,0,0,0,5,2] [] [] t18821 = true := by
  decide +kernel
def t18820 : CertTree := (.advance 8 10 t39062)
theorem t18820_ok : checkTreeNode 11 72 7 [6,0,0,3,1,0,0,0,5,2] [] [] t18820 = true := by
  dsimp only [t18820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39062_ok]
  decide +kernel
def t18819 : CertTree := (.dual 30 [(1,p 0x1555520c50e620d2cb),(2,p 0x155511cc50c620b249),(2,p 0xa9e78c62871c7),(1,p 0x1e318c145),(9,p 0x3)] [])
theorem t18819_ok : checkTreeNode 11 72 7 [0,0,0,3,1,0,0,0,5,2] [6] [] t18819 = true := by
  decide +kernel
def t18818 : CertTree := (.dual 10 [(1,p 0xaaa890628831068a310b),(1,p 0x108403)] [])
theorem t18818_ok : checkTreeNode 11 72 7 [0,5,0,3,1,0,0,0,6,2] [] [] t18818 = true := by
  decide +kernel
def t18817 : CertTree := (.dual 10 [(1,p 0x1529282a890628831068a310b),(4,p 0x129483)] [])
theorem t18817_ok : checkTreeNode 11 72 7 [0,5,0,3,1,0,0,6,0,2] [] [] t18817 = true := by
  decide +kernel
def t18816 : CertTree := (.dual 10000 [(217,p 0x1554a41ca90628731068a310b),(870,p 0x1554a41c890628731058a310b),(652,p 0x1521080c6305),(218,p 0xa908405),(652,p 0x149485)] [])
theorem t18816_ok : checkTreeNode 11 72 7 [0,5,0,3,1,0,6,0,0,2] [] [] t18816 = true := by
  decide +kernel
def t18815 : CertTree := (.dual 9999 [(571,p 0x1555528e614728739068c310d),(858,p 0xaaa78e73073943863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t18815_ok : checkTreeNode 11 72 7 [0,5,0,3,1,6,0,0,0,2] [] [] t18815 = true := by
  decide +kernel
def t18814 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t18814_ok : checkTreeNode 11 72 7 [0,5,6,3,1,0,0,0,0,2] [] [] t18814 = true := by
  decide +kernel
def t18813 : CertTree := (.branch false t39056 [(2,t39057),(5,t39058),(6,t39059),(7,t39060),(8,t39061)])
theorem t18813_ok : checkTreeNode 11 72 7 [6,5,0,3,1,0,0,0,0,2] [] [] t18813 = true := by
  dsimp only [t18813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39056_ok,t39057_ok,t39058_ok,t39059_ok,t39060_ok,t39061_ok]
  decide +kernel
def t18812 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628731068a310b),(2,p 0x2aaaa88e62863105883109),(2,p 0x1554f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t18812_ok : checkTreeNode 11 72 7 [0,5,0,3,1,0,0,0,0,2] [6] [] t18812 = true := by
  decide +kernel
def t18811 : CertTree := (.branch false t39050 [(1,t39051),(2,t39052),(5,t39053),(6,t39054),(7,t39055)])
theorem t18811_ok : checkTreeNode 11 72 7 [5,0,0,3,1,0,0,0,6,2] [] [] t18811 = true := by
  dsimp only [t18811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39050_ok,t39051_ok,t39052_ok,t39053_ok,t39054_ok,t39055_ok]
  decide +kernel
def t18810 : CertTree := (.branch false t39044 [(1,t39045),(2,t39046),(5,t39047),(6,t39048),(8,t39049)])
theorem t18810_ok : checkTreeNode 11 72 7 [5,0,0,3,1,0,0,6,0,2] [] [] t18810 = true := by
  dsimp only [t18810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39044_ok,t39045_ok,t39046_ok,t39047_ok,t39048_ok,t39049_ok]
  decide +kernel
def t18809 : CertTree := (.dual 9 [(1,p 0x1554a41c89062883105962882),(1,p 0x94a41084)] [])
theorem t18809_ok : checkTreeNode 11 72 7 [5,0,0,3,1,0,6,0,0,2] [] [] t18809 = true := by
  decide +kernel
def t18808 : CertTree := (.dual 10000 [(312,p 0x1555528e612728939079a3082),(313,p 0x1555524e610728839069a3082),(938,p 0x154c739c48a1082),(156,p 0x1544739c48a1082),(781,p 0x5511ce70a1082)] [])
theorem t18808_ok : checkTreeNode 11 72 7 [5,0,0,3,1,6,0,0,0,2] [] [] t18808 = true := by
  decide +kernel
def t18807 : CertTree := (.dual 50 [(2,p 0x15555549314498818c31a2882),(1,p 0x15555447314398818c3162882),(2,p 0xaaaa9e398a1cc4162882),(3,p 0x5484201084),(2,p 0x4c84201084),(3,p 0x94a41084)] [])
theorem t18807_ok : checkTreeNode 11 72 7 [5,0,6,3,1,0,0,0,0,2] [] [] t18807 = true := by
  decide +kernel
def t18806 : CertTree := (.branch false t39038 [(2,t39039),(5,t39040),(6,t39041),(7,t39042),(8,t39043)])
theorem t18806_ok : checkTreeNode 11 72 7 [5,6,0,3,1,0,0,0,0,2] [] [] t18806 = true := by
  dsimp only [t18806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39038_ok,t39039_ok,t39040_ok,t39041_ok,t39042_ok,t39043_ok]
  decide +kernel
def t18805 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873106962882),(2,p 0x2aaaa88e62863105922082),(2,p 0x1554f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t18805_ok : checkTreeNode 11 72 7 [5,0,0,3,1,0,0,0,0,2] [6] [] t18805 = true := by
  decide +kernel
def t6857 : CertTree := (.branch false t18819 [(0,t18820),(1,t18821),(2,t18822),(5,t18823),(6,t18824),(7,t18825)])
theorem t6857_ok : checkTreeNode 11 72 6 [0,0,0,3,1,0,0,0,5,2] [] [] t6857 = true := by
  dsimp only [t6857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18819_ok,t18820_ok,t18821_ok,t18822_ok,t18823_ok,t18824_ok,t18825_ok]
  decide +kernel
def t6856 : CertTree := (.dual 10000 [(588,p 0x2a525055320c510620d2cb),(294,p 0x2a52505511cc50e620b2cb),(491,p 0x2a525044d18c50c620b145),(196,p 0xa4a439ce143),(1764,p 0x4a52143)] [])
theorem t6856_ok : checkTreeNode 11 72 6 [0,0,0,3,1,0,0,5,0,2] [] [] t6856 = true := by
  decide +kernel
def t6855 : CertTree := (.dual 50 [(2,p 0x2aa94839524c512620d34b),(1,p 0x2aa9483911cc50e620d2cb),(2,p 0x2aa94838f1cc50e620b2cb),(3,p 0x2a4210143),(2,p 0x264210143),(3,p 0x4a52143),(17,p 0x3)] [])
theorem t6855_ok : checkTreeNode 11 72 6 [0,0,0,3,1,0,5,0,0,2] [] [] t6855 = true := by
  decide +kernel
def t6854 : CertTree := (.dual 50 [(2,p 0x2aaaa51cc24e512720d34b),(1,p 0x2aaaa41cc1ce50e720d2cb),(2,p 0x2aaaa39cc1ce50e720b2cb),(3,p 0x2a4210143),(2,p 0x264210143),(3,p 0x4a52143),(17,p 0x3)] [])
theorem t6854_ok : checkTreeNode 11 72 6 [0,0,0,3,1,5,0,0,0,2] [] [] t6854 = true := by
  decide +kernel
def t6853 : CertTree := (.dual 9999 [(833,p 0x2aaaa98e628631031862c9),(417,p 0x2aaa688c62863103186249),(208,p 0xaaa89e318a249),(209,p 0x29291e318c1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t6853_ok : checkTreeNode 11 72 6 [0,0,5,3,1,0,0,0,0,2] [] [] t6853 = true := by
  decide +kernel
def t6852 : CertTree := (.branch false t18812 [(0,t18813),(2,t18814),(5,t18815),(6,t18816),(7,t18817),(8,t18818)])
theorem t6852_ok : checkTreeNode 11 72 6 [0,5,0,3,1,0,0,0,0,2] [] [] t6852 = true := by
  dsimp only [t6852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18812_ok,t18813_ok,t18814_ok,t18815_ok,t18816_ok,t18817_ok,t18818_ok]
  decide +kernel
def t6851 : CertTree := (.branch false t18805 [(1,t18806),(2,t18807),(5,t18808),(6,t18809),(7,t18810),(8,t18811)])
theorem t6851_ok : checkTreeNode 11 72 6 [5,0,0,3,1,0,0,0,0,2] [] [] t6851 = true := by
  dsimp only [t6851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18805_ok,t18806_ok,t18807_ok,t18808_ok,t18809_ok,t18810_ok,t18811_ok]
  decide +kernel
def t6850 : CertTree := (.dual 30 [(1,p 0x55555520c50e620d2cb),(2,p 0x5555511cc50c620b249),(2,p 0x2aa9e78c62871c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t6850_ok : checkTreeNode 11 72 6 [0,0,0,3,1,0,0,0,0,2] [5] [] t6850 = true := by
  decide +kernel
def t1949 : CertTree := (.branch false t6850 [(0,t6851),(1,t6852),(2,t6853),(5,t6854),(6,t6855),(7,t6856),(8,t6857)])
theorem t1949_ok : checkTreeNode 11 72 5 [0,0,0,3,1,0,0,0,0,2] [] [] t1949 = true := by
  dsimp only [t1949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6850_ok,t6851_ok,t6852_ok,t6853_ok,t6854_ok,t6855_ok,t6856_ok,t6857_ok]
  decide +kernel
def t378 : CertTree := (.advance 3 5 t1949)
theorem t378_ok : checkTreeNode 11 72 4 [0,0,0,3,1,0,0,0,0,2] [] [] t378 = true := by
  dsimp only [t378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1949_ok]
  decide +kernel
end Pure11L72
